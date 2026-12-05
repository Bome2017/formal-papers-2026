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

public import Papers.arxiv_2607_22478.KoszulComplex
public import Papers.arxiv_2607_22478.LinearIndependence
public import Papers.arxiv_2607_22478.WeakDeRham

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# The ReLU$^k$ Neural de Rham Complex and Arbitrary-Dimensional Exactness

Formalizes Sections 3 and 6 (`\ref{sec:relu-complex}` and `\ref{sec:main}`) of `arXiv:2607.22478`:

1. **Neuron-wise $\mathrm{ReLU}^k$ differential forms and differential inclusion**
   (Proposition 3.1 `\ref{prop:inclusion}`):
   for $k \ge d$ and $0 \le p \le d$, defines the finite-dimensional neural differential form
   spaces $\mathcal{C}^p = \{\sum_{i=1}^n \sigma_{k-p}(s_i) \alpha_i : \alpha_i \in \Lambda^p\}$
   inside `AEEqForm d Ω p` (`neuralFormSubmoduleAE`), establishes the single-neuron exterior
   derivative identity
   $d(\sigma_{k-p}(s_i)\alpha) = (k - p)\sigma_{k-p-1}(s_i)\, ds_i \wedge \alpha$
   (`hasWeakExtDerivOn_ridgeFormOn_succ`, `weakExtDerivAE_neuronFormAE_succ`), proves the
   differential inclusion $d\mathcal{C}^p \subset \mathcal{C}^{p+1}$
   (`neuralFormSubmoduleAE_le_weakDeRhamSubmodule`, `weakExtDerivLinear_mem_neuralFormSubmoduleAE`),
   and constructs the cochain subcomplex `neuralDeRhamComplex` (`\ref{eq:relu-complex}`).
2. **Exactness in arbitrary dimension** (Theorem 6.2 `\ref{thm:exact}`):
   under $k \ge d$, $\omega_i \neq 0$, and linear independence of $\{\sigma_{k-d}(s_i)\}_{i=1}^n$,
   proves unique neuron-wise decomposition (`eq_zero_of_sum_neuronFormAE_eq_zero`), degreewise
   kernel--range identities (`ker_neuralExtDerivLinear_zero`,
   `range_neuralExtDerivLinear_eq_ker`, `surjective_neuralExtDerivLinear_pred`), and homological
   exactness/acyclicity (`neuralDeRhamComplex_exactAt`, `neuralDeRhamComplex_acyclic`), as well
   as corollaries under the geometric nondegeneracy assumption `IsNondegenerateNeurons`.

## Main declarations

* `Papers.arxiv_2607_22478.ridgeFormOn`, `Papers.arxiv_2607_22478.ridgeFormAE`,
  `Papers.arxiv_2607_22478.neuronFormOn`, `Papers.arxiv_2607_22478.neuronFormAE`:
  single-neuron $\mathrm{ReLU}^r$ differential $p$-forms.
* `Papers.arxiv_2607_22478.hasWeakExtDerivOn_ridgeFormOn_succ`,
  `Papers.arxiv_2607_22478.weakExtDerivAE_neuronFormAE_succ`: weak exterior derivative of
  $\sigma_{r+1}(s_i)\alpha$.
* `Papers.arxiv_2607_22478.neuralFormSubmoduleAE`,
  `Papers.arxiv_2607_22478.mem_neuralFormSubmoduleAE_iff`: the neural $p$-form spaces
  $\mathcal{C}^p$.
* `Papers.arxiv_2607_22478.neuralFormSubmoduleAE_le_weakDeRhamSubmodule`,
  `Papers.arxiv_2607_22478.weakExtDerivLinear_mem_neuralFormSubmoduleAE`,
  `Papers.arxiv_2607_22478.neuralExtDerivLinear`,
  `Papers.arxiv_2607_22478.neuralDeRhamComplex`: differential inclusion and the neural de Rham
  cochain complex.
* `Papers.arxiv_2607_22478.ker_neuralExtDerivLinear_zero`,
  `Papers.arxiv_2607_22478.range_neuralExtDerivLinear_eq_ker`,
  `Papers.arxiv_2607_22478.surjective_neuralExtDerivLinear_pred`,
  `Papers.arxiv_2607_22478.neuralDeRhamComplex_exactAt`,
  `Papers.arxiv_2607_22478.neuralDeRhamComplex_acyclic`: exactness of the neural de Rham
  complex in arbitrary dimension.

## Source correspondence

Corresponds to Section 3 (`\ref{sec:relu-complex}`, Proposition 3.1 `\ref{prop:inclusion}`,
`\ref{eq:relu-complex}`) and Section 6 (`\ref{sec:main}`, Theorem 6.2 `\ref{thm:exact}`,
`\ref{eq:derham}`) of `arXiv:2607.22478`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_22478

open CategoryTheory MeasureTheory TopologicalSpace

/-! ### Section 1: Single-Neuron Differential Forms and Differential Inclusion (Proposition 3.1) -/

section SingleNeuronForms

/-- Single-neuron `r`-th ReLU differential `p`-form `x ↦ σ_r(⟪ω, x⟫ + b) • α` on `ℝ^d`. -/
def ridgeFormOn {d p : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ :=
  fun x ↦ SimplexSpline.posPow r (ridgeAffine ω b x) • α

theorem ridgeFormOn_def {d p : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    ridgeFormOn ω b r α = fun x ↦ SimplexSpline.posPow r (ridgeAffine ω b x) • α := rfl

@[simp, grind =]
theorem ridgeFormOn_apply {d p : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ridgeFormOn ω b r α x = SimplexSpline.posPow r (ridgeAffine ω b x) • α := rfl

theorem aestronglyMeasurable_ridgeFormOn {d p : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    AEStronglyMeasurable (ridgeFormOn ω b r α) μ :=
  (aestronglyMeasurable_posPow_ridgeAffine ω b r).smul_const α

theorem locallyIntegrableOn_ridgeFormOn {d p : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    LocallyIntegrableOn (ridgeFormOn ω b r α) Ω volume := by
  let L : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight α
  have hcomp : ridgeFormOn ω b r α = L ∘ fun x ↦ SimplexSpline.posPow r (ridgeAffine ω b x) := by
    ext x
    simp [L, ridgeFormOn_apply]
  rw [hcomp]
  exact L.locallyIntegrableOn_comp (locallyIntegrableOn_posPow_ridgeAffine Ω ω b r)

/-- `AEEqForm` class of the single-neuron form `x ↦ σ_r(⟪ω, x⟫ + b) • α` on `Ω`. -/
def ridgeFormAE {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) : AEEqForm d Ω p :=
  AEEqFun.mk (ridgeFormOn ω b r α) (aestronglyMeasurable_ridgeFormOn ω b r α)

theorem ridgeFormAE_def {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    ridgeFormAE Ω ω b r α =
      AEEqFun.mk (ridgeFormOn ω b r α) (aestronglyMeasurable_ridgeFormOn ω b r α) := rfl

theorem ridgeFormAE_coe_ae {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    (ridgeFormAE Ω ω b r α :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      ridgeFormOn ω b r α :=
  AEEqFun.coeFn_mk _ _

@[simp]
theorem ridgeFormAE_zero {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ) :
    ridgeFormAE Ω ω b r (0 : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) = 0 := by
  apply AEEqFun.ext
  filter_upwards [ridgeFormAE_coe_ae Ω ω b r 0,
    AEEqFun.coeFn_zero
      (α := EuclideanSpace ℝ (Fin d)) (β := EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ)
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx hz
  rw [hx, hz]
  simp [ridgeFormOn_apply]

@[simp]
theorem ridgeFormAE_add {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ)
    (α₁ α₂ : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    ridgeFormAE Ω ω b r (α₁ + α₂) =
      ridgeFormAE Ω ω b r α₁ + ridgeFormAE Ω ω b r α₂ := by
  apply AEEqFun.ext
  filter_upwards [ridgeFormAE_coe_ae Ω ω b r (α₁ + α₂),
    AEEqFun.coeFn_add (ridgeFormAE Ω ω b r α₁) (ridgeFormAE Ω ω b r α₂),
    ridgeFormAE_coe_ae Ω ω b r α₁, ridgeFormAE_coe_ae Ω ω b r α₂] with x hx hxadd hx1 hx2
  rw [hx, hxadd, Pi.add_apply, hx1, hx2]
  simp [ridgeFormOn_apply, smul_add]

@[simp]
theorem ridgeFormAE_smul {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ) (c : ℝ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    ridgeFormAE Ω ω b r (c • α) = c • ridgeFormAE Ω ω b r α := by
  apply AEEqFun.ext
  filter_upwards [ridgeFormAE_coe_ae Ω ω b r (c • α),
    AEEqFun.coeFn_smul c (ridgeFormAE Ω ω b r α),
    ridgeFormAE_coe_ae Ω ω b r α] with x hx hxsmul hx1
  rw [hx, hxsmul, Pi.smul_apply, hx1]
  simp only [ridgeFormOn_apply]
  rw [smul_comm]

/-- Single-neuron form `x ↦ σ_r(s_i(x)) • α` for neuron parameter family `θ`. -/
def neuronFormOn {d p : ℕ} {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ :=
  ridgeFormOn (neuronWeight (θ i)) (neuronBias (θ i)) r α

theorem neuronFormOn_def {d p : ℕ} {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n) :
    neuronFormOn θ r α i = ridgeFormOn (neuronWeight (θ i)) (neuronBias (θ i)) r α := rfl

@[simp, grind =]
theorem neuronFormOn_apply {d p : ℕ} {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    neuronFormOn θ r α i x = SimplexSpline.posPow r (ridgeParam (θ i) x) • α := by
  rw [neuronFormOn_def, ridgeFormOn_apply, ridgeParam_def]

/-- `AEEqForm` class of `neuronFormOn θ r α i` on `Ω`. -/
def neuronFormAE {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n) : AEEqForm d Ω p :=
  ridgeFormAE Ω (neuronWeight (θ i)) (neuronBias (θ i)) r α

theorem neuronFormAE_def {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n) :
    neuronFormAE Ω θ r α i = ridgeFormAE Ω (neuronWeight (θ i)) (neuronBias (θ i)) r α := rfl

theorem neuronFormAE_coe_ae {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n) :
    (neuronFormAE Ω θ r α i :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      neuronFormOn θ r α i :=
  ridgeFormAE_coe_ae Ω _ _ r α

@[simp]
theorem neuronFormAE_zero {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) (i : Fin n) :
    neuronFormAE Ω θ r (0 : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) i = 0 :=
  ridgeFormAE_zero Ω _ _ r

@[simp]
theorem neuronFormAE_add {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ)
    (α₁ α₂ : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n) :
    neuronFormAE Ω θ r (α₁ + α₂) i = neuronFormAE Ω θ r α₁ i + neuronFormAE Ω θ r α₂ i :=
  ridgeFormAE_add Ω _ _ r α₁ α₂

@[simp]
theorem neuronFormAE_smul {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) (c : ℝ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n) :
    neuronFormAE Ω θ r (c • α) i = c • neuronFormAE Ω θ r α i :=
  ridgeFormAE_smul Ω _ _ r c α

private lemma hasFDerivAt_posPow_ridgeAffine_of_ne {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d)} {b : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ridgeAffine ω b x ≠ 0) (m : ℕ) :
    HasFDerivAt (fun y ↦ SimplexSpline.posPow (m + 1) (ridgeAffine ω b y))
      ((((m + 1 : ℕ) : ℝ) * SimplexSpline.posPow m (ridgeAffine ω b x)) • innerSL ℝ ω) x := by
  have haff := hasFDerivAt_ridgeAffine ω b x
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : (fun y ↦ SimplexSpline.posPow (m + 1) (ridgeAffine ω b y)) =ᶠ[nhds x]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt (lipschitzWith_ridgeAffine ω b).continuous
        continuous_const).mem_nhds hneg] with y hy
      exact SimplexSpline.posPow_of_neg hy
    rw [SimplexSpline.posPow_of_neg hneg, mul_zero, zero_smul]
    exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  · have hev : (fun y ↦ SimplexSpline.posPow (m + 1) (ridgeAffine ω b y)) =ᶠ[nhds x]
        fun y ↦ (ridgeAffine ω b y) ^ (m + 1) := by
      filter_upwards [(isOpen_lt continuous_const
        (lipschitzWith_ridgeAffine ω b).continuous).mem_nhds hpos] with y hy
      exact SimplexSpline.posPow_of_nonneg (le_of_lt hy)
    rw [SimplexSpline.posPow_of_nonneg hpos.le]
    have hid : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) (ridgeAffine ω b x) :=
      hasDerivAt_id (ridgeAffine ω b x)
    have hpow := ((HasDerivAt.pow hid (m + 1)).comp_hasFDerivAt x haff).congr_of_eventuallyEq hev
    simpa [Nat.add_sub_cancel, mul_smul] using hpow

/-- Single-neuron exterior derivative formula (Proposition 3.1, equation (3.3)):
`d(σ_{m+1}(s) α) = (m + 1) σ_m(s) ds ∧ α` in the weak sense on `Ω`. -/
theorem hasWeakExtDerivOn_ridgeFormOn_succ {d p : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (m : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    HasWeakExtDerivOn Ω
      (ridgeFormOn ω b (m + 1) α)
      (ridgeFormOn ω b m (((m + 1 : ℕ) : ℝ) • covectorWedge (ridgeCovector ω) p α)) := by
  let L : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight α
  have hlip : LocallyLipschitz (ridgeFormOn ω b (m + 1) α) := by
    have hcomp : ridgeFormOn ω b (m + 1) α =
        L ∘ fun x ↦ SimplexSpline.posPow (m + 1) (ridgeAffine ω b x) := by
      ext x
      simp [L, ridgeFormOn_apply]
    rw [hcomp]
    exact L.lipschitzWith.locallyLipschitz.comp (locallyLipschitz_posPow_ridgeAffine_succ ω b m)
  have hw := hasWeakExtDerivOn_extDeriv_of_locallyLipschitzOn (Ω := Ω) fun x _ ↦
    let ⟨K, t, ht, hK⟩ := hlip x
    ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  refine hw.congr_ae Filter.EventuallyEq.rfl ?_
  by_cases hω : ω = 0
  · subst hω
    have hconst : ridgeFormOn 0 b (m + 1) α =
        constForm (SimplexSpline.posPow (m + 1) b • α) := by
      ext x
      simp [ridgeFormOn_apply, constForm_apply, ridgeAffine_apply]
    have hcov0 : ridgeCovector (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [ridgeCovector_eq_zero_iff]
    rw [hconst, extDeriv_constForm, hcov0]
    filter_upwards with x
    simp [ridgeFormOn_apply]
  · have hnull : ∀ᵐ x ∂volume, ridgeAffine ω b x ≠ 0 :=
      mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using measure_ridgeAffine_eq_zero_of_ne_zero hω b)
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hnull] with x hx _
    have hfd_scalar := hasFDerivAt_posPow_ridgeAffine_of_ne hx m
    have hclm :
        L.comp ((((m + 1 : ℕ) : ℝ) * SimplexSpline.posPow m (ridgeAffine ω b x)) •
          innerSL ℝ ω) =
        ((((m + 1 : ℕ) : ℝ) * SimplexSpline.posPow m (ridgeAffine ω b x)) •
          innerSL ℝ ω).smulRight α := by
      ext v w
      simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hfd_form : HasFDerivAt (ridgeFormOn ω b (m + 1) α)
        (((((m + 1 : ℕ) : ℝ) * SimplexSpline.posPow m (ridgeAffine ω b x)) •
          innerSL ℝ ω).smulRight α) x := by
      have hcomp : ridgeFormOn ω b (m + 1) α =
          L ∘ fun y ↦ SimplexSpline.posPow (m + 1) (ridgeAffine ω b y) := by
        ext y
        simp [L, ridgeFormOn_apply]
      rw [hcomp, ← hclm]
      exact L.hasFDerivAt.comp x hfd_scalar
    rw [extDeriv, hfd_form.fderiv, alternatizeUncurryFin_smulRight_eq_covectorWedge]
    have hof : ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) ℝ 0
        ((((m + 1 : ℕ) : ℝ) * SimplexSpline.posPow m (ridgeAffine ω b x)) • innerSL ℝ ω) =
        (((m + 1 : ℕ) : ℝ) * SimplexSpline.posPow m (ridgeAffine ω b x)) • ridgeCovector ω := by
      ext v
      simp [ridgeCovector_apply, smul_eq_mul]
    rw [hof, covectorWedge_smul_left, ridgeFormOn_apply, smul_smul, mul_comm]

/-- `AEEqForm` weak exterior derivative of `neuronFormAE Ω θ (m + 1) α i`. -/
theorem weakExtDerivAE_neuronFormAE_succ {d p : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (m : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n) :
    WeakExtDerivAE Ω
      (neuronFormAE Ω θ (m + 1) α i)
      (neuronFormAE Ω θ m
        (((m + 1 : ℕ) : ℝ) • covectorWedge (ridgeCovector (neuronWeight (θ i))) p α) i) :=
  (weakExtDerivAE_iff Ω _ _).mpr
    ((hasWeakExtDerivOn_ridgeFormOn_succ Ω (neuronWeight (θ i)) (neuronBias (θ i)) m α).congr_ae
      (neuronFormAE_coe_ae Ω θ (m + 1) α i).symm
      (neuronFormAE_coe_ae Ω θ m _ i).symm)

end SingleNeuronForms

/-! ### Section 2: The ReLU$^k$ Neural de Rham Subcomplex (Section 3) -/

section NeuralComplex

/-- The finite-dimensional neural differential `p`-form space `𝒞^p` on `Ω` (Section 3, eq. (3.1)),
defined for `p ≤ k` as the span of `σ_{k-p}(s_i) • α` (`α ∈ Λ^p`), and `⊥` for `k < p`. -/
def neuralFormSubmoduleAE (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (k p : ℕ) :
    Submodule ℝ (AEEqForm d Ω p) :=
  if p ≤ k then
    Submodule.span ℝ
      {u | ∃ (i : Fin n) (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ),
        u = neuronFormAE Ω θ (k - p) α i}
  else ⊥

theorem neuralFormSubmoduleAE_def (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (k p : ℕ) :
    neuralFormSubmoduleAE d Ω θ k p =
      if p ≤ k then
        Submodule.span ℝ
          {u | ∃ (i : Fin n) (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ),
            u = neuronFormAE Ω θ (k - p) α i}
      else ⊥ := rfl

/-- Characterization of `𝒞^p` (`p ≤ k`) as finite neuron-wise sums `∑ i, σ_{k-p}(s_i) • α_i`. -/
theorem mem_neuralFormSubmoduleAE_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))} {k p : ℕ} (hpk : p ≤ k)
    {u : AEEqForm d Ω p} :
    u ∈ neuralFormSubmoduleAE d Ω θ k p ↔
      ∃ α : Fin n → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ,
        u = ∑ i : Fin n, neuronFormAE Ω θ (k - p) (α i) i := by
  classical
  simp only [neuralFormSubmoduleAE_def, hpk, ↓reduceIte]
  constructor
  · intro hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, α, rfl⟩
      refine ⟨fun j ↦ if j = i then α else 0, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · exact ⟨fun _ ↦ 0, by simp⟩
    · rintro _ _ _ _ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
      refine ⟨fun i ↦ α₁ i + α₂ i, ?_⟩
      simp [Finset.sum_add_distrib]
    · rintro c _ _ ⟨α, rfl⟩
      refine ⟨fun i ↦ c • α i, ?_⟩
      simp [Finset.smul_sum]
  · rintro ⟨α, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, α i, rfl⟩

theorem sum_neuronFormAE_mem_neuralFormSubmoduleAE {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) {k p : ℕ} (hpk : p ≤ k)
    (α : Fin n → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    (∑ i : Fin n, neuronFormAE Ω θ (k - p) (α i) i) ∈ neuralFormSubmoduleAE d Ω θ k p :=
  (mem_neuralFormSubmoduleAE_iff hpk).mpr ⟨α, rfl⟩

/-- Every `u ∈ 𝒞^p` (`d ≤ k`) lies in the ambient weak de Rham space `H Λ^p(Ω)`. -/
theorem neuralFormSubmoduleAE_le_weakDeRhamSubmodule {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) {k : ℕ} (hk : d ≤ k) (p : ℕ) :
    neuralFormSubmoduleAE d Ω θ k p ≤ weakDeRhamSubmodule Ω p := by
  by_cases hpd : p < d
  · have hpk : p ≤ k := le_trans (le_of_lt hpd) hk
    intro u hu
    obtain ⟨α, rfl⟩ := (mem_neuralFormSubmoduleAE_iff hpk).mp hu
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hsub : k - p = (k - (p + 1)) + 1 := by omega
    rw [hsub, mem_weakDeRhamSubmodule_iff]
    exact ⟨_, weakExtDerivAE_neuronFormAE_succ Ω θ (k - (p + 1)) (α i) i⟩
  · have hdp : d ≤ p := not_lt.mp hpd
    have _ : Subsingleton (EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ) :=
      subsingleton_alternatingMap_of_lt (Nat.lt_succ_of_le hdp)
    by_cases hpk : p ≤ k
    · intro u hu
      obtain ⟨α, rfl⟩ := (mem_neuralFormSubmoduleAE_iff hpk).mp hu
      refine Submodule.sum_mem _ fun i _ ↦ mem_weakDeRhamSubmodule_iff.mpr ⟨0, ?_⟩
      exact (weakExtDerivAE_iff Ω _ _).mpr
        ((hasWeakExtDerivOn_zero_of_le hdp
          (locallyIntegrableOn_ridgeFormOn Ω (neuronWeight (θ i)) (neuronBias (θ i)) (k - p)
            (α i))).congr_ae
          (neuronFormAE_coe_ae Ω θ (k - p) (α i) i).symm AEEqFun.coeFn_zero.symm)
    · simp only [neuralFormSubmoduleAE_def, hpk, ite_false]
      exact bot_le

/-- Differential inclusion (Proposition 3.1): for `d ≤ k` and every `p : ℕ`, the weak exterior
derivative maps `𝒞^p` into `𝒞^{p + 1}`. -/
theorem weakExtDerivLinear_mem_neuralFormSubmoduleAE {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) {k : ℕ} (hk : d ≤ k) (p : ℕ)
    (u : neuralFormSubmoduleAE d Ω θ k p) :
    (weakExtDerivLinear Ω p ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩ :
        AEEqForm d Ω (p + 1)) ∈
      neuralFormSubmoduleAE d Ω θ k (p + 1) := by
  by_cases hpd : p < d
  · have hpk : p ≤ k := by omega
    have hp1k : p + 1 ≤ k := by omega
    obtain ⟨α, hu⟩ := (mem_neuralFormSubmoduleAE_iff hpk).mp u.2
    have hsub : k - p = (k - (p + 1)) + 1 := by omega
    let β : Fin n → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ := fun i ↦
      ((k - p : ℕ) : ℝ) • covectorWedge (ridgeCovector (neuronWeight (θ i))) p (α i)
    have hsum_s : ∀ s : Finset (Fin n),
        WeakExtDerivAE Ω
          (∑ i ∈ s, neuronFormAE Ω θ (k - p) (α i) i)
          (∑ i ∈ s, neuronFormAE Ω θ (k - (p + 1)) (β i) i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact weakExtDerivAE_zero Ω
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        refine WeakExtDerivAE.add ?_ ih
        have hstep := weakExtDerivAE_neuronFormAE_succ Ω θ (k - (p + 1)) (α a) a
        simpa [hsub, β] using hstep
    have heq :
        (weakExtDerivLinear Ω p ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩ :
          AEEqForm d Ω (p + 1)) =
        ∑ i : Fin n, neuronFormAE Ω θ (k - (p + 1)) (β i) i := by
      rw [coe_weakExtDerivLinear_apply, weakExtDerivMap_eq_iff, hu]
      exact hsum_s Finset.univ
    rw [heq]
    exact sum_neuronFormAE_mem_neuralFormSubmoduleAE Ω θ hp1k β
  · have hdp : d ≤ p := not_lt.mp hpd
    have _ : Subsingleton (EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ) :=
      subsingleton_alternatingMap_of_lt (Nat.lt_succ_of_le hdp)
    have hzero :
        (weakExtDerivLinear Ω p ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩ :
          AEEqForm d Ω (p + 1)) = 0 := by
      apply AEEqFun.ext
      filter_upwards with x
      exact Subsingleton.elim _ _
    rw [hzero]
    exact Submodule.zero_mem _

/-- Exterior derivative operator `d^p : 𝒞^p →ₗ[ℝ] 𝒞^{p + 1}` on the ReLU$^k$ neural complex. -/
def neuralExtDerivLinear (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) (hk : d ≤ k) (p : ℕ) :
    neuralFormSubmoduleAE d Ω θ k p →ₗ[ℝ] neuralFormSubmoduleAE d Ω θ k (p + 1) where
  toFun u :=
    ⟨weakExtDerivLinear Ω p ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩,
      weakExtDerivLinear_mem_neuralFormSubmoduleAE Ω θ hk p u⟩
  map_add' u₁ u₂ := by
    apply Subtype.ext
    have hsub :
        (⟨(u₁ + u₂).1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p (u₁ + u₂).2⟩ :
          weakDeRhamSubmodule Ω p) =
        ⟨u₁.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u₁.2⟩ +
          ⟨u₂.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u₂.2⟩ :=
      Subtype.ext rfl
    change (weakExtDerivLinear Ω p
        ⟨(u₁ + u₂).1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p (u₁ + u₂).2⟩ :
          AEEqForm d Ω (p + 1)) =
      (weakExtDerivLinear Ω p ⟨u₁.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u₁.2⟩ :
          AEEqForm d Ω (p + 1)) +
        (weakExtDerivLinear Ω p ⟨u₂.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u₂.2⟩ :
          AEEqForm d Ω (p + 1))
    rw [hsub, (weakExtDerivLinear Ω p).map_add]
    rfl
  map_smul' c u := by
    apply Subtype.ext
    have hsub :
        (⟨(c • u).1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p (c • u).2⟩ :
          weakDeRhamSubmodule Ω p) =
        c • ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩ :=
      Subtype.ext rfl
    change (weakExtDerivLinear Ω p
        ⟨(c • u).1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p (c • u).2⟩ :
          AEEqForm d Ω (p + 1)) =
      c • (weakExtDerivLinear Ω p ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩ :
          AEEqForm d Ω (p + 1))
    rw [hsub, (weakExtDerivLinear Ω p).map_smul]
    rfl

@[simp]
theorem coe_neuralExtDerivLinear_apply (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) (hk : d ≤ k) (p : ℕ)
    (u : neuralFormSubmoduleAE d Ω θ k p) :
    (neuralExtDerivLinear d Ω θ k hk p u : AEEqForm d Ω (p + 1)) =
      weakExtDerivLinear Ω p ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩ :=
  rfl

theorem coe_neuralExtDerivLinear_sum (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) (hk : d ≤ k)
    {p : ℕ} (hpd : p < d)
    (α : Fin n → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    (neuralExtDerivLinear d Ω θ k hk p
      ⟨∑ i : Fin n, neuronFormAE Ω θ (k - p) (α i) i,
        sum_neuronFormAE_mem_neuralFormSubmoduleAE Ω θ (by omega) α⟩ : AEEqForm d Ω (p + 1)) =
      ∑ i : Fin n, neuronFormAE Ω θ (k - (p + 1))
        (((k - p : ℕ) : ℝ) • covectorWedge (ridgeCovector (neuronWeight (θ i))) p (α i)) i := by
  have hsub : k - p = (k - (p + 1)) + 1 := by omega
  rw [coe_neuralExtDerivLinear_apply, coe_weakExtDerivLinear_apply, weakExtDerivMap_eq_iff]
  have hsum_s : ∀ s : Finset (Fin n),
      WeakExtDerivAE Ω
        (∑ i ∈ s, neuronFormAE Ω θ (k - p) (α i) i)
        (∑ i ∈ s, neuronFormAE Ω θ (k - (p + 1))
          (((k - p : ℕ) : ℝ) • covectorWedge (ridgeCovector (neuronWeight (θ i))) p (α i)) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact weakExtDerivAE_zero Ω
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine WeakExtDerivAE.add ?_ ih
      have hstep := weakExtDerivAE_neuronFormAE_succ Ω θ (k - (p + 1)) (α a) a
      simpa [hsub] using hstep
  exact hsum_s Finset.univ

theorem neuralExtDerivLinear_comp_neuralExtDerivLinear (d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) (hk : d ≤ k) (p : ℕ) :
    (neuralExtDerivLinear d Ω θ k hk (p + 1)).comp (neuralExtDerivLinear d Ω θ k hk p) = 0 := by
  refine LinearMap.ext fun u ↦ Subtype.ext ?_
  have h0 := congrArg
    (fun f ↦ (f ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩).1)
    (weakExtDerivLinear_comp_weakExtDerivLinear Ω p)
  have hsub :
      (⟨(weakExtDerivLinear Ω p ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩).1,
        neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk (p + 1)
          (weakExtDerivLinear_mem_neuralFormSubmoduleAE Ω θ hk p u)⟩ :
        weakDeRhamSubmodule Ω (p + 1)) =
      weakExtDerivLinear Ω p ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩ :=
    Subtype.ext rfl
  change (weakExtDerivLinear Ω (p + 1)
      ⟨(weakExtDerivLinear Ω p ⟨u.1, neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk p u.2⟩).1,
        neuralFormSubmoduleAE_le_weakDeRhamSubmodule Ω θ hk (p + 1)
          (weakExtDerivLinear_mem_neuralFormSubmoduleAE Ω θ hk p u)⟩ :
        AEEqForm d Ω (p + 1 + 1)) = 0
  rw [hsub]
  exact h0

/-- The ReLU$^k$ neural de Rham cochain complex `(𝒞^•, d^•)` in `CochainComplex (ModuleCat ℝ) ℕ`
(Section 3, eq. (3.5)). -/
def neuralDeRhamComplex (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) (hk : d ≤ k) :
    CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of
    (fun p ↦ ModuleCat.of ℝ (neuralFormSubmoduleAE d Ω θ k p))
    (fun p ↦ ModuleCat.ofHom (neuralExtDerivLinear d Ω θ k hk p))
    (fun p ↦ ModuleCat.hom_ext (neuralExtDerivLinear_comp_neuralExtDerivLinear d Ω θ k hk p))

@[simp]
theorem neuralDeRhamComplex_X (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) (hk : d ≤ k) (p : ℕ) :
    (neuralDeRhamComplex d Ω θ k hk).X p =
      ModuleCat.of ℝ (neuralFormSubmoduleAE d Ω θ k p) := rfl

@[simp]
theorem neuralDeRhamComplex_d (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) (hk : d ≤ k) (p : ℕ) :
    (neuralDeRhamComplex d Ω θ k hk).d p (p + 1) =
      ModuleCat.ofHom (neuralExtDerivLinear d Ω θ k hk p) :=
  CochainComplex.of_d (fun p ↦ ModuleCat.of ℝ (neuralFormSubmoduleAE d Ω θ k p))
    (fun p ↦ ModuleCat.ofHom (neuralExtDerivLinear d Ω θ k hk p)) p

end NeuralComplex

/-! ### Section 3: Exactness in Arbitrary Dimension (Theorem 6.2) -/

section Exactness

/-- Unique neuron-wise decomposition (eq. (6.6)): when `{σ_r(s_i)}_{i=1}^n` is linearly
independent on `Ω`, `∑ i, σ_r(s_i) • α_i = 0` implies `α_i = 0` for all `i`. -/
theorem eq_zero_of_sum_neuronFormAE_eq_zero {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))} {r : ℕ}
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ r))
    (α : Fin n → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ)
    (hsum : ∑ i : Fin n, neuronFormAE Ω θ r (α i) i = 0) :
    ∀ i : Fin n, α i = 0 := by
  rw [Fintype.linearIndependent_iff] at hli
  intro i
  ext v
  have hc : ∀ j : Fin n, (α j v) = 0 := by
    apply hli (fun j ↦ α j v)
    apply AEEqFun.ext
    have h1 : (⇑(∑ j : Fin n, (α j v) • neuronActivationAE Ω θ r j)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ j : Fin n, (α j v) * SimplexSpline.posPow r (ridgeParam (θ j) x) := by
      refine (AEEqFun.coeFn_fun_finsetSum Finset.univ _).trans ?_
      have hterm : ∀ j : Fin n,
          (fun x ↦ ((α j v) • neuronActivationAE Ω θ r j) x) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ (α j v) * SimplexSpline.posPow r (ridgeParam (θ j) x) := fun j ↦ by
        filter_upwards [AEEqFun.coeFn_smul (α j v) (neuronActivationAE Ω θ r j),
          neuronActivationAE_coe_ae Ω θ r j] with x hx1 hx2
        simp only [Pi.smul_apply, smul_eq_mul] at hx1 ⊢
        rw [hx1, hx2]
      filter_upwards [Filter.eventually_all.mpr hterm] with x hx
      exact Finset.sum_congr rfl fun j _ ↦ hx j
    have h2 : (⇑(∑ j : Fin n, neuronFormAE Ω θ r (α j) j)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ j : Fin n, SimplexSpline.posPow r (ridgeParam (θ j) x) • α j := by
      refine (AEEqFun.coeFn_fun_finsetSum Finset.univ _).trans ?_
      have hterm : ∀ j : Fin n,
          (fun x ↦ (neuronFormAE Ω θ r (α j) j) x) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ SimplexSpline.posPow r (ridgeParam (θ j) x) • α j := fun j ↦ by
        filter_upwards [neuronFormAE_coe_ae Ω θ r (α j) j] with x hx
        rw [hx, neuronFormOn_apply]
      filter_upwards [Filter.eventually_all.mpr hterm] with x hx
      exact Finset.sum_congr rfl fun j _ ↦ hx j
    rw [hsum] at h2
    filter_upwards [h1, h2,
      AEEqFun.coeFn_zero
        (α := EuclideanSpace ℝ (Fin d)) (β := EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ)
        (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      AEEqFun.coeFn_zero
        (α := EuclideanSpace ℝ (Fin d)) (β := ℝ)
        (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx2 hz1 hz2
    have hxv := congrArg (fun β : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ ↦ β v)
      (hx2.symm.trans hz1)
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hxv
    rw [hx1, hz2]
    simpa [mul_comm] using hxv
  exact hc i

/-- Injectivity of `d^0 : 𝒞^0 → 𝒞^1` (Theorem 6.2, degree 0). -/
theorem ker_neuralExtDerivLinear_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {k : ℕ} (hk : d ≤ k)
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ (k - d))) :
    LinearMap.ker (neuralExtDerivLinear d Ω θ k hk 0) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  obtain ⟨α, hu_eq⟩ := (mem_neuralFormSubmoduleAE_iff (Nat.zero_le k)).mp u.2
  by_cases hd0 : d = 0
  · subst hd0
    have hn0 : IsEmpty (Fin n) := ⟨fun i ↦ hω i (Subsingleton.elim _ _)⟩
    apply Subtype.ext
    rw [hu_eq]
    simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hu_sub : u = ⟨∑ i : Fin n, neuronFormAE Ω θ (k - 0) (α i) i,
        sum_neuronFormAE_mem_neuralFormSubmoduleAE Ω θ (Nat.zero_le k) α⟩ :=
      Subtype.ext hu_eq
    rw [hu_sub] at hu
    have hval := congrArg Subtype.val hu
    rw [coe_neuralExtDerivLinear_sum d Ω θ k hk hdpos α, ZeroMemClass.coe_zero] at hval
    have hli1 : LinearIndependent ℝ (neuronActivationAE Ω θ (k - 1)) :=
      linearIndependent_neuronActivationAE_of_le Ω hω (by omega : k - d ≤ k - 1) hli
    have hcoeff := eq_zero_of_sum_neuronFormAE_eq_zero hli1 _ hval
    have hk0 : ((k - 0 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hα0 : ∀ i : Fin n, α i = 0 := by
      intro i
      have hi := hcoeff i
      rw [smul_eq_zero] at hi
      have hwedge0 : covectorWedge (ridgeCovector (neuronWeight (θ i))) 0 (α i) = 0 :=
        hi.resolve_left hk0
      exact injective_covectorWedge_zero ((ridgeCovector_eq_zero_iff _).not.mpr (hω i))
        (hwedge0.trans (covectorWedge_zero_right _ 0).symm)
    apply Subtype.ext
    rw [hu_eq]
    simp [hα0]

/-- Degreewise kernel--range exactness `range (d^p) = ker (d^{p+1})` for all `p : ℕ`
(Theorem 6.2, middle and top degrees). -/
theorem range_neuralExtDerivLinear_eq_ker {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {k : ℕ} (hk : d ≤ k)
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ (k - d))) (p : ℕ) :
    LinearMap.range (neuralExtDerivLinear d Ω θ k hk p) =
      LinearMap.ker (neuralExtDerivLinear d Ω θ k hk (p + 1)) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    exact congrArg (fun f ↦ f u) (neuralExtDerivLinear_comp_neuralExtDerivLinear d Ω θ k hk p)
  · intro hv
    by_cases hp1d : p + 1 < d
    · obtain ⟨α, hv_eq⟩ := (mem_neuralFormSubmoduleAE_iff (by omega : p + 1 ≤ k)).mp v.2
      have hv_sub : v = ⟨∑ i : Fin n, neuronFormAE Ω θ (k - (p + 1)) (α i) i,
          sum_neuronFormAE_mem_neuralFormSubmoduleAE Ω θ (by omega) α⟩ :=
        Subtype.ext hv_eq
      rw [hv_sub] at hv
      have hval := congrArg Subtype.val hv
      rw [coe_neuralExtDerivLinear_sum d Ω θ k hk hp1d α, ZeroMemClass.coe_zero] at hval
      have hli_next : LinearIndependent ℝ (neuronActivationAE Ω θ (k - (p + 1 + 1))) :=
        linearIndependent_neuronActivationAE_of_le Ω hω (by omega : k - d ≤ k - (p + 1 + 1)) hli
      have hcoeff := eq_zero_of_sum_neuronFormAE_eq_zero hli_next _ hval
      have hkp1 : ((k - (p + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hker_i : ∀ i : Fin n,
          α i ∈ LinearMap.range (covectorWedgeLinear (ridgeCovector (neuronWeight (θ i))) p) := by
        intro i
        rw [range_covectorWedgeLinear_eq_ker ((ridgeCovector_eq_zero_iff _).not.mpr (hω i)) p,
          LinearMap.mem_ker, covectorWedgeLinear_apply]
        have hi := hcoeff i
        rw [smul_eq_zero] at hi
        exact hi.resolve_left hkp1
      choose β hβ using hker_i
      have hkp : ((k - p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ⟨⟨∑ i : Fin n, neuronFormAE Ω θ (k - p) (((k - p : ℕ) : ℝ)⁻¹ • β i) i,
        sum_neuronFormAE_mem_neuralFormSubmoduleAE Ω θ (by omega) _⟩, ?_⟩
      apply Subtype.ext
      rw [coe_neuralExtDerivLinear_sum d Ω θ k hk (by omega : p < d), hv_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hβi : covectorWedge (ridgeCovector (neuronWeight (θ i))) p (β i) = α i := by
        simpa [covectorWedgeLinear_apply] using hβ i
      rw [covectorWedge_smul_right, smul_smul, mul_inv_cancel₀ hkp, one_smul, hβi]
    · by_cases heqd : p + 1 = d
      · obtain ⟨α, hv_eq⟩ := (mem_neuralFormSubmoduleAE_iff (by omega : p + 1 ≤ k)).mp v.2
        have _ : Subsingleton (EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1 + 1)]→L[ℝ] ℝ) :=
          subsingleton_alternatingMap_of_lt (by omega : d < p + 1 + 1)
        have hker_i : ∀ i : Fin n,
            α i ∈ LinearMap.range (covectorWedgeLinear (ridgeCovector (neuronWeight (θ i))) p) := by
          intro i
          rw [range_covectorWedgeLinear_eq_ker ((ridgeCovector_eq_zero_iff _).not.mpr (hω i)) p,
            LinearMap.mem_ker, covectorWedgeLinear_apply]
          exact Subsingleton.elim _ _
        choose β hβ using hker_i
        have hkp : ((k - p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        refine ⟨⟨∑ i : Fin n, neuronFormAE Ω θ (k - p) (((k - p : ℕ) : ℝ)⁻¹ • β i) i,
          sum_neuronFormAE_mem_neuralFormSubmoduleAE Ω θ (by omega) _⟩, ?_⟩
        apply Subtype.ext
        rw [coe_neuralExtDerivLinear_sum d Ω θ k hk (by omega : p < d), hv_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hβi : covectorWedge (ridgeCovector (neuronWeight (θ i))) p (β i) = α i := by
          simpa [covectorWedgeLinear_apply] using hβ i
        rw [covectorWedge_smul_right, smul_smul, mul_inv_cancel₀ hkp, one_smul, hβi]
      · have hdp1 : d < p + 1 := by omega
        have _ : Subsingleton (EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ) :=
          subsingleton_alternatingMap_of_lt hdp1
        refine ⟨0, ?_⟩
        apply Subtype.ext
        apply AEEqFun.ext
        filter_upwards with x
        exact Subsingleton.elim _ _

/-- Top-degree surjectivity `d^{d-1} : 𝒞^{d-1} ↠ 𝒞^d` for `d ≥ 1` (Theorem 6.2). -/
theorem surjective_neuralExtDerivLinear_pred {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {k : ℕ} (hk : d ≤ k)
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ (k - d))) :
    Function.Surjective (neuralExtDerivLinear d Ω θ k hk (d - 1)) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hsub : p.succ - 1 = p := Nat.succ_sub_one p
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro v _
  revert v
  rw [hsub]
  intro v _
  rw [range_neuralExtDerivLinear_eq_ker hω hk hli p, LinearMap.mem_ker]
  have _ : Subsingleton (EuclideanSpace ℝ (Fin (p + 1)) [⋀^Fin (p + 1 + 1)]→L[ℝ] ℝ) :=
    subsingleton_alternatingMap_of_lt (Nat.lt_succ_self (p + 1))
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards with x
  exact Subsingleton.elim _ _

/-- Homological exactness at every degree `p` of the ReLU$^k$ neural de Rham cochain complex
(Theorem 6.2). -/
theorem neuralDeRhamComplex_exactAt {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {k : ℕ} (hk : d ≤ k)
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ (k - d))) (p : ℕ) :
    (neuralDeRhamComplex d Ω θ k hk).ExactAt p := by
  cases p with
  | zero =>
    rw [HomologicalComplex.exactAt_iff]
    refine (ShortComplex.moduleCat_exact_iff _).mpr ?_
    have hnext : (ComplexShape.up ℕ).next 0 = 1 :=
      (ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel 0 1)
    have hf0 : (neuralDeRhamComplex d Ω θ k hk).d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
      (neuralDeRhamComplex d Ω θ k hk).shape _ _ (by simp)
    have hd0 : (neuralDeRhamComplex d Ω θ k hk).d 0 ((ComplexShape.up ℕ).next 0) =
        (neuralDeRhamComplex d Ω θ k hk).d 0 1 ≫
          eqToHom (congrArg (neuralDeRhamComplex d Ω θ k hk).X hnext.symm) :=
      ((neuralDeRhamComplex d Ω θ k hk).d_comp_eqToHom
        (hnext.symm : (ComplexShape.up ℕ).Rel 0 ((ComplexShape.up ℕ).next 0))
        (rfl : (ComplexShape.up ℕ).Rel 0 1)).symm
    dsimp only [HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor,
      HomologicalComplex.shortComplexFunctor', HomologicalComplex.sc', ShortComplex.mk]
    rw [hf0, hd0]
    intro x hx
    refine ⟨0, ?_⟩
    change ((neuralDeRhamComplex d Ω θ k hk).d 0 1 ≫
        eqToHom (congrArg (neuralDeRhamComplex d Ω θ k hk).X hnext.symm)).hom x = 0 at hx
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hx
    have hinj : Function.Injective
        (eqToHom (congrArg (neuralDeRhamComplex d Ω θ k hk).X hnext.symm)).hom :=
      (Iso.toLinearEquiv
        (eqToIso (congrArg (neuralDeRhamComplex d Ω θ k hk).X hnext.symm))).injective
    have hx0 : ((neuralDeRhamComplex d Ω θ k hk).d 0 1).hom x = 0 :=
      hinj (hx.trans (map_zero _).symm)
    rw [neuralDeRhamComplex_d] at hx0
    dsimp only [neuralDeRhamComplex_X] at x hx0 ⊢
    have hker : x ∈ LinearMap.ker (neuralExtDerivLinear d Ω θ k hk 0) := hx0
    rw [ker_neuralExtDerivLinear_zero hω hk hli, Submodule.mem_bot] at hker
    rw [hker]
    rfl
  | succ q =>
    rw [(neuralDeRhamComplex d Ω θ k hk).exactAt_iff' q (q + 1) (q + 2)
      ((ComplexShape.up ℕ).prev_eq' (rfl : (ComplexShape.up ℕ).Rel q (q + 1)))
      ((ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel (q + 1) (q + 2)))]
    refine (ShortComplex.moduleCat_exact_iff _).mpr ?_
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', ShortComplex.mk]
    rw [neuralDeRhamComplex_d, neuralDeRhamComplex_d]
    dsimp only [neuralDeRhamComplex_X]
    intro x hx
    have hker : x ∈ LinearMap.ker (neuralExtDerivLinear d Ω θ k hk (q + 1)) := hx
    rw [← range_neuralExtDerivLinear_eq_ker hω hk hli q, LinearMap.mem_range] at hker
    obtain ⟨u, hu⟩ := hker
    exact ⟨u, hu⟩

/-- Acyclicity of the ReLU$^k$ neural de Rham cochain complex (Theorem 6.2). -/
theorem neuralDeRhamComplex_acyclic {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {k : ℕ} (hk : d ≤ k)
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ (k - d))) :
    (neuralDeRhamComplex d Ω θ k hk).Acyclic :=
  fun p ↦ neuralDeRhamComplex_exactAt hω hk hli p

/-- Combined corollary of Lemma 4.4 and Theorem 6.2: geometric nondegeneracy implies
acyclicity of the ReLU$^k$ neural de Rham complex for every `k ≥ d`. -/
theorem neuralDeRhamComplex_acyclic_of_nondegenerate {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsNondegenerateNeurons d Ω θ) {k : ℕ} (hk : d ≤ k) :
    (neuralDeRhamComplex d Ω θ k hk).Acyclic :=
  neuralDeRhamComplex_acyclic (fun i ↦ h.neuronWeight_ne_zero i) hk
    (linearIndependent_neuronActivationAE_of_nondegenerate h (k - d))

end Exactness

end Papers.arxiv_2607_22478
