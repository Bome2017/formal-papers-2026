module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2602_19469.CirculantWalk
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import TauCeti.Analysis.Convex.StdSimplex

/-!
# de Finetti Exchangeable Random Walks on $\mathbb{Z}_q^d$

Formalizes Subsection 3.1 of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `deFinettiProb`, `isProbDist_deFinettiProb`, `deFinettiProb_comp_perm`: de Finetti mixture
  distribution $P(v) = \int_{\Delta_q} \prod_{k=1}^d p[v_k]\,\mu(dp)$ and exchangeability.
- `simplexCharFun`, `invSimplexCharFun`, `invSimplexCharFun_simplexCharFun`,
  `simplexCharFun_injective`: Fourier bijection between $\Delta_q \subset \mathbb{R}^{\mathbb{Z}_q}$
  and $\mathcal{X}_\xi \subset \mathbb{C}^{\mathbb{Z}_q}$ (`pxi:00`, inverse map at line 622).
- `nonzeroCounts`, `deFinettiKappa`, `charFuncZMod_deFinettiProb`,
  `deFinettiKappa_eq_integral_map`: grouped eigenvalues $\kappa_l$ (`rhoval:00`, lines 624–630).
- `pointProcess_superposition_pgfl`, `starlimit_pgfl_tendsto`: geometric superposition p.g.fl.
  (`points:01`) and $\alpha \to 1$ Poisson intensity limit (Remark at lines 658–664).
- `deFinettiKappa_two`, `simplexCharFun_two_one`: binary $q = 2$ Bernoulli reductions.
- `deFinettiKappa_resolvent_eq_tsum`, `multitype_pgfl_eq_resolvent`,
  `mainlemma_moments_partition`: Lemma `mainlemma` (`evlemma:00`, lines 700–715) and the
  partitioned point-process product realization (`partition:111`).
- `jointLaplaceTransform_meanPointProd`, `simplexCharFun_lazyWalkProb`,
  `deFinettiKappa_lazyWalk`: Corollary `LT:345` and lazy nearest-neighbor walk (lines 756–779).
- `tsum_negativeBinomialWeight_deFinettiKappa`, `halflemma_prod_eq`: negative binomial killing
  (`Tid:000`, lines 781–795) and Lemma `halflemma` for $\phi = 1/2$.
- `uniformSimplex_pgfl`, `erratum_uniformSimplex_density_mismatch`, `killedGreenSpectral_re`,
  `killedGreenSpectral_re_of_real`: uniform simplex p.g.fl. (lines 837–844), density normalization
  counterexample, and real/imaginary decomposition (`cossin:01`, `real:01`).

## Source correspondence

- `GaussianCircle21SPARevision.tex` Subsection 3.1 lines 567–845 (`\label{deFinetti:sec}`,
  uniform simplex example at
  lines 837–844) and Remark `\label{cossin:01}` / `\label{real:01}` at lines 484–498.

## Formalization notes

- Line 838 (`GaussianCircle21SPARevision.tex`) states density $\frac{1}{(q-1)!}$ on
  $\mathcal{P}_{\mathcal{V}_q}$ (which is the Euclidean volume of the $(q-1)$-simplex; the
  normalized probability density is $(q-1)!$), as demonstrated by
  `erratum_uniformSimplex_density_mismatch` ($1/4 \neq 1$ total mass and $4/7 \neq 1$ p.g.fl.).
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators ProbabilityTheory ENNReal
open MeasureTheory Convexity

public section

/-- Module-local Borel measurable space on `StdSimplex ℝ X` induced by its standard topology. -/
@[expose, instance_reducible]
noncomputable def stdSimplexMeasurableSpace (X : Type*) :
    MeasurableSpace (StdSimplex ℝ X) :=
  borel (StdSimplex ℝ X)

/-- Module-local `BorelSpace` witness for `stdSimplexMeasurableSpace`. -/
theorem stdSimplexBorelSpace (X : Type*) :
    @BorelSpace (StdSimplex ℝ X) _ (stdSimplexMeasurableSpace X) :=
  @BorelSpace.mk _ _ (stdSimplexMeasurableSpace X) rfl

attribute [local instance] stdSimplexMeasurableSpace stdSimplexBorelSpace

/-- The finite-dimensional distribution on $\mathbb{Z}_q^d$ induced by a de Finetti mixing
measure $\mu$ on the probability simplex `StdSimplex ℝ (ZMod q)`
(`GaussianCircle21SPARevision.tex:573`). -/
noncomputable def deFinettiProb (q d : ℕ)
    (μ : Measure (StdSimplex ℝ (ZMod q))) (v : Fin d → ZMod q) : ℝ :=
  ∫ p : StdSimplex ℝ (ZMod q), ∏ k : Fin d, p.weights (v k) ∂μ

lemma deFinettiProb_def (q d : ℕ)
    (μ : Measure (StdSimplex ℝ (ZMod q))) (v : Fin d → ZMod q) :
    deFinettiProb q d μ v = ∫ p : StdSimplex ℝ (ZMod q), ∏ k : Fin d, p.weights (v k) ∂μ := (rfl)

/-- Discrete Fourier transform $\xi[k] = \sum_{j=0}^{q-1} \theta_1^{kj} p[j]$ on $\mathbb{Z}_q$
(`pxi:00`, line 614). -/
noncomputable def simplexCharFun (q : ℕ) [NeZero q] (p : ZMod q → ℝ) (k : ZMod q) : ℂ :=
  ∑ j : ZMod q, (p j : ℂ) * rootOfUnityPow q (k * j)

lemma simplexCharFun_def (q : ℕ) [NeZero q] (p : ZMod q → ℝ) (k : ZMod q) :
    simplexCharFun q p k = ∑ j : ZMod q, (p j : ℂ) * rootOfUnityPow q (k * j) := (rfl)

/-- Inverse discrete Fourier transform $p[j] = q^{-1} \sum_{k=0}^{q-1} \theta_1^{-kj} \xi[k]$
(`GaussianCircle21SPARevision.tex:622`). -/
noncomputable def invSimplexCharFun (q : ℕ) [NeZero q] (ξ : ZMod q → ℂ) (j : ZMod q) : ℂ :=
  (1 / (q : ℂ)) * ∑ k : ZMod q, rootOfUnityPow q (-k * j) * ξ k

lemma invSimplexCharFun_def (q : ℕ) [NeZero q] (ξ : ZMod q → ℂ) (j : ZMod q) :
    invSimplexCharFun q ξ j = (1 / (q : ℂ)) * ∑ k : ZMod q, rootOfUnityPow q (-k * j) * ξ k :=
  (rfl)

/-- Grouped eigenvalues $\kappa_l = \int_{\mathcal{P}_{\mathcal{V}_q}} \prod_{k=1}^{q-1}
\xi[k]^{l[k]}\,\mu(dp)$ from Equation (`rhoval:00`) (`GaussianCircle21SPARevision.tex:609`). -/
noncomputable def deFinettiKappa (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) (l : {k : ZMod q // k ≠ 0} → ℕ) : ℂ :=
  ∫ p : StdSimplex ℝ (ZMod q),
    ∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q p.weights k.1) ^ (l k) ∂μ

lemma deFinettiKappa_def (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    deFinettiKappa q μ l = ∫ p : StdSimplex ℝ (ZMod q),
      ∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q p.weights k.1) ^ (l k) ∂μ := (rfl)

/-- Product of $t$ independent mean Fourier vectors $Y_\xi^{(t)}[k] = \prod_{a=1}^t \xi_a[k]$
(`GaussianCircle21SPARevision.tex:651-655, 719-720`). -/
noncomputable def meanPointProd (q t : ℕ) [NeZero q]
    (pSeq : Fin t → StdSimplex ℝ (ZMod q)) (k : ZMod q) : ℂ :=
  ∏ a : Fin t, simplexCharFun q (pSeq a).weights k

lemma meanPointProd_def (q t : ℕ) [NeZero q]
    (pSeq : Fin t → StdSimplex ℝ (ZMod q)) (k : ZMod q) :
    meanPointProd q t pSeq k = ∏ a : Fin t, simplexCharFun q (pSeq a).weights k := (rfl)

/-- Partitioned point-process product $Y[0] = 1$,
$Y[k] = \prod_{a=1}^t \prod_{m=1}^{l[k]} \theta_1^{k V_{a,m}^{(k)}}$
(`partition:111`, lines 739-743). -/
noncomputable def partitionWalkProd (q t : ℕ)
    (l : {k : ZMod q // k ≠ 0} → ℕ)
    (vSeq : Fin t → (k : {k : ZMod q // k ≠ 0}) → Fin (l k) → ZMod q) (k : ZMod q) : ℂ :=
  if hk : k = 0 then 1
  else ∏ a : Fin t, ∏ m : Fin (l ⟨k, hk⟩), rootOfUnityPow q (k * vSeq a ⟨k, hk⟩ m)

lemma partitionWalkProd_def (q t : ℕ)
    (l : {k : ZMod q // k ≠ 0} → ℕ)
    (vSeq : Fin t → (k : {k : ZMod q // k ≠ 0}) → Fin (l k) → ZMod q) (k : ZMod q) :
    partitionWalkProd q t l vSeq k =
      if hk : k = 0 then 1
      else ∏ a : Fin t, ∏ m : Fin (l ⟨k, hk⟩), rootOfUnityPow q (k * vSeq a ⟨k, hk⟩ m) := (rfl)

/-- Step distribution of the lazy nearest-neighbor walk on $\mathbb{Z}_q$ ($q \ge 3$) with
holding probability $1 - \gamma$ and step probabilities $\gamma / 2$ to $\pm 1$
(`GaussianCircle21SPARevision.tex:762`). -/
noncomputable def lazyWalkProb (q : ℕ) (γ : ℝ) (j : ZMod q) : ℝ :=
  if j = 0 then 1 - γ else if j = 1 ∨ j = -1 then γ / 2 else 0

lemma lazyWalkProb_def (q : ℕ) (γ : ℝ) (j : ZMod q) :
    lazyWalkProb q γ j = if j = 0 then 1 - γ else if j = 1 ∨ j = -1 then γ / 2 else 0 := (rfl)

/-- Spectral expansion of the killed Green function $(1 - \alpha) G(x, y; \alpha)$ on
$\mathbb{Z}_q^d$ (`killed:00`, lines 452-456). -/
noncomputable def killedGreenSpectral {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (x y : Fin d → ZMod q) : ℂ :=
  (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q,
    (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r))⁻¹ * rootOfUnityPow q (innerZMod (x - y) r)

lemma killedGreenSpectral_def {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (x y : Fin d → ZMod q) :
    killedGreenSpectral α ρ x y = (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q,
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r))⁻¹ *
        rootOfUnityPow q (innerZMod (x - y) r) := (rfl)

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {α β ι : Type*} [TopologicalSpace α]
    [CommMonoid β] [TopologicalSpace β] [ContinuousMul β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) :=
  continuous_finsetProd s hf

private lemma integrable_sum_finset {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  integrable_finsetSum s hf

private lemma integral_sum_finset {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  integral_finsetSum s hf

/-! ### 1. de Finetti exchangeable mixtures (`deFinetti:sec`) -/

lemma deFinettiProb_nonneg (q d : ℕ)
    (μ : Measure (StdSimplex ℝ (ZMod q))) (v : Fin d → ZMod q) :
    0 ≤ deFinettiProb q d μ v := by
  rw [deFinettiProb_def]
  exact integral_nonneg fun p ↦ Finset.prod_nonneg fun k _ ↦ p.nonneg (v k)

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      calc f a * ∏ i ∈ s, f i
          ≤ 1 * ∏ i ∈ s, f i :=
            mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s))
              (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        _ = ∏ i ∈ s, f i := one_mul _
        _ ≤ 1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))

private lemma continuous_stdSimplex_weight (q : ℕ) [NeZero q] (j : ZMod q) :
    Continuous (fun p : StdSimplex ℝ (ZMod q) ↦ p.weights j) :=
  (continuous_apply j).comp
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (ZMod q)).continuous

private lemma integrable_stdSimplex_prod (q d : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsFiniteMeasure μ] (v : Fin d → ZMod q) :
    Integrable (fun p : StdSimplex ℝ (ZMod q) ↦ ∏ k : Fin d, p.weights (v k)) μ := by
  have hcont : Continuous (fun p : StdSimplex ℝ (ZMod q) ↦ ∏ k : Fin d, p.weights (v k)) :=
    continuous_prod_finset _ _ fun k _ ↦ continuous_stdSimplex_weight q (v k)
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ p.nonneg (v k))]
  exact prod_le_one_of_nonneg Finset.univ _ (fun k _ ↦ p.nonneg (v k))
    (fun k _ ↦ (ProbabilityTheory.isProbDist_weights p).le_one (v k))

lemma sum_deFinettiProb (q d : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ] :
    ∑ v : Fin d → ZMod q, deFinettiProb q d μ v = 1 := by
  simp_rw [deFinettiProb_def]
  rw [← integral_sum_finset _ _ _ fun v _ ↦ integrable_stdSimplex_prod q d μ v]
  have hpoint : ∀ p : StdSimplex ℝ (ZMod q),
      ∑ v : Fin d → ZMod q, ∏ k : Fin d, p.weights (v k) = 1 := by
    intro p
    rw [← Fintype.prod_sum (fun (_ : Fin d) (j : ZMod q) ↦ p.weights j)]
    simp [(ProbabilityTheory.isProbDist_weights p).sum_eq_one]
  simp_rw [hpoint, integral_const, probReal_univ, one_smul]

/-- Every de Finetti mixture on `StdSimplex ℝ (ZMod q)` defines a discrete probability
distribution on $\mathbb{Z}_q^d$. -/
theorem isProbDist_deFinettiProb (q d : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ] :
    ProbabilityTheory.IsProbDist (deFinettiProb q d μ) := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨deFinettiProb_nonneg q d μ, sum_deFinettiProb q d μ⟩

/-- Exchangeability (`deFinetti:sec`, line 575): `deFinettiProb q d μ` is invariant under every
coordinate permutation $\sigma \in S_d$. -/
theorem deFinettiProb_comp_perm (q d : ℕ)
    (μ : Measure (StdSimplex ℝ (ZMod q))) (v : Fin d → ZMod q) (σ : Equiv.Perm (Fin d)) :
    deFinettiProb q d μ (v ∘ σ) = deFinettiProb q d μ v := by
  simp only [deFinettiProb_def, Function.comp_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact Equiv.prod_comp σ (fun k : Fin d ↦ p.weights (v k))

/-! ### 2. Fourier bijection on the probability simplex (`pxi:00`, line 622) -/

@[simp]
lemma simplexCharFun_zero_of_sum_eq_one {q : ℕ} [NeZero q] {p : ZMod q → ℝ}
    (hp : ∑ j : ZMod q, p j = 1) :
    simplexCharFun q p 0 = 1 := by
  simp [simplexCharFun_def, ← Complex.ofReal_sum, hp]

lemma simplexCharFun_weights_zero {q : ℕ} [NeZero q] (p : StdSimplex ℝ (ZMod q)) :
    simplexCharFun q p.weights 0 = 1 :=
  simplexCharFun_zero_of_sum_eq_one (ProbabilityTheory.isProbDist_weights p).sum_eq_one

/-- Fourier inversion on $\mathbb{Z}_q$ (`GaussianCircle21SPARevision.tex:622`). -/
theorem invSimplexCharFun_simplexCharFun {q : ℕ} [NeZero q] (p : ZMod q → ℝ) (j : ZMod q) :
    invSimplexCharFun q (simplexCharFun q p) j = (p j : ℂ) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [invSimplexCharFun_def]
  have hinner : ∑ k : ZMod q, rootOfUnityPow q (-k * j) * simplexCharFun q p k =
      (p j : ℂ) * (q : ℂ) := by
    simp_rw [simplexCharFun_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j' : ZMod q,
        ∑ k : ZMod q, rootOfUnityPow q (-k * j) * ((p j' : ℂ) * rootOfUnityPow q (k * j')) =
          (p j' : ℂ) * if j' - j = 0 then (q : ℂ) else 0 := by
      intro j'
      have hmul : ∀ k : ZMod q,
          rootOfUnityPow q (-k * j) * ((p j' : ℂ) * rootOfUnityPow q (k * j')) =
            (p j' : ℂ) * rootOfUnityPow q ((j' - j) * k) := by
        intro k
        calc rootOfUnityPow q (-k * j) * ((p j' : ℂ) * rootOfUnityPow q (k * j'))
            = (p j' : ℂ) * (rootOfUnityPow q (-k * j) * rootOfUnityPow q (k * j')) := by ring
          _ = (p j' : ℂ) * rootOfUnityPow q (-k * j + k * j') := by rw [← rootOfUnityPow_add]
          _ = (p j' : ℂ) * rootOfUnityPow q ((j' - j) * k) := by congr 2; ring
      simp_rw [hmul, ← Finset.mul_sum, sum_rootOfUnityPow_mul_eq_ite]
    refine (Finset.sum_congr rfl fun j' _ ↦ hterm j').trans ?_
    rw [Finset.sum_eq_single j]
    · rw [sub_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro j' _ hj'
      have hne : j' - j ≠ 0 := sub_ne_zero.mpr hj'
      rw [ite_eq_right hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hinner]
  field_simp [hq]

/-- Injectivity of the Fourier transform $p \mapsto \xi$ on $\mathbb{Z}_q$
(`pxi:00`, line 620). -/
theorem simplexCharFun_injective (q : ℕ) [NeZero q] :
    Function.Injective (simplexCharFun q) := by
  intro p₁ p₂ h
  ext j
  have hj := congrFun (congrArg (invSimplexCharFun q) h) j
  rw [invSimplexCharFun_simplexCharFun, invSimplexCharFun_simplexCharFun] at hj
  exact Complex.ofReal_injective hj

/-- Left-inverse property of `invSimplexCharFun` on $\mathbb{C}^{\mathbb{Z}_q}$. -/
theorem simplexCharFun_invSimplexCharFun {q : ℕ} [NeZero q] (ξ : ZMod q → ℂ) (k : ZMod q) :
    ∑ j : ZMod q, invSimplexCharFun q ξ j * rootOfUnityPow q (k * j) = ξ k := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp_rw [invSimplexCharFun_def, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ k' : ZMod q, ∑ j : ZMod q,
      rootOfUnityPow q (-k' * j) * ξ k' * rootOfUnityPow q (k * j) = ξ k * (q : ℂ) := by
    have hterm : ∀ k' : ZMod q,
        ∑ j : ZMod q, rootOfUnityPow q (-k' * j) * ξ k' * rootOfUnityPow q (k * j) =
          ξ k' * if k - k' = 0 then (q : ℂ) else 0 := by
      intro k'
      have hmul : ∀ j : ZMod q,
          rootOfUnityPow q (-k' * j) * ξ k' * rootOfUnityPow q (k * j) =
            ξ k' * rootOfUnityPow q ((k - k') * j) := by
        intro j
        calc rootOfUnityPow q (-k' * j) * ξ k' * rootOfUnityPow q (k * j)
            = ξ k' * (rootOfUnityPow q (-k' * j) * rootOfUnityPow q (k * j)) := by ring
          _ = ξ k' * rootOfUnityPow q (-k' * j + k * j) := by rw [← rootOfUnityPow_add]
          _ = ξ k' * rootOfUnityPow q ((k - k') * j) := by congr 2; ring
      simp_rw [hmul, ← Finset.mul_sum, sum_rootOfUnityPow_mul_eq_ite]
    refine (Finset.sum_congr rfl fun k' _ ↦ hterm k').trans ?_
    rw [Finset.sum_eq_single k]
    · rw [sub_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro k' _ hk'
      have hne : k - k' ≠ 0 := sub_ne_zero.mpr hk'.symm
      rw [ite_eq_right hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hinner]
  field_simp [hq]

/-- Modulus bound $|\xi[k]| \le 1$ for any probability vector $p \in \Delta_q$. -/
lemma norm_simplexCharFun_le_one {q : ℕ} [NeZero q] (p : StdSimplex ℝ (ZMod q)) (k : ZMod q) :
    ‖simplexCharFun q p.weights k‖ ≤ 1 := by
  rw [simplexCharFun_def]
  calc ‖∑ j : ZMod q, (p.weights j : ℂ) * rootOfUnityPow q (k * j)‖
      ≤ ∑ j : ZMod q, ‖(p.weights j : ℂ) * rootOfUnityPow q (k * j)‖ := norm_sum_le _ _
    _ = ∑ j : ZMod q, p.weights j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg j),
          norm_rootOfUnityPow, mul_one]
    _ = 1 := (ProbabilityTheory.isProbDist_weights p).sum_eq_one

lemma simplexCharFun_neg {q : ℕ} [NeZero q] (p : ZMod q → ℝ) (k : ZMod q) :
    simplexCharFun q p (-k) = star (simplexCharFun q p k) := by
  simp only [simplexCharFun_def, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, neg_mul, rootOfUnityPow_neg,
    Complex.star_def, mul_comm]

/-! ### 3. Grouped eigenvalues $\kappa_l$ and pushforward to $\mathcal{X}_\xi$
(`rhoval:00`, lines 624–630) -/

private lemma continuous_simplexCharFun_weights (q : ℕ) [NeZero q] (k : ZMod q) :
    Continuous (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights k) := by
  simp only [simplexCharFun_def]
  refine continuous_sum_finset _ _ fun j _ ↦ ?_
  exact (Complex.continuous_ofReal.comp (continuous_stdSimplex_weight q j)).mul continuous_const

private lemma norm_prod_simplexCharFun_pow_le_one {q : ℕ} [NeZero q]
    (p : StdSimplex ℝ (ZMod q)) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ‖∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q p.weights k.1) ^ (l k)‖ ≤ 1 := by
  rw [norm_prod]
  refine prod_le_one_of_nonneg Finset.univ _ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_simplexCharFun_le_one p k.1)

private lemma integrable_prod_simplexCharFun_pow (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsFiniteMeasure μ]
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    Integrable (fun p : StdSimplex ℝ (ZMod q) ↦
      ∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q p.weights k.1) ^ (l k)) μ := by
  have hcont : Continuous (fun p : StdSimplex ℝ (ZMod q) ↦
      ∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q p.weights k.1) ^ (l k)) :=
    continuous_prod_finset _ _ fun k _ ↦ (continuous_simplexCharFun_weights q k.1).pow (l k)
  exact Integrable.of_bound hcont.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ norm_prod_simplexCharFun_pow_le_one p l)

lemma norm_deFinettiKappa_le_one (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ‖deFinettiKappa q μ l‖ ≤ 1 := by
  rw [deFinettiKappa_def]
  calc ‖∫ p, ∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q p.weights k.1) ^ (l k) ∂μ‖
      ≤ ∫ p, ‖∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q p.weights k.1) ^ (l k)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _p : StdSimplex ℝ (ZMod q), (1 : ℝ) ∂μ := by
        refine integral_mono (integrable_prod_simplexCharFun_pow q μ l).norm (integrable_const 1) ?_
        exact fun p ↦ norm_prod_simplexCharFun_pow_le_one p l
    _ = 1 := by simp

private lemma prod_simplexCharFun_eq_prod_nonzeroCounts {q d : ℕ} [NeZero q]
    (p : StdSimplex ℝ (ZMod q)) (r : Fin d → ZMod q) :
    ∏ i : Fin d, simplexCharFun q p.weights (r i) =
      ∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q p.weights k.1) ^ (nonzeroCounts r k) := by
  classical
  have hfib : ∏ i : Fin d, simplexCharFun q p.weights (r i) =
      ∏ z : ZMod q, ∏ _i ∈ Finset.univ.filter (fun i : Fin d ↦ r i = z),
        simplexCharFun q p.weights z := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := r)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hfib]
  simp_rw [Finset.prod_const, nonzeroCounts_def]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (ZMod q)) (fun z ↦ z = 0)]
  have hzero : ∏ z ∈ Finset.univ.filter (fun z : ZMod q ↦ z = 0),
      (simplexCharFun q p.weights z) ^ (Finset.univ.filter fun i : Fin d ↦ r i = z).card = 1 := by
    refine Finset.prod_eq_one fun z hz ↦ ?_
    have hz0 : z = 0 := (Finset.mem_filter.mp hz).2
    subst hz0
    simp
  rw [hzero, one_mul]
  refine (Finset.prod_bij
    (fun (k : {k : ZMod q // k ≠ 0}) _ ↦ k.1)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
    (fun k₁ _ k₂ _ h ↦ Subtype.ext h)
    (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- The characteristic function of `deFinettiProb q d μ` at $r \in \mathbb{Z}_q^d$ equals the
grouped eigenvalue $\kappa_{l(r)}$ (`rhoval:00`, line 609). -/
theorem charFuncZMod_deFinettiProb (q d : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ] (r : Fin d → ZMod q) :
    charFuncZMod (deFinettiProb q d μ) r = deFinettiKappa q μ (nonzeroCounts r) := by
  rw [charFuncZMod_def, deFinettiKappa_def]
  have hint : ∀ v : Fin d → ZMod q,
      Integrable (fun p : StdSimplex ℝ (ZMod q) ↦
        ((∏ k : Fin d, p.weights (v k) : ℝ) : ℂ) * rootOfUnityPow q (innerZMod v r)) μ := by
    intro v
    exact ((integrable_stdSimplex_prod q d μ v).ofReal).mul_const _
  have hterm : ∀ v : Fin d → ZMod q,
      (deFinettiProb q d μ v : ℂ) * rootOfUnityPow q (innerZMod v r) =
        ∫ p : StdSimplex ℝ (ZMod q),
          ((∏ k : Fin d, p.weights (v k) : ℝ) : ℂ) * rootOfUnityPow q (innerZMod v r) ∂μ := by
    intro v
    rw [deFinettiProb_def, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm (integrable_stdSimplex_prod q d μ v)]
    simp_rw [Complex.ofRealCLM_apply]
    rw [integral_mul_const]
  simp_rw [hterm]
  rw [← integral_sum_finset _ _ _ fun v _ ↦ hint v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  have hinner : ∑ v : Fin d → ZMod q,
      ((∏ k : Fin d, p.weights (v k) : ℝ) : ℂ) * rootOfUnityPow q (innerZMod v r) =
      ∏ k : Fin d, simplexCharFun q p.weights (r k) := by
    have hprod : ∀ v : Fin d → ZMod q,
        ((∏ k : Fin d, p.weights (v k) : ℝ) : ℂ) * rootOfUnityPow q (innerZMod v r) =
          ∏ k : Fin d, ((p.weights (v k) : ℂ) * rootOfUnityPow q (r k * v k)) := by
      intro v
      rw [Complex.ofReal_prod, rootOfUnityPow_innerZMod_eq_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [mul_comm (v k) (r k)]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (k : Fin d) (j : ZMod q) ↦
      (p.weights j : ℂ) * rootOfUnityPow q (r k * j))]
    rfl
  rw [hinner, prod_simplexCharFun_eq_prod_nonzeroCounts]

/-- Pushforward formula (`GaussianCircle21SPARevision.tex:624-630`): under
$\nu = \mu \circ \xi^{-1}$ on $\mathbb{Z}_q \to \mathbb{C}$,
$\kappa_l = \int \prod_{k=1}^{q-1} \xi[k]^{l_k}\,\nu(d\xi)$. -/
theorem deFinettiKappa_eq_integral_map (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q)))
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    deFinettiKappa q μ l =
      ∫ ξ : ZMod q → ℂ, ∏ k : {k : ZMod q // k ≠ 0}, (ξ k.1) ^ (l k)
        ∂(μ.map (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights)) := by
  have hcont_map : Continuous (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights) :=
    continuous_pi fun k ↦ continuous_simplexCharFun_weights q k
  have hcont_int : Continuous (fun ξ : ZMod q → ℂ ↦
      ∏ k : {k : ZMod q // k ≠ 0}, (ξ k.1) ^ (l k)) :=
    continuous_prod_finset _ _ fun k _ ↦ (continuous_apply k.1).pow (l k)
  rw [deFinettiKappa_def,
    integral_map hcont_map.aemeasurable hcont_int.aestronglyMeasurable]

/-! ### 4. Point process superposition p.g.fl. (`points:01`) and $\alpha \to 1$ limit
(lines 658–664) -/

/-- Algebraic resolvent identity for geometric killing (`points:01`, lines 702–705): for
$0 \le \alpha < 1$ and $\|z\| \le 1$,
$\sum_{t=0}^\infty (1-\alpha)\alpha^t z^t = (1 + \frac{\alpha}{1-\alpha}(1 - z))^{-1}$. -/
theorem tsum_geomKilling_eq_resolvent {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * z ^ t =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - z))⁻¹ := by
  have h1α : (1 - α : ℝ) ≠ 0 := by linarith
  have h1αC : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α
  have hnorm : ‖(α : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0]
    calc α * ‖z‖ ≤ α * 1 := mul_le_mul_of_nonneg_left hz hα0
      _ = α := mul_one α
      _ < 1 := hα1
  have hgeom : ∑' t : ℕ, ((α : ℂ) * z) ^ t = (1 - (α : ℂ) * z)⁻¹ :=
    tsum_geometric_of_norm_lt_one hnorm
  have hne_az : 1 - (α : ℂ) * z ≠ 0 := by
    intro h
    have : ‖(α : ℂ) * z‖ = 1 := by
      have heq : (α : ℂ) * z = 1 := (sub_eq_zero.mp h).symm
      rw [heq, norm_one]
    linarith
  have hmul_pow : ∀ t : ℕ,
      ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * z ^ t = ((1 - α : ℝ) : ℂ) * ((α : ℂ) * z) ^ t := by
    intro t
    rw [mul_pow, mul_assoc]
  simp_rw [hmul_pow]
  rw [tsum_mul_left, hgeom]
  have hident : ((1 - α : ℝ) : ℂ) * (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - z)) =
      1 - (α : ℂ) * z := by
    rw [Complex.ofReal_div, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ h1αC]
    push_cast
    ring
  have hne_w : 1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - z) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hident
    exact hne_az hident.symm
  rw [← hident, mul_inv, mul_inv_cancel_left₀ h1αC]

/-- **Equation (`points:01`) (`GaussianCircle21SPARevision.tex:599-606`)**: probability generating
functional of the superposition of $T_\alpha$ i.i.d. points
$\theta_1^{V_1},\dots,\theta_1^{V_{T_\alpha}}$ with geometric killing
$T_\alpha \sim \mathrm{Geom}(1-\alpha)$. -/
theorem pointProcess_superposition_pgfl (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f : ZMod q → ℂ) (hf : ∀ j : ZMod q, ‖f j‖ ≤ 1) :
    ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        (∫ p : StdSimplex ℝ (ZMod q), ∑ j : ZMod q, f j * (p.weights j : ℂ) ∂μ) ^ t =
      (1 + ((α / (1 - α) : ℝ) : ℂ) *
        ∫ p : StdSimplex ℝ (ZMod q), (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) ∂μ)⁻¹ := by
  have hint_f : Integrable (fun p : StdSimplex ℝ (ZMod q) ↦
      ∑ j : ZMod q, f j * (p.weights j : ℂ)) μ := by
    have hcont : Continuous (fun p : StdSimplex ℝ (ZMod q) ↦
        ∑ j : ZMod q, f j * (p.weights j : ℂ)) :=
      continuous_sum_finset _ _ fun j _ ↦
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_stdSimplex_weight q j))
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    calc ‖∑ j : ZMod q, f j * (p.weights j : ℂ)‖
        ≤ ∑ j : ZMod q, ‖f j * (p.weights j : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ j : ZMod q, p.weights j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg j)]
          exact mul_le_of_le_one_left (p.nonneg j) (hf j)
      _ = 1 := (ProbabilityTheory.isProbDist_weights p).sum_eq_one
  have hnorm_z : ‖∫ p : StdSimplex ℝ (ZMod q), ∑ j : ZMod q, f j * (p.weights j : ℂ) ∂μ‖ ≤ 1 := by
    calc ‖∫ p, ∑ j : ZMod q, f j * (p.weights j : ℂ) ∂μ‖
        ≤ ∫ p, ‖∑ j : ZMod q, f j * (p.weights j : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _p : StdSimplex ℝ (ZMod q), (1 : ℝ) ∂μ := by
          refine integral_mono hint_f.norm (integrable_const 1) fun p ↦ ?_
          calc ‖∑ j : ZMod q, f j * (p.weights j : ℂ)‖
              ≤ ∑ j : ZMod q, ‖f j * (p.weights j : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ j : ZMod q, p.weights j := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg j)]
                exact mul_le_of_le_one_left (p.nonneg j) (hf j)
            _ = 1 := (ProbabilityTheory.isProbDist_weights p).sum_eq_one
      _ = 1 := by simp
  rw [tsum_geomKilling_eq_resolvent hα0 hα1 hnorm_z]
  have hsub : 1 - ∫ p : StdSimplex ℝ (ZMod q), ∑ j : ZMod q, f j * (p.weights j : ℂ) ∂μ =
      ∫ p : StdSimplex ℝ (ZMod q), (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) ∂μ := by
    calc 1 - ∫ p : StdSimplex ℝ (ZMod q), ∑ j : ZMod q, f j * (p.weights j : ℂ) ∂μ
        = (∫ _p : StdSimplex ℝ (ZMod q), (1 : ℂ) ∂μ) -
            ∫ p : StdSimplex ℝ (ZMod q), ∑ j : ZMod q, f j * (p.weights j : ℂ) ∂μ := by simp
      _ = ∫ p : StdSimplex ℝ (ZMod q), (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) ∂μ :=
            (integral_sub (integrable_const (1 : ℂ)) hint_f).symm
  rw [hsub]

/-- **Remark (`GaussianCircle21SPARevision.tex:658-664`)**: if $\alpha_n \to 1$ and
$\frac{\alpha_n}{1-\alpha_n}\mu_{\alpha_n}$ converges against $1 - \sum_j f(\theta_1^j)p[j]$
to a finite intensity measure $\mu^*$, then the superposition p.g.fl. (`points:01`) converges
to $(1 + \int_{\Delta_q} (1 - \sum_j f(\theta_1^j)p[j])\,\mu^*(dp))^{-1}$. -/
theorem starlimit_pgfl_tendsto {ι : Type*} {l : Filter ι} (q : ℕ) [NeZero q]
    (α : ι → ℝ) (μ_α : ι → Measure (StdSimplex ℝ (ZMod q)))
    (μ_star : Measure (StdSimplex ℝ (ZMod q))) [IsFiniteMeasure μ_star]
    (hα : ∀ᶠ i in l, 0 ≤ α i ∧ α i < 1)
    (hμ : ∀ᶠ i in l, IsProbabilityMeasure (μ_α i))
    (f : ZMod q → ℂ) (hf : ∀ j : ZMod q, ‖f j‖ ≤ 1)
    (htend : Filter.Tendsto
      (fun i ↦ ((α i / (1 - α i) : ℝ) : ℂ) *
        ∫ p : StdSimplex ℝ (ZMod q), (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) ∂(μ_α i))
      l (nhds (∫ p : StdSimplex ℝ (ZMod q), (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) ∂μ_star))) :
    Filter.Tendsto
      (fun i ↦ ∑' t : ℕ, ((1 - α i : ℝ) : ℂ) * (α i : ℂ) ^ t *
        (∫ p : StdSimplex ℝ (ZMod q), ∑ j : ZMod q, f j * (p.weights j : ℂ) ∂(μ_α i)) ^ t)
      l (nhds (1 + ∫ p : StdSimplex ℝ (ZMod q),
        (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) ∂μ_star)⁻¹) := by
  have hcont_int : Continuous (fun p : StdSimplex ℝ (ZMod q) ↦
      1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) :=
    continuous_const.sub (continuous_sum_finset _ _ fun j _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_stdSimplex_weight q j)))
  have hint_star : Integrable (fun p : StdSimplex ℝ (ZMod q) ↦
      1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) μ_star := by
    refine Integrable.of_bound hcont_int.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun p ↦ ?_)
    calc ‖1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ j : ZMod q, f j * (p.weights j : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + ∑ j : ZMod q, p.weights j := by
          rw [norm_one]
          gcongr
          calc ‖∑ j : ZMod q, f j * (p.weights j : ℂ)‖
              ≤ ∑ j : ZMod q, ‖f j * (p.weights j : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ j : ZMod q, p.weights j := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg j)]
                exact mul_le_of_le_one_left (p.nonneg j) (hf j)
      _ = 2 := by rw [(ProbabilityTheory.isProbDist_weights p).sum_eq_one]; norm_num
  have hre_nonneg : ∀ p : StdSimplex ℝ (ZMod q),
      0 ≤ (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)).re := by
    intro p
    rw [Complex.sub_re, Complex.one_re, Complex.re_sum]
    have hle : ∑ j : ZMod q, (f j * (p.weights j : ℂ)).re ≤ 1 := by
      calc ∑ j : ZMod q, (f j * (p.weights j : ℂ)).re
          = ∑ j : ZMod q, (f j).re * p.weights j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [Complex.mul_re]
        _ ≤ ∑ j : ZMod q, p.weights j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hre_j : (f j).re ≤ 1 := (Complex.re_le_norm (f j)).trans (hf j)
              exact mul_le_of_le_one_left (p.nonneg j) hre_j
        _ = 1 := (ProbabilityTheory.isProbDist_weights p).sum_eq_one
    linarith
  have hdenom_ne : 1 + ∫ p : StdSimplex ℝ (ZMod q),
      (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) ∂μ_star ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_star] at hre0
    simp only [Complex.reCLM_apply] at hre0
    have hint_nn : 0 ≤ ∫ p : StdSimplex ℝ (ZMod q),
        (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)).re ∂μ_star :=
      integral_nonneg hre_nonneg
    linarith
  have hlim : Filter.Tendsto
      (fun i ↦ (1 + ((α i / (1 - α i) : ℝ) : ℂ) *
        ∫ p : StdSimplex ℝ (ZMod q), (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) ∂(μ_α i))⁻¹)
      l (nhds (1 + ∫ p : StdSimplex ℝ (ZMod q),
        (1 - ∑ j : ZMod q, f j * (p.weights j : ℂ)) ∂μ_star)⁻¹) :=
    ((continuousAt_const.add continuousAt_id).inv₀ hdenom_ne).tendsto.comp htend
  refine hlim.congr' ?_
  filter_upwards [hα, hμ] with i ⟨hα0, hα1⟩ hμi
  exact (pointProcess_superposition_pgfl q (μ_α i) hα0 hα1 f hf).symm

/-! ### 5. Binary $q = 2$ Bernoulli examples
(`GaussianCircle21SPARevision.tex:631-638, 666-692`) -/

lemma rootOfUnity_two : rootOfUnity 2 = -1 := by
  rw [rootOfUnity_def]
  have h : (2 : ℂ) * Real.pi * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    simp only [Nat.cast_ofNat]
    field_simp
  rw [h, Complex.exp_pi_mul_I]

lemma rootOfUnityPow_two (v : ZMod 2) : rootOfUnityPow 2 v = if v = 0 then 1 else -1 := by
  have hv : v = 0 ∨ v = 1 := by revert v; decide
  rcases hv with rfl | rfl
  · simp
  · rw [ite_eq_right (by decide), rootOfUnityPow_def, ZMod.val_one, pow_one, rootOfUnity_two]

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ j : ZMod 2, f j = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- For $q = 2$, $\xi[0] = p[0] + p[1]$ (`GaussianCircle21SPARevision.tex:686`). -/
lemma simplexCharFun_two_zero (p : ZMod 2 → ℝ) :
    simplexCharFun 2 p 0 = (p 0 : ℂ) + (p 1 : ℂ) := by
  rw [simplexCharFun_def, sum_zmod_two]
  simp

/-- For $q = 2$, $\xi[1] = p[0] - p[1]$ (`GaussianCircle21SPARevision.tex:634, 687`). -/
lemma simplexCharFun_two_one (p : ZMod 2 → ℝ) :
    simplexCharFun 2 p 1 = (p 0 : ℂ) - (p 1 : ℂ) := by
  rw [simplexCharFun_def, sum_zmod_two]
  simp [rootOfUnityPow_two, sub_eq_add_neg]

/-- When $p[0] + p[1] = 1$, $\xi[1] = 1 - 2p[1]$ (`GaussianCircle21SPARevision.tex:635, 687`). -/
lemma simplexCharFun_two_one_of_sum_eq_one {p : ZMod 2 → ℝ} (hp : p 0 + p 1 = 1) :
    simplexCharFun 2 p 1 = ((1 - 2 * p 1 : ℝ) : ℂ) := by
  rw [simplexCharFun_two_one]
  have hp0 : p 0 = 1 - p 1 := by linarith
  rw [hp0]
  push_cast
  ring

/-- Binary $q = 2$ formula for $\kappa_l = \int_{\Delta_2} (1 - 2p[1])^{l_1}\,\mu(dp)$
(`GaussianCircle21SPARevision.tex:634-635`). -/
theorem deFinettiKappa_two
    (μ : Measure (StdSimplex ℝ (ZMod 2))) (l : {k : ZMod 2 // k ≠ 0} → ℕ) :
    deFinettiKappa 2 μ l =
      ∫ p : StdSimplex ℝ (ZMod 2),
        ((1 - 2 * p.weights 1 : ℝ) : ℂ) ^ (l ⟨1, by decide⟩) ∂μ := by
  rw [deFinettiKappa_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have huniv : (Finset.univ : Finset {k : ZMod 2 // k ≠ 0}) = {⟨1, by decide⟩} := by decide
  have hsum : p.weights 0 + p.weights 1 = 1 := by
    have hs := (ProbabilityTheory.isProbDist_weights p).sum_eq_one
    rw [sum_zmod_two] at hs
    exact hs
  simp [huniv, simplexCharFun_two_one_of_sum_eq_one hsum]

/-! ### 6. Lemma `mainlemma` (`evlemma:00`) and partitioned point process
(`partition:111`) -/

/-- Resolvent series expansion for grouped eigenvalues
(`GaussianCircle21SPARevision.tex:703, 724-727`):
$(1 + \frac{\alpha}{1-\alpha}(1 - \kappa_l))^{-1} =
\sum_{t=0}^\infty (1-\alpha)\alpha^t \kappa_l^t$. -/
theorem deFinettiKappa_resolvent_eq_tsum (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ =
      ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * (deFinettiKappa q μ l) ^ t :=
  (tsum_geomKilling_eq_resolvent hα0 hα1 (norm_deFinettiKappa_le_one q μ l)).symm

/-- **Multitype p.g.fl. (`evlemma:00`, lines 707-713)**: for any measurable functions
$f_k : \mathbb{C} \to \mathbb{C}$ ($k \in \mathbb{Z}_q \setminus \{0\}$) bounded by $1$ on the
closed unit disk,
$G[f_1,\dots,f_{q-1}] = (1 + \frac{\alpha}{1-\alpha}\int_{\mathcal{X}_\xi}
(1 - \prod_{k \ne 0} f_k(\xi[k]))\,\nu(d\xi))^{-1}$. -/
theorem multitype_pgfl_eq_resolvent (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f : {k : ZMod q // k ≠ 0} → ℂ → ℂ)
    (hf_meas : ∀ k : {k : ZMod q // k ≠ 0}, Measurable (f k))
    (hf_bound : ∀ (k : {k : ZMod q // k ≠ 0}) (z : ℂ), ‖z‖ ≤ 1 → ‖f k z‖ ≤ 1) :
    ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        (∫ p : StdSimplex ℝ (ZMod q),
          ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1) ∂μ) ^ t =
      (1 + ((α / (1 - α) : ℝ) : ℂ) *
        ∫ ξ : ZMod q → ℂ,
          (1 - ∏ k : {k : ZMod q // k ≠ 0}, f k (ξ k.1))
            ∂(μ.map (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights)))⁻¹ := by
  have hcont_map : Continuous (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights) :=
    continuous_pi fun k ↦ continuous_simplexCharFun_weights q k
  have hmeas_prod : Measurable (fun ξ : ZMod q → ℂ ↦
      ∏ k : {k : ZMod q // k ≠ 0}, f k (ξ k.1)) :=
    Finset.measurable_prod _ fun k _ ↦ (hf_meas k).comp (measurable_pi_apply k.1)
  have hint_prod : Integrable (fun p : StdSimplex ℝ (ZMod q) ↦
      ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1)) μ := by
    refine Integrable.of_bound (hmeas_prod.comp hcont_map.measurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_prod]
    refine prod_le_one_of_nonneg Finset.univ _ (fun _ _ ↦ norm_nonneg _) ?_
    exact fun k _ ↦ hf_bound k _ (norm_simplexCharFun_le_one p k.1)
  have hnorm_I : ‖∫ p : StdSimplex ℝ (ZMod q),
      ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1) ∂μ‖ ≤ 1 := by
    calc ‖∫ p, ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1) ∂μ‖
        ≤ ∫ p, ‖∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _p : StdSimplex ℝ (ZMod q), (1 : ℝ) ∂μ := by
          refine integral_mono hint_prod.norm (integrable_const 1) fun p ↦ ?_
          rw [norm_prod]
          refine prod_le_one_of_nonneg Finset.univ _ (fun _ _ ↦ norm_nonneg _) ?_
          exact fun k _ ↦ hf_bound k _ (norm_simplexCharFun_le_one p k.1)
      _ = 1 := by simp
  rw [tsum_geomKilling_eq_resolvent hα0 hα1 hnorm_I]
  have hsub_meas : AEStronglyMeasurable
      (fun ξ : ZMod q → ℂ ↦ (1 : ℂ) - ∏ k : {k : ZMod q // k ≠ 0}, f k (ξ k.1))
      (μ.map (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights)) :=
    (measurable_const.sub hmeas_prod).aestronglyMeasurable
  have hpush : ∫ ξ : ZMod q → ℂ, (1 - ∏ k : {k : ZMod q // k ≠ 0}, f k (ξ k.1))
        ∂(μ.map (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights)) =
      1 - ∫ p : StdSimplex ℝ (ZMod q),
        ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1) ∂μ := by
    rw [integral_map hcont_map.aemeasurable hsub_meas]
    calc ∫ p : StdSimplex ℝ (ZMod q),
          ((1 : ℂ) - ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1)) ∂μ
        = (∫ _p : StdSimplex ℝ (ZMod q), (1 : ℂ) ∂μ) -
            ∫ p : StdSimplex ℝ (ZMod q),
              ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1) ∂μ :=
            integral_sub (integrable_const (1 : ℂ)) hint_prod
      _ = 1 - ∫ p : StdSimplex ℝ (ZMod q),
            ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1) ∂μ := by simp
  rw [hpush]

@[simp]
lemma meanPointProd_zero {q t : ℕ} [NeZero q] (pSeq : Fin t → StdSimplex ℝ (ZMod q)) :
    meanPointProd q t pSeq 0 = 1 := by
  simp [meanPointProd_def]

@[simp]
lemma partitionWalkProd_zero {q t : ℕ}
    (l : {k : ZMod q // k ≠ 0} → ℕ)
    (vSeq : Fin t → (k : {k : ZMod q // k ≠ 0}) → Fin (l k) → ZMod q) :
    partitionWalkProd q t l vSeq 0 = 1 := by
  simp [partitionWalkProd_def]

@[simp]
lemma partitionWalkProd_of_ne_zero {q t : ℕ}
    (l : {k : ZMod q // k ≠ 0} → ℕ)
    (vSeq : Fin t → (k : {k : ZMod q // k ≠ 0}) → Fin (l k) → ZMod q)
    (k : {k : ZMod q // k ≠ 0}) :
    partitionWalkProd q t l vSeq k.1 =
      ∏ a : Fin t, ∏ m : Fin (l k), rootOfUnityPow q (k.1 * vSeq a k m) := by
  simp [partitionWalkProd_def, k.2]

/-- Conditional on $T_\alpha = t$, the $t$-step expectation of $\prod_{k \ne 0} Y_\xi[k]^{l_k}$
under the i.i.d. product measure $\mu^{\otimes t}$ equals $\kappa_l^t$
(`GaussianCircle21SPARevision.tex:718-722`). -/
theorem integral_pi_prod_meanPointProd (q t : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
        ∏ k : {k : ZMod q // k ≠ 0}, (meanPointProd q t pSeq k.1) ^ (l k)
        ∂(Measure.pi fun _ : Fin t ↦ μ) =
      (deFinettiKappa q μ l) ^ t := by
  have hrew : (fun pSeq : Fin t → StdSimplex ℝ (ZMod q) ↦
      ∏ k : {k : ZMod q // k ≠ 0}, (meanPointProd q t pSeq k.1) ^ (l k)) =
      fun pSeq ↦ ∏ a : Fin t,
        ∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q (pSeq a).weights k.1) ^ (l k) := by
    ext pSeq
    simp_rw [meanPointProd_def, ← Finset.prod_pow]
    exact Finset.prod_comm
  rw [hrew, MeasureTheory.integral_fintype_prod_eq_pow
    (f := fun p : StdSimplex ℝ (ZMod q) ↦
      ∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q p.weights k.1) ^ (l k)),
    Fintype.card_fin]
  rfl

private lemma integral_pmf_rootOfUnityPow {q : ℕ} [NeZero q]
    (p : StdSimplex ℝ (ZMod q)) (k : ZMod q) :
    ∫ z : ZMod q, rootOfUnityPow q (k * z)
      ∂((ProbabilityTheory.isProbDist_weights p).toPMF.toMeasure) =
      simplexCharFun q p.weights k := by
  rw [integral_fintype (Integrable.of_finite), simplexCharFun_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j),
    ProbabilityTheory.IsProbDist.toPMF_apply,
    ENNReal.toReal_ofReal (p.nonneg j), Complex.real_smul]

/-- Conditional on $(p_1,\dots,p_t)$, averaging the partitioned point-process product
(`partition:111`) over the independent categorical draws $V_{a,m}^{(k)} \sim p_a$ recovers
$\prod_{k \ne 0} Y_\xi[k]^{l_k}$. -/
theorem integral_pi_prod_partitionWalkProd {q t : ℕ} [NeZero q]
    (pSeq : Fin t → StdSimplex ℝ (ZMod q)) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ∫ vSeq : Fin t → (k : {k : ZMod q // k ≠ 0}) → Fin (l k) → ZMod q,
        ∏ k : {k : ZMod q // k ≠ 0}, partitionWalkProd q t l vSeq k.1
        ∂(Measure.pi fun a : Fin t ↦
          Measure.pi fun k : {k : ZMod q // k ≠ 0} ↦
            Measure.pi fun _ : Fin (l k) ↦
              (ProbabilityTheory.isProbDist_weights (pSeq a)).toPMF.toMeasure) =
      ∏ k : {k : ZMod q // k ≠ 0}, (meanPointProd q t pSeq k.1) ^ (l k) := by
  have hrew : (fun vSeq : Fin t → (k : {k : ZMod q // k ≠ 0}) → Fin (l k) → ZMod q ↦
      ∏ k : {k : ZMod q // k ≠ 0}, partitionWalkProd q t l vSeq k.1) =
      fun vSeq ↦ ∏ a : Fin t, ∏ k : {k : ZMod q // k ≠ 0}, ∏ m : Fin (l k),
        rootOfUnityPow q (k.1 * vSeq a k m) := by
    ext vSeq
    simp_rw [partitionWalkProd_of_ne_zero]
    exact Finset.prod_comm
  rw [hrew, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin t) (va : (k : {k : ZMod q // k ≠ 0}) → Fin (l k) → ZMod q) ↦
      ∏ k : {k : ZMod q // k ≠ 0}, ∏ m : Fin (l k), rootOfUnityPow q (k.1 * va k m))]
  have htrial : ∀ a : Fin t,
      ∫ v : (k : {k : ZMod q // k ≠ 0}) → Fin (l k) → ZMod q,
          ∏ k : {k : ZMod q // k ≠ 0}, ∏ m : Fin (l k), rootOfUnityPow q (k.1 * v k m)
          ∂(Measure.pi fun k : {k : ZMod q // k ≠ 0} ↦
            Measure.pi fun _ : Fin (l k) ↦
              (ProbabilityTheory.isProbDist_weights (pSeq a)).toPMF.toMeasure) =
        ∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q (pSeq a).weights k.1) ^ (l k) := by
    intro a
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (k : {k : ZMod q // k ≠ 0}) (vk : Fin (l k) → ZMod q) ↦
        ∏ m : Fin (l k), rootOfUnityPow q (k.1 * vk m))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_fintype_prod_eq_pow
      (f := fun z : ZMod q ↦ rootOfUnityPow q (k.1 * z)),
      integral_pmf_rootOfUnityPow, Fintype.card_fin]
  rw [Finset.prod_congr rfl fun a _ ↦ htrial a]
  simp_rw [meanPointProd_def, ← Finset.prod_pow]
  exact Finset.prod_comm

/-- **Lemma `mainlemma` (`partition:111`, lines 700-744)**: the joint moment
$\mathbb{E}[\prod_{k=1}^{q-1} Y[k]^{l_k}]$ of the geometrically killed partitioned point process
equals $(1 + \frac{\alpha}{1-\alpha}(1 - \kappa_l))^{-1}$. -/
theorem mainlemma_moments_partition (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        ∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
          (∫ vSeq : Fin t → (k : {k : ZMod q // k ≠ 0}) → Fin (l k) → ZMod q,
            ∏ k : {k : ZMod q // k ≠ 0}, partitionWalkProd q t l vSeq k.1
            ∂(Measure.pi fun a : Fin t ↦
              Measure.pi fun k : {k : ZMod q // k ≠ 0} ↦
                Measure.pi fun _ : Fin (l k) ↦
                  (ProbabilityTheory.isProbDist_weights (pSeq a)).toPMF.toMeasure))
          ∂(Measure.pi fun _ : Fin t ↦ μ) =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ := by
  simp_rw [integral_pi_prod_partitionWalkProd, integral_pi_prod_meanPointProd]
  exact (deFinettiKappa_resolvent_eq_tsum q μ hα0 hα1 l).symm

/-! ### 7. Corollary `LT:345` and lazy nearest-neighbor walk Example (lines 756–779) -/

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.rpow (∏ i ∈ s, f i) y = ∏ i ∈ s, Real.rpow (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Real.rpow_eq_pow]
      rw [Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
      congr 1
      exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- **Corollary (`LT:345`) (`GaussianCircle21SPARevision.tex:746-754`)**: joint Laplace
transform of $(-\log |Y[1]|, \dots, -\log |Y[q-1]|)$ at parameters $\varphi_k \ge 0$, using
the identity $\exp(-\varphi_k (-\log \|Y[k]\|)) = \|Y[k]\|^{\varphi_k}$. -/
theorem jointLaplaceTransform_meanPointProd (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (φ : {k : ZMod q // k ≠ 0} → ℝ) (hφ : ∀ k : {k : ZMod q // k ≠ 0}, 0 ≤ φ k) :
    ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        (∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
          ((∏ k : {k : ZMod q // k ≠ 0},
            Real.rpow ‖meanPointProd q t pSeq k.1‖ (φ k) : ℝ) : ℂ)
          ∂(Measure.pi fun _ : Fin t ↦ μ)) =
      (1 + ((α / (1 - α) : ℝ) : ℂ) *
        ∫ ξ : ZMod q → ℂ,
          (1 - ((∏ k : {k : ZMod q // k ≠ 0}, Real.rpow ‖ξ k.1‖ (φ k) : ℝ) : ℂ))
          ∂(μ.map (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights)))⁻¹ := by
  have hprod_t : ∀ (t : ℕ) (pSeq : Fin t → StdSimplex ℝ (ZMod q)),
      ((∏ k : {k : ZMod q // k ≠ 0},
        Real.rpow ‖meanPointProd q t pSeq k.1‖ (φ k) : ℝ) : ℂ) =
      ∏ a : Fin t, ∏ k : {k : ZMod q // k ≠ 0},
        ((Real.rpow ‖simplexCharFun q (pSeq a).weights k.1‖ (φ k) : ℝ) : ℂ) := by
    intro t pSeq
    rw [Complex.ofReal_prod]
    have hk_eq : ∀ k : {k : ZMod q // k ≠ 0},
        ((Real.rpow ‖meanPointProd q t pSeq k.1‖ (φ k) : ℝ) : ℂ) =
        ∏ a : Fin t, ((Real.rpow ‖simplexCharFun q (pSeq a).weights k.1‖ (φ k) : ℝ) : ℂ) := by
      intro k
      rw [meanPointProd_def, norm_prod,
        prod_rpow_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _), Complex.ofReal_prod]
    simp_rw [hk_eq]
    exact Finset.prod_comm
  have hint_t : ∀ t : ℕ,
      (∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
        ((∏ k : {k : ZMod q // k ≠ 0},
          Real.rpow ‖meanPointProd q t pSeq k.1‖ (φ k) : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin t ↦ μ)) =
      (∫ p : StdSimplex ℝ (ZMod q),
        ∏ k : {k : ZMod q // k ≠ 0},
          ((Real.rpow ‖simplexCharFun q p.weights k.1‖ (φ k) : ℝ) : ℂ) ∂μ) ^ t := by
    intro t
    simp_rw [hprod_t t]
    rw [MeasureTheory.integral_fintype_prod_eq_pow
      (f := fun p : StdSimplex ℝ (ZMod q) ↦
        ∏ k : {k : ZMod q // k ≠ 0},
          ((Real.rpow ‖simplexCharFun q p.weights k.1‖ (φ k) : ℝ) : ℂ)),
      Fintype.card_fin]
  simp_rw [hint_t]
  have hpush_eq : (∫ ξ : ZMod q → ℂ,
      (1 - ((∏ k : {k : ZMod q // k ≠ 0}, Real.rpow ‖ξ k.1‖ (φ k) : ℝ) : ℂ))
      ∂(μ.map (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights))) =
      ∫ ξ : ZMod q → ℂ,
        (1 - ∏ k : {k : ZMod q // k ≠ 0}, ((Real.rpow ‖ξ k.1‖ (φ k) : ℝ) : ℂ))
        ∂(μ.map (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights)) := by
    simp [Complex.ofReal_prod]
  rw [hpush_eq]
  refine multitype_pgfl_eq_resolvent q μ hα0 hα1
    (fun k z ↦ ((Real.rpow ‖z‖ (φ k) : ℝ) : ℂ))
    (fun k ↦ Complex.continuous_ofReal.measurable.comp
      ((continuous_norm.measurable.pow_const (φ k))))
    (fun k z hz ↦ ?_)
  rw [Complex.norm_real,
    Real.norm_of_nonneg (r := Real.rpow ‖z‖ (φ k)) (Real.rpow_nonneg (norm_nonneg z) _)]
  exact Real.rpow_le_one (norm_nonneg z) hz (hφ k)

private lemma zmod_zero_ne_one_of_three_le {q : ℕ} (hq : 3 ≤ q) : (0 : ZMod q) ≠ 1 := by
  intro h
  have hval := congrArg ZMod.val h
  have : Fact (1 < q) := ⟨by omega⟩
  simp [ZMod.val_zero, ZMod.val_one] at hval

private lemma zmod_zero_ne_neg_one_of_three_le {q : ℕ} (hq : 3 ≤ q) : (0 : ZMod q) ≠ -1 := by
  intro h
  apply zmod_zero_ne_one_of_three_le hq
  calc (0 : ZMod q) = -(0 : ZMod q) := neg_zero.symm
    _ = -(-1 : ZMod q) := by rw [h]
    _ = 1 := neg_neg 1

private lemma zmod_one_ne_neg_one_of_three_le {q : ℕ} (hq : 3 ≤ q) : (1 : ZMod q) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod q) = 0 := by
    calc (2 : ZMod q) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel 1
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

lemma isProbDist_lazyWalkProb {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ProbabilityTheory.IsProbDist (lazyWalkProb q γ) := by
  have h01 := zmod_zero_ne_one_of_three_le hq
  have h0m1 := zmod_zero_ne_neg_one_of_three_le hq
  have h1m1 := zmod_one_ne_neg_one_of_three_le hq
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [lazyWalkProb_def]
    split_ifs <;> linarith
  · have hsum : ∑ j : ZMod q, lazyWalkProb q γ j =
        lazyWalkProb q γ 0 + lazyWalkProb q γ 1 + lazyWalkProb q γ (-1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
      have h1_mem : (1 : ZMod q) ∈ Finset.univ.erase (0 : ZMod q) :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h1_mem]
      have hm1_mem : (-1 : ZMod q) ∈ (Finset.univ.erase (0 : ZMod q)).erase (1 : ZMod q) :=
        Finset.mem_erase.mpr ⟨h1m1.symm, Finset.mem_erase.mpr ⟨h0m1.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hm1_mem]
      have hrest : ∑ j ∈ ((Finset.univ.erase (0 : ZMod q)).erase (1 : ZMod q)).erase (-1 : ZMod q),
          lazyWalkProb q γ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjm1 : j ≠ -1 := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj0 : j ≠ 0 :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
        simp [lazyWalkProb_def, hj0, hj1, hjm1]
      rw [hrest, add_zero, add_assoc]
    rw [hsum]
    simp only [lazyWalkProb_def, ↓reduceIte, h01.symm, h0m1.symm, true_or, or_true]
    ring

/-- The lazy nearest-neighbor walk distribution as an element of `StdSimplex ℝ (ZMod q)`. -/
noncomputable def lazyWalkSimplex {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    StdSimplex ℝ (ZMod q) where
  weights := Finsupp.equivFunOnFinite.symm (lazyWalkProb q γ)
  nonneg j := (isProbDist_lazyWalkProb hq hγ0 hγ1).nonneg j
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact (isProbDist_lazyWalkProb hq hγ0 hγ1).sum_eq_one

/-- **Lazy walk Example, item (d) (`GaussianCircle21SPARevision.tex:765-766`)**: for the lazy
nearest-neighbor walk on $\mathbb{Z}_q$ ($q \ge 3$),
$\xi[k] = 1 - \gamma + \gamma \cos(2\pi k / q)$. -/
theorem simplexCharFun_lazyWalkProb {q : ℕ} [NeZero q] (hq : 3 ≤ q) (γ : ℝ) (k : ZMod q) :
    simplexCharFun q (lazyWalkProb q γ) k =
      ((1 - γ + γ * Real.cos (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
  have h01 := zmod_zero_ne_one_of_three_le hq
  have h0m1 := zmod_zero_ne_neg_one_of_three_le hq
  have h1m1 := zmod_one_ne_neg_one_of_three_le hq
  rw [simplexCharFun_def]
  have hsplit : ∑ j : ZMod q, (lazyWalkProb q γ j : ℂ) * rootOfUnityPow q (k * j) =
      (lazyWalkProb q γ 0 : ℂ) * rootOfUnityPow q (k * 0) +
        (lazyWalkProb q γ 1 : ℂ) * rootOfUnityPow q (k * 1) +
        (lazyWalkProb q γ (-1) : ℂ) * rootOfUnityPow q (k * (-1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    have h1_mem : (1 : ZMod q) ∈ Finset.univ.erase (0 : ZMod q) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have hm1_mem : (-1 : ZMod q) ∈ (Finset.univ.erase (0 : ZMod q)).erase (1 : ZMod q) :=
      Finset.mem_erase.mpr ⟨h1m1.symm, Finset.mem_erase.mpr ⟨h0m1.symm, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hm1_mem]
    have hrest : ∑ j ∈ ((Finset.univ.erase (0 : ZMod q)).erase (1 : ZMod q)).erase (-1 : ZMod q),
        (lazyWalkProb q γ j : ℂ) * rootOfUnityPow q (k * j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm1 : j ≠ -1 := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
      simp [lazyWalkProb_def, hj0, hj1, hjm1]
    rw [hrest, add_zero, add_assoc]
  rw [hsplit]
  simp only [lazyWalkProb_def, ↓reduceIte, h01.symm, h0m1.symm, true_or, or_true,
    mul_zero, rootOfUnityPow_zero, mul_one, mul_neg, rootOfUnityPow_neg]
  have hconj : rootOfUnityPow q k + star (rootOfUnityPow q k) =
      ((2 * (rootOfUnityPow q k).re : ℝ) : ℂ) := by
    change rootOfUnityPow q k + starRingEnd ℂ (rootOfUnityPow q k) = _
    rw [Complex.add_conj]
  have hre : (rootOfUnityPow q k).re = Real.cos (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) := by
    rw [rootOfUnityPow_def, rootOfUnity_def, ← Complex.exp_nat_mul]
    have hexp : (k.val : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) =
        ((2 * Real.pi * (k.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  calc ((1 - γ : ℝ) : ℂ) + ((γ / 2 : ℝ) : ℂ) * rootOfUnityPow q k +
        ((γ / 2 : ℝ) : ℂ) * star (rootOfUnityPow q k)
      = ((1 - γ : ℝ) : ℂ) + ((γ / 2 : ℝ) : ℂ) *
          (rootOfUnityPow q k + star (rootOfUnityPow q k)) := by ring
    _ = ((1 - γ : ℝ) : ℂ) + ((γ / 2 : ℝ) : ℂ) *
          ((2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
          rw [hconj, hre]
    _ = ((1 - γ + γ * Real.cos (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
          push_cast
          ring

/-- **Lazy walk Example (`GaussianCircle21SPARevision.tex:756-760`)**: grouped eigenvalues for the
lazy nearest-neighbor walk on $\mathbb{Z}_q$ ($q \ge 3$) with random holding parameter
$\gamma \in [0, 1]$ distributed according to $\mu_\gamma$. -/
theorem deFinettiKappa_lazyWalk {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (μ_γ : Measure unitInterval)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    deFinettiKappa q (μ_γ.map fun γ : unitInterval ↦ lazyWalkSimplex hq γ.2.1 γ.2.2) l =
      ∫ γ : unitInterval,
        ∏ k : {k : ZMod q // k ≠ 0},
          ((1 - (γ : ℝ) + (γ : ℝ) *
            Real.cos (2 * Real.pi * (k.1.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) ^ (l k) ∂μ_γ := by
  have hcont_map : Continuous (fun γ : unitInterval ↦ lazyWalkSimplex hq γ.2.1 γ.2.2) := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (ZMod q)).continuous_iff]
    refine continuous_pi fun j ↦ ?_
    have hj : (fun x : unitInterval ↦
        ((fun p : StdSimplex ℝ (ZMod q) ↦ (p.weights : ZMod q → ℝ)) ∘
          fun γ : unitInterval ↦ lazyWalkSimplex hq γ.2.1 γ.2.2) x j) =
        fun γ : unitInterval ↦ lazyWalkProb q γ j := by
      ext γ
      simp [lazyWalkSimplex]
    rw [hj]
    simp_rw [lazyWalkProb_def]
    split_ifs
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val.div_const 2
    · exact continuous_const
  have hcont_int : Continuous (fun p : StdSimplex ℝ (ZMod q) ↦
      ∏ k : {k : ZMod q // k ≠ 0}, (simplexCharFun q p.weights k.1) ^ (l k)) :=
    continuous_prod_finset _ _ fun k _ ↦ (continuous_simplexCharFun_weights q k.1).pow (l k)
  rw [deFinettiKappa_def, integral_map hcont_map.aemeasurable hcont_int.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hw : ((lazyWalkSimplex hq γ.2.1 γ.2.2).weights : ZMod q → ℝ) = lazyWalkProb q γ := by
    ext j
    simp [lazyWalkSimplex]
  rw [hw, simplexCharFun_lazyWalkProb hq]

/-! ### 8. Negative binomial killing (`Tid:000`) and Lemma `halflemma` -/

/-- **Remark `Tid:000` (`GaussianCircle21SPARevision.tex:781-795`)**: for negative binomial
killing $T_{\alpha,\phi}$ with success probability $1 - \alpha$ ($0 \le \alpha < 1$) and shape
$\phi > 0$, $\sum_{k=0}^\infty \mathbb{P}(T_{\alpha,\phi} = k) z^k =
(1 + \frac{\alpha}{1-\alpha}(1 - z))^{-\phi}$ for every $z \in \mathbb{C}$ with $\|z\| \le 1$. -/
theorem tsum_negativeBinomialWeight_mul_pow {φ α : ℝ} (hφ : 0 < φ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑' k : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal φ (1 - α) k : ℝ) : ℂ) * z ^ k =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - z)) ^ (-(φ : ℂ)) := by
  have h1α_pos : 0 < 1 - α := by linarith
  have h1αC : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1α_pos)
  have hmc : ∀ k : ℕ, ((Ring.multichoose φ k : ℝ) : ℂ) = Ring.multichoose (φ : ℂ) k := by
    intro k
    have h := Ring.map_multichoose Complex.ofRealHom φ k
    simpa using h
  have hterm : ∀ k : ℕ,
      ((TauCeti.Probability.negativeBinomialWeightReal φ (1 - α) k : ℝ) : ℂ) * z ^ k =
        ((Real.rpow (1 - α) φ : ℝ) : ℂ) *
          (Ring.multichoose (φ : ℂ) k * ((α : ℂ) * z) ^ k) := by
    intro k
    rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (le_of_lt hφ),
      sub_sub_cancel, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      hmc k, mul_pow]
    ring
  simp_rw [hterm]
  have hnorm : ‖(α : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0]
    calc α * ‖z‖ ≤ α * 1 := mul_le_mul_of_nonneg_left hz hα0
      _ = α := mul_one α
      _ < 1 := hα1
  have hsum := (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
    (r := (φ : ℂ)) hnorm).tsum_eq
  rw [tsum_mul_left, hsum]
  set w : ℂ := 1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - z)
  have hw_re : 1 ≤ w.re := by
    have hre_z : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
    have hq_nonneg : 0 ≤ α / (1 - α) := div_nonneg hα0 (le_of_lt h1α_pos)
    simp only [w, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
    nlinarith
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hw_re
    linarith
  have hident : ((1 - α : ℝ) : ℂ) * w = 1 - (α : ℂ) * z := by
    simp only [w, Complex.ofReal_div]
    rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ h1αC]
    push_cast
    ring
  have hcpow_mul : ((Real.rpow (1 - α) φ : ℝ) : ℂ) * w ^ (φ : ℂ) =
      (1 - (α : ℂ) * z) ^ (φ : ℂ) := by
    have hrpow : ((Real.rpow (1 - α) φ : ℝ) : ℂ) = ((1 - α : ℝ) : ℂ) ^ (φ : ℂ) :=
      Complex.ofReal_cpow (le_of_lt h1α_pos) φ
    rw [hrpow, ← hident,
      Complex.cpow_def_of_ne_zero (mul_ne_zero h1αC hw_ne),
      Complex.log_ofReal_mul h1α_pos hw_ne,
      Complex.ofReal_log (le_of_lt h1α_pos),
      add_mul, Complex.exp_add,
      Complex.cpow_def_of_ne_zero h1αC,
      Complex.cpow_def_of_ne_zero hw_ne]
  have haz_re : 0 < (1 - (α : ℂ) * z).re := by
    have hre_az : ((α : ℂ) * z).re ≤ α := by
      calc ((α : ℂ) * z).re ≤ ‖(α : ℂ) * z‖ := Complex.re_le_norm _
        _ = α * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0]
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hz hα0
        _ = α := mul_one α
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have haz_ne : 1 - (α : ℂ) * z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at haz_re
    linarith
  have haz_cpow_ne : (1 - (α : ℂ) * z) ^ (φ : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl haz_ne)
  have hw_cpow_ne : w ^ (φ : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hw_ne)
  rw [Complex.cpow_neg, one_div, mul_inv_eq_iff_eq_mul₀ haz_cpow_ne,
    eq_inv_mul_iff_mul_eq₀ hw_cpow_ne, mul_comm (w ^ (φ : ℂ)), hcpow_mul]

/-- **Remark `Tid:000` (`GaussianCircle21SPARevision.tex:790-794`)**:
$\mathbb{E}[\kappa_l^{T_{\alpha,\phi}}] = (1 + \frac{\alpha}{1-\alpha}(1 - \kappa_l))^{-\phi}$. -/
theorem tsum_negativeBinomialWeight_deFinettiKappa (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {φ α : ℝ} (hφ : 0 < φ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ∑' k : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal φ (1 - α) k : ℝ) : ℂ) *
        (deFinettiKappa q μ l) ^ k =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-(φ : ℂ)) :=
  tsum_negativeBinomialWeight_mul_pow hφ hα0 hα1 (norm_deFinettiKappa_le_one q μ l)

/-- **Lemma `halflemma` (`GaussianCircle21SPARevision.tex:797-835`)**: the product of the two
independent $\phi = 1/2$ half-index expectations equals the $\phi = 1$ expectation
(`mainlemma`). -/
theorem halflemma_prod_eq (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    (∑' k : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) k : ℝ) : ℂ) *
        (deFinettiKappa q μ l) ^ k) *
      (∑' k : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) k : ℝ) : ℂ) *
        (deFinettiKappa q μ l) ^ k) =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  rw [tsum_negativeBinomialWeight_deFinettiKappa q μ hhalf hα0 hα1 l]
  set w : ℂ := 1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)
  have hw_re : 1 ≤ w.re := by
    have hre_k : (deFinettiKappa q μ l).re ≤ 1 :=
      (Complex.re_le_norm _).trans (norm_deFinettiKappa_le_one q μ l)
    have h1α_pos : 0 < 1 - α := by linarith
    have hq_nonneg : 0 ≤ α / (1 - α) := div_nonneg hα0 (le_of_lt h1α_pos)
    simp only [w, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
    nlinarith
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hw_re
    linarith
  rw [← Complex.cpow_add _ _ hw_ne]
  have hexp : -(((1 / 2 : ℝ) : ℂ)) + -(((1 / 2 : ℝ) : ℂ)) = (-1 : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.cpow_neg_one]

/-! ### 9. Uniform simplex example and Remark `cossin:01` (`real:01`) -/

/-- **Uniform simplex example (`GaussianCircle21SPARevision.tex:837-844`)**: for a uniform
probability measure $\mu_{\mathrm{unif}} = (q - 1)! \cdot \mu_{\mathrm{Leb}}$ on
`StdSimplex ℝ (ZMod q)` (where $\mu_{\mathrm{Leb}}$ has total mass $((q - 1)!)^{-1}$), the
multitype p.g.fl. (`evlemma:00`) evaluates to the simplex integral with uniform density
$(q - 1)!$. -/
theorem uniformSimplex_pgfl (q : ℕ) [NeZero q]
    (μ_leb : Measure (StdSimplex ℝ (ZMod q)))
    (hvol : μ_leb Set.univ = ENNReal.ofReal (((q - 1).factorial : ℝ)⁻¹))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f : {k : ZMod q // k ≠ 0} → ℂ → ℂ)
    (hf_meas : ∀ k : {k : ZMod q // k ≠ 0}, Measurable (f k))
    (hf_bound : ∀ (k : {k : ZMod q // k ≠ 0}) (z : ℂ), ‖z‖ ≤ 1 → ‖f k z‖ ≤ 1) :
    ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        (∫ p : StdSimplex ℝ (ZMod q),
          ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1)
          ∂(ENNReal.ofReal ((q - 1).factorial : ℝ) • μ_leb)) ^ t =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (((q - 1).factorial : ℝ) : ℂ) *
        ∫ p : StdSimplex ℝ (ZMod q),
          (1 - ∏ k : {k : ZMod q // k ≠ 0}, f k (simplexCharFun q p.weights k.1)) ∂μ_leb)⁻¹ := by
  have : IsProbabilityMeasure (ENNReal.ofReal ((q - 1).factorial : ℝ) • μ_leb) := by
    refine ⟨?_⟩
    simp only [smul_apply, smul_eq_mul, hvol]
    have hfac_pos : (0 : ℝ) < (q - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [← ENNReal.ofReal_mul (le_of_lt hfac_pos), mul_inv_cancel₀ (ne_of_gt hfac_pos),
      ENNReal.ofReal_one]
  have hcont_map : Continuous (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights) :=
    continuous_pi fun k ↦ continuous_simplexCharFun_weights q k
  have hmeas_prod : Measurable (fun ξ : ZMod q → ℂ ↦
      ∏ k : {k : ZMod q // k ≠ 0}, f k (ξ k.1)) :=
    Finset.measurable_prod _ fun k _ ↦ (hf_meas k).comp (measurable_pi_apply k.1)
  have hsub_meas : AEStronglyMeasurable
      (fun ξ : ZMod q → ℂ ↦ (1 : ℂ) - ∏ k : {k : ZMod q // k ≠ 0}, f k (ξ k.1))
      ((ENNReal.ofReal ((q - 1).factorial : ℝ) • μ_leb).map
        (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights)) :=
    (measurable_const.sub hmeas_prod).aestronglyMeasurable
  rw [multitype_pgfl_eq_resolvent q (ENNReal.ofReal ((q - 1).factorial : ℝ) • μ_leb)
      hα0 hα1 f hf_meas hf_bound,
    integral_map hcont_map.aemeasurable hsub_meas]
  have hfac_nn : (0 : ℝ) ≤ (q - 1).factorial := Nat.cast_nonneg _
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hfac_nn, Complex.real_smul]
  ring_nf

/-- **Uniform simplex density normalization counterexample (`GaussianCircle21SPARevision.tex:838`,
line 841)**: for $q = 3$ and any simplex measure $\mu_{\mathrm{Leb}}$ of Euclidean volume mass
$((3 - 1)!)^{-1} = 1/2$ (non-vacuously realized by $\frac{1}{2} \delta_{p_0}$), scaling by the
literal density $\frac{1}{(3 - 1)!}$ yields total mass $1/4 \neq 1$ (failing to be a probability
measure) and gives geometric p.g.fl. sum $4/7 \neq 1$ at $\alpha = 1/2, f \equiv 1$, whereas the
normalized probability measure $(3 - 1)! \cdot \mu_{\mathrm{Leb}}$ has mass $1$ and p.g.fl. $1$
matching `uniformSimplex_pgfl`. -/
theorem erratum_uniformSimplex_density_mismatch :
    (∃ μ_leb : Measure (StdSimplex ℝ (ZMod 3)),
      μ_leb ≠ 0 ∧ μ_leb Set.univ = ENNReal.ofReal (((3 - 1).factorial : ℝ)⁻¹)) ∧
    (∀ μ_leb : Measure (StdSimplex ℝ (ZMod 3)),
      μ_leb Set.univ = ENNReal.ofReal (((3 - 1).factorial : ℝ)⁻¹) →
      let μ_lit := ENNReal.ofReal (((3 - 1).factorial : ℝ)⁻¹) • μ_leb
      let μ_norm := ENNReal.ofReal ((3 - 1).factorial : ℝ) • μ_leb
      let f : {k : ZMod 3 // k ≠ 0} → ℂ → ℂ := fun _ _ ↦ 1
      μ_lit Set.univ = ENNReal.ofReal (1 / 4) ∧ μ_lit Set.univ ≠ 1 ∧
        ¬ IsProbabilityMeasure μ_lit ∧
        (∑' t : ℕ, ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ t *
          (∫ p : StdSimplex ℝ (ZMod 3),
            ∏ k : {k : ZMod 3 // k ≠ 0}, f k (simplexCharFun 3 p.weights k.1) ∂μ_lit) ^ t) =
          4 / 7 ∧
        (∑' t : ℕ, ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ t *
          (∫ p : StdSimplex ℝ (ZMod 3),
            ∏ k : {k : ZMod 3 // k ≠ 0}, f k (simplexCharFun 3 p.weights k.1) ∂μ_lit) ^ t) ≠
          1 ∧
        μ_norm Set.univ = 1 ∧ IsProbabilityMeasure μ_norm ∧
        (∑' t : ℕ, ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ t *
          (∫ p : StdSimplex ℝ (ZMod 3),
            ∏ k : {k : ZMod 3 // k ≠ 0}, f k (simplexCharFun 3 p.weights k.1) ∂μ_norm) ^ t) =
          1) := by
  refine ⟨?_, fun μ_leb hvol ↦ ?_⟩
  · let p₀ : StdSimplex ℝ (ZMod 3) :=
      { weights := Finsupp.equivFunOnFinite.symm fun j : ZMod 3 ↦ if j = 0 then 1 else 0
        nonneg := fun j ↦ by
          simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
          split_ifs <;> norm_num
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
            show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
            Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          have h10 : (1 : ZMod 3) ≠ 0 := by decide
          have h20 : (2 : ZMod 3) ≠ 0 := by decide
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ↓reduceIte, h10, h20]; norm_num }
    let μ₀ : Measure (StdSimplex ℝ (ZMod 3)) := ENNReal.ofReal (1 / 2) • Measure.dirac p₀
    have hμ₀_univ : μ₀ Set.univ = ENNReal.ofReal (((3 - 1).factorial : ℝ)⁻¹) := by
      simp only [μ₀, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]; norm_num
    refine ⟨μ₀, fun h0 ↦ ?_, hμ₀_univ⟩
    have hu := congrArg (fun m : Measure (StdSimplex ℝ (ZMod 3)) ↦ m Set.univ) h0
    rw [hμ₀_univ, FunLike.coe_zero, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hu; norm_num at hu
  · intro μ_lit μ_norm f
    have hinv_half : (((3 - 1).factorial : ℝ)⁻¹) = 1 / 2 := by norm_num
    have hfac_two : ((3 - 1).factorial : ℝ) = 2 := by norm_num
    have hlit_univ : μ_lit Set.univ = ENNReal.ofReal (1 / 4) := by
      simp only [μ_lit, smul_apply, smul_eq_mul, hvol, hinv_half,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    have hlit_ne_one : μ_lit Set.univ ≠ 1 := by
      rw [hlit_univ]; intro h; have ht := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at ht; norm_num at ht
    have hint_lit :
        (∫ p : StdSimplex ℝ (ZMod 3),
          ∏ k : {k : ZMod 3 // k ≠ 0}, f k (simplexCharFun 3 p.weights k.1) ∂μ_lit) =
          1 / 4 := by
      simp only [f, Finset.prod_const_one, integral_const, Measure.real_def, hlit_univ,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), Complex.real_smul, mul_one]
      norm_num
    have hsum_lit :
        (∑' t : ℕ, ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ t *
          (∫ p : StdSimplex ℝ (ZMod 3),
            ∏ k : {k : ZMod 3 // k ≠ 0}, f k (simplexCharFun 3 p.weights k.1) ∂μ_lit) ^ t) =
          4 / 7 := by
      rw [hint_lit]
      have hterm (t : ℕ) : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ t *
          (1 / 4 : ℂ) ^ t = (1 / 2 : ℂ) * (1 / 8 : ℂ) ^ t := by
        push_cast; rw [mul_assoc, ← mul_pow]; norm_num
      simp_rw [hterm]; rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]; norm_num
    have hnorm_univ : μ_norm Set.univ = 1 := by
      simp only [μ_norm, smul_apply, smul_eq_mul, hvol, hfac_two,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hsum_norm :
        (∑' t : ℕ, ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ t *
          (∫ p : StdSimplex ℝ (ZMod 3),
            ∏ k : {k : ZMod 3 // k ≠ 0}, f k (simplexCharFun 3 p.weights k.1) ∂μ_norm) ^ t) =
          1 := by
      rw [uniformSimplex_pgfl 3 μ_leb hvol (α := 1 / 2) (by norm_num) (by norm_num) f
        (fun _ ↦ measurable_const) (fun _ _ _ ↦ by simp [f])]; simp [f]
    refine ⟨hlit_univ, hlit_ne_one, fun hp ↦ hlit_ne_one hp.measure_univ, hsum_lit, ?_,
      hnorm_univ, ⟨hnorm_univ⟩, hsum_norm⟩
    rw [hsum_lit]; norm_num

private lemma rootOfUnityPow_eq_exp (q : ℕ) (a : ZMod q) :
    rootOfUnityPow q a =
      Complex.exp (((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [rootOfUnityPow_def, rootOfUnity_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma rootOfUnityPow_re (q : ℕ) (a : ZMod q) :
    (rootOfUnityPow q a).re = Real.cos (2 * Real.pi * (a.val : ℝ) / (q : ℝ)) := by
  rw [rootOfUnityPow_eq_exp, Complex.exp_ofReal_mul_I_re]

private lemma rootOfUnityPow_im (q : ℕ) (a : ZMod q) :
    (rootOfUnityPow q a).im = Real.sin (2 * Real.pi * (a.val : ℝ) / (q : ℝ)) := by
  rw [rootOfUnityPow_eq_exp, Complex.exp_ofReal_mul_I_im]

/-- **Remark `cossin:01` / `real:01` (`GaussianCircle21SPARevision.tex:484-498`)**: real and
imaginary decomposition of $(1 - \alpha) G(x, y; \alpha)$ into cosine and sine sums. -/
theorem killedGreenSpectral_re {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (x y : Fin d → ZMod q) :
    (killedGreenSpectral α ρ x y).re = (1 / (q : ℝ) ^ d) *
      (∑ r : Fin d → ZMod q,
        ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r))⁻¹).re *
          Real.cos (2 * Real.pi * ((innerZMod (x - y) r).val : ℝ) / (q : ℝ)) -
       ∑ r : Fin d → ZMod q,
        ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r))⁻¹).im *
          Real.sin (2 * Real.pi * ((innerZMod (x - y) r).val : ℝ) / (q : ℝ))) := by
  rw [killedGreenSpectral_def, show (1 / (q : ℂ) ^ d) = ((1 / (q : ℝ) ^ d : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine congrArg ((1 / (q : ℝ) ^ d) * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [Complex.mul_re, rootOfUnityPow_re, rootOfUnityPow_im]

/-- **Remark `cossin:01` / `real:01` (`GaussianCircle21SPARevision.tex:484-498`, line 497)**: if
the eigenvalue sequence $(\rho_r)$ is real ($\mathfrak{Im}\,\rho_r = 0$ for all $r$), the sine
sum vanishes identically. -/
theorem killedGreenSpectral_re_of_real {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (hρ : ∀ r : Fin d → ZMod q, (ρ r).im = 0)
    (x y : Fin d → ZMod q) :
    (killedGreenSpectral α ρ x y).re = (1 / (q : ℝ) ^ d) *
      ∑ r : Fin d → ZMod q,
        ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r))⁻¹).re *
          Real.cos (2 * Real.pi * ((innerZMod (x - y) r).val : ℝ) / (q : ℝ)) := by
  rw [killedGreenSpectral_re]
  have hsin_zero : ∑ r : Fin d → ZMod q,
      ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r))⁻¹).im *
        Real.sin (2 * Real.pi * ((innerZMod (x - y) r).val : ℝ) / (q : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have him : (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r)).im = 0 := by
      rw [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_im,
        Complex.sub_im, Complex.one_im, hρ r, sub_self, mul_zero, zero_mul, add_zero]
    rw [Complex.inv_im, him, neg_zero, zero_div, zero_mul]
  rw [hsin_zero, sub_zero]

end

end Papers.arxiv_2602_19469
