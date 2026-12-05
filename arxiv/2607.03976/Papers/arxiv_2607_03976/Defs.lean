module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Sezer, Shanukie Vithana, Sara
   Hastings-Simon, Souren Iwazian, "A Static Mean Field Game for Optimal Renewable Energy
   Investment", arXiv:2607.03976, https://arxiv.org/abs/2607.03976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Core Definitions for the Static Mean Field Game of Renewable Investment

This module formalizes the static mean field game (MFG) setup, payoff functions, empirical
distributions, density constraints, and MFG solution concept from Section 2.1 of
Sezer, Vithana, Hastings-Simon, and Iwazian (`arXiv:2607.03976`).

## Main declarations

- `Papers.arxiv_2607_03976.expectedCF`, `windCovMatrix`: expected wind capacity factor
  $\mathbb{E}[W(x)]$ and covariance matrix $\mathbf{C}_{x,y} = \mathrm{Cov}(W(x), W(y))$ on a
  probability space $(\Omega, P)$, together with `windCovMatrix_isSymm`,
  `windCovMatrix_posSemidef`, and the bridge `windCovMatrix_eq_tauCeti_covMatrix`.
- `Papers.arxiv_2607_03976.tildeMu`, `IsFeasibleDensity`, `saturatedSites`: aggregated site
  capacity $\tilde{\mu}(x) = \sum_c c \mu(c, x)$, density bound $\tilde{\mu}(x) \le C_{\max}$,
  and saturated-site locus $X_{\max}$.
- `Papers.arxiv_2607_03976.tildeF`, `payoffF`, `agentRevenue`: marginal site payoff
  $\tilde{F}(x, w)$ and agent payoff $F((c, x), \mu) = c \tilde{F}(x, \tilde{\mu})$, plus the
  $N$-player revenue equivalence `agentRevenue_eq_div_payoffF`.
- `Papers.arxiv_2607_03976.IsMFGSolution`: literal formalization of Definition 1 together with
  the unpacked equivalence `isMFGSolution_iff`.
- `Papers.arxiv_2607_03976.empiricalDist`, `toProbMeasure`: finite-$N$ empirical action
  distribution $\mu^N$ and canonical `Measure` bridge via `ProbabilityTheory.IsProbDist.toPMF`.

## Source correspondence

- `StaticMFG.tex:275-320`: action space $A = \mathbb{C} \times \mathbb{X}$, total capacity
  constraint (`eq:Total_capacity_constraint`), density constraint (`eq:density_constraint`),
  $N$-player revenue, mean-field payoff $F$, marginal payoff $\tilde{F}$, and aggregate
  $\tilde{\mu}$.
- `StaticMFG.tex:322-332`: `IsMFGSolution` and `isMFGSolution_iff`.

## Formalization Notes

None in this module (pure definitions and exact identities).
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_03976

section WindField

variable {ιX Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Expected wind capacity factor $\mathbb{E}[W(x)]$ at site $x$. -/
noncomputable def expectedCF (W : ιX → Ω → ℝ) (x : ιX) : ℝ :=
  ∫ ω, W x ω ∂P

lemma expectedCF_def (W : ιX → Ω → ℝ) (x : ιX) :
    expectedCF P W x = ∫ ω, W x ω ∂P := by rfl

/-- Spatial wind capacity-factor covariance matrix
$\mathbf{C}_{x,y} = \mathrm{Cov}(W(x), W(y))$. -/
noncomputable def windCovMatrix (W : ιX → Ω → ℝ) : Matrix ιX ιX ℝ :=
  Matrix.of fun x y ↦ covariance (W x) (W y) P

lemma windCovMatrix_def (W : ιX → Ω → ℝ) :
    windCovMatrix P W = Matrix.of fun x y ↦ covariance (W x) (W y) P := by rfl

@[simp]
lemma windCovMatrix_apply (W : ιX → Ω → ℝ) (x y : ιX) :
    windCovMatrix P W x y = covariance (W x) (W y) P := by rfl

/-- The wind covariance matrix is symmetric. -/
theorem windCovMatrix_isSymm (W : ιX → Ω → ℝ) : (windCovMatrix P W).IsSymm := by
  ext x y
  simp [Matrix.transpose_apply, covariance_comm]

/-- The wind covariance matrix of any $L^2(P)$ wind capacity-factor field is positive
semidefinite. -/
theorem windCovMatrix_posSemidef [Finite ιX] [IsFiniteMeasure P] {W : ιX → Ω → ℝ}
    (hW : ∀ x, MemLp (W x) 2 P) : (windCovMatrix P W).PosSemidef := by
  let := Fintype.ofFinite ιX
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (windCovMatrix_isSymm P W) fun v ↦ ?_
  have hvW : ∀ x, MemLp (fun ω ↦ v x * W x ω) 2 P := fun x ↦ (hW x).const_mul (v x)
  have hcov : star v ⬝ᵥ (Matrix.mulVec (windCovMatrix P W) v) =
      covariance (fun ω ↦ ∑ x : ιX, v x * W x ω) (fun ω ↦ ∑ y : ιX, v y * W y ω) P := by
    rw [covariance_fun_sum_fun_sum hvW hvW]
    simp only [star_trivial, dotProduct, Matrix.mulVec, windCovMatrix_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  have haes : AEStronglyMeasurable (fun ω ↦ ∑ x : ιX, v x * W x ω) P := by
    classical
    suffices ∀ s : Finset ιX, AEStronglyMeasurable (fun ω ↦ ∑ x ∈ s, v x * W x ω) P from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aestronglyMeasurable_const
    | insert a s ha ih =>
      have hadd : (fun ω ↦ ∑ x ∈ insert a s, v x * W x ω) =
          fun ω ↦ v a * W a ω + ∑ x ∈ s, v x * W x ω := by
        ext ω
        exact Finset.sum_insert ha
      rw [hadd]
      exact (hvW a).aestronglyMeasurable.add ih
  rw [hcov, covariance_self haes.aemeasurable]
  exact variance_nonneg _ P

/-- Bridge between `windCovMatrix` and `TauCeti.covMatrix` of the joint wind vector law. -/
theorem windCovMatrix_eq_tauCeti_covMatrix [Finite ιX] {W : ιX → Ω → ℝ}
    (hW : ∀ x, Measurable (W x)) :
    windCovMatrix P W =
      TauCeti.covMatrix (P.map (fun ω ↦ (WithLp.toLp 2 (fun x ↦ W x ω) :
        EuclideanSpace ℝ ιX))) := by
  let := Fintype.ofFinite ιX
  ext x y
  rw [windCovMatrix_apply, TauCeti.covMatrix_apply]
  let Z : Ω → EuclideanSpace ℝ ιX := fun ω ↦ WithLp.toLp 2 (fun z ↦ W z ω)
  have hZ : Measurable Z :=
    (WithLp.measurable_toLp 2 (ιX → ℝ)).comp (Measurable.of_eval (f := fun ω z ↦ W z ω) hW)
  have hcx : Measurable (fun z : EuclideanSpace ℝ ιX ↦ z x) :=
    (PiLp.continuous_apply 2 (fun _ : ιX ↦ ℝ) x).measurable
  have hcy : Measurable (fun z : EuclideanSpace ℝ ιX ↦ z y) :=
    (PiLp.continuous_apply 2 (fun _ : ιX ↦ ℝ) y).measurable
  change covariance (W x) (W y) P =
    covariance (fun z : EuclideanSpace ℝ ιX ↦ z x) (fun z : EuclideanSpace ℝ ιX ↦ z y)
      (P.map Z)
  rw [covariance_map hcx.aestronglyMeasurable hcy.aestronglyMeasurable hZ.aemeasurable]
  rfl

end WindField

section StaticMFGDefs

variable {ιC ιX Ω : Type*}

/-- Canonical conversion of a finite probability distribution `μ : ιC × ιX → ℝ` to a genuine
`Measure` (an instance of `IsProbabilityMeasure`) via `ProbabilityTheory.IsProbDist.toPMF`. -/
noncomputable def toProbMeasure [Fintype ιC] [Fintype ιX]
    [MeasurableSpace (ιC × ιX)]
    {μ : ιC × ιX → ℝ} (hμ : IsProbDist μ) : Measure (ιC × ιX) :=
  hμ.toPMF.toMeasure

lemma toProbMeasure_def [Fintype ιC] [Fintype ιX]
    [MeasurableSpace (ιC × ιX)]
    {μ : ιC × ιX → ℝ} (hμ : IsProbDist μ) :
    toProbMeasure hμ = hμ.toPMF.toMeasure := by rfl

lemma isProbabilityMeasure_toProbMeasure [Fintype ιC] [Fintype ιX]
    [MeasurableSpace (ιC × ιX)]
    {μ : ιC × ιX → ℝ} (hμ : IsProbDist μ) :
    IsProbabilityMeasure (toProbMeasure hμ) := by
  rw [toProbMeasure_def]
  infer_instance

/-- Marginal site-capacity measure $\tilde{\mu}(x) = \sum_{c \in \mathbb{C}} c \, \mu(c, x)$. -/
def tildeMu [Fintype ιC] (cap : ιC → ℝ) (μ : ιC × ιX → ℝ) (x : ιX) : ℝ :=
  ∑ i : ιC, cap i * μ (i, x)

lemma tildeMu_def [Fintype ιC] (cap : ιC → ℝ) (μ : ιC × ιX → ℝ) :
    tildeMu cap μ = fun x ↦ ∑ i : ιC, cap i * μ (i, x) := by rfl

@[simp]
lemma tildeMu_apply [Fintype ιC] (cap : ιC → ℝ) (μ : ιC × ιX → ℝ) (x : ιX) :
    tildeMu cap μ x = ∑ i : ιC, cap i * μ (i, x) := by rfl

lemma continuous_tildeMu [Fintype ιC] (cap : ιC → ℝ) :
    Continuous (tildeMu cap : (ιC × ιX → ℝ) → ιX → ℝ) := by
  classical
  rw [continuous_pi_iff]
  intro x
  simp only [tildeMu_apply]
  suffices ∀ s : Finset ιC, Continuous fun μ : ιC × ιX → ℝ ↦ ∑ i ∈ s, cap i * μ (i, x) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hadd : (fun μ : ιC × ιX → ℝ ↦ ∑ i ∈ insert a s, cap i * μ (i, x)) =
        fun μ : ιC × ιX → ℝ ↦ cap a * μ (a, x) + ∑ i ∈ s, cap i * μ (i, x) := by
      ext μ
      exact Finset.sum_insert ha
    rw [hadd]
    exact (continuous_const.mul (continuous_apply (a, x))).add ih

/-- Total capacity $\sum_x \tilde{\mu}(x)$ lies in $[\tilde{c}, \tilde{C}]$ whenever $\mu$ is a
probability distribution and every action capacity $c_i \in [\tilde{c}, \tilde{C}]$. -/
theorem sum_tildeMu_mem_Icc [Fintype ιC] [Fintype ιX] {cap : ιC → ℝ} {cMin cMax : ℝ}
    (hcap : ∀ i, cap i ∈ Set.Icc cMin cMax) {μ : ιC × ιX → ℝ} (hμ : IsProbDist μ) :
    ∑ x : ιX, tildeMu cap μ x ∈ Set.Icc cMin cMax := by
  have hsum : ∑ x : ιX, tildeMu cap μ x = ∑ p : ιC × ιX, cap p.1 * μ p := by
    calc ∑ x : ιX, tildeMu cap μ x
        = ∑ x : ιX, ∑ i : ιC, cap i * μ (i, x) := by simp only [tildeMu_apply]
      _ = ∑ i : ιC, ∑ x : ιX, cap i * μ (i, x) := Finset.sum_comm
      _ = ∑ p : ιC × ιX, cap p.1 * μ p :=
          (Fintype.sum_prod_type (fun p : ιC × ιX ↦ cap p.1 * μ p)).symm
  rw [hsum]
  constructor
  · calc cMin = cMin * ∑ p : ιC × ιX, μ p := by rw [hμ.sum_eq_one, mul_one]
      _ = ∑ p : ιC × ιX, cMin * μ p := Finset.mul_sum _ _ _
      _ ≤ ∑ p : ιC × ιX, cap p.1 * μ p :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hcap p.1).1 (hμ.nonneg p)
  · calc ∑ p : ιC × ιX, cap p.1 * μ p
        ≤ ∑ p : ιC × ιX, cMax * μ p :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hcap p.1).2 (hμ.nonneg p)
      _ = cMax * ∑ p : ιC × ιX, μ p := (Finset.mul_sum _ _ _).symm
      _ = cMax := by rw [hμ.sum_eq_one, mul_one]

/-- Site capacity density constraint: $\tilde{\mu}(x) \le C_{\max}$ for every location $x$. -/
def IsFeasibleDensity [Fintype ιC] (cap : ιC → ℝ) (cMax : ℝ) (μ : ιC × ιX → ℝ) : Prop :=
  ∀ x : ιX, tildeMu cap μ x ≤ cMax

lemma isFeasibleDensity_def [Fintype ιC] (cap : ιC → ℝ) (cMax : ℝ) (μ : ιC × ιX → ℝ) :
    IsFeasibleDensity cap cMax μ = (∀ x : ιX, tildeMu cap μ x ≤ cMax) := by rfl

@[simp]
lemma isFeasibleDensity_iff [Fintype ιC] {cap : ιC → ℝ} {cMax : ℝ} {μ : ιC × ιX → ℝ} :
    IsFeasibleDensity cap cMax μ ↔ ∀ x : ιX, tildeMu cap μ x ≤ cMax := Iff.rfl

/-- Set of saturated locations $X_{\max}(\mu) = \{x \mid \tilde{\mu}(x) = C_{\max}\}$. -/
def saturatedSites [Fintype ιC] (cap : ιC → ℝ) (cMax : ℝ) (μ : ιC × ιX → ℝ) : Set ιX :=
  {x : ιX | tildeMu cap μ x = cMax}

lemma saturatedSites_def [Fintype ιC] (cap : ιC → ℝ) (cMax : ℝ) (μ : ιC × ιX → ℝ) :
    saturatedSites cap cMax μ = {x : ιX | tildeMu cap μ x = cMax} := by rfl

@[simp]
lemma mem_saturatedSites_iff [Fintype ιC] {cap : ιC → ℝ} {cMax : ℝ} {μ : ιC × ιX → ℝ}
    {x : ιX} : x ∈ saturatedSites cap cMax μ ↔ tildeMu cap μ x = cMax := Iff.rfl

/-- Reduced site payoff $\tilde{F}(x, w) = \lambda \mathbb{E}[W(x)] - \sigma \sum_y
\mathrm{Cov}(W(x), W(y)) w(y)$. -/
noncomputable def tildeF [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (w : ιX → ℝ) (x : ιX) : ℝ :=
  lam * expectedCF P W x - sig * ∑ y : ιX, windCovMatrix P W x y * w y

lemma tildeF_def [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (w : ιX → ℝ) (x : ιX) :
    tildeF P W lam sig w x =
      lam * expectedCF P W x - sig * ∑ y : ιX, windCovMatrix P W x y * w y := by rfl

@[simp]
lemma tildeF_apply [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (w : ιX → ℝ) (x : ιX) :
    tildeF P W lam sig w x =
      lam * expectedCF P W x - sig * ∑ y : ιX, windCovMatrix P W x y * w y := by rfl

lemma continuous_tildeF [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (x : ιX) :
    Continuous (fun w : ιX → ℝ ↦ tildeF P W lam sig w x) := by
  classical
  simp only [tildeF_apply]
  refine continuous_const.sub (continuous_const.mul ?_)
  suffices ∀ s : Finset ιX, Continuous fun w : ιX → ℝ ↦ ∑ y ∈ s, windCovMatrix P W x y * w y from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hadd : (fun w : ιX → ℝ ↦ ∑ y ∈ insert a s, windCovMatrix P W x y * w y) =
        fun w : ιX → ℝ ↦ windCovMatrix P W x a * w a + ∑ y ∈ s, windCovMatrix P W x y * w y := by
      ext w
      exact Finset.sum_insert ha
    rw [hadd]
    exact (continuous_const.mul (continuous_apply a)).add ih

/-- Mean-field agent payoff $F((c, x), \mu) = c \tilde{F}(x, \tilde{\mu})$. -/
noncomputable def payoffF [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig : ℝ) (a : ιC × ιX) (μ : ιC × ιX → ℝ) : ℝ :=
  cap a.1 * tildeF P W lam sig (tildeMu cap μ) a.2

lemma payoffF_def [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig : ℝ) (a : ιC × ιX) (μ : ιC × ιX → ℝ) :
    payoffF P W cap lam sig a μ = cap a.1 * tildeF P W lam sig (tildeMu cap μ) a.2 := by rfl

@[simp]
lemma payoffF_apply [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig : ℝ) (a : ιC × ιX) (μ : ιC × ιX → ℝ) :
    payoffF P W cap lam sig a μ = cap a.1 * tildeF P W lam sig (tildeMu cap μ) a.2 := by rfl

lemma continuous_payoffF [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig : ℝ) (a : ιC × ιX) :
    Continuous (fun μ : ιC × ιX → ℝ ↦ payoffF P W cap lam sig a μ) := by
  simp only [payoffF_apply]
  exact continuous_const.mul ((continuous_tildeF P W lam sig a.2).comp (continuous_tildeMu cap))

/-- Empirical probability distribution $\mu^N$ induced by an $N$-agent action profile
$a : \mathrm{Fin}\, N \to \iota_C \times \iota_X$. -/
noncomputable def empiricalDist [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) (p : ιC × ιX) : ℝ :=
  (N : ℝ)⁻¹ * ((Finset.univ.filter fun q : Fin N ↦ a q = p).card : ℝ)

lemma empiricalDist_def [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) :
    empiricalDist a = fun p ↦ (N : ℝ)⁻¹ * ((Finset.univ.filter fun q : Fin N ↦ a q = p).card : ℝ) :=
  by rfl

@[simp]
lemma empiricalDist_apply [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) (p : ιC × ιX) :
    empiricalDist a p = (N : ℝ)⁻¹ * ((Finset.univ.filter fun q : Fin N ↦ a q = p).card : ℝ) :=
  by rfl

lemma empiricalDist_nonneg [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) (p : ιC × ιX) : 0 ≤ empiricalDist a p := by
  rw [empiricalDist_apply]
  positivity

lemma sum_empiricalDist [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    {N : ℕ} (hN : 0 < N) (a : Fin N → ιC × ιX) : ∑ p : ιC × ιX, empiricalDist a p = 1 := by
  simp only [empiricalDist_apply, ← Finset.mul_sum]
  have hcard : (∑ p : ιC × ιX, (Finset.univ.filter fun q : Fin N ↦ a q = p).card) = N := by
    rw [← Finset.card_biUnion (fun p _ p' _ hne ↦ Finset.disjoint_filter.mpr
      fun q _ h1 h2 ↦ hne (h1.symm.trans h2))]
    have huniv : Finset.univ.biUnion (fun p : ιC × ιX ↦
        Finset.univ.filter fun q : Fin N ↦ a q = p) = Finset.univ := by
      ext q
      simp
    rw [huniv, Finset.card_fin]
  have hcast : (∑ p : ιC × ιX, ((Finset.univ.filter fun q : Fin N ↦ a q = p).card : ℝ)) = N := by
    exact_mod_cast hcard
  rw [hcast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

theorem isProbDist_empiricalDist [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    {N : ℕ} (hN : 0 < N) (a : Fin N → ιC × ιX) : IsProbDist (empiricalDist a) :=
  ⟨empiricalDist_nonneg a, sum_empiricalDist hN a⟩

/-- Expressing sums against the empirical distribution $\mu^N$ as player averages over
$\mathrm{Fin}\, N$. -/
theorem sum_mul_empiricalDist [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    {N : ℕ} (a : Fin N → ιC × ιX) (f : ιC × ιX → ℝ) :
    ∑ p : ιC × ιX, f p * empiricalDist a p = (N : ℝ)⁻¹ * ∑ q : Fin N, f (a q) := by
  simp only [empiricalDist_apply]
  calc ∑ p : ιC × ιX, f p * ((N : ℝ)⁻¹ *
        ((Finset.univ.filter fun q : Fin N ↦ a q = p).card : ℝ))
      = (N : ℝ)⁻¹ * ∑ p : ιC × ιX,
          ((Finset.univ.filter fun q : Fin N ↦ a q = p).card : ℝ) * f p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        ring
    _ = (N : ℝ)⁻¹ * ∑ p : ιC × ιX,
          ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ a q = p), f (a q) := by
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (N : ℝ)⁻¹ * ∑ q : Fin N, f (a q) := by
        congr 1
        exact Finset.sum_fiberwise Finset.univ a (fun q ↦ f (a q))

/-- Explicit expansion of $\tilde{\mu}^N(x)$ as the total per-agent capacity invested at site
$x$: $\sum_{q=1}^N \frac{c(a_q)}{N} \mathbf{1}_{\{X_q = x\}}$. -/
theorem tildeMu_empiricalDist_eq [Fintype ιC] [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (cap : ιC → ℝ) (a : Fin N → ιC × ιX) (x : ιX) :
    tildeMu cap (empiricalDist a) x =
      ∑ q : Fin N, (cap (a q).1 / (N : ℝ)) * (if (a q).2 = x then 1 else 0) := by
  rw [tildeMu_apply]
  calc ∑ i : ιC, cap i * empiricalDist a (i, x)
      = ∑ i : ιC, (cap i / (N : ℝ)) *
          ((Finset.univ.filter fun q : Fin N ↦ (a q).1 = i ∧ (a q).2 = x).card : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [empiricalDist_apply]
        have hflt : (Finset.univ.filter fun q : Fin N ↦ a q = (i, x)) =
            Finset.univ.filter fun q : Fin N ↦ (a q).1 = i ∧ (a q).2 = x := by
          ext q
          simp [Prod.ext_iff]
        rw [hflt, div_eq_mul_inv]
        ring
    _ = ∑ i : ιC, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ (a q).1 = i),
          (cap (a q).1 / (N : ℝ)) * (if (a q).2 = x then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcongr : (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ (a q).1 = i),
              (cap (a q).1 / (N : ℝ)) * (if (a q).2 = x then 1 else 0)) =
            (cap i / (N : ℝ)) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ (a q).1 = i),
                (if (a q).2 = x then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [(Finset.mem_filter.mp hq).2]
        rw [hcongr]
        congr 1
        rw [← Finset.sum_filter (p := fun q : Fin N ↦ (a q).2 = x)]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
    _ = ∑ q : Fin N, (cap (a q).1 / (N : ℝ)) * (if (a q).2 = x then 1 else 0) :=
        Finset.sum_fiberwise Finset.univ (fun q : Fin N ↦ (a q).1)
          (fun q ↦ (cap (a q).1 / (N : ℝ)) * (if (a q).2 = x then 1 else 0))

theorem isFeasibleDensity_empiricalDist_iff [Fintype ιC] [DecidableEq ιC] [DecidableEq ιX]
    {N : ℕ} (cap : ιC → ℝ) (cMax : ℝ) (a : Fin N → ιC × ιX) :
    IsFeasibleDensity cap cMax (empiricalDist a) ↔
      ∀ x : ιX, ∑ q : Fin N, (cap (a q).1 / (N : ℝ)) * (if (a q).2 = x then 1 else 0) ≤ cMax := by
  simp only [isFeasibleDensity_iff, tildeMu_empiricalDist_eq]

/-- $N$-player agent yearly expected revenue (`StaticMFG.tex`, eq. (2)):
$$\mathrm{Revenue}_p = \lambda \frac{c_p}{N} \mathbb{E}[W(X_p)] -
  \sigma \sum_{q=1}^N \frac{c_p}{N} \mathrm{Cov}\!\left(W(X_p), \frac{c_q}{N} W(X_q)\right).$$ -/
noncomputable def agentRevenue [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig : ℝ)
    {N : ℕ} (a : Fin N → ιC × ιX) (p : Fin N) : ℝ :=
  lam * (cap (a p).1 / (N : ℝ)) * expectedCF P W (a p).2 -
    sig * ∑ q : Fin N, (cap (a p).1 / (N : ℝ)) *
      covariance (W (a p).2) (fun ω ↦ (cap (a q).1 / (N : ℝ)) * W (a q).2 ω) P

lemma agentRevenue_def [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig : ℝ)
    {N : ℕ} (a : Fin N → ιC × ιX) (p : Fin N) :
    agentRevenue P W cap lam sig a p =
      lam * (cap (a p).1 / (N : ℝ)) * expectedCF P W (a p).2 -
        sig * ∑ q : Fin N, (cap (a p).1 / (N : ℝ)) *
          covariance (W (a p).2) (fun ω ↦ (cap (a q).1 / (N : ℝ)) * W (a q).2 ω) P := by rfl

/-- Exact correspondence between the $N$-player revenue and the scaled mean-field payoff
$F(a_p, \mu^N)$ (`StaticMFG.tex:303, 316`). -/
theorem agentRevenue_eq_div_payoffF [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig : ℝ)
    {N : ℕ} (a : Fin N → ιC × ιX) (p : Fin N) :
    agentRevenue P W cap lam sig a p =
      payoffF P W cap lam sig (a p) (empiricalDist a) / (N : ℝ) := by
  rw [agentRevenue_def, payoffF_apply, tildeF_apply]
  have hcov : (∑ q : Fin N, (cap (a p).1 / (N : ℝ)) *
      covariance (W (a p).2) (fun ω ↦ (cap (a q).1 / (N : ℝ)) * W (a q).2 ω) P) =
      (cap (a p).1 / (N : ℝ)) *
        ∑ y : ιX, windCovMatrix P W (a p).2 y * tildeMu cap (empiricalDist a) y := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [tildeMu_empiricalDist_eq, Finset.mul_sum, covariance_const_mul_right,
      windCovMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    calc (cap (a q).1 / (N : ℝ)) * covariance (W (a p).2) (W (a q).2) P
        = ∑ y : ιX, if y = (a q).2 then
            covariance (W (a p).2) (W y) P * (cap (a q).1 / (N : ℝ) * 1)
          else covariance (W (a p).2) (W y) P * (cap (a q).1 / (N : ℝ) * 0) := by
          simp only [mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
      _ = ∑ y : ιX, covariance (W (a p).2) (W y) P *
            (cap (a q).1 / (N : ℝ) * (if (a q).2 = y then 1 else 0)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases h : y = (a q).2
          · simp [h]
          · simp [h, eq_comm]
  rw [hcov]
  ring

/-- **MFG Solution** (`StaticMFG.tex:322-332`). -/
noncomputable def IsMFGSolution [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig cMax : ℝ) (μ : ιC × ιX → ℝ) : Prop :=
  IsProbDist μ ∧
  IsFeasibleDensity cap cMax μ ∧
  (∀ x ∈ saturatedSites cap cMax μ, ∀ i : ιC, 0 < μ (i, x) →
    (∀ j : ιC, ∀ y : ιX, tildeMu cap μ y < cMax →
      payoffF P W cap lam sig (j, y) μ ≤ payoffF P W cap lam sig (i, x) μ) ∧
    (∀ j : ιC, cap j < cap i →
      payoffF P W cap lam sig (j, x) μ ≤ payoffF P W cap lam sig (i, x) μ)) ∧
  (∀ x ∉ saturatedSites cap cMax μ, ∀ i : ιC, 0 < μ (i, x) →
    payoffF P W cap lam sig (i, x) μ =
      sSup {r : ℝ | ∃ j : ιC, ∃ y ∉ saturatedSites cap cMax μ,
        r = payoffF P W cap lam sig (j, y) μ})

lemma isMFGSolution_def [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig cMax : ℝ) (μ : ιC × ιX → ℝ) :
    IsMFGSolution P W cap lam sig cMax μ = (
      IsProbDist μ ∧
      IsFeasibleDensity cap cMax μ ∧
      (∀ x ∈ saturatedSites cap cMax μ, ∀ i : ιC, 0 < μ (i, x) →
        (∀ j : ιC, ∀ y : ιX, tildeMu cap μ y < cMax →
          payoffF P W cap lam sig (j, y) μ ≤ payoffF P W cap lam sig (i, x) μ) ∧
        (∀ j : ιC, cap j < cap i →
          payoffF P W cap lam sig (j, x) μ ≤ payoffF P W cap lam sig (i, x) μ)) ∧
      (∀ x ∉ saturatedSites cap cMax μ, ∀ i : ιC, 0 < μ (i, x) →
        payoffF P W cap lam sig (i, x) μ =
          sSup {r : ℝ | ∃ j : ιC, ∃ y ∉ saturatedSites cap cMax μ,
            r = payoffF P W cap lam sig (j, y) μ})) := by rfl

/-- Equivalent unpacked characterization of `IsMFGSolution` replacing the supremum over
unsaturated actions with explicit pointwise inequalities. -/
theorem isMFGSolution_iff [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ} {μ : ιC × ιX → ℝ} :
    IsMFGSolution P W cap lam sig cMax μ ↔
      IsProbDist μ ∧
      (∀ x : ιX, tildeMu cap μ x ≤ cMax) ∧
      (∀ x : ιX, tildeMu cap μ x = cMax → ∀ i : ιC, 0 < μ (i, x) →
        (∀ j : ιC, ∀ y : ιX, tildeMu cap μ y < cMax →
          payoffF P W cap lam sig (j, y) μ ≤ payoffF P W cap lam sig (i, x) μ) ∧
        (∀ j : ιC, cap j < cap i →
          payoffF P W cap lam sig (j, x) μ ≤ payoffF P W cap lam sig (i, x) μ)) ∧
      (∀ x : ιX, tildeMu cap μ x < cMax → ∀ i : ιC, 0 < μ (i, x) →
        ∀ j : ιC, ∀ y : ιX, tildeMu cap μ y < cMax →
          payoffF P W cap lam sig (j, y) μ ≤ payoffF P W cap lam sig (i, x) μ) := by
  rw [isMFGSolution_def, isFeasibleDensity_iff]
  refine and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x hx ↦ h2 x hx, fun x hx i hi j y hy ↦ ?_⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x hx ↦ h2 x hx, fun x hx i hi ↦ ?_⟩⟩
  · have hx' : x ∉ saturatedSites cap cMax μ := by
      rw [mem_saturatedSites_iff]
      exact ne_of_lt hx
    have hy' : y ∉ saturatedSites cap cMax μ := by
      rw [mem_saturatedSites_iff]
      exact ne_of_lt hy
    have hsup := h3 x hx' i hi
    have hbdd : BddAbove {r : ℝ | ∃ j : ιC, ∃ y ∉ saturatedSites cap cMax μ,
        r = payoffF P W cap lam sig (j, y) μ} := by
      let S : Finset ℝ := Finset.univ.image fun a : ιC × ιX ↦ payoffF P W cap lam sig a μ
      refine ⟨sSup (S : Set ℝ), ?_⟩
      rintro r ⟨j', y', _, rfl⟩
      exact le_csSup S.bddAbove (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rw [hsup]
    exact le_csSup hbdd ⟨j, y, hy', rfl⟩
  · have hlt : tildeMu cap μ x < cMax := lt_of_le_of_ne (h1 x) (by simpa using hx)
    have hne : ({r : ℝ | ∃ j : ιC, ∃ y ∉ saturatedSites cap cMax μ,
        r = payoffF P W cap lam sig (j, y) μ}).Nonempty :=
      ⟨payoffF P W cap lam sig (i, x) μ, i, x, hx, rfl⟩
    have hbdd : BddAbove {r : ℝ | ∃ j : ιC, ∃ y ∉ saturatedSites cap cMax μ,
        r = payoffF P W cap lam sig (j, y) μ} := by
      let S : Finset ℝ := Finset.univ.image fun a : ιC × ιX ↦ payoffF P W cap lam sig a μ
      refine ⟨sSup (S : Set ℝ), ?_⟩
      rintro r ⟨j', y', _, rfl⟩
      exact le_csSup S.bddAbove (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    apply le_antisymm
    · exact le_csSup hbdd ⟨i, x, hx, rfl⟩
    · refine csSup_le hne ?_
      rintro r ⟨j, y, hy, rfl⟩
      have hylt : tildeMu cap μ y < cMax := lt_of_le_of_ne (h1 y) (by simpa using hy)
      exact h3 x hlt i hi j y hylt

end StaticMFGDefs

end Papers.arxiv_2607_03976
