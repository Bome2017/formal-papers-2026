module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Core Definitions for DP-DiPP and Step-Limited PPR (`arXiv:2607.03392`)

Core mathematical definitions and foundational API for the formalization of
*Scalable Differentially Private Data Compression via Diffusion and Stochastic Codes*
(`arXiv:2607.03392`, Gergely Flamich, Öykü Sıla Güner, Yanxiao Liu, and Deniz Gündüz).

## Main definitions

- `Papers.arxiv_2607_03392.IsLocalDP`: pure `ε`-local differential privacy (`ε`-LDP) for
  measure-valued privacy mechanisms (Section 2.1, `main.tex:847-850`), with a 1:1 bridge to
  `Cslib.Privacy.DifferentiallyPrivate` on discrete `PMF` mechanisms.
- `Papers.arxiv_2607_03392.klDivBits`: Kullback–Leibler divergence in bits (`main.tex:822, 835`).
- `Papers.arxiv_2607_03392.halfTvDist`: `[0, 1]`-normalized total variation distance
  `tvDist μ ν / 2` (`main.tex:835, 1061`).
- `Papers.arxiv_2607_03392.StochasticCode`: stochastic code `(Z, enc, dec)` (`main.tex:880-891`).
- `Papers.arxiv_2607_03392.PPRSpace`, `pprMeasure`, `IsPPRProcess`, `pprArrivalTime`,
  `pprScore`, `exactPPRIndex`, `stepLimitedPPRIndex`, `pprLogBound`: exact and step-limited
  Poisson Private Representation (Definitions 1 & 2, `def:ppr`, `def:step_limited_ppr`,
  `main.tex:922-956, 1016-1038`).
- `Papers.arxiv_2607_03392.snr`, `gammaStep`, `sigmaStepSq`, `sigmaStep`, `posteriorStd`,
  `posteriorMean`, `momentMatchedLaplaceScale`: DDPM forward/posterior and moment-matched
  Laplace parameters (Sections 2.4 & 4.1, `main.tex:974-985, 1136-1138`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_03392

/-! ### Pure Local Differential Privacy (Section 2.1, `main.tex:847-850`) -/

/-- A measure-valued privacy mechanism `M : X → Measure 𝓜` satisfies pure `ε`-local differential
privacy (`ε`-LDP) if `M x S ≤ exp ε * M x' S` for all inputs `x, x'` and every measurable set `S`
(Section 2.1, `main.tex:847-850`). -/
@[expose] def IsLocalDP {X 𝓜 : Type*} [MeasurableSpace 𝓜] (M : X → Measure 𝓜) (ε : ℝ) : Prop :=
  ∀ x x' : X, ∀ S : Set 𝓜, MeasurableSet S →
    M x S ≤ ENNReal.ofReal (Real.exp ε) * M x' S

namespace IsLocalDP

variable {X 𝓜 𝓝 : Type*} [MeasurableSpace 𝓜] [MeasurableSpace 𝓝]
  {M : X → Measure 𝓜} {ε : ℝ}

/-- Applying `IsLocalDP` to a measurable event. -/
theorem apply_le (h : IsLocalDP M ε) (x x' : X) {S : Set 𝓜} (hS : MeasurableSet S) :
    M x S ≤ ENNReal.ofReal (Real.exp ε) * M x' S :=
  h x x' S hS

/-- Pure `ε`-LDP is monotone in the privacy parameter `ε`. -/
theorem mono (h : IsLocalDP M ε) {ε' : ℝ} (hε : ε ≤ ε') : IsLocalDP M ε' := by
  intro x x' S hS
  refine (h x x' S hS).trans ?_
  gcongr

/-- Measure-level inequality `M x ≤ exp ε • M x'` for an `ε`-LDP mechanism. -/
theorem measure_le (h : IsLocalDP M ε) (x x' : X) :
    M x ≤ ENNReal.ofReal (Real.exp ε) • M x' := by
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  simpa only [smul_apply, smul_eq_mul] using h x x' S hS

/-- Any two output measures of an `ε`-LDP mechanism are mutually absolutely continuous. -/
theorem absolutelyContinuous (h : IsLocalDP M ε) (x x' : X) : M x ≪ M x' := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
  have hle := h x x' S hS
  rw [h0, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Post-processing property of `ε`-LDP under a measurable map (Section 2.2, `main.tex:867`). -/
theorem map (h : IsLocalDP M ε) {f : 𝓜 → 𝓝} (hf : Measurable f) :
    IsLocalDP (fun x ↦ (M x).map f) ε := by
  intro x x' S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  exact h x x' (f ⁻¹' S) (hf hS)

/-- Lebesgue integral bound for an `ε`-LDP mechanism. -/
theorem lintegral_le (h : IsLocalDP M ε) (x x' : X) (f : 𝓜 → ℝ≥0∞) :
    ∫⁻ m, f m ∂M x ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ m, f m ∂M x' := by
  calc
    ∫⁻ m, f m ∂M x ≤ ∫⁻ m, f m ∂(ENNReal.ofReal (Real.exp ε) • M x') :=
      lintegral_mono' (h.measure_le x x') le_rfl
    _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ m, f m ∂M x' := by
      rw [lintegral_smul_measure, smul_eq_mul]

/-- Randomized post-processing of an `ε`-LDP mechanism by a measurable Markov/s-finite kernel. -/
theorem bind (h : IsLocalDP M ε) (κ : 𝓜 → Measure 𝓝) (hκ : Measurable κ) :
    IsLocalDP (fun x ↦ (M x).bind κ) ε := by
  intro x x' S hS
  rw [Measure.bind_apply hS hκ.aemeasurable, Measure.bind_apply hS hκ.aemeasurable]
  exact h.lintegral_le x x' (fun m ↦ κ m S)

/-- Radon–Nikodym derivative upper bound `r(m | x) ≤ exp ε * r(m | x')` almost everywhere
with respect to any dominating σ-finite measure `Q` (`main.tex:1071`). -/
theorem ae_rnDeriv_le (h : IsLocalDP M ε) {Q : Measure 𝓜} [SigmaFinite Q]
    [∀ x, SigmaFinite (M x)] (hQ : ∀ x, M x ≪ Q) (x x' : X) :
    ∀ᵐ m ∂Q, (M x).rnDeriv Q m ≤ ENNReal.ofReal (Real.exp ε) * (M x').rnDeriv Q m := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv (M x) Q) ?_
  intro S hS _
  rw [Measure.setLIntegral_rnDeriv (hQ x),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.setLIntegral_rnDeriv (hQ x')]
  exact h x x' S hS

/-- Two-sided Radon–Nikodym ratio bound `e^(-ε) * r(m | x') ≤ r(m | x) ≤ e^ε * r(m | x')`
almost everywhere (`main.tex:1071`). -/
theorem ae_rnDeriv_bounds (h : IsLocalDP M ε) {Q : Measure 𝓜} [SigmaFinite Q]
    [∀ x, SigmaFinite (M x)] (hQ : ∀ x, M x ≪ Q) (x x' : X) :
    ∀ᵐ m ∂Q, ENNReal.ofReal (Real.exp (-ε)) * (M x').rnDeriv Q m ≤ (M x).rnDeriv Q m ∧
      (M x).rnDeriv Q m ≤ ENNReal.ofReal (Real.exp ε) * (M x').rnDeriv Q m := by
  filter_upwards [h.ae_rnDeriv_le hQ x x', h.ae_rnDeriv_le hQ x' x] with m h1 h2
  refine ⟨?_, h1⟩
  have hmul : ENNReal.ofReal (Real.exp (-ε)) * (M x').rnDeriv Q m ≤
      ENNReal.ofReal (Real.exp (-ε)) * (ENNReal.ofReal (Real.exp ε) * (M x).rnDeriv Q m) :=
    mul_le_mul_right h2 (ENNReal.ofReal (Real.exp (-ε)))
  have hcancel : ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal (Real.exp ε) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- Two-mechanism independent product composition of `ε`-LDP mechanisms. -/
theorem prod {M₁ : X → Measure 𝓜} {M₂ : X → Measure 𝓝} {ε₁ ε₂ : ℝ}
    [∀ x, SFinite (M₂ x)]
    (h₁ : IsLocalDP M₁ ε₁) (h₂ : IsLocalDP M₂ ε₂) :
    IsLocalDP (fun x ↦ (M₁ x).prod (M₂ x)) (ε₁ + ε₂) := by
  intro x x' S hS
  rw [Measure.prod_apply hS, Measure.prod_apply hS, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc
    ∫⁻ m, M₂ x (Prod.mk m ⁻¹' S) ∂M₁ x
      ≤ ∫⁻ m, ENNReal.ofReal (Real.exp ε₂) * M₂ x' (Prod.mk m ⁻¹' S) ∂M₁ x :=
        lintegral_mono fun m ↦ h₂ x x' (Prod.mk m ⁻¹' S) (hS.preimage measurable_prodMk_left)
    _ = ENNReal.ofReal (Real.exp ε₂) * ∫⁻ m, M₂ x' (Prod.mk m ⁻¹' S) ∂M₁ x :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp ε₂) *
          (ENNReal.ofReal (Real.exp ε₁) * ∫⁻ m, M₂ x' (Prod.mk m ⁻¹' S) ∂M₁ x') := by
        gcongr
        exact h₁.lintegral_le x x' _
    _ = ENNReal.ofReal (Real.exp ε₁) * ENNReal.ofReal (Real.exp ε₂) *
          ∫⁻ m, M₂ x' (Prod.mk m ⁻¹' S) ∂M₁ x' := by ring

/-- Adaptive (two-stage) composition of `ε`-LDP mechanisms using `Measure.compProd`. -/
theorem compProd {M₁ : X → Measure 𝓜} {κ₂ : X → Kernel 𝓜 𝓝} {ε₁ ε₂ : ℝ}
    [∀ x, SFinite (M₁ x)] [∀ x, IsSFiniteKernel (κ₂ x)]
    (h₁ : IsLocalDP M₁ ε₁) (h₂ : ∀ m : 𝓜, IsLocalDP (fun x ↦ κ₂ x m) ε₂) :
    IsLocalDP (fun x ↦ (M₁ x) ⊗ₘ (κ₂ x)) (ε₁ + ε₂) := by
  intro x x' S hS
  rw [Measure.compProd_apply hS, Measure.compProd_apply hS, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc
    ∫⁻ m, κ₂ x m (Prod.mk m ⁻¹' S) ∂M₁ x
      ≤ ∫⁻ m, ENNReal.ofReal (Real.exp ε₂) * κ₂ x' m (Prod.mk m ⁻¹' S) ∂M₁ x :=
        lintegral_mono fun m ↦ h₂ m x x' (Prod.mk m ⁻¹' S) (hS.preimage measurable_prodMk_left)
    _ = ENNReal.ofReal (Real.exp ε₂) * ∫⁻ m, κ₂ x' m (Prod.mk m ⁻¹' S) ∂M₁ x :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp ε₂) *
          (ENNReal.ofReal (Real.exp ε₁) * ∫⁻ m, κ₂ x' m (Prod.mk m ⁻¹' S) ∂M₁ x') := by
        gcongr
        exact h₁.lintegral_le x x' _
    _ = ENNReal.ofReal (Real.exp ε₁) * ENNReal.ofReal (Real.exp ε₂) *
          ∫⁻ m, κ₂ x' m (Prod.mk m ⁻¹' S) ∂M₁ x' := by ring

end IsLocalDP

/-- Finite-product basic composition of `ε`-LDP mechanisms (used for `C`-channel per-pixel
guarantees in Section 4.1, `main.tex:1154-1157`, and multi-step composition in Section 4.2,
`main.tex:1185-1188`). -/
theorem isLocalDP_pi {X : Type*} {n : ℕ} {𝓜 : Fin n → Type*}
    [∀ i, MeasurableSpace (𝓜 i)]
    (M : ∀ i, X → Measure (𝓜 i)) [∀ i x, IsProbabilityMeasure (M i x)]
    (ε : Fin n → ℝ) (hM : ∀ i, IsLocalDP (M i) (ε i)) :
    IsLocalDP (fun x ↦ Measure.pi (fun i ↦ M i x)) (∑ i : Fin n, ε i) := by
  induction n with
  | zero =>
    intro x x' S _
    have hEq : Measure.pi (fun i : Fin 0 ↦ M i x) = Measure.pi (fun i : Fin 0 ↦ M i x') :=
      Measure.pi_eq fun s _ ↦ by simp
    simp [hEq]
  | succ k ih =>
    have htail : IsLocalDP (fun x ↦ Measure.pi (fun i : Fin k ↦ M (Fin.succAbove 0 i) x))
        (∑ i : Fin k, ε (Fin.succAbove 0 i)) :=
      ih (fun i ↦ M (Fin.succAbove 0 i)) (fun i ↦ ε (Fin.succAbove 0 i))
        (fun i ↦ hM (Fin.succAbove 0 i))
    have hprod := IsLocalDP.prod (hM 0) htail
    have hmap := hprod.map (MeasurableEquiv.piFinSuccAbove 𝓜 0).symm.measurable
    have hsum : ε 0 + ∑ i : Fin k, ε (Fin.succAbove 0 i) = ∑ i : Fin (k + 1), ε i :=
      (Fin.sum_univ_succAbove ε 0).symm
    rw [hsum] at hmap
    intro x x' S hS
    have hmp (y : X) :
        ((M 0 y).prod (Measure.pi (fun i : Fin k ↦ M (Fin.succAbove 0 i) y))).map
          (MeasurableEquiv.piFinSuccAbove 𝓜 0).symm = Measure.pi (fun i : Fin (k + 1) ↦ M i y) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun i : Fin (k + 1) ↦ M i y) 0).symm.map_eq
    simpa only [hmp] using hmap x x' S hS

/-- Exact 1:1 equivalence between measure-theoretic `IsLocalDP` on `PMF.toMeasure` (with the
discrete σ-algebra) and `Cslib.Privacy.DifferentiallyPrivate (fun _ _ ↦ True) M ε 0`. -/
theorem isLocalDP_toMeasure_iff_cslib {X R : Type*} [MeasurableSpace R]
    [DiscreteMeasurableSpace R] (M : X → PMF R) (ε : ℝ) :
    IsLocalDP (fun x ↦ (M x).toMeasure) ε ↔
      Cslib.Privacy.DifferentiallyPrivate (fun _ _ ↦ True) M ε 0 := by
  constructor
  · intro h x x' _ S
    have hS : MeasurableSet S := MeasurableSet.of_discrete
    simpa [PMF.toMeasure_apply_eq_toOuterMeasure_apply (p := M x) hS,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply (p := M x') hS] using h x x' S hS
  · intro h x x' S hS
    simpa [PMF.toMeasure_apply_eq_toOuterMeasure_apply (p := M x) hS,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply (p := M x') hS] using h trivial S

/-! ### KL Divergence in Bits and `[0, 1]`-Normalized Total Variation Distance -/

/-- Kullback–Leibler divergence measured in bits (`log = log₂`, Section 1.1, `main.tex:822, 835`).
Wraps Mathlib's `InformationTheory.klDiv` (measured in nats). -/
@[expose] def klDivBits {𝓜 : Type*} [MeasurableSpace 𝓜] (μ ν : Measure 𝓜) : ℝ :=
  (InformationTheory.klDiv μ ν).toReal / Real.log 2

/-- `klDivBits` is always nonnegative. -/
theorem klDivBits_nonneg {𝓜 : Type*} [MeasurableSpace 𝓜] (μ ν : Measure 𝓜) :
    0 ≤ klDivBits μ ν :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- Conversion between `klDivBits` and Mathlib's nat-valued `InformationTheory.klDiv`. -/
theorem klDivBits_mul_log_two {𝓜 : Type*} [MeasurableSpace 𝓜] (μ ν : Measure 𝓜) :
    klDivBits μ ν * Real.log 2 = (InformationTheory.klDiv μ ν).toReal :=
  div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'

/-- KL divergence in bits of a σ-finite measure with itself is zero. -/
@[simp]
theorem klDivBits_self {𝓜 : Type*} [MeasurableSpace 𝓜] (μ : Measure 𝓜) [SigmaFinite μ] :
    klDivBits μ μ = 0 := by
  simp [klDivBits, InformationTheory.klDiv_self]

/-- Bounding `klDivBits μ ν ≤ c` from the nat-valued bound `(klDiv μ ν).toReal ≤ c * log 2`. -/
theorem klDivBits_le_of_toReal_le {𝓜 : Type*} [MeasurableSpace 𝓜] {μ ν : Measure 𝓜} {c : ℝ}
    (h : (InformationTheory.klDiv μ ν).toReal ≤ c * Real.log 2) :
    klDivBits μ ν ≤ c :=
  (div_le_iff₀ (Real.log_pos one_lt_two)).mpr h

/-- `[0, 1]`-normalized total variation distance between finite measures, matching the standard
probability/information-theory convention `D_TV[Q ‖ P] = sup_A |Q(A) - P(A)| = tvDist Q P / 2`
used in Section 1.1 and Theorem 3.1 (`main.tex:835, 1061`). -/
@[expose] def halfTvDist {𝓜 : Type*} [MeasurableSpace 𝓜] (μ ν : Measure 𝓜) : ℝ :=
  MeasureTheory.tvDist μ ν / 2

/-- `halfTvDist` is nonnegative. -/
theorem halfTvDist_nonneg {𝓜 : Type*} [MeasurableSpace 𝓜] (μ ν : Measure 𝓜) :
    0 ≤ halfTvDist μ ν :=
  div_nonneg MeasureTheory.tvDist_nonneg (by norm_num)

/-- `halfTvDist` is symmetric. -/
theorem halfTvDist_comm {𝓜 : Type*} [MeasurableSpace 𝓜] (μ ν : Measure 𝓜) :
    halfTvDist μ ν = halfTvDist ν μ := by
  simp only [halfTvDist, MeasureTheory.tvDist_comm]

/-- For probability measures `μ, ν` and any measurable set `A`, `|μ(A) - ν(A)| ≤ halfTvDist μ ν`. -/
theorem abs_measureReal_sub_le_halfTvDist {𝓜 : Type*} [MeasurableSpace 𝓜]
    {μ ν : Measure 𝓜} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set 𝓜} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ halfTvDist μ ν := by
  have hcomp : μ.real Aᶜ - ν.real Aᶜ = -(μ.real A - ν.real A) := by
    rw [measureReal_compl hA, measureReal_compl hA, probReal_univ, probReal_univ]
    ring
  by_cases h0 : A = ∅
  · subst h0
    simpa using halfTvDist_nonneg μ ν
  by_cases h1 : A = Set.univ
  · subst h1
    simp only [probReal_univ, sub_self, abs_zero]
    exact halfTvDist_nonneg μ ν
  have hAne : (⟨A, hA⟩ : Subtype (MeasurableSet (α := 𝓜))) ≠ ⊥ := by
    intro heq
    exact h0 (congrArg Subtype.val heq)
  have hAcne : (⟨Aᶜ, hA.compl⟩ : Subtype (MeasurableSet (α := 𝓜))) ≠ ⊥ := by
    intro heq
    have hAc : Aᶜ = ∅ := congrArg Subtype.val heq
    exact h1 (compl_empty_iff.mp hAc)
  have hdisj : Disjoint (⟨A, hA⟩ : Subtype (MeasurableSet (α := 𝓜))) ⟨Aᶜ, hA.compl⟩ :=
    disjoint_compl_right
  have hne : (⟨A, hA⟩ : Subtype (MeasurableSet (α := 𝓜))) ≠ ⟨Aᶜ, hA.compl⟩ := by
    intro heq
    have : A = Aᶜ := congrArg Subtype.val heq
    exact h0 (by ext x; constructor <;> intro hx <;> [exact (this ▸ hx) hx; exact hx.elim])
  let P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := 𝓜))) :=
    { parts := {⟨A, hA⟩, ⟨Aᶜ, hA.compl⟩}
      supIndep := by
        rw [Finset.supIndep_pair hne]
        exact hdisj
      sup_parts := by
        ext x
        simp only [Finset.sup_insert, Finset.sup_singleton]
        exact ⟨fun _ ↦ trivial,
          fun _ ↦ by by_cases hx : x ∈ A <;> [exact Or.inl hx; exact Or.inr hx]⟩
      bot_notMem := by
        simp [hAne.symm, hAcne.symm] }
  have hbdd : BddAbove (Set.range fun Q : Finpartition
      (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := 𝓜))) ↦
      ∑ p ∈ Q.parts, |μ.real p - ν.real p|) := by
    refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
    rintro _ ⟨Q, rfl⟩
    have hdisjQ : Set.PairwiseDisjoint (Q.parts : Set _)
        (fun p : Subtype (MeasurableSet (α := 𝓜)) ↦ (p : Set 𝓜)) := by
      intro a ha b hb hab
      exact Set.disjoint_iff_inter_eq_empty.mpr
        (congrArg Subtype.val (Q.supIndep.pairwiseDisjoint ha hb hab).eq_bot)
    calc
      ∑ p ∈ Q.parts, |μ.real p - ν.real p|
        ≤ ∑ p ∈ Q.parts, (μ.real p + ν.real p) :=
          Finset.sum_le_sum fun p _ ↦
            (abs_sub _ _).trans (by rw [abs_of_nonneg measureReal_nonneg,
              abs_of_nonneg measureReal_nonneg])
      _ = (∑ p ∈ Q.parts, μ.real p) + ∑ p ∈ Q.parts, ν.real p := Finset.sum_add_distrib
      _ ≤ μ.real Set.univ + ν.real Set.univ := by
        gcongr
        · rw [← measureReal_biUnion_finset hdisjQ (fun p _ ↦ p.2)]
          exact measureReal_mono (Set.subset_univ _)
        · rw [← measureReal_biUnion_finset hdisjQ (fun p _ ↦ p.2)]
          exact measureReal_mono (Set.subset_univ _)
  have hle : ∑ p ∈ P.parts, |μ.real p - ν.real p| ≤ MeasureTheory.tvDist μ ν := by
    rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
    exact le_ciSup hbdd P
  have hsum : ∑ p ∈ P.parts, |μ.real p - ν.real p| = 2 * |μ.real A - ν.real A| := by
    simp only [P, Finset.sum_pair hne, hcomp, abs_neg]
    ring
  rw [halfTvDist]
  linarith

/-- Coupling upper bound for `[0, 1]`-normalized total variation distance: if two measurable
random variables `f, g : Ω → 𝓜` agree on a measurable event `E`, then
`halfTvDist (P.map f) (P.map g) ≤ P.real Eᶜ` (used in `thm:approximate_ppr_properties` Part 3,
`main.tex:1097-1099`). -/
theorem halfTvDist_map_le_of_eq_on {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → 𝓜} (hf : Measurable f)
    (hg : Measurable g) {E : Set Ω} (hE : MeasurableSet E)
    (hfg : ∀ ω ∈ E, f ω = g ω) :
    halfTvDist (P.map f) (P.map g) ≤ P.real Eᶜ := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  rw [halfTvDist, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    MeasureTheory.tvDist_eq_iSup_finPartition_abs]
  refine ciSup_le fun Q ↦ ?_
  have hpart (p : Subtype (MeasurableSet (α := 𝓜))) :
      |(P.map f).real p - (P.map g).real p| ≤
        P.real (f ⁻¹' (p : Set 𝓜) ∩ Eᶜ) + P.real (g ⁻¹' (p : Set 𝓜) ∩ Eᶜ) := by
    have hfeq : f ⁻¹' (p : Set 𝓜) ∩ E = g ⁻¹' (p : Set 𝓜) ∩ E := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hfg ω h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(hfg ω h2).symm ▸ h1, h2⟩⟩
    have hfsplit : (P.map f).real p =
        P.real (f ⁻¹' (p : Set 𝓜) ∩ E) + P.real (f ⁻¹' (p : Set 𝓜) ∩ Eᶜ) := by
      rw [map_measureReal_apply hf p.2,
        ← measureReal_union (disjoint_compl_right.mono Set.inter_subset_right
          Set.inter_subset_right) ((hf p.2).inter hE.compl),
        ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hgsplit : (P.map g).real p =
        P.real (g ⁻¹' (p : Set 𝓜) ∩ E) + P.real (g ⁻¹' (p : Set 𝓜) ∩ Eᶜ) := by
      rw [map_measureReal_apply hg p.2,
        ← measureReal_union (disjoint_compl_right.mono Set.inter_subset_right
          Set.inter_subset_right) ((hg p.2).inter hE.compl),
        ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    rw [hfsplit, hgsplit, hfeq, add_sub_add_left_eq_sub]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
  have hsum_f : ∑ p ∈ Q.parts, P.real (f ⁻¹' (p : Set 𝓜) ∩ Eᶜ) ≤ P.real Eᶜ := by
    have hdisj : Set.PairwiseDisjoint (Q.parts : Set _)
        (fun p : Subtype (MeasurableSet (α := 𝓜)) ↦ f ⁻¹' (p : Set 𝓜) ∩ Eᶜ) := by
      intro a ha b hb hab
      have hdb : Disjoint (a : Set 𝓜) (b : Set 𝓜) :=
        Set.disjoint_iff_inter_eq_empty.mpr
          (congrArg Subtype.val (Q.supIndep.pairwiseDisjoint ha hb hab).eq_bot)
      exact (hdb.preimage f).mono Set.inter_subset_left Set.inter_subset_left
    rw [← measureReal_biUnion_finset hdisj (fun p _ ↦ (hf p.2).inter hE.compl)]
    exact measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
  have hsum_g : ∑ p ∈ Q.parts, P.real (g ⁻¹' (p : Set 𝓜) ∩ Eᶜ) ≤ P.real Eᶜ := by
    have hdisj : Set.PairwiseDisjoint (Q.parts : Set _)
        (fun p : Subtype (MeasurableSet (α := 𝓜)) ↦ g ⁻¹' (p : Set 𝓜) ∩ Eᶜ) := by
      intro a ha b hb hab
      have hdb : Disjoint (a : Set 𝓜) (b : Set 𝓜) :=
        Set.disjoint_iff_inter_eq_empty.mpr
          (congrArg Subtype.val (Q.supIndep.pairwiseDisjoint ha hb hab).eq_bot)
      exact (hdb.preimage g).mono Set.inter_subset_left Set.inter_subset_left
    rw [← measureReal_biUnion_finset hdisj (fun p _ ↦ (hg p.2).inter hE.compl)]
    exact measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
  calc
    ∑ p ∈ Q.parts, |(P.map f).real p - (P.map g).real p|
      ≤ ∑ p ∈ Q.parts, (P.real (f ⁻¹' (p : Set 𝓜) ∩ Eᶜ) + P.real (g ⁻¹' (p : Set 𝓜) ∩ Eᶜ)) :=
        Finset.sum_le_sum fun p _ ↦ hpart p
    _ = (∑ p ∈ Q.parts, P.real (f ⁻¹' (p : Set 𝓜) ∩ Eᶜ)) +
          ∑ p ∈ Q.parts, P.real (g ⁻¹' (p : Set 𝓜) ∩ Eᶜ) := Finset.sum_add_distrib
    _ ≤ P.real Eᶜ + P.real Eᶜ := add_le_add hsum_f hsum_g
    _ = P.real Eᶜ * 2 := by ring

/-! ### Stochastic Codes (Section 2.2, `main.tex:880-891`) -/

/-- A stochastic code `(Z, enc, dec)` with common randomness space `𝓩` (and private encoder
randomness space `𝓥`) encoding inputs `x : X` as finite binary strings `List Bool` and decoding
them into `𝓜` (Section 2.2, `main.tex:880-891`). -/
@[ext]
structure StochasticCode (X 𝓩 𝓥 𝓜 : Type*) where
  /-- Encoder mapping input `x`, common randomness `z`, and private randomness `v` to a binary
  string. -/
  enc : X → 𝓩 → 𝓥 → List Bool
  /-- Decoder mapping a binary string and common randomness `z` to an element of `𝓜`. -/
  dec : List Bool → 𝓩 → 𝓜

/-- Exactness condition for a stochastic code with respect to conditional distribution `P_M`
(`eq:stochastic_code_correctness`, `main.tex:890`): for every `x`, `dec (enc x Z V) Z ~ P_M x`. -/
@[expose] def StochasticCode.IsExact {X 𝓩 𝓥 𝓜 : Type*} [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    [MeasurableSpace 𝓜] (C : StochasticCode X 𝓩 𝓥 𝓜) (P_ZV : Measure (𝓩 × 𝓥))
    (P_M : X → Measure 𝓜) : Prop :=
  ∀ x : X, P_ZV.map (fun zv ↦ C.dec (C.enc x zv.1 zv.2) zv.1) = P_M x

/-! ### Poisson Private Representation (Definitions 1 & 2, `def:ppr`, `def:step_limited_ppr`) -/

/-- Canonical probability space for the Poisson Private Representation: candidate samples
`M : ℕ → 𝓜`, exponential interarrival times `E : ℕ → ℝ`, and private exponential variables
`V : ℕ → ℝ` (Definition 1, `main.tex:931-935`). -/
abbrev PPRSpace (𝓜 : Type*) : Type _ := (ℕ → 𝓜) × (ℕ → ℝ) × (ℕ → ℝ)

/-- Canonical product probability measure on `PPRSpace 𝓜` where `M_k ~ Q`, `E_k ~ Exp(1)`, and
`V_k ~ Exp(1)` are all mutually independent. -/
@[expose] def pprMeasure {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜) :
    Measure (PPRSpace 𝓜) :=
  (Measure.infinitePi fun _ : ℕ ↦ Q).prod
    ((Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1).prod
      (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1))

/-- The canonical PPR measure is a probability measure. -/
instance isProbabilityMeasure_pprMeasure {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (pprMeasure Q) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  unfold pprMeasure
  infer_instance

/-- Tonelli decomposition of integration against `pprMeasure Q` into candidate samples `M`
and exponential sequences `(E, V)`. -/
theorem lintegral_pprMeasure {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    {f : PPRSpace 𝓜 → ℝ≥0∞} (hf : AEMeasurable f (pprMeasure Q)) :
    ∫⁻ ω, f ω ∂pprMeasure Q =
      ∫⁻ M, ∫⁻ ev, f (M, ev)
        ∂((Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1).prod
            (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1))
        ∂(Measure.infinitePi fun _ : ℕ ↦ Q) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  unfold pprMeasure at hf ⊢
  exact lintegral_prod f hf

/-- Reassociation of `pprMeasure Q` grouping common randomness `(M, E)` against private
randomness `V`. -/
theorem measurePreserving_prodAssoc_pprMeasure {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜) :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := ℕ → 𝓜) (β := ℕ → ℝ) (γ := ℕ → ℝ)).symm
      (pprMeasure Q)
      (((Measure.infinitePi fun _ : ℕ ↦ Q).prod
          (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  unfold pprMeasure
  exact (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm

/-- Predicate stating that random sequences `(M, E, V)` on `(Ω, P)` form a valid PPR process
with proposal distribution `Q`: `M_k ~ Q`, `E_k ~ Exp(1)`, `V_k ~ Exp(1)`, all mutually
independent (Definition 1, `main.tex:931-935`). -/
@[expose] def IsPPRProcess {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    (P : Measure Ω) (Q : Measure 𝓜)
    (M : ℕ → Ω → 𝓜) (E V : ℕ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    HasLaw (fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)) (pprMeasure Q) P

/-- The canonical coordinate projections on `(PPRSpace 𝓜, pprMeasure Q)` form a valid PPR
process. -/
theorem isPPRProcess_canonical {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] :
    IsPPRProcess (pprMeasure Q) Q
      (fun k ω ↦ ω.1 k) (fun k ω ↦ ω.2.1 k) (fun k ω ↦ ω.2.2 k) :=
  ⟨inferInstance, ⟨measurable_id.aemeasurable, Measure.map_id⟩⟩

/-- Arrival times `T_k = ∑_{j=0}^{k} E_j` of the unit-rate Poisson process (`T_0 = 0`,
`T_{k+1} - T_k = E_k ~ Exp(1)` in 1-based indexing, `main.tex:932`). Here 0-based index `k : ℕ`
represents the `(k + 1)`-th arrival time `T_{k+1}`. -/
@[expose] def pprArrivalTime (E : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), E j

/-- Measurability of `pprArrivalTime`. -/
@[fun_prop]
theorem measurable_pprArrivalTime (k : ℕ) : Measurable (fun E : ℕ → ℝ ↦ pprArrivalTime E k) := by
  unfold pprArrivalTime
  fun_prop

/-- Base case: `pprArrivalTime E 0 = E 0`. -/
@[simp]
theorem pprArrivalTime_zero (E : ℕ → ℝ) : pprArrivalTime E 0 = E 0 := by
  simp [pprArrivalTime]

/-- Step relation: `pprArrivalTime E (k + 1) = pprArrivalTime E k + E (k + 1)`. -/
theorem pprArrivalTime_succ (E : ℕ → ℝ) (k : ℕ) :
    pprArrivalTime E (k + 1) = pprArrivalTime E k + E (k + 1) := by
  simp [pprArrivalTime, Finset.sum_range_succ]

/-- Positivity of `pprArrivalTime E k` when all interarrival times up to `k` are positive. -/
theorem pprArrivalTime_pos {E : ℕ → ℝ} {k : ℕ} (hE : ∀ i ≤ k, 0 < E i) :
    0 < pprArrivalTime E k := by
  unfold pprArrivalTime
  exact Finset.sum_pos (fun i hi ↦ hE i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

/-- Additive suffix decomposition of `pprArrivalTime`. -/
theorem pprArrivalTime_add_succ (E : ℕ → ℝ) (k i : ℕ) :
    pprArrivalTime E (k + 1 + i) =
      pprArrivalTime E k + pprArrivalTime (fun l ↦ E (k + 1 + l)) i := by
  simp only [pprArrivalTime]
  rw [show k + 1 + i + 1 = (k + 1) + (i + 1) by omega, Finset.sum_range_add]

/-- Sum over `Fin (k + 1)` equals `pprArrivalTime E k`. -/
theorem sum_univ_eq_pprArrivalTime (E : ℕ → ℝ) (k : ℕ) :
    ∑ i : Fin (k + 1), E i.val = pprArrivalTime E k := by
  rw [pprArrivalTime, Fin.sum_univ_eq_sum_range (fun i ↦ E i) (k + 1)]

/-- Filtered sum over `i ≤ j.castSucc` in `Fin (k + 1)` equals `pprArrivalTime E j.val`. -/
theorem sum_le_castSucc_eq_pprArrivalTime (E : ℕ → ℝ) {k : ℕ} (j : Fin k) :
    ∑ i : Fin (k + 1) with i ≤ j.castSucc, E i.val = pprArrivalTime E j.val := by
  rw [pprArrivalTime]
  refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castSucc] at hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  · intro a _ b _ hab; exact Fin.ext hab
  · intro m hm
    have hlt : m < k + 1 := lt_trans (Finset.mem_range.mp hm) (Nat.succ_lt_succ j.isLt)
    refine ⟨⟨m, hlt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castSucc]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  · intro _ _; rfl

/-- PPR selection score `V_k * (T_k / r(M_k)) ^ α` in `ℝ≥0∞` (Definitions 1 & 2,
`eq:ppr_index`, `eq:approx_ppr_index`, `main.tex:938, 1027`). When `r(m) = 0` and `t, v > 0`,
the score is `∞`, automatically excluding zero-density candidates. -/
@[expose] def pprScore {𝓜 : Type*} (α : ℝ) (r : 𝓜 → ℝ≥0∞) (m : 𝓜) (t v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal v * (ENNReal.ofReal t / r m) ^ α

/-- Measurability of `pprScore` as a function of `(m, t, v)`. -/
@[fun_prop]
theorem measurable_pprScore {𝓜 : Type*} [MeasurableSpace 𝓜] {α : ℝ} {r : 𝓜 → ℝ≥0∞}
    (hr : Measurable r) :
    Measurable (fun p : 𝓜 × ℝ × ℝ ↦ pprScore α r p.1 p.2.1 p.2.2) := by
  unfold pprScore
  fun_prop

/-- A zero-density candidate receives score `∞` when `α > 0`, `t > 0`, and `v > 0`. -/
theorem pprScore_eq_top_of_zero {𝓜 : Type*} {α : ℝ} (hα : 0 < α) {r : 𝓜 → ℝ≥0∞} {m : 𝓜}
    {t v : ℝ} (hrm : r m = 0) (ht : 0 < t) (hv : 0 < v) :
    pprScore α r m t v = ∞ := by
  simp only [pprScore, hrm, ENNReal.div_zero (ENNReal.ofReal_pos.mpr ht).ne',
    ENNReal.top_rpow_of_pos hα, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hv).ne']

/-- A positive finite-density candidate with `t > 0` and `v > 0` receives a nonzero score. -/
theorem pprScore_ne_zero {𝓜 : Type*} {α : ℝ} {r : 𝓜 → ℝ≥0∞} {m : 𝓜} {t v : ℝ}
    (hrm0 : r m ≠ 0) (hrmtop : r m ≠ ∞) (ht : 0 < t) (hv : 0 < v) :
    pprScore α r m t v ≠ 0 := by
  simp only [pprScore]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr hv).ne'
    (ENNReal.rpow_pos (ENNReal.div_pos (ENNReal.ofReal_pos.mpr ht).ne' hrmtop)
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top hrm0)).ne'

/-- A positive-density candidate receives a finite score when `α ≥ 0`. -/
theorem pprScore_ne_top {𝓜 : Type*} {α : ℝ} (hα : 0 ≤ α) {r : 𝓜 → ℝ≥0∞} {m : 𝓜} {t v : ℝ}
    (hrm0 : r m ≠ 0) :
    pprScore α r m t v ≠ ∞ := by
  simp only [pprScore]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hα (ENNReal.div_ne_top ENNReal.ofReal_ne_top hrm0))

/-- Quotient form `pprScore α r m t v = v / (r m / t)^α` for `α > 0`, `t > 0`, `v > 0`. -/
theorem pprScore_eq_div_weight {𝓜 : Type*} {α : ℝ} (hα : 0 < α) {r : 𝓜 → ℝ≥0∞}
    {m : 𝓜} {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    pprScore α r m t v = ENNReal.ofReal v / (r m / ENNReal.ofReal t) ^ α := by
  unfold pprScore
  rcases eq_or_ne (r m) 0 with hrm0 | hrm0
  · have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
    have hv0 : ENNReal.ofReal v ≠ 0 := (ENNReal.ofReal_pos.mpr hv).ne'
    rw [hrm0, ENNReal.div_zero ht0, ENNReal.top_rpow_of_pos hα, ENNReal.zero_div,
      ENNReal.zero_rpow_of_pos hα, ENNReal.mul_top hv0, ENNReal.div_zero hv0]
  · have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
    have httop : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
    rw [ENNReal.div_eq_inv_mul (a := ENNReal.ofReal v), mul_comm]
    congr 1
    rw [← ENNReal.inv_rpow, ENNReal.inv_div (Or.inl httop) (Or.inl ht0)]

/-- Exact PPR selected index `K(x, Z, V)` (0-based, so the 1-based index in `main.tex:938` is
`exactPPRIndex + 1`): the least `k : ℕ` minimizing `pprScore α r (M k ω) (T k ω) (V k ω)` over
all `k : ℕ`, defaulting to `0` if no global minimum exists (which has probability `0`). -/
def exactPPRIndex {Ω 𝓜 : Type*} (α : ℝ) (r : 𝓜 → ℝ≥0∞)
    (M : ℕ → Ω → 𝓜) (E V : ℕ → Ω → ℝ) (ω : Ω) : ℕ := by
  classical
  let s : ℕ → ℝ≥0∞ := fun k ↦ pprScore α r (M k ω) (pprArrivalTime (fun j ↦ E j ω) k) (V k ω)
  exact if h : ∃ k : ℕ, ∀ j : ℕ, s k ≤ s j then Nat.find h else 0

/-- Step-limited PPR selected index `K_n^α(x, Z, V)` (0-based, so the 1-based index in
`eq:approx_ppr_index`, `main.tex:1027` is `stepLimitedPPRIndex + 1 ∈ {1, ..., n}`): the least
`k < n` minimizing `pprScore α r (M k ω) (T k ω) (V k ω)` over `k < n`, defaulting to `0` when
`n = 0`. -/
def stepLimitedPPRIndex {Ω 𝓜 : Type*} (n : ℕ) (α : ℝ) (r : 𝓜 → ℝ≥0∞)
    (M : ℕ → Ω → 𝓜) (E V : ℕ → Ω → ℝ) (ω : Ω) : ℕ := by
  classical
  let s : ℕ → ℝ≥0∞ := fun k ↦ pprScore α r (M k ω) (pprArrivalTime (fun j ↦ E j ω) k) (V k ω)
  exact if h : ∃ k : ℕ, k < n ∧ ∀ j < n, s k ≤ s j then Nat.find h else 0

/-- Functoriality of `exactPPRIndex` under composition with a map `φ : Ω' → Ω`. -/
theorem exactPPRIndex_comp {Ω Ω' 𝓜 : Type*} (α : ℝ) (r : 𝓜 → ℝ≥0∞)
    (M : ℕ → Ω → 𝓜) (E V : ℕ → Ω → ℝ) (φ : Ω' → Ω) (ω' : Ω') :
    exactPPRIndex α r (fun k x ↦ M k (φ x)) (fun k x ↦ E k (φ x)) (fun k x ↦ V k (φ x)) ω' =
      exactPPRIndex α r M E V (φ ω') := by
  unfold exactPPRIndex; rfl

/-- Functoriality of `stepLimitedPPRIndex` under composition with a map `φ : Ω' → Ω`. -/
theorem stepLimitedPPRIndex_comp {Ω Ω' 𝓜 : Type*} (n : ℕ) (α : ℝ) (r : 𝓜 → ℝ≥0∞)
    (M : ℕ → Ω → 𝓜) (E V : ℕ → Ω → ℝ) (φ : Ω' → Ω) (ω' : Ω') :
    stepLimitedPPRIndex n α r (fun k x ↦ M k (φ x)) (fun k x ↦ E k (φ x))
        (fun k x ↦ V k (φ x)) ω' =
      stepLimitedPPRIndex n α r M E V (φ ω') := by
  unfold stepLimitedPPRIndex; rfl

/-- For `n ≥ 1`, `stepLimitedPPRIndex` always lies strictly below `n`. -/
theorem stepLimitedPPRIndex_lt {Ω 𝓜 : Type*} {n : ℕ} (hn : 0 < n) (α : ℝ) (r : 𝓜 → ℝ≥0∞)
    (M : ℕ → Ω → 𝓜) (E V : ℕ → Ω → ℝ) (ω : Ω) :
    stepLimitedPPRIndex n α r M E V ω < n := by
  classical
  unfold stepLimitedPPRIndex
  dsimp only
  have hex : ∃ k : ℕ, k < n ∧ ∀ j < n,
      pprScore α r (M k ω) (pprArrivalTime (fun j ↦ E j ω) k) (V k ω) ≤
        pprScore α r (M j ω) (pprArrivalTime (fun j ↦ E j ω) j) (V j ω) := by
    obtain ⟨k, hk_mem, hk_min⟩ := (Finset.range n).exists_min_image
      (fun k ↦ pprScore α r (M k ω) (pprArrivalTime (fun j ↦ E j ω) k) (V k ω))
      (Finset.nonempty_range_iff.mpr hn.ne')
    exact ⟨k, Finset.mem_range.mp hk_mem, fun j hj ↦ hk_min j (Finset.mem_range.mpr hj)⟩
  rw [dite_eq_left hex]
  exact (Nat.find_spec hex).1

/-- If `k` is a strict global minimizer of the PPR score, then `exactPPRIndex` equals `k`. -/
theorem exactPPRIndex_eq_of_strict_min {Ω 𝓜 : Type*} {α : ℝ} {r : 𝓜 → ℝ≥0∞}
    {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} {ω : Ω} {k : ℕ}
    (hk : ∀ j : ℕ, j ≠ k →
      pprScore α r (M k ω) (pprArrivalTime (fun i ↦ E i ω) k) (V k ω) <
        pprScore α r (M j ω) (pprArrivalTime (fun i ↦ E i ω) j) (V j ω)) :
    exactPPRIndex α r M E V ω = k := by
  classical
  unfold exactPPRIndex
  dsimp only
  have hex : ∃ m : ℕ, ∀ j : ℕ,
      pprScore α r (M m ω) (pprArrivalTime (fun i ↦ E i ω) m) (V m ω) ≤
        pprScore α r (M j ω) (pprArrivalTime (fun i ↦ E i ω) j) (V j ω) := by
    refine ⟨k, fun j ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; exact le_rfl
    · exact (hk j hjk).le
  rw [dite_eq_left hex]
  have hspec := Nat.find_spec hex
  by_contra hne
  exact (hk _ hne).not_ge (hspec k)

/-- If `k < n` is a strict minimizer among indices `< n`, then `stepLimitedPPRIndex n` equals
`k`. -/
theorem stepLimitedPPRIndex_eq_of_strict_min {Ω 𝓜 : Type*} {n : ℕ} {α : ℝ} {r : 𝓜 → ℝ≥0∞}
    {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} {ω : Ω} {k : ℕ} (hkn : k < n)
    (hk : ∀ j < n, j ≠ k →
      pprScore α r (M k ω) (pprArrivalTime (fun i ↦ E i ω) k) (V k ω) <
        pprScore α r (M j ω) (pprArrivalTime (fun i ↦ E i ω) j) (V j ω)) :
    stepLimitedPPRIndex n α r M E V ω = k := by
  classical
  unfold stepLimitedPPRIndex
  dsimp only
  have hex : ∃ m : ℕ, m < n ∧ ∀ j < n,
      pprScore α r (M m ω) (pprArrivalTime (fun i ↦ E i ω) m) (V m ω) ≤
        pprScore α r (M j ω) (pprArrivalTime (fun i ↦ E i ω) j) (V j ω) := by
    refine ⟨k, hkn, fun j hj ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; exact le_rfl
    · exact (hk j hj hjk).le
  rw [dite_eq_left hex]
  have hspec := Nat.find_spec hex
  by_contra hne
  exact (hk _ hspec.1 hne).not_ge (hspec.2 k hkn)

/-- If `n > 0` and index `0` achieves the minimum PPR score among indices `< n`, then
`stepLimitedPPRIndex n` equals `0`. -/
theorem stepLimitedPPRIndex_eq_zero_of_min {Ω 𝓜 : Type*} {n : ℕ} (hn : 0 < n)
    {α : ℝ} {r : 𝓜 → ℝ≥0∞} {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} {ω : Ω}
    (h0 : ∀ j < n,
      pprScore α r (M 0 ω) (pprArrivalTime (fun i ↦ E i ω) 0) (V 0 ω) ≤
        pprScore α r (M j ω) (pprArrivalTime (fun i ↦ E i ω) j) (V j ω)) :
    stepLimitedPPRIndex n α r M E V ω = 0 := by
  classical
  unfold stepLimitedPPRIndex
  dsimp only
  have hex : ∃ m : ℕ, m < n ∧ ∀ j < n,
      pprScore α r (M m ω) (pprArrivalTime (fun i ↦ E i ω) m) (V m ω) ≤
        pprScore α r (M j ω) (pprArrivalTime (fun i ↦ E i ω) j) (V j ω) :=
    ⟨0, hn, h0⟩
  rw [dite_eq_left hex, Nat.find_eq_zero]
  exact ⟨hn, h0⟩

/-- Pointwise monotonicity `stepLimitedPPRIndex n ≤ exactPPRIndex` whenever a strict global
minimizer exists (`main.tex:1085`). -/
theorem stepLimitedPPRIndex_le_exactPPRIndex_of_strict_min {Ω 𝓜 : Type*} {n : ℕ} (hn : 0 < n)
    {α : ℝ} {r : 𝓜 → ℝ≥0∞} {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} {ω : Ω} {k : ℕ}
    (hk : ∀ j : ℕ, j ≠ k →
      pprScore α r (M k ω) (pprArrivalTime (fun i ↦ E i ω) k) (V k ω) <
        pprScore α r (M j ω) (pprArrivalTime (fun i ↦ E i ω) j) (V j ω)) :
    stepLimitedPPRIndex n α r M E V ω ≤ exactPPRIndex α r M E V ω := by
  rw [exactPPRIndex_eq_of_strict_min hk]
  by_cases hkn : k < n
  · rw [stepLimitedPPRIndex_eq_of_strict_min hkn (fun j _ hne ↦ hk j hne)]
  · exact (stepLimitedPPRIndex_lt hn α r M E V ω).le.trans (not_lt.mp hkn)

/-- Measurability of `exactPPRIndex`. -/
@[fun_prop]
theorem measurable_exactPPRIndex {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {α : ℝ} {r : 𝓜 → ℝ≥0∞} (hr : Measurable r) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ}
    (hM : ∀ k, Measurable (M k)) (hE : ∀ k, Measurable (E k)) (hV : ∀ k, Measurable (V k)) :
    Measurable (exactPPRIndex α r M E V) := by
  classical
  let s : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    pprScore α r (M k ω) (pprArrivalTime (fun i ↦ E i ω) k) (V k ω)
  have hs (k : ℕ) : Measurable (s k) := by
    have hEpi : Measurable (fun ω i ↦ E i ω) := Measurable.of_eval hE
    have hT : Measurable (fun ω ↦ pprArrivalTime (fun i ↦ E i ω) k) :=
      (measurable_pprArrivalTime k).comp hEpi
    exact (measurable_pprScore hr).comp ((hM k).prodMk (hT.prodMk (hV k)))
  have hMin (k : ℕ) : MeasurableSet {ω | ∀ j : ℕ, s k ω ≤ s j ω} := by
    have : {ω | ∀ j : ℕ, s k ω ≤ s j ω} = ⋂ j : ℕ, {ω | s k ω ≤ s j ω} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (hs k) (hs j)
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : exactPPRIndex α r M E V ⁻¹' {k} =
      ({ω | ∀ j : ℕ, s k ω ≤ s j ω} ∩ ⋂ i < k, {ω | ∀ j : ℕ, s i ω ≤ s j ω}ᶜ) ∪
      (if k = 0 then (⋃ m : ℕ, {ω | ∀ j : ℕ, s m ω ≤ s j ω})ᶜ else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, exactPPRIndex]
    change (if h : ∃ m : ℕ, ∀ j : ℕ, s m ω ≤ s j ω then Nat.find h else 0) = k ↔ _
    by_cases hex : ∃ m : ℕ, ∀ j : ℕ, s m ω ≤ s j ω
    · rw [dite_eq_left hex, Nat.find_eq_iff]
      have hnot : ω ∉ (if k = 0 then (⋃ m : ℕ, {ω | ∀ j : ℕ, s m ω ≤ s j ω})ᶜ else ∅) := by
        split_ifs
        · simp [hex]
        · simp
      exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun hc ↦ (hnot hc).elim⟩
    · rw [dite_eq_right hex]
      have hleft : ¬ ((∀ j, s k ω ≤ s j ω) ∧ ∀ i < k, ¬ ∀ j, s i ω ≤ s j ω) :=
        fun h ↦ hex ⟨k, h.1⟩
      simp only [hleft, false_or]
      split_ifs with hk0
      · subst hk0
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
        exact hex
      · simp [Ne.symm hk0]
  rw [hpre]
  refine ((hMin k).inter
    (MeasurableSet.biInter (Set.to_countable _) fun i _ ↦ (hMin i).compl)).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion hMin).compl
  · exact MeasurableSet.empty

/-- Measurability of `stepLimitedPPRIndex`. -/
@[fun_prop]
theorem measurable_stepLimitedPPRIndex {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    (n : ℕ) {α : ℝ} {r : 𝓜 → ℝ≥0∞} (hr : Measurable r) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ}
    (hM : ∀ k, Measurable (M k)) (hE : ∀ k, Measurable (E k)) (hV : ∀ k, Measurable (V k)) :
    Measurable (stepLimitedPPRIndex n α r M E V) := by
  classical
  let s : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    pprScore α r (M k ω) (pprArrivalTime (fun i ↦ E i ω) k) (V k ω)
  have hs (k : ℕ) : Measurable (s k) := by
    have hEpi : Measurable (fun ω i ↦ E i ω) := Measurable.of_eval hE
    have hT : Measurable (fun ω ↦ pprArrivalTime (fun i ↦ E i ω) k) :=
      (measurable_pprArrivalTime k).comp hEpi
    exact (measurable_pprScore hr).comp ((hM k).prodMk (hT.prodMk (hV k)))
  have hMin (k : ℕ) : MeasurableSet {ω | k < n ∧ ∀ j < n, s k ω ≤ s j ω} := by
    have : {ω | k < n ∧ ∀ j < n, s k ω ≤ s j ω} =
        {ω | k < n} ∩ ⋂ j < n, {ω | s k ω ≤ s j ω} := by ext; simp
    rw [this]
    exact (MeasurableSet.const _).inter
      (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ measurableSet_le (hs k) (hs j))
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : stepLimitedPPRIndex n α r M E V ⁻¹' {k} =
      ({ω | k < n ∧ ∀ j < n, s k ω ≤ s j ω} ∩
        ⋂ i < k, {ω | i < n ∧ ∀ j < n, s i ω ≤ s j ω}ᶜ) ∪
      (if k = 0 then (⋃ m : ℕ, {ω | m < n ∧ ∀ j < n, s m ω ≤ s j ω})ᶜ else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, stepLimitedPPRIndex]
    change (if h : ∃ m : ℕ, m < n ∧ ∀ j < n, s m ω ≤ s j ω then Nat.find h else 0) = k ↔ _
    by_cases hex : ∃ m : ℕ, m < n ∧ ∀ j < n, s m ω ≤ s j ω
    · rw [dite_eq_left hex, Nat.find_eq_iff]
      have hnot :
          ω ∉ (if k = 0 then (⋃ m : ℕ, {ω | m < n ∧ ∀ j < n, s m ω ≤ s j ω})ᶜ else ∅) := by
        split_ifs
        · simp [hex]
        · simp
      exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun hc ↦ (hnot hc).elim⟩
    · rw [dite_eq_right hex]
      have hleft : ¬ ((k < n ∧ ∀ j < n, s k ω ≤ s j ω) ∧
          ∀ i < k, ¬ (i < n ∧ ∀ j < n, s i ω ≤ s j ω)) := fun h ↦ hex ⟨k, h.1⟩
      simp only [hleft, false_or]
      split_ifs with hk0
      · subst hk0
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
        exact hex
      · simp [Ne.symm hk0]
  rw [hpre]
  refine ((hMin k).inter
    (MeasurableSet.biInter (Set.to_countable _) fun i _ ↦ (hMin i).compl)).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion hMin).compl
  · exact MeasurableSet.empty

/-- The additive overhead constant `log₂(3.56) / min((α - 1) / 2, 1)` in PPR codelength
and approximation bounds (`eq:ppr_codelength`, `thm:approximate_ppr_properties`,
`main.tex:944, 1049`). -/
@[expose] def pprLogConst (α : ℝ) : ℝ :=
  Real.logb 2 (3.56 : ℝ) / min ((α - 1) / 2) 1

/-- The PPR log-index bound `ℓ_α(x) = D_KL[P ‖ Q] + log₂(3.56) / min((α - 1) / 2, 1)`
in bits (`main.tex:944, 1049`). -/
@[expose] def pprLogBound {𝓜 : Type*} [MeasurableSpace 𝓜] (α : ℝ) (P Q : Measure 𝓜) : ℝ :=
  klDivBits P Q + pprLogConst α

/-- For `α > 1`, the PPR additive constant `pprLogConst α` is strictly positive. -/
theorem pprLogConst_pos {α : ℝ} (hα : 1 < α) : 0 < pprLogConst α := by
  unfold pprLogConst
  refine div_pos ?_ (lt_min (by linarith) zero_lt_one)
  exact Real.logb_pos one_lt_two (by norm_num)

/-- For `α > 1`, `pprLogBound α P Q` is strictly positive. -/
theorem pprLogBound_pos {𝓜 : Type*} [MeasurableSpace 𝓜] {α : ℝ} (hα : 1 < α)
    (P Q : Measure 𝓜) : 0 < pprLogBound α P Q :=
  add_pos_of_nonneg_of_pos (klDivBits_nonneg P Q) (pprLogConst_pos hα)

/-- Multiplicative form of `pprLogConst α` for `α > 1`. -/
theorem pprLogConst_mul_min {α : ℝ} (hα : 1 < α) :
    pprLogConst α * min ((α - 1) / 2) 1 = Real.logb 2 (3.56 : ℝ) :=
  div_mul_cancel₀ _ (lt_min (by linarith) zero_lt_one).ne'

/-- For `α ≥ 3`, `pprLogConst α = log₂(3.56)`. -/
theorem pprLogConst_eq_of_three_le {α : ℝ} (hα : 3 ≤ α) :
    pprLogConst α = Real.logb 2 (3.56 : ℝ) := by
  unfold pprLogConst
  rw [min_eq_right (by linarith), div_one]

/-- For `α ≤ 3`, `pprLogConst α = 2 log₂(3.56) / (α - 1)`. -/
theorem pprLogConst_eq_of_le_three {α : ℝ} (hα : α ≤ 3) :
    pprLogConst α = 2 * Real.logb 2 (3.56 : ℝ) / (α - 1) := by
  unfold pprLogConst
  rw [min_eq_left (by linarith), div_div_eq_mul_div, mul_comm]

/-- Self-divergence specialization: `pprLogBound α Q Q = pprLogConst α`. -/
@[simp]
theorem pprLogBound_self {𝓜 : Type*} [MeasurableSpace 𝓜] (α : ℝ) (Q : Measure 𝓜)
    [SigmaFinite Q] :
    pprLogBound α Q Q = pprLogConst α := by
  simp [pprLogBound]

/-- Difference between `pprLogBound` and `klDivBits` is `pprLogConst`. -/
theorem pprLogBound_sub_klDivBits {𝓜 : Type*} [MeasurableSpace 𝓜] (α : ℝ) (P Q : Measure 𝓜) :
    pprLogBound α P Q - klDivBits P Q = pprLogConst α := by
  simp [pprLogBound]

/-- `pprLogBound` dominates the additive overhead `pprLogConst`. -/
theorem pprLogConst_le_pprLogBound {𝓜 : Type*} [MeasurableSpace 𝓜] (α : ℝ) (P Q : Measure 𝓜) :
    pprLogConst α ≤ pprLogBound α P Q := by
  unfold pprLogBound
  linarith [klDivBits_nonneg P Q]

/-! ### DDPM Noise Schedule and Moment-Matched Laplace Parameters (Sections 2.4 & 4.1) -/

/-- Signal-to-noise ratio `SNR(t) = γ_t² / σ_t²` (`main.tex:978`). -/
@[expose] def snr (γ σ : ℝ) : ℝ := γ ^ 2 / σ ^ 2

/-- Relative signal scaling `γ_{t|s} = γ_t / γ_s` (`main.tex:984`). -/
@[expose] def gammaStep (γ_s γ_t : ℝ) : ℝ := γ_t / γ_s

/-- Conditional forward transition variance `σ_{t|s}² = σ_t² - γ_{t|s}² σ_s²` (`main.tex:984`). -/
@[expose] def sigmaStepSq (γ_s σ_s γ_t σ_t : ℝ) : ℝ :=
  σ_t ^ 2 - gammaStep γ_s γ_t ^ 2 * σ_s ^ 2

/-- Conditional forward transition standard deviation `σ_{t|s} = √(σ_{t|s}²)` (`main.tex:984`). -/
@[expose] def sigmaStep (γ_s σ_s γ_t σ_t : ℝ) : ℝ :=
  Real.sqrt (sigmaStepSq γ_s σ_s γ_t σ_t)

/-- Conditional posterior standard deviation `σ(s, t) = σ_{t|s} * σ_s / σ_t` (`main.tex:984`). -/
@[expose] def posteriorStd (γ_s σ_s γ_t σ_t : ℝ) : ℝ :=
  sigmaStep γ_s σ_s γ_t σ_t * σ_s / σ_t

/-- Conditional posterior mean `μ_q(x_t, x_0; s, t)` (`main.tex:982`). -/
@[expose] def posteriorMean (γ_s σ_s γ_t σ_t x_t x_0 : ℝ) : ℝ :=
  (γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) * x_0 +
    (gammaStep γ_s γ_t * σ_s ^ 2 / σ_t ^ 2) * x_t

/-- Moment-matched Laplace scale `b = σ / √2` matching variance `2 b² = σ²`
(`eq:privacy_mechanism_laplace`, `main.tex:1138`). -/
@[expose] def momentMatchedLaplaceScale (σ : ℝ) : ℝ :=
  σ / Real.sqrt 2

/-- Monotonicity characterization of `snr γ_t σ_t < snr γ_s σ_s`. -/
theorem snr_lt_iff {γ_t σ_t γ_s σ_s : ℝ} (hσt : 0 < σ_t) (hσs : 0 < σ_s) :
    snr γ_t σ_t < snr γ_s σ_s ↔ γ_t ^ 2 * σ_s ^ 2 < γ_s ^ 2 * σ_t ^ 2 := by
  unfold snr
  exact div_lt_div_iff₀ (sq_pos_of_pos hσt) (sq_pos_of_pos hσs)

/-- Multiplicative cancellation `gammaStep γ_s γ_t * γ_s = γ_t` when `γ_s ≠ 0`. -/
theorem gammaStep_mul_left {γ_s : ℝ} (hγs : γ_s ≠ 0) (γ_t : ℝ) :
    gammaStep γ_s γ_t * γ_s = γ_t :=
  div_mul_cancel₀ γ_t hγs

/-- Variance decomposition `γ_{t|s}² σ_s² + σ_{t|s}² = σ_t²`. -/
theorem gammaStep_sq_mul_add_sigmaStepSq (γ_s σ_s γ_t σ_t : ℝ) :
    gammaStep γ_s γ_t ^ 2 * σ_s ^ 2 + sigmaStepSq γ_s σ_s γ_t σ_t = σ_t ^ 2 := by
  unfold sigmaStepSq; ring

/-- Expresses `σ_{t|s}²` directly in terms of the SNR drop `SNR(s) - SNR(t)`. -/
theorem sigmaStepSq_eq_mul_snr_sub {γ_s σ_s γ_t σ_t : ℝ} (hγs : γ_s ≠ 0) (hσs : σ_s ≠ 0)
    (hσt : σ_t ≠ 0) :
    sigmaStepSq γ_s σ_s γ_t σ_t =
      (σ_s ^ 2 * σ_t ^ 2 / γ_s ^ 2) * (snr γ_s σ_s - snr γ_t σ_t) := by
  unfold sigmaStepSq gammaStep snr
  field_simp [hγs, hσs, hσt]

/-- Nonnegativity of `sigmaStep`. -/
theorem sigmaStep_nonneg (γ_s σ_s γ_t σ_t : ℝ) : 0 ≤ sigmaStep γ_s σ_s γ_t σ_t :=
  Real.sqrt_nonneg _

/-- Positivity of `sigmaStep` when `sigmaStepSq` is positive. -/
theorem sigmaStep_pos {γ_s σ_s γ_t σ_t : ℝ} (h : 0 < sigmaStepSq γ_s σ_s γ_t σ_t) :
    0 < sigmaStep γ_s σ_s γ_t σ_t :=
  Real.sqrt_pos.mpr h

/-- Square of `sigmaStep` recovers `sigmaStepSq` when `sigmaStepSq ≥ 0`. -/
theorem sigmaStep_sq {γ_s σ_s γ_t σ_t : ℝ} (h : 0 ≤ sigmaStepSq γ_s σ_s γ_t σ_t) :
    sigmaStep γ_s σ_s γ_t σ_t ^ 2 = sigmaStepSq γ_s σ_s γ_t σ_t :=
  Real.sq_sqrt h

/-- Multiplicative form `posteriorStd γ_s σ_s γ_t σ_t * σ_t = sigmaStep γ_s σ_s γ_t σ_t * σ_s`. -/
theorem posteriorStd_mul_sigma_t {γ_s σ_s γ_t σ_t : ℝ} (hσt : σ_t ≠ 0) :
    posteriorStd γ_s σ_s γ_t σ_t * σ_t = sigmaStep γ_s σ_s γ_t σ_t * σ_s :=
  div_mul_cancel₀ _ hσt

/-- Posterior variance formula `σ(s, t)² = σ_{t|s}² σ_s² / σ_t²`. -/
theorem posteriorStd_sq {γ_s σ_s γ_t σ_t : ℝ} (h : 0 ≤ sigmaStepSq γ_s σ_s γ_t σ_t) :
    posteriorStd γ_s σ_s γ_t σ_t ^ 2 = sigmaStepSq γ_s σ_s γ_t σ_t * σ_s ^ 2 / σ_t ^ 2 := by
  unfold posteriorStd sigmaStep
  rw [div_pow, mul_pow, Real.sq_sqrt h]

/-- Linearity of `posteriorMean` in the clean coordinate `x_0`. -/
theorem posteriorMean_sub (γ_s σ_s γ_t σ_t x_t x_0 x_0' : ℝ) :
    posteriorMean γ_s σ_s γ_t σ_t x_t x_0 - posteriorMean γ_s σ_s γ_t σ_t x_t x_0' =
      (γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) * (x_0 - x_0') := by
  unfold posteriorMean; ring

/-- Exact completing-the-square quadratic identity underlying the DDPM Gaussian posterior
factorization (`eq:diffusion_conditional_posterior`, `main.tex:980-984`). -/
theorem posterior_quad_identity {γ_s σ_s γ_t σ_t : ℝ} (hγs : γ_s ≠ 0) (hσs : σ_s ≠ 0)
    (hσt : σ_t ≠ 0) (hstep : 0 < sigmaStepSq γ_s σ_s γ_t σ_t) (x_0 x_s x_t : ℝ) :
    (x_s - γ_s * x_0) ^ 2 / σ_s ^ 2 +
        (x_t - gammaStep γ_s γ_t * x_s) ^ 2 / sigmaStepSq γ_s σ_s γ_t σ_t =
      (x_t - γ_t * x_0) ^ 2 / σ_t ^ 2 +
        (x_s - posteriorMean γ_s σ_s γ_t σ_t x_t x_0) ^ 2 /
          posteriorStd γ_s σ_s γ_t σ_t ^ 2 := by
  rw [posteriorStd_sq hstep.le]
  unfold posteriorMean sigmaStepSq gammaStep at *
  have hts_ne : σ_t ^ 2 - (γ_t / γ_s) ^ 2 * σ_s ^ 2 ≠ 0 := hstep.ne'
  have hden_ne : σ_t ^ 2 * γ_s ^ 2 - σ_s ^ 2 * γ_t ^ 2 ≠ 0 := by
    have h2 : (σ_t ^ 2 - (γ_t / γ_s) ^ 2 * σ_s ^ 2) * γ_s ^ 2 =
        σ_t ^ 2 * γ_s ^ 2 - σ_s ^ 2 * γ_t ^ 2 := by
      field_simp [hγs]
    have h3 : 0 < σ_t ^ 2 * γ_s ^ 2 - σ_s ^ 2 * γ_t ^ 2 :=
      h2 ▸ mul_pos hstep (sq_pos_of_ne_zero hγs)
    exact h3.ne'
  field_simp [hγs, hσs, hσt, hts_ne, hden_ne]
  field_simp [hden_ne]
  ring

/-- Positivity of `momentMatchedLaplaceScale σ` for `σ > 0`. -/
theorem momentMatchedLaplaceScale_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < momentMatchedLaplaceScale σ :=
  div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)

/-- Exact variance-matching identity `2 * (momentMatchedLaplaceScale σ)² = σ²`. -/
theorem two_mul_momentMatchedLaplaceScale_sq (σ : ℝ) :
    2 * momentMatchedLaplaceScale σ ^ 2 = σ ^ 2 := by
  unfold momentMatchedLaplaceScale
  rw [div_pow, Real.sq_sqrt zero_le_two]
  ring

/-- Quotient rescaling `a / momentMatchedLaplaceScale σ = √2 * (a / σ)`. -/
theorem div_momentMatchedLaplaceScale (a σ : ℝ) :
    a / momentMatchedLaplaceScale σ = Real.sqrt 2 * (a / σ) := by
  unfold momentMatchedLaplaceScale
  rw [div_div_eq_mul_div, mul_comm a (Real.sqrt 2), mul_div_assoc]

end Papers.arxiv_2607_03392
