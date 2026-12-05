module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Uniform Asymptotic Notations and $o_{\mathcal{P}}$ Algebra

This module formalizes the uniform asymptotic convergence notations from Section 4.1 of
*Outcome-adapted Automatic Debiased Machine Learning*
(`arXiv:2607.03351v1`), together with $\varepsilon$-$\eta$ / $\varepsilon$-$N$ characterizations
and algebraic closure laws for $o_{\mathcal{P}}(a_n)$, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_03351.TendstoInProbUnifOn`,
  `Papers.arxiv_2607_03351.TendstoInProbUnif`,
  `Papers.arxiv_2607_03351.TendstoInProbUnifDep`,
  `Papers.arxiv_2607_03351.TendstoInProbUnifIdx`: uniform convergence in probability
  $o_{\mathcal{P}}(a_n)$ and $o_{\mathcal{P},\mathcal{H}}(a_n)$ with $\varepsilon$-$\eta$
  equivalences.
- `Papers.arxiv_2607_03351.TendstoInDistGaussianUnifOn`,
  `Papers.arxiv_2607_03351.TendstoInDistGaussianUnif`,
  `Papers.arxiv_2607_03351.TendstoInDistGaussianUnifDep`,
  `Papers.arxiv_2607_03351.TendstoInDistGaussianUnifIdx`: uniform convergence in distribution
  to $\mathcal{N}(0, 1)$ ($\stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0,1)$ and
  $\stackrel{d/(\mathcal{P},\mathcal{H})}{\to} \mathcal{N}(0,1)$) with $\varepsilon$-$N$
  characterizations.
- `Papers.arxiv_2607_03351.TendstoInProbUnifOn.add`,
  `Papers.arxiv_2607_03351.TendstoInProbUnifOn.sub`,
  `Papers.arxiv_2607_03351.TendstoInProbUnifOn.mul`,
  `Papers.arxiv_2607_03351.TendstoInProbUnifOn.mono_ae`,
  `Papers.arxiv_2607_03351.TendstoInProbUnifOn.of_rate_le`: algebraic closure and rate
  comparison rules, with `tendstoInProbUnifDep_*` counterparts.

## Source correspondence

- `\label{sec-asymp}`: `TendstoInProbUnif`, `TendstoInProbUnifDep`, `TendstoInDistGaussianUnif`,
  `TendstoInDistGaussianUnifDep`, and indexed/triangular counterparts.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology

namespace Papers.arxiv_2607_03351

/-! ### 1. Uniform Asymptotic Notations -/

section UniformNotations

/-- Uniform convergence to zero in probability at rate `a n` over an indexed family
`(P n θ)_{θ ∈ S}` of probability measures on varying sample spaces `Ω n`: for every `ε > 0`,
`sup_{θ ∈ S} (P n θ).real {ω | ε < |T n θ ω / a n|} → 0` as `n → ∞`. -/
@[expose] def TendstoInProbUnifOn {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} (S : Set ι) (P : (n : ℕ) → ι → Measure (Ω n))
    (T : (n : ℕ) → ι → Ω n → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto
    (fun n ↦ sSup ((fun θ : ι ↦ (P n θ).real {ω | ε < |T n θ ω / a n|}) '' S))
    atTop (𝓝 0)

theorem tendstoInProbUnifOn_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} (S : Set ι) (P : (n : ℕ) → ι → Measure (Ω n))
    (T : (n : ℕ) → ι → Ω n → ℝ) (a : ℕ → ℝ) :
    TendstoInProbUnifOn S P T a ↔
      ∀ ε > (0 : ℝ), Tendsto
        (fun n ↦ sSup ((fun θ : ι ↦ (P n θ).real {ω | ε < |T n θ ω / a n|}) '' S))
        atTop (𝓝 0) := Iff.rfl

/-- Uniform convergence to zero in probability $T_n = o_{\mathcal{P}}(a_n)$ over `calP`. -/
@[expose] def TendstoInProbUnif {Ω : Type*} [MeasurableSpace Ω] (calP : Set (Measure Ω))
    (T : ℕ → Ω → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto
    (fun n ↦ sSup ((fun P : Measure Ω ↦ P.real {ω | ε < |T n ω / a n|}) '' calP))
    atTop (𝓝 0)

theorem tendstoInProbUnif_def {Ω : Type*} [MeasurableSpace Ω] (calP : Set (Measure Ω))
    (T : ℕ → Ω → ℝ) (a : ℕ → ℝ) :
    TendstoInProbUnif calP T a ↔
      ∀ ε > (0 : ℝ), Tendsto
        (fun n ↦ sSup ((fun P : Measure Ω ↦ P.real {ω | ε < |T n ω / a n|}) '' calP))
        atTop (𝓝 0) := Iff.rfl

/-- Parameter-dependent uniform convergence to zero in probability
$T_{n,P} = o_{\mathcal{P}}(a_n)$ over `calP`. -/
@[expose] def TendstoInProbUnifDep {Ω : Type*} [MeasurableSpace Ω] (calP : Set (Measure Ω))
    (T : Measure Ω → ℕ → Ω → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto
    (fun n ↦ sSup ((fun P : Measure Ω ↦ P.real {ω | ε < |T P n ω / a n|}) '' calP))
    atTop (𝓝 0)

theorem tendstoInProbUnifDep_def {Ω : Type*} [MeasurableSpace Ω] (calP : Set (Measure Ω))
    (T : Measure Ω → ℕ → Ω → ℝ) (a : ℕ → ℝ) :
    TendstoInProbUnifDep calP T a ↔
      ∀ ε > (0 : ℝ), Tendsto
        (fun n ↦ sSup ((fun P : Measure Ω ↦ P.real {ω | ε < |T P n ω / a n|}) '' calP))
        atTop (𝓝 0) := Iff.rfl

/-- Joint uniform convergence to zero in probability
$T_{n,P,h} = o_{\mathcal{P},\mathcal{H}}(a_n)$ over `calP ×ˢ calH`. -/
@[expose] def TendstoInProbUnifIdx {Ω H : Type*} [MeasurableSpace Ω] (calP : Set (Measure Ω))
    (calH : Set H) (T : Measure Ω → H → ℕ → Ω → ℝ) (a : ℕ → ℝ) : Prop :=
  TendstoInProbUnifOn (calP ×ˢ calH) (fun _ ph ↦ ph.1) (fun n ph ↦ T ph.1 ph.2 n) a

theorem tendstoInProbUnifIdx_def {Ω H : Type*} [MeasurableSpace Ω] (calP : Set (Measure Ω))
    (calH : Set H) (T : Measure Ω → H → ℕ → Ω → ℝ) (a : ℕ → ℝ) :
    TendstoInProbUnifIdx calP calH T a ↔
      TendstoInProbUnifOn (calP ×ˢ calH) (fun _ ph ↦ ph.1) (fun n ph ↦ T ph.1 ph.2 n) a :=
  Iff.rfl

/-- Uniform convergence in distribution to the standard normal $\mathcal{N}(0, 1)$ over an
indexed family `(P n θ)_{θ ∈ S}` on varying sample spaces `Ω n`. -/
@[expose] def TendstoInDistGaussianUnifOn {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} (S : Set ι) (P : (n : ℕ) → ι → Measure (Ω n))
    (T : (n : ℕ) → ι → Ω n → ℝ) : Prop :=
  Tendsto
    (fun n ↦ sSup ((fun θ : ι ↦ sSup (Set.range fun t : ℝ ↦
      |(P n θ).real {ω | T n θ ω ≤ t} - cdf (gaussianReal 0 1) t|)) '' S))
    atTop (𝓝 0)

theorem tendstoInDistGaussianUnifOn_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} (S : Set ι) (P : (n : ℕ) → ι → Measure (Ω n))
    (T : (n : ℕ) → ι → Ω n → ℝ) :
    TendstoInDistGaussianUnifOn S P T ↔
      Tendsto
        (fun n ↦ sSup ((fun θ : ι ↦ sSup (Set.range fun t : ℝ ↦
          |(P n θ).real {ω | T n θ ω ≤ t} - cdf (gaussianReal 0 1) t|)) '' S))
        atTop (𝓝 0) := Iff.rfl

/-- Uniform convergence in distribution to a standard Gaussian
$T_n \stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)$ over `calP`. -/
@[expose] def TendstoInDistGaussianUnif {Ω : Type*} [MeasurableSpace Ω]
    (calP : Set (Measure Ω)) (T : ℕ → Ω → ℝ) : Prop :=
  Tendsto
    (fun n ↦ sSup ((fun P : Measure Ω ↦ sSup (Set.range fun t : ℝ ↦
      |P.real {ω | T n ω ≤ t} - cdf (gaussianReal 0 1) t|)) '' calP))
    atTop (𝓝 0)

theorem tendstoInDistGaussianUnif_def {Ω : Type*} [MeasurableSpace Ω]
    (calP : Set (Measure Ω)) (T : ℕ → Ω → ℝ) :
    TendstoInDistGaussianUnif calP T ↔
      Tendsto
        (fun n ↦ sSup ((fun P : Measure Ω ↦ sSup (Set.range fun t : ℝ ↦
          |P.real {ω | T n ω ≤ t} - cdf (gaussianReal 0 1) t|)) '' calP))
        atTop (𝓝 0) := Iff.rfl

/-- Parameter-dependent uniform convergence in distribution to a standard Gaussian
$T_{n,P} \stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)$ over `calP`. -/
@[expose] def TendstoInDistGaussianUnifDep {Ω : Type*} [MeasurableSpace Ω]
    (calP : Set (Measure Ω)) (T : Measure Ω → ℕ → Ω → ℝ) : Prop :=
  Tendsto
    (fun n ↦ sSup ((fun P : Measure Ω ↦ sSup (Set.range fun t : ℝ ↦
      |P.real {ω | T P n ω ≤ t} - cdf (gaussianReal 0 1) t|)) '' calP))
    atTop (𝓝 0)

theorem tendstoInDistGaussianUnifDep_def {Ω : Type*} [MeasurableSpace Ω]
    (calP : Set (Measure Ω)) (T : Measure Ω → ℕ → Ω → ℝ) :
    TendstoInDistGaussianUnifDep calP T ↔
      Tendsto
        (fun n ↦ sSup ((fun P : Measure Ω ↦ sSup (Set.range fun t : ℝ ↦
          |P.real {ω | T P n ω ≤ t} - cdf (gaussianReal 0 1) t|)) '' calP))
        atTop (𝓝 0) := Iff.rfl

/-- Joint uniform convergence in distribution to a standard Gaussian
$T_{n,P,h} \stackrel{d/(\mathcal{P},\mathcal{H})}{\to} \mathcal{N}(0, 1)$ over
`calP ×ˢ calH`. -/
@[expose] def TendstoInDistGaussianUnifIdx {Ω H : Type*} [MeasurableSpace Ω]
    (calP : Set (Measure Ω)) (calH : Set H) (T : Measure Ω → H → ℕ → Ω → ℝ) : Prop :=
  TendstoInDistGaussianUnifOn (calP ×ˢ calH) (fun _ ph ↦ ph.1) (fun n ph ↦ T ph.1 ph.2 n)

theorem tendstoInDistGaussianUnifIdx_def {Ω H : Type*} [MeasurableSpace Ω]
    (calP : Set (Measure Ω)) (calH : Set H) (T : Measure Ω → H → ℕ → Ω → ℝ) :
    TendstoInDistGaussianUnifIdx calP calH T ↔
      TendstoInDistGaussianUnifOn (calP ×ˢ calH) (fun _ ph ↦ ph.1)
        (fun n ph ↦ T ph.1 ph.2 n) := Iff.rfl

private lemma bddAbove_image_measureReal {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (S : Set ι) (P : ι → Measure Ω) (hprob : ∀ θ ∈ S, IsProbabilityMeasure (P θ))
    (E : ι → Set Ω) : BddAbove ((fun θ : ι ↦ (P θ).real (E θ)) '' S) :=
  ⟨1, by
    rintro _ ⟨θ, hθ, rfl⟩
    have := hprob θ hθ
    exact measureReal_le_one⟩

private lemma abs_measureReal_sub_cdf_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) (t : ℝ) :
    |P.real {ω | f ω ≤ t} - cdf (gaussianReal 0 1) t| ≤ 1 :=
  abs_sub_le_iff.mpr
    ⟨by linarith [measureReal_le_one (μ := P) (s := {ω | f ω ≤ t}),
        cdf_nonneg (gaussianReal 0 1) t],
     by linarith [cdf_le_one (gaussianReal 0 1) t,
        measureReal_nonneg (μ := P) (s := {ω | f ω ≤ t})]⟩

private lemma bddAbove_range_abs_measureReal_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ |P.real {ω | f ω ≤ t} - cdf (gaussianReal 0 1) t|) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact abs_measureReal_sub_cdf_le_one P f t⟩

/-- Epsilon-eta characterization of `TendstoInProbUnifOn` over probability measures. -/
theorem tendstoInProbUnifOn_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T : (n : ℕ) → ι → Ω n → ℝ} {a : ℕ → ℝ} :
    TendstoInProbUnifOn S P T a ↔
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ S,
        (P n θ).real {ω | ε < |T n θ ω / a n|} < η := by
  constructor
  · intro h ε hε η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h ε hε) η hη
    refine ⟨N, fun n hn θ hθ ↦ ?_⟩
    have hle := le_csSup
      (bddAbove_image_measureReal S (P n) (hprob n) fun θ ↦ {ω | ε < |T n θ ω / a n|})
      ⟨θ, hθ, rfl⟩
    have hnn : 0 ≤ sSup ((fun θ : ι ↦ (P n θ).real {ω | ε < |T n θ ω / a n|}) '' S) :=
      Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    exact hle.trans_lt hdist
  · intro h ε hε
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := h ε hε (η / 2) (half_pos hη)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnn : 0 ≤ sSup ((fun θ : ι ↦ (P n θ).real {ω | ε < |T n θ ω / a n|}) '' S) :=
      Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [hη]
    · have hle : sSup ((fun θ : ι ↦ (P n θ).real {ω | ε < |T n θ ω / a n|}) '' S) ≤ η / 2 :=
        csSup_le (hS.image _) <| by rintro _ ⟨θ, hθ, rfl⟩; exact (hN n hn θ hθ).le
      exact hle.trans_lt (half_lt_self hη)

/-- Rate-1 epsilon-eta characterization of `TendstoInProbUnifOn`. -/
theorem tendstoInProbUnifOn_one_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T : (n : ℕ) → ι → Ω n → ℝ} :
    TendstoInProbUnifOn S P T (fun _ ↦ 1) ↔
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ S,
        (P n θ).real {ω | ε < |T n θ ω|} < η := by
  simpa only [div_one] using tendstoInProbUnifOn_iff hprob (T := T) (a := fun _ ↦ 1)

/-- Epsilon-eta characterization of `TendstoInProbUnif` over probability measures. -/
theorem tendstoInProbUnif_iff {Ω : Type*} [MeasurableSpace Ω] {calP : Set (Measure Ω)}
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {T : ℕ → Ω → ℝ} {a : ℕ → ℝ} :
    TendstoInProbUnif calP T a ↔
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ P ∈ calP,
        P.real {ω | ε < |T n ω / a n|} < η :=
  tendstoInProbUnifOn_iff (fun _ P hP ↦ hprob P hP)

/-- Rate-1 epsilon-eta characterization of `TendstoInProbUnif`. -/
theorem tendstoInProbUnif_one_iff {Ω : Type*} [MeasurableSpace Ω] {calP : Set (Measure Ω)}
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {T : ℕ → Ω → ℝ} :
    TendstoInProbUnif calP T (fun _ ↦ 1) ↔
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ P ∈ calP,
        P.real {ω | ε < |T n ω|} < η := by
  simpa only [div_one] using tendstoInProbUnif_iff hprob (T := T) (a := fun _ ↦ 1)

/-- Epsilon-eta characterization of `TendstoInProbUnifDep` over probability measures. -/
theorem tendstoInProbUnifDep_iff {Ω : Type*} [MeasurableSpace Ω] {calP : Set (Measure Ω)}
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {T : Measure Ω → ℕ → Ω → ℝ} {a : ℕ → ℝ} :
    TendstoInProbUnifDep calP T a ↔
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ P ∈ calP,
        P.real {ω | ε < |T P n ω / a n|} < η :=
  tendstoInProbUnifOn_iff (fun _ P hP ↦ hprob P hP)

/-- Rate-1 epsilon-eta characterization of `TendstoInProbUnifDep`. -/
theorem tendstoInProbUnifDep_one_iff {Ω : Type*} [MeasurableSpace Ω] {calP : Set (Measure Ω)}
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {T : Measure Ω → ℕ → Ω → ℝ} :
    TendstoInProbUnifDep calP T (fun _ ↦ 1) ↔
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ P ∈ calP,
        P.real {ω | ε < |T P n ω|} < η := by
  simpa only [div_one] using tendstoInProbUnifDep_iff hprob (T := T) (a := fun _ ↦ 1)

/-- Epsilon-eta characterization of `TendstoInProbUnifIdx` over probability measures. -/
theorem tendstoInProbUnifIdx_iff {Ω H : Type*} [MeasurableSpace Ω] {calP : Set (Measure Ω)}
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {calH : Set H}
    {T : Measure Ω → H → ℕ → Ω → ℝ} {a : ℕ → ℝ} :
    TendstoInProbUnifIdx calP calH T a ↔
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ P ∈ calP, ∀ h ∈ calH,
        P.real {ω | ε < |T P h n ω / a n|} < η := by
  rw [tendstoInProbUnifIdx_def,
    tendstoInProbUnifOn_iff (S := calP ×ˢ calH) (fun _ ph hph ↦ hprob ph.1 hph.1)]
  simp only [Set.mem_prod, and_imp, Prod.forall]
  constructor
  · intro h ε hε η hη
    obtain ⟨N, hN⟩ := h ε hε η hη
    exact ⟨N, fun n hn P hP h' hh' ↦ hN n hn P h' hP hh'⟩
  · intro h ε hε η hη
    obtain ⟨N, hN⟩ := h ε hε η hη
    exact ⟨N, fun n hn P h' hP hh' ↦ hN n hn P hP h' hh'⟩

/-- Epsilon-N characterization of `TendstoInDistGaussianUnifOn` over probability measures. -/
theorem tendstoInDistGaussianUnifOn_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ)) {T : (n : ℕ) → ι → Ω n → ℝ} :
    TendstoInDistGaussianUnifOn S P T ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ S, ∀ t : ℝ,
        |(P n θ).real {ω | T n θ ω ≤ t} - cdf (gaussianReal 0 1) t| < ε := by
  let K (n : ℕ) (θ : ι) : ℝ :=
    sSup (Set.range fun t : ℝ ↦ |(P n θ).real {ω | T n θ ω ≤ t} - cdf (gaussianReal 0 1) t|)
  have hK_nn (n : ℕ) (θ : ι) : 0 ≤ K n θ :=
    Real.sSup_nonneg <| by rintro _ ⟨_, rfl⟩; exact abs_nonneg _
  have hK_bdd (n : ℕ) : BddAbove ((fun θ : ι ↦ K n θ) '' S) :=
    ⟨1, by
      rintro _ ⟨θ, hθ, rfl⟩
      have := hprob n θ hθ
      exact csSup_le (Set.range_nonempty _) <| by
        rintro _ ⟨t, rfl⟩
        exact abs_measureReal_sub_cdf_le_one (P n θ) (T n θ) t⟩
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
    refine ⟨N, fun n hn θ hθ t ↦ ?_⟩
    have := hprob n θ hθ
    have h1 : |(P n θ).real {ω | T n θ ω ≤ t} - cdf (gaussianReal 0 1) t| ≤ K n θ :=
      le_csSup (bddAbove_range_abs_measureReal_sub_cdf (P n θ) (T n θ)) ⟨t, rfl⟩
    have h2 : K n θ ≤ sSup ((fun θ : ι ↦ K n θ) '' S) := le_csSup (hK_bdd n) ⟨θ, hθ, rfl⟩
    have hsnn : 0 ≤ sSup ((fun θ : ι ↦ K n θ) '' S) :=
      Real.sSup_nonneg <| by rintro _ ⟨θ', _, rfl⟩; exact hK_nn n θ'
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsnn] at hdist
    exact (h1.trans h2).trans_lt hdist
  · intro h
    rw [tendstoInDistGaussianUnifOn_def, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsnn : 0 ≤ sSup ((fun θ : ι ↦ K n θ) '' S) :=
      Real.sSup_nonneg <| by rintro _ ⟨θ', _, rfl⟩; exact hK_nn n θ'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsnn]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [hε]
    · have hle : sSup ((fun θ : ι ↦ K n θ) '' S) ≤ ε / 2 :=
        csSup_le (hS.image _) <| by
          rintro _ ⟨θ, hθ, rfl⟩
          exact csSup_le (Set.range_nonempty _) <| by
            rintro _ ⟨t, rfl⟩
            exact (hN n hn θ hθ t).le
      exact hle.trans_lt (half_lt_self hε)

/-- Epsilon-N characterization of `TendstoInDistGaussianUnif` over probability measures. -/
theorem tendstoInDistGaussianUnif_iff {Ω : Type*} [MeasurableSpace Ω] {calP : Set (Measure Ω)}
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {T : ℕ → Ω → ℝ} :
    TendstoInDistGaussianUnif calP T ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ P ∈ calP, ∀ t : ℝ,
        |P.real {ω | T n ω ≤ t} - cdf (gaussianReal 0 1) t| < ε :=
  tendstoInDistGaussianUnifOn_iff (fun _ P hP ↦ hprob P hP)

/-- Epsilon-N characterization of `TendstoInDistGaussianUnifDep` over probability measures. -/
theorem tendstoInDistGaussianUnifDep_iff {Ω : Type*} [MeasurableSpace Ω] {calP : Set (Measure Ω)}
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {T : Measure Ω → ℕ → Ω → ℝ} :
    TendstoInDistGaussianUnifDep calP T ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ P ∈ calP, ∀ t : ℝ,
        |P.real {ω | T P n ω ≤ t} - cdf (gaussianReal 0 1) t| < ε :=
  tendstoInDistGaussianUnifOn_iff (fun _ P hP ↦ hprob P hP)

/-- Epsilon-N characterization of `TendstoInDistGaussianUnifIdx` over probability measures. -/
theorem tendstoInDistGaussianUnifIdx_iff {Ω H : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {calH : Set H}
    {T : Measure Ω → H → ℕ → Ω → ℝ} :
    TendstoInDistGaussianUnifIdx calP calH T ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ P ∈ calP, ∀ h ∈ calH, ∀ t : ℝ,
        |P.real {ω | T P h n ω ≤ t} - cdf (gaussianReal 0 1) t| < ε := by
  rw [tendstoInDistGaussianUnifIdx_def,
    tendstoInDistGaussianUnifOn_iff (S := calP ×ˢ calH) (fun _ ph hph ↦ hprob ph.1 hph.1)]
  simp only [Set.mem_prod, and_imp, Prod.forall]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn P hP h' hh' t ↦ hN n hn P h' hP hh' t⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn P h' hP hh' t ↦ hN n hn P hP h' hh' t⟩

end UniformNotations

/-! ### 2. Algebra and Rate Transfers for $o_{\mathcal{P}}$ -/

section UniformProbAlgebra

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ι : Type*} {S : Set ι}
  {P : (n : ℕ) → ι → Measure (Ω n)}

/-- The zero sequence satisfies `TendstoInProbUnifOn` at every rate. -/
theorem tendstoInProbUnifOn_zero (S : Set ι) (P : (n : ℕ) → ι → Measure (Ω n)) (a : ℕ → ℝ) :
    TendstoInProbUnifOn S P (fun _ _ _ ↦ 0) a := by
  intro ε hε
  refine tendsto_const_nhds.congr fun n ↦ ?_
  have heq : (fun θ : ι ↦ (P n θ).real {ω | ε < |(0 : ℝ) / a n|}) '' S =
      (fun _ : ι ↦ (0 : ℝ)) '' S := by
    ext x
    simp [hε.not_gt]
  rw [heq]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · simp [hS.image_const]

/-- Domination by a constant multiple preserves `TendstoInProbUnifOn` almost everywhere. -/
theorem TendstoInProbUnifOn.mono_ae (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T T' : (n : ℕ) → ι → Ω n → ℝ} {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hT : TendstoInProbUnifOn S P T a)
    (hle : ∀ n, ∀ θ ∈ S, ∀ᵐ ω ∂(P n θ), |T' n θ ω| ≤ c * |T n θ ω|) :
    TendstoInProbUnifOn S P T' a := by
  rw [tendstoInProbUnifOn_iff hprob] at hT ⊢
  intro ε hε η hη
  obtain ⟨N, hN⟩ := hT (ε / c) (div_pos hε hc) η hη
  refine ⟨N, fun n hn θ hθ ↦ ?_⟩
  have := hprob n θ hθ
  have hsub : {ω | ε < |T' n θ ω / a n|} ≤ᵐ[P n θ] {ω | ε / c < |T n θ ω / a n|} := by
    filter_upwards [hle n θ hθ] with ω hω hlt
    rw [abs_div] at hlt ⊢
    have hmul : |T' n θ ω| / |a n| ≤ c * (|T n θ ω| / |a n|) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hω (abs_nonneg _)
    exact (div_lt_iff₀' hc).mpr (hlt.trans_le hmul)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans_lt (hN n hn θ hθ)

/-- Pointwise domination preserves `TendstoInProbUnifOn`. -/
theorem TendstoInProbUnifOn.mono (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T T' : (n : ℕ) → ι → Ω n → ℝ} {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hT : TendstoInProbUnifOn S P T a)
    (hle : ∀ n, ∀ θ ∈ S, ∀ ω, |T' n θ ω| ≤ c * |T n θ ω|) :
    TendstoInProbUnifOn S P T' a :=
  hT.mono_ae hprob hc (fun n θ hθ ↦ ae_of_all _ (hle n θ hθ))

/-- Negation preserves `TendstoInProbUnifOn`. -/
theorem TendstoInProbUnifOn.neg {T : (n : ℕ) → ι → Ω n → ℝ} {a : ℕ → ℝ}
    (hT : TendstoInProbUnifOn S P T a) :
    TendstoInProbUnifOn S P (fun n θ ω ↦ -T n θ ω) a := by
  intro ε hε
  simpa only [neg_div, abs_neg] using hT ε hε

/-- Constant scaling preserves `TendstoInProbUnifOn`. -/
theorem TendstoInProbUnifOn.const_mul (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T : (n : ℕ) → ι → Ω n → ℝ} {a : ℕ → ℝ} (hT : TendstoInProbUnifOn S P T a) (c : ℝ) :
    TendstoInProbUnifOn S P (fun n θ ω ↦ c * T n θ ω) a :=
  hT.mono hprob (c := |c| + 1) (by positivity) fun n θ _ ω ↦ by
    rw [abs_mul]; nlinarith [abs_nonneg (T n θ ω)]

/-- Addition preserves `TendstoInProbUnifOn`. -/
theorem TendstoInProbUnifOn.add (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T₁ T₂ : (n : ℕ) → ι → Ω n → ℝ} {a : ℕ → ℝ}
    (h₁ : TendstoInProbUnifOn S P T₁ a) (h₂ : TendstoInProbUnifOn S P T₂ a) :
    TendstoInProbUnifOn S P (fun n θ ω ↦ T₁ n θ ω + T₂ n θ ω) a := by
  rw [tendstoInProbUnifOn_iff hprob] at h₁ h₂ ⊢
  intro ε hε η hη
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (half_pos hε) (η / 2) (half_pos hη)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (half_pos hε) (η / 2) (half_pos hη)
  refine ⟨max N₁ N₂, fun n hn θ hθ ↦ ?_⟩
  have := hprob n θ hθ
  have hsub : {ω | ε < |(T₁ n θ ω + T₂ n θ ω) / a n|} ⊆
      {ω | ε / 2 < |T₁ n θ ω / a n|} ∪ {ω | ε / 2 < |T₂ n θ ω / a n|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hle
    have htri : |(T₁ n θ ω + T₂ n θ ω) / a n| ≤ |T₁ n θ ω / a n| + |T₂ n θ ω / a n| := by
      rw [add_div]; exact abs_add_le _ _
    linarith [hle.1, hle.2]
  have hmu := (measureReal_mono (μ := P n θ) hsub).trans (measureReal_union_le _ _)
  linarith [hN₁ n (le_trans (le_max_left _ _) hn) θ hθ,
    hN₂ n (le_trans (le_max_right _ _) hn) θ hθ]

/-- Subtraction preserves `TendstoInProbUnifOn`. -/
theorem TendstoInProbUnifOn.sub (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T₁ T₂ : (n : ℕ) → ι → Ω n → ℝ} {a : ℕ → ℝ}
    (h₁ : TendstoInProbUnifOn S P T₁ a) (h₂ : TendstoInProbUnifOn S P T₂ a) :
    TendstoInProbUnifOn S P (fun n θ ω ↦ T₁ n θ ω - T₂ n θ ω) a := by
  simpa only [sub_eq_add_neg] using h₁.add hprob h₂.neg

/-- Multiplication preserves `o_P(1)` in `TendstoInProbUnifOn`. -/
theorem TendstoInProbUnifOn.mul (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T₁ T₂ : (n : ℕ) → ι → Ω n → ℝ}
    (h₁ : TendstoInProbUnifOn S P T₁ (fun _ ↦ 1))
    (h₂ : TendstoInProbUnifOn S P T₂ (fun _ ↦ 1)) :
    TendstoInProbUnifOn S P (fun n θ ω ↦ T₁ n θ ω * T₂ n θ ω) (fun _ ↦ 1) := by
  rw [tendstoInProbUnifOn_one_iff hprob] at h₁ h₂ ⊢
  intro ε hε η hη
  obtain ⟨N₁, hN₁⟩ := h₁ (√ε) (Real.sqrt_pos.mpr hε) (η / 2) (half_pos hη)
  obtain ⟨N₂, hN₂⟩ := h₂ (√ε) (Real.sqrt_pos.mpr hε) (η / 2) (half_pos hη)
  refine ⟨max N₁ N₂, fun n hn θ hθ ↦ ?_⟩
  have := hprob n θ hθ
  have hsub : {ω | ε < |T₁ n θ ω * T₂ n θ ω|} ⊆
      {ω | √ε < |T₁ n θ ω|} ∪ {ω | √ε < |T₂ n θ ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hle
    have hmul : |T₁ n θ ω * T₂ n θ ω| ≤ √ε * √ε := by
      rw [abs_mul]
      exact mul_le_mul hle.1 hle.2 (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hε.le] at hmul
    linarith
  have hmu := (measureReal_mono (μ := P n θ) hsub).trans (measureReal_union_le _ _)
  linarith [hN₁ n (le_trans (le_max_left _ _) hn) θ hθ,
    hN₂ n (le_trans (le_max_right _ _) hn) θ hθ]

/-- Rate rescaling equivalence: `T_n = o_P(a_n)` iff `(a_n)⁻¹ * T_n = o_P(1)`. -/
theorem tendstoInProbUnifOn_iff_inv_mul {T : (n : ℕ) → ι → Ω n → ℝ} {a : ℕ → ℝ} :
    TendstoInProbUnifOn S P T a ↔
      TendstoInProbUnifOn S P (fun n θ ω ↦ (a n)⁻¹ * T n θ ω) (fun _ ↦ 1) := by
  simp only [TendstoInProbUnifOn, div_eq_inv_mul, inv_one, one_mul]

/-- Rate comparison: if `a n ≠ 0`, `b n ≠ 0`, and `|a n| ≤ c * |b n|` eventually with `c > 0`,
then `T_n = o_P(a_n)` implies `T_n = o_P(b_n)`. -/
theorem TendstoInProbUnifOn.of_rate_le (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T : (n : ℕ) → ι → Ω n → ℝ} {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hT : TendstoInProbUnifOn S P T a) (ha : ∀ᶠ n in atTop, a n ≠ 0)
    (hb : ∀ᶠ n in atTop, b n ≠ 0) (hle : ∀ᶠ n in atTop, |a n| ≤ c * |b n|) :
    TendstoInProbUnifOn S P T b := by
  rw [tendstoInProbUnifOn_iff hprob] at hT ⊢
  intro ε hε η hη
  obtain ⟨N₀, hN₀⟩ := hT (ε / c) (div_pos hε hc) η hη
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ha.and (hb.and hle))
  refine ⟨max N₀ N₁, fun n hn θ hθ ↦ ?_⟩
  have := hprob n θ hθ
  obtain ⟨han, hbn, hle_n⟩ := hN₁ n (le_trans (le_max_right _ _) hn)
  have hsub : {ω | ε < |T n θ ω / b n|} ⊆ {ω | ε / c < |T n θ ω / a n|} := by
    intro ω hω
    simp only [mem_ofPred_eq, abs_div] at hω ⊢
    have hle_div : |T n θ ω| / (c * |b n|) ≤ |T n θ ω| / |a n| :=
      div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr han) hle_n
    have hlt : ε / c < |T n θ ω| / (c * |b n|) := by
      rw [lt_div_iff₀ (mul_pos hc (abs_pos.mpr hbn))]
      rw [lt_div_iff₀ (abs_pos.mpr hbn)] at hω
      have hcancel : ε / c * (c * |b n|) = ε * |b n| := by field_simp [hc.ne']
      linarith
    exact hlt.trans_le hle_div
  exact (measureReal_mono hsub).trans_lt (hN₀ n (le_trans (le_max_left _ _) hn) θ hθ)

/-- The zero sequence satisfies `TendstoInProbUnifDep` at every rate. -/
theorem tendstoInProbUnifDep_zero {Ω' : Type*} [MeasurableSpace Ω']
    (calP : Set (Measure Ω')) (a : ℕ → ℝ) :
    TendstoInProbUnifDep calP (fun _ _ _ ↦ 0) a :=
  tendstoInProbUnifOn_zero calP (fun _ P ↦ P) a

/-- Domination by a constant multiple preserves `TendstoInProbUnifDep` almost everywhere. -/
theorem tendstoInProbUnifDep_mono_ae {Ω' : Type*} [MeasurableSpace Ω']
    {calP : Set (Measure Ω')} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {T T' : Measure Ω' → ℕ → Ω' → ℝ} {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hT : TendstoInProbUnifDep calP T a)
    (hle : ∀ n, ∀ P ∈ calP, ∀ᵐ ω ∂P, |T' P n ω| ≤ c * |T P n ω|) :
    TendstoInProbUnifDep calP T' a :=
  TendstoInProbUnifOn.mono_ae (S := calP) (P := fun _ P ↦ P) (fun _ P hP ↦ hprob P hP) hc hT hle

/-- Negation preserves `TendstoInProbUnifDep`. -/
theorem tendstoInProbUnifDep_neg {Ω' : Type*} [MeasurableSpace Ω']
    {calP : Set (Measure Ω')} {T : Measure Ω' → ℕ → Ω' → ℝ} {a : ℕ → ℝ}
    (hT : TendstoInProbUnifDep calP T a) :
    TendstoInProbUnifDep calP (fun P n ω ↦ -T P n ω) a :=
  TendstoInProbUnifOn.neg (S := calP) (P := fun _ P ↦ P) hT

/-- Constant scaling preserves `TendstoInProbUnifDep`. -/
theorem tendstoInProbUnifDep_const_mul {Ω' : Type*} [MeasurableSpace Ω']
    {calP : Set (Measure Ω')} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {T : Measure Ω' → ℕ → Ω' → ℝ} {a : ℕ → ℝ}
    (hT : TendstoInProbUnifDep calP T a) (c : ℝ) :
    TendstoInProbUnifDep calP (fun P n ω ↦ c * T P n ω) a :=
  TendstoInProbUnifOn.const_mul (S := calP) (P := fun _ P ↦ P) (fun _ P hP ↦ hprob P hP) hT c

/-- Addition preserves `TendstoInProbUnifDep`. -/
theorem tendstoInProbUnifDep_add {Ω' : Type*} [MeasurableSpace Ω']
    {calP : Set (Measure Ω')} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {T₁ T₂ : Measure Ω' → ℕ → Ω' → ℝ} {a : ℕ → ℝ}
    (h₁ : TendstoInProbUnifDep calP T₁ a) (h₂ : TendstoInProbUnifDep calP T₂ a) :
    TendstoInProbUnifDep calP (fun P n ω ↦ T₁ P n ω + T₂ P n ω) a :=
  TendstoInProbUnifOn.add (S := calP) (P := fun _ P ↦ P) (fun _ P hP ↦ hprob P hP) h₁ h₂

/-- Subtraction preserves `TendstoInProbUnifDep`. -/
theorem tendstoInProbUnifDep_sub {Ω' : Type*} [MeasurableSpace Ω']
    {calP : Set (Measure Ω')} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {T₁ T₂ : Measure Ω' → ℕ → Ω' → ℝ} {a : ℕ → ℝ}
    (h₁ : TendstoInProbUnifDep calP T₁ a) (h₂ : TendstoInProbUnifDep calP T₂ a) :
    TendstoInProbUnifDep calP (fun P n ω ↦ T₁ P n ω - T₂ P n ω) a :=
  TendstoInProbUnifOn.sub (S := calP) (P := fun _ P ↦ P) (fun _ P hP ↦ hprob P hP) h₁ h₂

/-- Multiplication preserves `o_P(1)` in `TendstoInProbUnifDep`. -/
theorem tendstoInProbUnifDep_mul {Ω' : Type*} [MeasurableSpace Ω']
    {calP : Set (Measure Ω')} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {T₁ T₂ : Measure Ω' → ℕ → Ω' → ℝ}
    (h₁ : TendstoInProbUnifDep calP T₁ (fun _ ↦ 1))
    (h₂ : TendstoInProbUnifDep calP T₂ (fun _ ↦ 1)) :
    TendstoInProbUnifDep calP (fun P n ω ↦ T₁ P n ω * T₂ P n ω) (fun _ ↦ 1) :=
  TendstoInProbUnifOn.mul (S := calP) (P := fun _ P ↦ P) (fun _ P hP ↦ hprob P hP) h₁ h₂

end UniformProbAlgebra

end Papers.arxiv_2607_03351
