module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.Model
public import Papers.arxiv_2603_18080.Compression
public import Papers.arxiv_2603_18080.ChiSquareBound
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Sharp Geometric Dichotomy: Diluting vs. Persistent Channel Families

This module formalizes Section 6 setup, auxiliary lemmas, and Theorem 6.2 parts (i), (ii), and
(iv) of Alex Shvets, *"Growing Alphabets in Canonical Shuffle Experiments: Likelihood-Ratio Laws,
Estimation Bounds, and Low-Budget Equivariant Design"* (`arXiv:2603.18080v2`):

- **Definition 6.1**: `IsDiluting` ($I_d^\star \to 0$) and `IsPersistent`
  ($\limsup_d I_d^\star > 0$), complementarity (`isPersistent_iff_not_isDiluting`), and
  subsequential lower-bound characterization (`isPersistent_iff_exists_strictMono`).
- **Lemma 6.3**: `classical_berry_esseen_le`,
  `kolmogorovDistToStdNormal_sum_le`, and `classical_berry_esseen` with `berryEsseenConst := 27`.
- **Lemma 6.4**: general CDF perturbation
  `sSup_abs_measureReal_add_le_of_lip` and normal bound `kolmogorovDistToStdNormal_add_le`.
- **Lemma 6.5**: `abs_log_one_add_sub_add_sq_div_two_le`, giving
  $|\log(1 + u) - u + u^2 / 2| \le |u|^3$ on $[-1/2, 1/2]$.
- **Theorem 6.2**:
  Part (i) `isDiluting_iff_tendsto_lrPushforwardMeasure`,
  Part (ii) `isPersistent_iff_exists_subseq_tendsto_ne_dirac` (via Prokhorov compactness), and
  Part (iv) `exists_chiSq_ge_of_isPersistent`.

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  Section 6, lines 1024–1350 and 1570–1635.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Finset
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2603_18080

/-! ### Section 6 Setup: Probability Measure Helpers and Diluting vs. Persistent Families -/

section SetupAndDefinitions

/-- Explicit Berry–Esseen constant from the quantitative i.i.d. Berry–Esseen theorem. -/
def berryEsseenConst : ℝ := 27

/-- Unfolding formula for `berryEsseenConst`. -/
lemma berryEsseenConst_def : berryEsseenConst = 27 := by rfl

/-- Positivity of `berryEsseenConst`. -/
lemma berryEsseenConst_pos : 0 < berryEsseenConst := by
  rw [berryEsseenConst_def]
  norm_num

/-- Kolmogorov distance from the law of `X` under `P` to the standard normal distribution
$\mathcal{N}(0, 1)$. -/
noncomputable def kolmogorovDistToStdNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦ |P.real {ω | X ω ≤ t} - stdNormalCdf t|)

/-- Unfolding formula for `kolmogorovDistToStdNormal`. -/
lemma kolmogorovDistToStdNormal_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) :
    kolmogorovDistToStdNormal P X =
      sSup (Set.range fun t : ℝ ↦ |P.real {ω | X ω ≤ t} - stdNormalCdf t|) := by
  rfl

/-- Package a measure carrying `IsProbabilityMeasure` as an element of `ProbabilityMeasure`. -/
noncomputable def toProbMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : ProbabilityMeasure α :=
  ⟨μ, inferInstance⟩

/-- Unfolding formula for `toProbMeasure`. -/
lemma toProbMeasure_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    toProbMeasure μ = ⟨μ, inferInstance⟩ := by
  rfl

/-- Underlying measure of `toProbMeasure μ`. -/
@[simp, grind =]
lemma toProbMeasure_toMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ((toProbMeasure μ : ProbabilityMeasure α) : Measure α) = μ := by
  rfl

/-- Dirac probability measure at a point `x` as an element of `ProbabilityMeasure`. -/
noncomputable def diracProbMeasure {α : Type*} [MeasurableSpace α] (x : α) :
    ProbabilityMeasure α :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

/-- Unfolding formula for `diracProbMeasure`. -/
lemma diracProbMeasure_def {α : Type*} [MeasurableSpace α] (x : α) :
    diracProbMeasure x = ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩ := by
  rfl

/-- Underlying measure of `diracProbMeasure x`. -/
@[simp, grind =]
lemma diracProbMeasure_toMeasure {α : Type*} [MeasurableSpace α] (x : α) :
    ((diracProbMeasure x : ProbabilityMeasure α) : Measure α) = Measure.dirac x := by
  rfl

/-- Integrating a real-valued function against `diracProbMeasure x` evaluates it at `x`. -/
lemma integral_diracProbMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x : α) (f : α → ℝ) :
    ∫ r, f r ∂((diracProbMeasure x : ProbabilityMeasure α) : Measure α) = f x := by
  rw [diracProbMeasure_toMeasure, integral_dirac]

/-- An indexed family of channels $\{W_d\}$ is *diluting* if its worst-case pairwise Pearson
chi-square divergence tends to $0$ as $d \to \infty$. -/
def IsDiluting {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] (W : ∀ d, X d → Y d → ℝ) : Prop :=
  Tendsto (fun d ↦ maxPairwiseChiSq (W d)) atTop (𝓝 0)

/-- Unfolding formula for `IsDiluting`. -/
lemma isDiluting_def {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] (W : ∀ d, X d → Y d → ℝ) :
    IsDiluting W = Tendsto (fun d ↦ maxPairwiseChiSq (W d)) atTop (𝓝 0) := by
  rfl

/-- Characterization of `IsDiluting`. -/
@[simp, grind =]
lemma isDiluting_iff {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] {W : ∀ d, X d → Y d → ℝ} :
    IsDiluting W ↔ Tendsto (fun d ↦ maxPairwiseChiSq (W d)) atTop (𝓝 0) := by
  rfl

/-- An indexed family of channels $\{W_d\}$ is *persistent* if the limit superior of its
worst-case pairwise Pearson chi-square divergence is strictly positive. -/
def IsPersistent {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] (W : ∀ d, X d → Y d → ℝ) : Prop :=
  0 < Filter.limsup (fun d ↦ maxPairwiseChiSq (W d)) atTop

/-- Unfolding formula for `IsPersistent`. -/
lemma isPersistent_def {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] (W : ∀ d, X d → Y d → ℝ) :
    IsPersistent W = (0 < Filter.limsup (fun d ↦ maxPairwiseChiSq (W d)) atTop) := by
  rfl

/-- Characterization of `IsPersistent`. -/
@[simp, grind =]
lemma isPersistent_iff {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] {W : ∀ d, X d → Y d → ℝ} :
    IsPersistent W ↔ 0 < Filter.limsup (fun d ↦ maxPairwiseChiSq (W d)) atTop := by
  rfl

private lemma nonempty_output_of_isLDP {X Y : Type*} [Nonempty X] [Fintype Y]
    {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) : Nonempty Y := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hsum := hW.isDiscreteMarkovKernel.sum_eq_one x
  simp at hsum

private lemma nonneg_of_isLDP_family {X Y : ℕ → Type*} [∀ d, Nontrivial (X d)]
    [∀ d, Fintype (Y d)] {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d)) : 0 ≤ ε₀ := by
  have hne : Nonempty (Y 0) := nonempty_output_of_isLDP (hW 0)
  exact @nonneg_of_isLDP (X 0) (Y 0) _ _ hne (W 0) ε₀ (hW 0) (hpos 0)

private lemma isBoundedUnder_le_maxPairwiseChiSq {X Y : ℕ → Type*}
    [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)] [∀ d, Fintype (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d)) :
    atTop.IsBoundedUnder (· ≤ ·) (fun d : ℕ ↦ maxPairwiseChiSq (W d)) :=
  ⟨(Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀,
    Filter.eventually_map.mpr (Eventually.of_forall fun d : ℕ ↦
      maxPairwiseChiSq_le_of_isLDP (hW d) (hpos d))⟩

private lemma isBoundedUnder_ge_maxPairwiseChiSq {X Y : ℕ → Type*}
    [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)] [∀ d, Fintype (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ} (hW : ∀ d, IsLDP (W d) ε₀) :
    atTop.IsBoundedUnder (· ≥ ·) (fun d : ℕ ↦ maxPairwiseChiSq (W d)) :=
  ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun d : ℕ ↦
    maxPairwiseChiSq_nonneg (hW d).isDiscreteMarkovKernel)⟩

/-- A pure-LDP channel family is persistent if and only if its worst-case pairwise chi-square
divergence stays bounded below by some positive constant along a subsequence. -/
theorem isPersistent_iff_exists_strictMono {X Y : ℕ → Type*}
    [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)] [∀ d, Fintype (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d)) :
    IsPersistent W ↔
      ∃ c > 0, ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∀ m, c ≤ maxPairwiseChiSq (W (φ m)) := by
  have hle := isBoundedUnder_le_maxPairwiseChiSq hW hpos
  have hge := isBoundedUnder_ge_maxPairwiseChiSq hW
  have hco : atTop.IsCoboundedUnder (· ≤ ·) (fun d : ℕ ↦ maxPairwiseChiSq (W d)) :=
    hge.isCoboundedUnder_le
  rw [isPersistent_iff]
  constructor
  · intro hlim
    set c : ℝ := Filter.limsup (fun d : ℕ ↦ maxPairwiseChiSq (W d)) atTop / 2
    have hc_pos : 0 < c := half_pos hlim
    have hc_lt : c < Filter.limsup (fun d : ℕ ↦ maxPairwiseChiSq (W d)) atTop :=
      half_lt_self hlim
    obtain ⟨φ, hφ_mono, hφ_lt⟩ :=
      extraction_of_frequently_atTop (frequently_lt_of_lt_limsup hco hc_lt)
    exact ⟨c, hc_pos, φ, hφ_mono, fun m ↦ (hφ_lt m).le⟩
  · rintro ⟨c, hc_pos, φ, hφ_mono, hφ_le⟩
    have hfreq : ∃ᶠ d in atTop, c ≤ maxPairwiseChiSq (W d) := by
      rw [frequently_atTop]
      intro N
      obtain ⟨m, hm⟩ := (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop N)).exists
      exact ⟨φ m, hm, hφ_le m⟩
    exact hc_pos.trans_le (le_limsup_of_frequently_le hfreq hle)

/-- Under pure LDP and full support, persistence is the exact logical negation of dilution. -/
theorem isPersistent_iff_not_isDiluting {X Y : ℕ → Type*}
    [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)] [∀ d, Fintype (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d)) :
    IsPersistent W ↔ ¬ IsDiluting W := by
  rw [isPersistent_iff, isDiluting_iff]
  have hle := isBoundedUnder_le_maxPairwiseChiSq hW hpos
  have hge := isBoundedUnder_ge_maxPairwiseChiSq hW
  constructor
  · intro hpos_lim htend
    rw [htend.limsup_eq] at hpos_lim
    exact lt_irrefl 0 hpos_lim
  · intro hnot_tend
    by_contra hle_lim
    rw [not_lt] at hle_lim
    have h0_inf : 0 ≤ Filter.liminf (fun d : ℕ ↦ maxPairwiseChiSq (W d)) atTop :=
      le_liminf_of_le hle.isCoboundedUnder_ge
        (Eventually.of_forall fun d ↦ maxPairwiseChiSq_nonneg (hW d).isDiscreteMarkovKernel)
    exact hnot_tend (tendsto_of_le_liminf_of_limsup_le h0_inf hle_lim hle hge)

/-- Under pure LDP and full support, dilution is equivalent to non-persistence. -/
theorem isDiluting_iff_not_isPersistent {X Y : ℕ → Type*}
    [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)] [∀ d, Fintype (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d)) :
    IsDiluting W ↔ ¬ IsPersistent W := by
  rw [isPersistent_iff_not_isDiluting hW hpos, not_not]

end SetupAndDefinitions

/-! ### Lemma 6.3: Classical Berry–Esseen Inequality -/

section ClassicalBerryEsseen

/-- Quantitative i.i.d. Berry–Esseen bound with the explicit constant `berryEsseenConst = 27`,
expressed in terms of `stdNormalCdf`. -/
theorem classical_berry_esseen_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) :
    sSup (Set.range fun t : ℝ ↦
        |P.real {ω | (∑ j ∈ Finset.range n, X j ω) / (√Var[X 0; P] * √(n : ℝ)) ≤ t} -
          stdNormalCdf t|) ≤
      berryEsseenConst * (∫ ω, |X 0 ω| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) := by
  have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind hident hint3 hvar hn
  have hmean' : P[X 0] = 0 := hmean
  simp_rw [hmean', sub_zero] at hbe
  have hrange :
      (Set.range fun t : ℝ ↦
        |P.real {ω | (∑ j ∈ Finset.range n, X j ω) / (√Var[X 0; P] * √(n : ℝ)) ≤ t} -
          stdNormalCdf t|) =
      Set.range fun t : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ t} -
          cdf (gaussianReal 0 1) t| := by
    congr 1
    ext t
    simp_rw [← stdNormalCdf_def, div_eq_inv_mul]
  rw [hrange, berryEsseenConst_def]
  exact hbe

/-- Quantitative i.i.d. Berry–Esseen bound packaged with `kolmogorovDistToStdNormal`. -/
theorem kolmogorovDistToStdNormal_sum_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) :
    kolmogorovDistToStdNormal P
        (fun ω ↦ (∑ j ∈ Finset.range n, X j ω) / (√Var[X 0; P] * √(n : ℝ))) ≤
      berryEsseenConst * (∫ ω, |X 0 ω| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) := by
  rw [kolmogorovDistToStdNormal_def]
  exact classical_berry_esseen_le hind hident hint3 hmean hvar hn

/-- **Classical Berry–Esseen inequality**: there exists an absolute positive constant
$C_{\mathrm{BE}}$ bounding the Kolmogorov distance between the standardized sum of centered
i.i.d. random variables with finite third absolute moment and positive variance and the
standard normal distribution. -/
theorem classical_berry_esseen :
    ∃ C_BE : ℝ, 0 < C_BE ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {n : ℕ},
        iIndepFun X P → (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        Integrable (fun ω ↦ |X 0 ω| ^ 3) P → ∫ ω, X 0 ω ∂P = 0 →
        0 < Var[X 0; P] → 1 ≤ n →
        sSup (Set.range fun t : ℝ ↦
          |P.real {ω | (∑ j ∈ Finset.range n, X j ω) / (√Var[X 0; P] * √(n : ℝ)) ≤ t} -
            stdNormalCdf t|) ≤
          C_BE * (∫ ω, |X 0 ω| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) :=
  ⟨berryEsseenConst, berryEsseenConst_pos, fun hind hident hint3 hmean hvar hn ↦
    classical_berry_esseen_le hind hident hint3 hmean hvar hn⟩

end ClassicalBerryEsseen

/-! ### Lemma 6.4: Kolmogorov Perturbation by a Bounded Shift -/

section BoundedPerturbation

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B : Set Ω} (h : A ≤ᵐ[P] B) :
    P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P B) (measure_mono_ae h)

private lemma pointwise_perturb_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} {F : ℝ → ℝ} {M η C : ℝ}
    (hlip : ∀ a b, a ≤ b → F b - F a ≤ M * (b - a))
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hY : ∀ᵐ ω ∂P, |Y ω| ≤ η)
    (hC : ∀ u : ℝ, |P.real {ω | X ω ≤ u} - F u| ≤ C) (t : ℝ) :
    |P.real {ω | X ω + Y ω ≤ t} - F t| ≤ C + 2 * M * η := by
  have hsub1 : {ω | X ω ≤ t - η} ≤ᵐ[P] {ω | X ω + Y ω ≤ t} := by
    filter_upwards [hY] with ω hω hX
    exact show X ω + Y ω ≤ t from by linarith [(abs_le.mp hω).2, show X ω ≤ t - η from hX]
  have hsub2 : {ω | X ω + Y ω ≤ t} ≤ᵐ[P] {ω | X ω ≤ t + η} := by
    filter_upwards [hY] with ω hω hXY
    exact show X ω ≤ t + η from by linarith [(abs_le.mp hω).1, show X ω + Y ω ≤ t from hXY]
  have hm1 : P.real {ω | X ω ≤ t - η} ≤ P.real {ω | X ω + Y ω ≤ t} :=
    measureReal_mono_ae hsub1
  have hm2 : P.real {ω | X ω + Y ω ≤ t} ≤ P.real {ω | X ω ≤ t + η} :=
    measureReal_mono_ae hsub2
  have hF1 : F t - F (t - η) ≤ M * η := by
    simpa [sub_sub_cancel] using hlip (t - η) t (sub_le_self t hη)
  have hF2 : F (t + η) - F t ≤ M * η := by
    simpa [add_sub_cancel_left] using hlip t (t + η) (le_add_of_nonneg_right hη)
  have hC1 : |P.real {ω | X ω ≤ t - η} - F (t - η)| ≤ C := hC (t - η)
  have hC2 : |P.real {ω | X ω ≤ t + η} - F (t + η)| ≤ C := hC (t + η)
  have hMη : 0 ≤ M * η := mul_nonneg hM hη
  rw [abs_le] at hC1 hC2 ⊢
  constructor <;> linarith

/-- **Kolmogorov perturbation by a bounded shift**: if $F : \mathbb{R} \to \mathbb{R}$ satisfies
`∀ a b, a ≤ b → F b - F a ≤ M * (b - a)` with `0 ≤ M`, and $|Y| \le \eta$ almost surely with
$0 \le \eta$, then shifting $X$ by $Y$ changes the Kolmogorov distance to $F$ by at most
$2 M \eta$. -/
theorem sSup_abs_measureReal_add_le_of_lip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} {F : ℝ → ℝ} {M η : ℝ}
    (hlip : ∀ a b, a ≤ b → F b - F a ≤ M * (b - a))
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hY : ∀ᵐ ω ∂P, |Y ω| ≤ η) :
    sSup (Set.range fun t : ℝ ↦ |P.real {ω | X ω + Y ω ≤ t} - F t|) ≤
      sSup (Set.range fun t : ℝ ↦ |P.real {ω | X ω ≤ t} - F t|) + 2 * M * η := by
  let S₁ : Set ℝ := Set.range fun t : ℝ ↦ |P.real {ω | X ω ≤ t} - F t|
  let S₂ : Set ℝ := Set.range fun t : ℝ ↦ |P.real {ω | X ω + Y ω ≤ t} - F t|
  change sSup S₂ ≤ sSup S₁ + 2 * M * η
  by_cases hbdd₁ : BddAbove S₁
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact pointwise_perturb_abs_le hlip hM hη hY
      (fun u ↦ le_csSup hbdd₁ ⟨u, rfl⟩) t
  · have hnot_bdd₂ : ¬ BddAbove S₂ := by
      intro hbdd₂
      apply hbdd₁
      refine ⟨sSup S₂ + 2 * M * η, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hnegY : ∀ᵐ ω ∂P, |-Y ω| ≤ η := hY.mono fun ω hω ↦ by simpa [abs_neg] using hω
      have heq : (fun ω ↦ (X ω + Y ω) + (-Y ω)) = X := by
        ext ω
        ring
      have hpt := pointwise_perturb_abs_le (X := fun ω ↦ X ω + Y ω) (Y := fun ω ↦ -Y ω)
        hlip hM hη hnegY (fun u ↦ le_csSup hbdd₂ ⟨u, rfl⟩) t
      simpa [heq] using hpt
    rw [Real.sSup_of_not_bddAbove hnot_bdd₂, Real.sSup_of_not_bddAbove hbdd₁, zero_add]
    positivity

/-- The standard normal CDF takes values in `[0, 1]`. -/
lemma stdNormalCdf_mem_Icc (t : ℝ) : stdNormalCdf t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [stdNormalCdf_def]
  exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

/-- The standard normal CDF satisfies `stdNormalCdf b - stdNormalCdf a ≤ (√(2 * π))⁻¹ * (b - a)`
for `a ≤ b`. -/
theorem stdNormalCdf_sub_le {a b : ℝ} (hab : a ≤ b) :
    stdNormalCdf b - stdNormalCdf a ≤ (√(2 * Real.pi))⁻¹ * (b - a) := by
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt stdNormalCdf (gaussianPDFReal 0 1 x) (Set.Icc a b) x := by
    intro x _
    have hd := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    have hfun : cdf (gaussianReal 0 1) = stdNormalCdf := funext fun t ↦ (stdNormalCdf_def t).symm
    rw [hfun] at hd
    exact hd.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc a b, ‖gaussianPDFReal 0 1 x‖ ≤ (√(2 * Real.pi))⁻¹ := by
    intro x _
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
      TauCeti.Probability.gaussianPDFReal_zero_one]
    refine mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg x) two_pos.le))
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.mpr hab)] at hmvt
  exact (le_abs_self _).trans hmvt

/-- **Standard normal Kolmogorov perturbation**: if $|Y| \le \eta$ almost surely ($0 \le \eta$),
then $d_K(X + Y, \mathcal{N}(0, 1)) \le d_K(X, \mathcal{N}(0, 1)) + \sqrt{2 / \pi}\,\eta$. -/
theorem kolmogorovDistToStdNormal_add_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} {η : ℝ} (hη : 0 ≤ η) (hY : ∀ᵐ ω ∂P, |Y ω| ≤ η) :
    kolmogorovDistToStdNormal P (fun ω ↦ X ω + Y ω) ≤
      kolmogorovDistToStdNormal P X + √(2 / Real.pi) * η := by
  have hM : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hgen := sSup_abs_measureReal_add_le_of_lip (X := X) (Y := Y)
    (fun a b hab ↦ stdNormalCdf_sub_le hab) hM hη hY
  have hconst : 2 * (√(2 * Real.pi))⁻¹ = √(2 / Real.pi) := by
    have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_div two_pos.le, mul_inv]
    calc
      2 * ((√2)⁻¹ * (√Real.pi)⁻¹)
          = (√2 * √2) * ((√2)⁻¹ * (√Real.pi)⁻¹) := by rw [Real.mul_self_sqrt two_pos.le]
      _ = √2 / √Real.pi := by field_simp [h2.ne']
  rw [kolmogorovDistToStdNormal_def, kolmogorovDistToStdNormal_def]
  calc
    sSup (Set.range fun t : ℝ ↦ |P.real {ω | X ω + Y ω ≤ t} - stdNormalCdf t|)
        ≤ sSup (Set.range fun t : ℝ ↦ |P.real {ω | X ω ≤ t} - stdNormalCdf t|) +
            2 * (√(2 * Real.pi))⁻¹ * η := hgen
    _ = sSup (Set.range fun t : ℝ ↦ |P.real {ω | X ω ≤ t} - stdNormalCdf t|) +
          √(2 / Real.pi) * η := by rw [hconst]

end BoundedPerturbation

/-! ### Lemma 6.5: Quadratic Logarithmic Remainder -/

section QuadraticLogRemainder

/-- **Quadratic logarithmic remainder**: for every $u \in [-1/2, 1/2]$,
$|\log(1 + u) - u + u^2 / 2| \le |u|^3$. -/
theorem abs_log_one_add_sub_add_sq_div_two_le {u : ℝ}
    (hu : u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    |Real.log (1 + u) - u + u ^ 2 / 2| ≤ |u| ^ 3 := by
  let B : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * t ^ 3
  have hB : ∀ t : ℝ, HasDerivAt B (2 * t ^ 2) t := fun t ↦ by
    convert (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ) using 1
    ring
  have hsq : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    ring
  rcases le_or_gt 0 u with hu_nn | hu_neg
  · let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
    have hcont : ContinuousOn g (Set.Icc 0 u) :=
      ((Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun t ht ↦ by change 1 + t ≠ 0; linarith [ht.1]).sub continuousOn_id).add
        ((continuousOn_id.pow 2).div_const 2)
    have hderiv : ∀ t ∈ Set.Ico 0 u, HasDerivWithinAt g (t ^ 2 / (1 + t)) (Set.Ici t) t := by
      intro t ht
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have hd : HasDerivAt g (1 / (1 + t) - 1 + t) t :=
        ((((hasDerivAt_id t).const_add 1).log hpos.ne').sub (hasDerivAt_id t)).add (hsq t)
      have heq : 1 / (1 + t) - 1 + t = t ^ 2 / (1 + t) := by field_simp [hpos.ne']; ring
      exact (heq ▸ hd).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico 0 u, ‖t ^ 2 / (1 + t)‖ ≤ 2 * t ^ 2 := by
      intro t ht
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg t) (by linarith [ht.1]))]
      have hle : t ^ 2 / (1 + t) ≤ t ^ 2 / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) (by linarith [ht.1])
      linarith
    have hm := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      hcont hderiv (by simp [g, B]) hB hbound (Set.right_mem_Icc.mpr hu_nn)
    rw [Real.norm_eq_abs] at hm
    have hcube : (2 / 3 : ℝ) * u ^ 3 ≤ |u| ^ 3 := by
      rw [abs_of_nonneg hu_nn]
      linarith [pow_nonneg hu_nn 3]
    exact hm.trans hcube
  · let v : ℝ := -u
    have hv_nn : 0 ≤ v := neg_nonneg.mpr hu_neg.le
    have hv_le : v ≤ 1 / 2 := by dsimp [v]; linarith [hu.1]
    let h : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
    have hcont : ContinuousOn h (Set.Icc 0 v) :=
      ((Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ by change 1 - t ≠ 0; linarith [ht.2, hv_le]).add continuousOn_id).add
        ((continuousOn_id.pow 2).div_const 2)
    have hderiv : ∀ t ∈ Set.Ico 0 v,
        HasDerivWithinAt h (-(t ^ 2 / (1 - t))) (Set.Ici t) t := by
      intro t ht
      have hpos : 0 < 1 - t := by linarith [ht.2.le, hv_le]
      have hd : HasDerivAt h ((-1) / (1 - t) + 1 + t) t :=
        ((((hasDerivAt_id t).const_sub (1 : ℝ)).log hpos.ne').add (hasDerivAt_id t)).add (hsq t)
      have heq : (-1) / (1 - t) + 1 + t = -(t ^ 2 / (1 - t)) := by
        field_simp [hpos.ne']; ring
      exact (heq ▸ hd).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico 0 v, ‖-(t ^ 2 / (1 - t))‖ ≤ 2 * t ^ 2 := by
      intro t ht
      rw [norm_neg, Real.norm_of_nonneg (div_nonneg (sq_nonneg t) (by linarith [ht.2.le, hv_le]))]
      have hle : t ^ 2 / (1 - t) ≤ t ^ 2 / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) (by linarith [ht.2.le, hv_le])
      linarith
    have hm := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      hcont hderiv (by simp [h, B]) hB hbound (Set.right_mem_Icc.mpr hv_nn)
    have hval : h v = Real.log (1 + u) - u + u ^ 2 / 2 := by
      dsimp only [h, v]
      rw [sub_neg_eq_add, neg_sq, ← sub_eq_add_neg]
    rw [hval, Real.norm_eq_abs] at hm
    have hcube : (2 / 3 : ℝ) * v ^ 3 ≤ |u| ^ 3 := by
      rw [abs_of_neg hu_neg]
      linarith [pow_nonneg hv_nn 3]
    exact hm.trans hcube

end QuadraticLogRemainder

/-! ### Theorem 6.2 Parts (i), (ii), and (iv): Sharp Dichotomy by LR-Law Collapse -/

section DichotomyTheorem

private def clampReal (a b r : ℝ) : ℝ :=
  max a (min b r)

private lemma clampReal_eq_self {a b r : ℝ} (hr : r ∈ Set.Icc a b) : clampReal a b r = r := by
  simp [clampReal, min_eq_right hr.2, max_eq_right hr.1]

private lemma clampReal_mem_Icc {a b : ℝ} (hab : a ≤ b) (r : ℝ) :
    clampReal a b r ∈ Set.Icc a b := by
  refine ⟨le_max_left a _, max_le hab (min_le_left b r)⟩

private lemma continuous_clampedSqSubOne (a b : ℝ) :
    Continuous fun r ↦ (clampReal a b r - 1) ^ 2 :=
  ((continuous_const.max (continuous_const.min continuous_id)).sub continuous_const).pow 2

private noncomputable def clampedSqSubOne {a b : ℝ} (hab : a ≤ b) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun r ↦ (clampReal a b r - 1) ^ 2, continuous_clampedSqSubOne a b⟩
    (max ((a - 1) ^ 2) ((b - 1) ^ 2))
    fun x y ↦ by
      have hbound (z : ℝ) (hz : z ∈ Set.Icc a b) :
          (z - 1) ^ 2 ≤ max ((a - 1) ^ 2) ((b - 1) ^ 2) := by
        by_cases hz1 : 0 ≤ z - 1
        · exact le_max_of_le_right (by nlinarith [hz.2])
        · exact le_max_of_le_left (by nlinarith [hz.1])
      have hfx := hbound (clampReal a b x) (clampReal_mem_Icc hab x)
      have hfy := hbound (clampReal a b y) (clampReal_mem_Icc hab y)
      have hnn_x : 0 ≤ (clampReal a b x - 1) ^ 2 := sq_nonneg _
      have hnn_y : 0 ≤ (clampReal a b y - 1) ^ 2 := sq_nonneg _
      rw [Real.dist_eq, abs_le]
      simp only [ContinuousMap.coe_mk]
      constructor <;> linarith

private lemma clampedSqSubOne_apply {a b : ℝ} (hab : a ≤ b) (r : ℝ) :
    clampedSqSubOne hab r = (clampReal a b r - 1) ^ 2 := rfl

private lemma integrable_bcf {μ : Measure ℝ} [IsFiniteMeasure μ] (f : ℝ →ᵇ ℝ) :
    Integrable (fun r : ℝ ↦ f r) μ :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all _ fun r ↦ f.norm_coe_le_norm r)

/-- For any $\varepsilon_0$-LDP channel with full support, the pairwise likelihood-ratio
pushforward law $\nu_{ab} = P^a \circ w_{ab}^{-1}$ vanishes outside
$[e^{-\varepsilon_0}, e^{\varepsilon_0}]$. -/
theorem lrPushforwardMeasure_Icc_compl_eq_zero {X Y : Type*} [Fintype Y]
    {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) (hpos : HasFullSupport W) (a b : X) :
    lrPushforwardMeasure W hW.isDiscreteMarkovKernel a b
      (Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀))ᶜ = 0 := by
  let _ : MeasurableSpace (Finset.univ : Finset Y) := ⊤
  rw [lrPushforwardMeasure_def, Measure.map_apply (measurable_of_finite _)
    measurableSet_Icc.compl]
  have hempty : (fun y : (Finset.univ : Finset Y) ↦ pairwiseLR W a b y.1) ⁻¹'
      (Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀))ᶜ = ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact pairwiseLR_mem_Icc_of_isLDP hW hpos a b y.1
  rw [hempty, measure_empty]

private lemma isCompact_probabilityMeasure_Icc (a b : ℝ) :
    IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) (Set.Icc a b)ᶜ = 0} := by
  let K : Set ℝ := Set.Icc a b
  let S : Set (ProbabilityMeasure ℝ) := {ν | (ν : Measure ℝ) Kᶜ = 0}
  change IsCompact S
  rw [(ProbabilityMeasure.toFiniteMeasure_isEmbedding ℝ).isCompact_iff]
  have himage : ProbabilityMeasure.toFiniteMeasure '' S =
      {μ : FiniteMeasure ℝ | μ.mass ≤ 1 ∧ μ Kᶜ = 0} ∩ {μ : FiniteMeasure ℝ | μ.mass = 1} := by
    ext μ
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨ν, hνK, rfl⟩
      refine ⟨⟨le_of_eq ν.mass_toFiniteMeasure, ?_⟩, ν.mass_toFiniteMeasure⟩
      rwa [FiniteMeasure.null_iff_toMeasure_null,
        ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
    · rintro ⟨⟨_, hμK⟩, hμ1⟩
      have hrange : μ ∈ Set.range (ProbabilityMeasure.toFiniteMeasure :
          ProbabilityMeasure ℝ → FiniteMeasure ℝ) :=
        (ProbabilityMeasure.range_toFiniteMeasure (Ω := ℝ)).symm ▸ hμ1
      rcases hrange with ⟨ν, rfl⟩
      refine ⟨ν, ?_, rfl⟩
      rwa [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        ← FiniteMeasure.null_iff_toMeasure_null]
  rw [himage]
  exact (isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))

private lemma integral_sq_sub_one_eq_integral_clamped {a b : ℝ} (hab : a ≤ b)
    {μ : Measure ℝ} (hμ : μ (Set.Icc a b)ᶜ = 0) :
    ∫ r, (r - 1) ^ 2 ∂μ = ∫ r, clampedSqSubOne hab r ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ] with r hr
  rw [clampedSqSubOne_apply, clampReal_eq_self hr]

private lemma integrable_sq_sub_one_of_Icc_compl_eq_zero {a b : ℝ} (hab : a ≤ b)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Set.Icc a b)ᶜ = 0) :
    Integrable (fun r : ℝ ↦ (r - 1) ^ 2) μ := by
  refine (integrable_bcf (clampedSqSubOne hab)).congr ?_
  filter_upwards [ae_iff.mpr hμ] with r hr
  rw [clampedSqSubOne_apply, clampReal_eq_self hr]

private lemma tendsto_integral_sq_sub_one_of_tendsto_probabilityMeasure {a b : ℝ} (hab : a ≤ b)
    {νs : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto νs atTop (𝓝 ν))
    (hνs : ∀ m, (νs m : Measure ℝ) (Set.Icc a b)ᶜ = 0)
    (hν : (ν : Measure ℝ) (Set.Icc a b)ᶜ = 0) :
    Tendsto (fun m ↦ ∫ r, (r - 1) ^ 2 ∂(νs m : Measure ℝ)) atTop
      (𝓝 (∫ r, (r - 1) ^ 2 ∂(ν : Measure ℝ))) := by
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (clampedSqSubOne hab)
  have hcongr : (fun m ↦ ∫ r, (r - 1) ^ 2 ∂(νs m : Measure ℝ)) =
      fun m ↦ ∫ r, clampedSqSubOne hab r ∂(νs m : Measure ℝ) :=
    funext fun m ↦ integral_sq_sub_one_eq_integral_clamped hab (hνs m)
  rw [hcongr, integral_sq_sub_one_eq_integral_clamped hab hν]
  exact ht

private lemma eq_dirac_of_compl_singleton_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ({1} : Set ℝ)ᶜ = 0) : μ = Measure.dirac 1 := by
  ext s hs
  by_cases h1 : (1 : ℝ) ∈ s
  · have hsc : μ sᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr h1)) hμ
    have hprob := prob_compl_eq_one_sub (μ := μ) hs
    rw [hsc] at hprob
    have hmu1 : μ s = 1 := le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hprob.symm)
    rw [hmu1, Measure.dirac_apply' _ hs, Set.indicator_of_mem h1, Pi.one_apply]
  · have hms : μ s = 0 := measure_mono_null (Set.subset_compl_singleton_iff.mpr h1) hμ
    rw [hms, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h1]

private lemma integral_sq_sub_one_pos_of_ne_dirac {a b : ℝ} (hab : a ≤ b)
    {ν : ProbabilityMeasure ℝ} (hνK : (ν : Measure ℝ) (Set.Icc a b)ᶜ = 0)
    (hne : ν ≠ diracProbMeasure 1) :
    0 < ∫ r, (r - 1) ^ 2 ∂(ν : Measure ℝ) := by
  refine lt_of_le_of_ne (integral_nonneg fun r ↦ sq_nonneg (r - 1)) fun hzero ↦ hne ?_
  have hint := integrable_sq_sub_one_of_Icc_compl_eq_zero hab hνK
  have hae_zero : ∀ᵐ r ∂(ν : Measure ℝ), (r - 1) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun r ↦ sq_nonneg _) hint).mp hzero.symm
  have hae_one : ∀ᵐ r ∂(ν : Measure ℝ), r = 1 :=
    hae_zero.mono fun r hr ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hr)
  exact ProbabilityMeasure.toMeasure_injective
    (eq_dirac_of_compl_singleton_eq_zero (ae_iff.mp hae_one))

/-- Forward implication of Theorem 6.2(i): if a channel family is diluting, then along every
sequence of pairs $(a_d, b_d)$ the pairwise likelihood-ratio laws converge weakly to
$\delta_1$. -/
theorem tendsto_lrPushforwardMeasure_of_isDiluting {X Y : ℕ → Type*}
    [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)] [∀ d, Fintype (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (hdil : IsDiluting W) (a b : ∀ d, X d) (hab : ∀ d, a d ≠ b d) :
    Tendsto (fun d ↦
      toProbMeasure (lrPushforwardMeasure (W d) (hW d).isDiscreteMarkovKernel (a d) (b d)))
      atTop (𝓝 (diracProbMeasure 1)) := by
  have hε₀ : 0 ≤ ε₀ := nonneg_of_isLDP_family hW hpos
  have hexp_le : Real.exp (-ε₀) ≤ Real.exp ε₀ := Real.exp_le_exp.mpr (by linarith)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [integral_diracProbMeasure, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := (1 : ℝ))) (ε / 2) (half_pos hε)
  have hC_lim : Tendsto (fun d ↦ (2 * ‖f‖ / δ ^ 2) * maxPairwiseChiSq (W d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdil.const_mul (2 * ‖f‖ / δ ^ 2)
  obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp hC_lim) (ε / 2) (half_pos hε)
  refine ⟨D, fun d hd ↦ ?_⟩
  let μ := lrPushforwardMeasure (W d) (hW d).isDiscreteMarkovKernel (a d) (b d)
  have hf_int : Integrable (fun r : ℝ ↦ f r) μ := integrable_bcf f
  have hsq_int : Integrable (fun r : ℝ ↦ (r - 1) ^ 2) μ :=
    integrable_sq_sub_one_of_Icc_compl_eq_zero hexp_le
      (lrPushforwardMeasure_Icc_compl_eq_zero (hW d) (hpos d) (a d) (b d))
  have hpt : ∀ r : ℝ, |f r - f 1| ≤ ε / 2 + (2 * ‖f‖ / δ ^ 2) * (r - 1) ^ 2 := by
    intro r
    by_cases hlt : |r - 1| < δ
    · have hf1 : |f r - f 1| < ε / 2 := by simpa [Real.dist_eq] using hδ hlt
      linarith [show 0 ≤ (2 * ‖f‖ / δ ^ 2) * (r - 1) ^ 2 by positivity]
    · rw [not_lt] at hlt
      have hdiv : 1 ≤ (r - 1) ^ 2 / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ_pos), ← sq_abs (r - 1)]
        exact pow_le_pow_left₀ hδ_pos.le hlt 2
      have hf2 : |f r - f 1| ≤ 2 * ‖f‖ := by
        rw [← Real.norm_eq_abs, two_mul]
        exact (norm_sub_le (f r) (f 1)).trans
          (add_le_add (f.norm_coe_le_norm r) (f.norm_coe_le_norm 1))
      have hmul : 2 * ‖f‖ ≤ (2 * ‖f‖ / δ ^ 2) * (r - 1) ^ 2 := by
        calc
          2 * ‖f‖ = (2 * ‖f‖) * 1 := (mul_one _).symm
          _ ≤ (2 * ‖f‖) * ((r - 1) ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (2 * ‖f‖ / δ ^ 2) * (r - 1) ^ 2 := by ring
      linarith [half_pos hε]
  have hint_sub : ∫ r, (f r - f 1) ∂μ = ∫ r, f r ∂μ - f 1 := by
    rw [integral_sub hf_int (integrable_const (f 1)), integral_const, probReal_univ, one_smul]
  have hle_int : |∫ r, f r ∂μ - f 1| ≤
      ε / 2 + (2 * ‖f‖ / δ ^ 2) * pairwiseChiSq (W d) (a d) (b d) := by
    calc
      |∫ r, f r ∂μ - f 1| = ‖∫ r, (f r - f 1) ∂μ‖ := by rw [← hint_sub, Real.norm_eq_abs]
      _ ≤ ∫ r, |f r - f 1| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun r ↦ f r - f 1)
      _ ≤ ∫ r, (ε / 2 + (2 * ‖f‖ / δ ^ 2) * (r - 1) ^ 2) ∂μ :=
        integral_mono (hf_int.sub (integrable_const _)).abs
          ((integrable_const (ε / 2)).add (hsq_int.const_mul _)) hpt
      _ = ε / 2 + (2 * ‖f‖ / δ ^ 2) * pairwiseChiSq (W d) (a d) (b d) := by
        rw [integral_add (integrable_const _) (hsq_int.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_sq_sub_one_lrPushforwardMeasure (hW d).isDiscreteMarkovKernel
            (hpos d) (a d) (b d)]
  have hDd : (2 * ‖f‖ / δ ^ 2) * maxPairwiseChiSq (W d) < ε / 2 := by
    have := hD d hd
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (maxPairwiseChiSq_nonneg (hW d).isDiscreteMarkovKernel))] at this
  have hmax := pairwiseChiSq_le_maxPairwiseChiSq (W d) (hab d)
  rw [toProbMeasure_toMeasure, Real.dist_eq]
  have hmul_max : (2 * ‖f‖ / δ ^ 2) * pairwiseChiSq (W d) (a d) (b d) ≤
      (2 * ‖f‖ / δ ^ 2) * maxPairwiseChiSq (W d) :=
    mul_le_mul_of_nonneg_left hmax (by positivity)
  linarith

/-- **Sharp dichotomy by LR-law collapse, Part (i)**: a pure-LDP channel family is diluting if
and only if for every sequence of distinct pairs $a_d \neq b_d$, the pairwise likelihood-ratio
laws $\nu_{a_d b_d, d}$ converge weakly to $\delta_1$. -/
theorem isDiluting_iff_tendsto_lrPushforwardMeasure {X Y : ℕ → Type*}
    [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)] [∀ d, Fintype (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d)) :
    IsDiluting W ↔
      ∀ (a b : ∀ d, X d), (∀ d, a d ≠ b d) →
        Tendsto (fun d ↦
          toProbMeasure (lrPushforwardMeasure (W d) (hW d).isDiscreteMarkovKernel (a d) (b d)))
          atTop (𝓝 (diracProbMeasure 1)) := by
  refine ⟨fun hdil a b hab ↦ tendsto_lrPushforwardMeasure_of_isDiluting hW hpos hdil a b hab,
    fun hconv ↦ ?_⟩
  have hε₀ : 0 ≤ ε₀ := nonneg_of_isLDP_family hW hpos
  have hexp_le : Real.exp (-ε₀) ≤ Real.exp ε₀ := Real.exp_le_exp.mpr (by linarith)
  choose a b hab hmax using fun d ↦ exists_eq_maxPairwiseChiSq (W d)
  have hint_lim := tendsto_integral_sq_sub_one_of_tendsto_probabilityMeasure hexp_le
    (hconv a b hab)
    (fun d ↦ by simpa using lrPushforwardMeasure_Icc_compl_eq_zero (hW d) (hpos d) (a d) (b d))
    (by
      have h1 : (1 : ℝ) ∈ Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀) :=
        ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp hε₀⟩
      rw [diracProbMeasure_toMeasure, Measure.dirac_apply' _ measurableSet_Icc.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h1)])
  have hcongr : (fun d ↦ ∫ r, (r - 1) ^ 2 ∂((toProbMeasure (lrPushforwardMeasure (W d)
      (hW d).isDiscreteMarkovKernel (a d) (b d)) : ProbabilityMeasure ℝ) : Measure ℝ)) =
      fun d ↦ maxPairwiseChiSq (W d) := by
    ext d
    rw [toProbMeasure_toMeasure,
      integral_sq_sub_one_lrPushforwardMeasure (hW d).isDiscreteMarkovKernel (hpos d) (a d) (b d),
      hmax d]
  have hdirac_int : ∫ r, (r - 1) ^ 2 ∂((diracProbMeasure (1 : ℝ) :
      ProbabilityMeasure ℝ) : Measure ℝ) = 0 := by
    rw [integral_diracProbMeasure]; norm_num
  rw [hcongr, hdirac_int] at hint_lim
  exact hint_lim

/-- **Sharp dichotomy by LR-law collapse, Part (ii)**: a pure-LDP channel family is persistent if
and only if there exist a subsequence $d_m \to \infty$ and distinct pairs $a_m \neq b_m$ such that
$\nu_{a_m b_m, d_m}$ converges weakly to some probability measure $\nu \neq \delta_1$ supported on
$[e^{-\varepsilon_0}, e^{\varepsilon_0}]$. -/
theorem isPersistent_iff_exists_subseq_tendsto_ne_dirac {X Y : ℕ → Type*}
    [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)] [∀ d, Fintype (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d)) :
    IsPersistent W ↔
      ∃ (φ : ℕ → ℕ) (a b : ∀ m, X (φ m)) (ν : ProbabilityMeasure ℝ),
        StrictMono φ ∧ (∀ m, a m ≠ b m) ∧
        (ν : Measure ℝ) (Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀))ᶜ = 0 ∧
        ν ≠ diracProbMeasure 1 ∧
        Tendsto (fun m ↦
          toProbMeasure (lrPushforwardMeasure (W (φ m))
            (hW (φ m)).isDiscreteMarkovKernel (a m) (b m)))
          atTop (𝓝 ν) := by
  have hε₀ : 0 ≤ ε₀ := nonneg_of_isLDP_family hW hpos
  have hexp_le : Real.exp (-ε₀) ≤ Real.exp ε₀ := Real.exp_le_exp.mpr (by linarith)
  constructor
  · intro hper
    obtain ⟨c, hc_pos, ψ, hψ_mono, hψ_le⟩ :=
      (isPersistent_iff_exists_strictMono hW hpos).mp hper
    choose a₀ b₀ hab₀ hmax₀ using fun m ↦ exists_eq_maxPairwiseChiSq (W (ψ m))
    let μs : ℕ → ProbabilityMeasure ℝ := fun m ↦
      toProbMeasure (lrPushforwardMeasure (W (ψ m))
        (hW (ψ m)).isDiscreteMarkovKernel (a₀ m) (b₀ m))
    have hmem : ∀ m, μs m ∈
        {ν : ProbabilityMeasure ℝ |
          (ν : Measure ℝ) (Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀))ᶜ = 0} :=
      fun m ↦ by simpa [μs] using
        lrPushforwardMeasure_Icc_compl_eq_zero (hW (ψ m)) (hpos (ψ m)) (a₀ m) (b₀ m)
    obtain ⟨ν, hνK, χ, hχ_mono, hlim⟩ :=
      (isCompact_probabilityMeasure_Icc (Real.exp (-ε₀)) (Real.exp ε₀)).tendsto_subseq hmem
    have hint_lim := tendsto_integral_sq_sub_one_of_tendsto_probabilityMeasure hexp_le hlim
      (fun k ↦ hmem (χ k)) hνK
    have hge_c : ∀ k, c ≤ ∫ r, (r - 1) ^ 2 ∂(μs (χ k) : Measure ℝ) := fun k ↦ by
      dsimp [μs]
      rw [toProbMeasure_toMeasure,
        integral_sq_sub_one_lrPushforwardMeasure (hW (ψ (χ k))).isDiscreteMarkovKernel
          (hpos (ψ (χ k))) (a₀ (χ k)) (b₀ (χ k)),
        hmax₀ (χ k)]
      exact hψ_le (χ k)
    have hν_ge : c ≤ ∫ r, (r - 1) ^ 2 ∂(ν : Measure ℝ) :=
      ge_of_tendsto hint_lim (Eventually.of_forall hge_c)
    have hν_ne : ν ≠ diracProbMeasure 1 := by
      intro heq
      rw [heq, integral_diracProbMeasure] at hν_ge
      norm_num at hν_ge
      linarith
    exact ⟨ψ ∘ χ, fun k ↦ a₀ (χ k), fun k ↦ b₀ (χ k), ν,
      hψ_mono.comp hχ_mono, fun k ↦ hab₀ (χ k), hνK, hν_ne, hlim⟩
  · rintro ⟨φ, a, b, ν, hφ_mono, hab, hνK, hν_ne, hlim⟩
    have hν_pos : 0 < ∫ r, (r - 1) ^ 2 ∂(ν : Measure ℝ) :=
      integral_sq_sub_one_pos_of_ne_dirac hexp_le hνK hν_ne
    have hint_lim := tendsto_integral_sq_sub_one_of_tendsto_probabilityMeasure hexp_le hlim
      (fun m ↦ by
        simpa using lrPushforwardMeasure_Icc_compl_eq_zero (hW (φ m)) (hpos (φ m)) (a m) (b m))
      hνK
    have hchi_eq : (fun m ↦ ∫ r, (r - 1) ^ 2 ∂((toProbMeasure (lrPushforwardMeasure (W (φ m))
        (hW (φ m)).isDiscreteMarkovKernel (a m) (b m)) : ProbabilityMeasure ℝ) : Measure ℝ)) =
        fun m ↦ pairwiseChiSq (W (φ m)) (a m) (b m) := by
      ext m
      rw [toProbMeasure_toMeasure,
        integral_sq_sub_one_lrPushforwardMeasure (hW (φ m)).isDiscreteMarkovKernel
          (hpos (φ m)) (a m) (b m)]
    rw [hchi_eq] at hint_lim
    set c : ℝ := (∫ r, (r - 1) ^ 2 ∂(ν : Measure ℝ)) / 2
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.1 hint_lim).1 c (half_lt_self hν_pos))
    exact (isPersistent_iff_exists_strictMono hW hpos).mpr
      ⟨c, half_pos hν_pos, fun k ↦ φ (k + M), fun _ _ hij ↦ hφ_mono (by omega), fun k ↦
        (hM (k + M) (Nat.le_add_left M k)).le.trans
          (pairwiseChiSq_le_maxPairwiseChiSq (W (φ (k + M))) (hab (k + M)))⟩

/-- **Sharp dichotomy by LR-law collapse, Part (iv)**: if a pure-LDP channel family is
persistent, then along a subsequence $d_m \to \infty$ and distinct pairs $a_m \neq b_m$, the
pairwise chi-square divergence stays bounded away from zero ($I_{0, d_m}(a_m, b_m) \ge c > 0$)
and the canonical Gaussian scale satisfies $\mu_{n, d_m}(a_m, b_m) \ge \sqrt{c / n}$. -/
theorem exists_chiSq_ge_of_isPersistent {X Y : ℕ → Type*}
    [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)] [∀ d, Fintype (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (hper : IsPersistent W) :
    ∃ c : ℝ, 0 < c ∧ ∃ (φ : ℕ → ℕ) (a b : ∀ m, X (φ m)),
      StrictMono φ ∧ (∀ m, a m ≠ b m) ∧
      (∀ m, c ≤ pairwiseChiSq (W (φ m)) (a m) (b m)) ∧
      (∀ n m : ℕ, √(c / (n : ℝ)) ≤ canonicalGaussianScale (W (φ m)) n (a m) (b m)) := by
  obtain ⟨c, hc_pos, φ, hφ_mono, hφ_le⟩ := (isPersistent_iff_exists_strictMono hW hpos).mp hper
  choose a b hab hmax using fun m ↦ exists_eq_maxPairwiseChiSq (W (φ m))
  have hchi : ∀ m, c ≤ pairwiseChiSq (W (φ m)) (a m) (b m) := fun m ↦ by
    rw [hmax m]
    exact hφ_le m
  have hmu : ∀ n m : ℕ, √(c / (n : ℝ)) ≤ canonicalGaussianScale (W (φ m)) n (a m) (b m) := by
    intro n m
    rw [canonicalGaussianScale_def]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hchi m) (Nat.cast_nonneg n))
  exact ⟨c, hc_pos, φ, a, b, hφ_mono, hab, hchi, hmu⟩

end DichotomyTheorem

end Papers.arxiv_2603_18080
