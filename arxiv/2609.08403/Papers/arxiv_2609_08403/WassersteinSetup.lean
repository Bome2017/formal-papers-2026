module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Jun Im, Jeong Min Jeon, Byeong U.
   Park, "A note on a local entropy condition in the Wasserstein space", arXiv:2609.08403,
   https://arxiv.org/abs/2609.08403. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.QuantileCovering
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic

import TauCeti.MeasureTheory.Measure.FrechetMean.Selection

/-!
# Setup, Covering Bridge, and Analytic Helpers for Wasserstein Local Entropy

Defines the conditional Fréchet mean and Condition A predicates from the Fréchet regression setup,
specializes `MeasureTheory.WassersteinIcc` to compact intervals and `[0, 1]`, exposes the local
entropy integral $H(F, \delta)$ together with its interval integrability, proves the separated
ball-union covering bridge used in both counterexamples, and collects the logarithmic-growth
divergence, quantile-inversion, and piecewise CDF patching lemmas.

## Main declarations

* `Papers.«arxiv-2609.08403».ConditionA`, `Papers.«arxiv-2609.08403».conditionA_def`,
  `Papers.«arxiv-2609.08403».conditionA_iff_exists`,
  `Papers.«arxiv-2609.08403».not_conditionA_of_tendsto_atTop`: boundedness of the local metric
  entropy integral as $\delta \to 0^+$.
* `Papers.«arxiv-2609.08403».IsConditionalFrechetMean`,
  `Papers.«arxiv-2609.08403».isConditionalFrechetMean_def`,
  `Papers.«arxiv-2609.08403».isConditionalFrechetMean_dirac`: quadratic Fréchet barycenter predicate
  and point-mass witness.
* `Papers.«arxiv-2609.08403».WassersteinInterval`, `Papers.«arxiv-2609.08403».WassersteinUnit`,
  `Papers.«arxiv-2609.08403».totallyBounded_wassersteinInterval`,
  `Papers.«arxiv-2609.08403».entropyIntegralH`, `Papers.«arxiv-2609.08403».entropyIntegralH_def`,
  `Papers.«arxiv-2609.08403».entropyIntegralH_nonneg`,
  `Papers.«arxiv-2609.08403».intervalIntegrable_entropyIntegralH`: compact-interval quadratic
  Wasserstein spaces, total boundedness, and local entropy integral API.
* `Papers.«arxiv-2609.08403».iUnion_ball_subset_ball_of_dist_le`,
  `Papers.«arxiv-2609.08403».internalOpenCoveringNumber_iUnion_ball_eq`,
  `Papers.«arxiv-2609.08403».localEntropyIntegral_ge_of_separated_family`: separated ball-union
  containment, exact internal open-ball covering count, and local entropy integral lower bound.
* `Papers.«arxiv-2609.08403».tendsto_const_mul_sqrt_one_add_log_floor_rpow`,
  `Papers.«arxiv-2609.08403».quantile_cdf_eq_of_strictMonoOn`,
  `Papers.«arxiv-2609.08403».isCdf_piecewisePatch`: divergence asymptotics, quantile left-inversion
  under strict monotonicity on `[0, 1]`, and piecewise CDF patching on `[a, b)`.

## Source correspondence

* `A_note_on_a_local_entropy_condition_in_the_Wasserstein_space.tex`
  (`arXiv:2609.08403`):
  * Section 1 (`\label{con:A}`): `Papers.«arxiv-2609.08403».ConditionA`,
    `Papers.«arxiv-2609.08403».IsConditionalFrechetMean`,
    `Papers.«arxiv-2609.08403».isConditionalFrechetMean_dirac`.
  * Section 2 (`\label{eq:wass-dist}`, `\label{eq:H}`):
    `Papers.«arxiv-2609.08403».WassersteinInterval`, `Papers.«arxiv-2609.08403».WassersteinUnit`,
    `Papers.«arxiv-2609.08403».totallyBounded_wassersteinInterval`,
    `Papers.«arxiv-2609.08403».entropyIntegralH`,
    `Papers.«arxiv-2609.08403».intervalIntegrable_entropyIntegralH`.
  * Sections 2–3 (`\label{covering1}`, `\label{claim-entropy}`):
    `Papers.«arxiv-2609.08403».iUnion_ball_subset_ball_of_dist_le`,
    `Papers.«arxiv-2609.08403».internalOpenCoveringNumber_iUnion_ball_eq`,
    `Papers.«arxiv-2609.08403».localEntropyIntegral_ge_of_separated_family`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_08403

/-! ### Section 1: Condition A and Conditional Fréchet Means -/

section ConditionA

/-- Condition A at a point `m` of a pseudometric space `M`: the local metric entropy integral
`Metric.localEntropyIntegral m δ` stays `O(1)` as `δ → 0⁺`. -/
def ConditionA {M : Type*} [PseudoMetricSpace M] (m : M) : Prop :=
  Metric.HasBoundedLocalEntropy m

/-- Definitional unfolding of `Papers.«arxiv-2609.08403».ConditionA`. -/
lemma conditionA_def {M : Type*} [PseudoMetricSpace M] (m : M) :
    ConditionA m = Metric.HasBoundedLocalEntropy m :=
  rfl

/-- Concrete `∃`-characterization of `Papers.«arxiv-2609.08403».ConditionA`. -/
theorem conditionA_iff_exists {M : Type*} [PseudoMetricSpace M] {m : M} :
    ConditionA m ↔
      ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, Metric.localEntropyIntegral m δ ≤ C :=
  Metric.hasBoundedLocalEntropy_iff_exists

/-- Divergence of `Metric.localEntropyIntegral m δ` as `δ → 0⁺` refutes
`Papers.«arxiv-2609.08403».ConditionA m`. -/
theorem not_conditionA_of_tendsto_atTop {M : Type*} [PseudoMetricSpace M] {m : M}
    (htend : Tendsto (Metric.localEntropyIntegral m) (𝓝[>] (0 : ℝ)) atTop) :
    ¬ ConditionA m :=
  Metric.not_hasBoundedLocalEntropy_of_tendsto_atTop htend

/-- Conditional Fréchet mean predicate for a conditional law `μ` on `M`: `m` is a quadratic
(`p = 2`) Fréchet barycenter of `μ`. -/
def IsConditionalFrechetMean {M : Type*} [PseudoEMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (m : M) : Prop :=
  TauCeti.IsFrechetBarycenter 2 μ m

/-- Definitional unfolding of `Papers.«arxiv-2609.08403».IsConditionalFrechetMean`. -/
lemma isConditionalFrechetMean_def {M : Type*} [PseudoEMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (m : M) :
    IsConditionalFrechetMean μ m = TauCeti.IsFrechetBarycenter 2 μ m :=
  rfl

/-- Every point `m` in a Borel metric space is a conditional Fréchet mean of the Dirac point mass
`Measure.dirac m`. -/
theorem isConditionalFrechetMean_dirac {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (m : M) :
    IsConditionalFrechetMean (Measure.dirac m) m := by
  rw [isConditionalFrechetMean_def]
  have hsum : Measure.dirac m =
      ∑ j : Fin 1, (1 : ℝ≥0) • Measure.dirac ((fun _ : Fin 1 ↦ m) j) := by
    simp
  have hiff : TauCeti.IsFrechetBarycenter 2
      (∑ j : Fin 1, (1 : ℝ≥0) • Measure.dirac ((fun _ : Fin 1 ↦ m) j)) m ↔
      ∑ j : Fin 1, ((1 : ℝ≥0) : ℝ≥0∞) * edist m ((fun _ : Fin 1 ↦ m) j) ^ ENNReal.toReal 2 =
        ⨅ z, ∑ j : Fin 1, ((1 : ℝ≥0) : ℝ≥0∞) * edist z ((fun _ : Fin 1 ↦ m) j) ^ ENNReal.toReal 2 :=
    TauCeti.isFrechetBarycenter_sum_smul_dirac_iff (by simp [ENNReal.ofNat_ne_top])
  rw [hsum, hiff]
  simp only [Finset.univ_unique, Finset.sum_singleton, ENNReal.coe_one, one_mul,
    edist_self, ENNReal.toReal_ofNat, ENNReal.rpow_two, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  exact le_antisymm zero_le ((iInf_le (fun z ↦ edist z m ^ 2) m).trans_eq (by simp))

end ConditionA

/-! ### Section 2: Compact-Interval Wasserstein Space and Entropy Integral -/

section WassersteinSpaceSetup

/-- The quadratic Wasserstein space of univariate probability distributions supported on
`[a, b]`. -/
abbrev WassersteinInterval (a b : ℝ) : Type :=
  MeasureTheory.WassersteinIcc 2 a b

/-- The quadratic Wasserstein space of univariate probability distributions supported on
`[0, 1]`. -/
abbrev WassersteinUnit : Type :=
  MeasureTheory.WassersteinIcc 2 0 1

/-- Every compact-interval quadratic Wasserstein space `WassersteinInterval a b` is totally
bounded. -/
theorem totallyBounded_wassersteinInterval (a b : ℝ) :
    TotallyBounded (Set.univ : Set (WassersteinInterval a b)) :=
  MeasureTheory.totallyBounded_univ_wassersteinIcc a b

/-- The local metric entropy integral $H(F, \delta)$ around `F : WassersteinUnit` at radius
`δ : ℝ`. -/
noncomputable def entropyIntegralH (F : WassersteinUnit) (δ : ℝ) : ℝ :=
  Metric.localEntropyIntegral F δ

/-- Definitional unfolding of `Papers.«arxiv-2609.08403».entropyIntegralH`. -/
lemma entropyIntegralH_def (F : WassersteinUnit) (δ : ℝ) :
    entropyIntegralH F δ = Metric.localEntropyIntegral F δ :=
  rfl

/-- Nonnegativity of `WassersteinEntropy.entropyIntegralH`. -/
theorem entropyIntegralH_nonneg (F : WassersteinUnit) (δ : ℝ) :
    0 ≤ entropyIntegralH F δ :=
  Metric.localEntropyIntegral_nonneg F δ

/-- For any `F : WassersteinUnit` and `0 < δ`, the local entropy integrand around `F` at scale
`δ * ε` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_entropyIntegralH (F : WassersteinUnit) {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable (fun ε ↦ Metric.localEntropyIntegrand (Metric.ball F δ) (δ * ε))
      volume 0 1 :=
  MeasureTheory.intervalIntegrable_localEntropyIntegrand_ball_wassersteinIcc F hδ

end WassersteinSpaceSetup

/-! ### Section 3: Separated Ball-Union Covering Bridge -/

section CoveringBridge

/-- If `0 < δ`, `ε < 1 / 2`, and each center `f l` lies within closed distance `δ / 2` of `F`,
then the union of open `(δ * ε)`-balls around `f l` is contained in `Metric.ball F δ`. -/
theorem iUnion_ball_subset_ball_of_dist_le {M : Type*} [PseudoMetricSpace M] {F : M}
    {L : ℕ} {f : Fin L → M} {δ ε : ℝ} (hδ : 0 < δ) (hε : ε < 1 / 2)
    (hdist : ∀ l, dist F (f l) ≤ δ / 2) :
    (⋃ l : Fin L, Metric.ball (f l) (δ * ε)) ⊆ Metric.ball F δ := by
  intro G hG
  rcases Set.mem_iUnion.mp hG with ⟨l, hl⟩
  rw [Metric.mem_ball] at hl ⊢
  have hδε : δ * ε < δ / 2 := (mul_lt_mul_of_pos_left hε hδ).trans_eq (by ring)
  calc dist G F
    _ ≤ dist G (f l) + dist (f l) F := dist_triangle G (f l) F
    _ = dist G (f l) + dist F (f l) := by rw [dist_comm (f l) F]
    _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le (hl.trans hδε) (hdist l)
    _ = δ := add_halves δ

/-- For an injective `(2 * δ * ε)`-separated family `f : Fin L → M` with `0 < δ` and `0 < ε`,
the internal open `(δ * ε)`-ball covering number of the union of open `(δ * ε)`-balls centered at
`f` equals `L`. -/
theorem internalOpenCoveringNumber_iUnion_ball_eq {M : Type*} [MetricSpace M] {L : ℕ}
    {f : Fin L → M} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hf_inj : Function.Injective f)
    (hsep : ∀ l m : Fin L, l ≠ m → 2 * δ * ε ≤ dist (f l) (f m)) :
    Metric.internalOpenCoveringNumber (⋃ l : Fin L, Metric.ball (f l) (δ * ε)) (δ * ε) = L := by
  classical
  let T : Finset M := Finset.univ.image f
  have hδε : 0 < δ * ε := mul_pos hδ hε
  have hTA : (T : Set M) ⊆ ⋃ l : Fin L, Metric.ball (f l) (δ * ε) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨l, rfl⟩
    exact Set.mem_iUnion.mpr ⟨l, Metric.mem_ball_self hδε⟩
  have hcov : (⋃ l : Fin L, Metric.ball (f l) (δ * ε)) ⊆
      ⋃ x ∈ T, Metric.ball x (δ * ε) := by
    intro G hG
    rcases Set.mem_iUnion.mp hG with ⟨l, hl⟩
    exact Set.mem_iUnion₂.mpr ⟨f l, Finset.mem_image_of_mem f (Finset.mem_univ l), hl⟩
  have hTsep : Metric.IsSeparatedBy (2 * (δ * ε)) (T : Set M) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨l, rfl⟩ _ ⟨m, rfl⟩ hne
    have hlm : l ≠ m := fun h ↦ hne (congrArg f h)
    simpa [mul_assoc] using hsep l m hlm
  have hcard : T.card = L :=
    (Finset.card_image_of_injective Finset.univ hf_inj).trans (Finset.card_fin L)
  simpa [hcard] using Metric.internalOpenCoveringNumber_eq_card_of_ball_union hTA hcov hTsep

/-- Separated ball-union lower bound on the local entropy integral: if `f : Fin L → M` (`L ≥ 1`)
lies in the closed `(δ / 2)`-ball around `F`, its pairwise distances are at least `2 * δ * ε₀` for
some `0 < ε₀ ≤ 1 / 2`, `Metric.ball F δ` is totally bounded, and the local entropy integrand is
interval integrable on `[0, 1]`, then
`(ε₀ / 2) * √(1 + Real.log (L : ℝ)) ≤ Metric.localEntropyIntegral F δ`. -/
theorem localEntropyIntegral_ge_of_separated_family {M : Type*} [MetricSpace M] {F : M}
    {δ ε₀ : ℝ} {L : ℕ} {f : Fin L → M} (hδ : 0 < δ) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 2)
    (hL : 1 ≤ L) (htb : TotallyBounded (Metric.ball F δ))
    (hint : IntervalIntegrable
      (fun ε ↦ Metric.localEntropyIntegrand (Metric.ball F δ) (δ * ε)) volume 0 1)
    (hdist : ∀ l, dist F (f l) ≤ δ / 2)
    (hsep : ∀ l m, l ≠ m → 2 * δ * ε₀ ≤ dist (f l) (f m)) :
    (ε₀ / 2) * √(1 + Real.log (L : ℝ)) ≤ Metric.localEntropyIntegral F δ := by
  have hf_inj : Function.Injective f := fun l m hlm ↦ by
    by_contra hne
    have hd := hsep l m hne
    rw [hlm, dist_self] at hd
    linarith [mul_pos (mul_pos two_pos hδ) hε₀_pos]
  refine Metric.mul_sqrt_one_add_log_le_localEntropyIntegral hδ hε₀_pos
    (hε₀_le.trans (by norm_num)) htb hint hL fun ε hε ↦ ?_
  have hsub : (⋃ l : Fin L, Metric.ball (f l) (δ * ε)) ⊆ Metric.ball F δ :=
    iUnion_ball_subset_ball_of_dist_le hδ (hε.2.trans_le hε₀_le) hdist
  have hsep_ε : ∀ l m : Fin L, l ≠ m → 2 * δ * ε ≤ dist (f l) (f m) := fun l m hlm ↦
    (mul_le_mul_of_nonneg_left hε.2.le (mul_pos two_pos hδ).le).trans (hsep l m hlm)
  have heq := internalOpenCoveringNumber_iUnion_ball_eq hδ hε.1 hf_inj hsep_ε
  exact heq.symm.le.trans (Metric.internalOpenCoveringNumber_mono_set_half hsub)

end CoveringBridge

/-! ### Section 4: Asymptotics, Quantile Inversion, and Piecewise CDF Patching -/

section Helpers

/-- Divergence of the logarithmic lower-bound profile
`δ ↦ α * √(1 + Real.log (Nat.floor ((c / δ ^ 2) ^ (1 / 3 : ℝ)) : ℝ))` to `+∞` as `δ → 0⁺` for
positive constants `α, c > 0`. -/
theorem tendsto_const_mul_sqrt_one_add_log_floor_rpow {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Tendsto (fun δ : ℝ ↦ α * √(1 + Real.log (Nat.floor ((c / δ ^ 2) ^ (1 / 3 : ℝ)) : ℝ)))
      (𝓝[>] 0) atTop := by
  have hsq : Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    have h0 : Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using
        ((continuous_pow 2 : Continuous fun δ : ℝ ↦ δ ^ 2).continuousAt (x := (0 : ℝ))).tendsto
    refine tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact pow_pos hδ 2
  have hdiv : Tendsto (fun δ : ℝ ↦ c / δ ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop hc
  have hrpow : Tendsto (fun δ : ℝ ↦ (c / δ ^ 2) ^ (1 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hdiv
  have hfloor : Tendsto (fun x : ℝ ↦ (Nat.floor x : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun x _ ↦ (Nat.sub_one_lt_floor x).le)
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  have hlog : Tendsto (fun δ : ℝ ↦ Real.log (Nat.floor ((c / δ ^ 2) ^ (1 / 3 : ℝ)) : ℝ))
      (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp (hfloor.comp hrpow)
  have hadd : Tendsto (fun δ : ℝ ↦ 1 + Real.log (Nat.floor ((c / δ ^ 2) ^ (1 / 3 : ℝ)) : ℝ))
      (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) 1 hlog
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨max b 0 ^ 2, fun x hx ↦
        (le_max_left b 0).trans
          ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt hx))⟩
  exact (hsqrt.comp hadd).const_mul_atTop hα

/-- For a law `F : WassersteinUnit` whose cumulative distribution function `F.cdf` is strictly
increasing on `[0, 1]`, the lower quantile function `F.quantile` is a left inverse of `F.cdf` on
`[0, 1]`. -/
theorem quantile_cdf_eq_of_strictMonoOn (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    F.quantile (F.cdf u) = u := by
  by_cases h0 : F.cdf u = 0
  · have hu0 : u = 0 := by
      refine le_antisymm ?_ hu.1
      by_contra! hpos
      have hlt : F.cdf 0 < F.cdf u :=
        hmono (Set.left_mem_Icc.mpr zero_le_one) hu hpos
      linarith [F.isCdf_cdf.nonneg 0]
    rw [hu0] at h0 ⊢
    rw [h0, WassersteinIcc.quantile_apply, Measure.quantile_of_nonpos _ le_rfl]
  · have hpos : 0 < F.cdf u := lt_of_le_of_ne (F.isCdf_cdf.nonneg u) (Ne.symm h0)
    have hset : {x : ℝ | F.cdf u ≤ ProbabilityTheory.cdf F.toMeasure x} = Set.Ici u := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_Ici, ← WassersteinIcc.cdf_apply]
      refine ⟨fun hle ↦ ?_, fun hux ↦ F.isCdf_cdf.monotone hux⟩
      by_contra! hxu
      rcases lt_or_ge x 0 with hx0 | hx0
      · rw [F.cdf_eq_zero_of_lt hx0] at hle
        exact hpos.not_ge hle
      · have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hxu.le.trans hu.2⟩
        exact (hmono hx_mem hu hxu).not_ge hle
    rw [WassersteinIcc.quantile_apply, Measure.quantile_def, hset, csInf_Ici]

/-- Patching a cumulative distribution function `F` on a half-open interval `[a, b)`: if `G` agrees
with `F` below `a` and from `b` onward, is monotone on `[a, b)`, satisfies `F a ≤ G u ≤ F b` on
`[a, b)`, and is right-continuous at every point of `[a, b)`, then `G` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_piecewisePatch {F G : ℝ → ℝ} {a b : ℝ}
    (hF : ProbabilityTheory.IsCdf F)
    (hleft : ∀ u < a, G u = F u)
    (hright : ∀ u ≥ b, G u = F u)
    (hmono : MonotoneOn G (Set.Ico a b))
    (hbound : ∀ u ∈ Set.Ico a b, F a ≤ G u ∧ G u ≤ F b)
    (hrc : ∀ u ∈ Set.Ico a b, ContinuousWithinAt G (Set.Ici u) u) :
    ProbabilityTheory.IsCdf G := by
  refine ⟨fun u v huv ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · rcases lt_or_ge u a with hua | hua
    · rw [hleft u hua]
      rcases lt_or_ge v a with hva | hva
      · rw [hleft v hva]; exact hF.monotone huv
      · rcases lt_or_ge v b with hvb | hvb
        · exact (hF.monotone hua.le).trans (hbound v ⟨hva, hvb⟩).1
        · rw [hright v hvb]; exact hF.monotone huv
    · rcases lt_or_ge u b with hub | hub
      · rcases lt_or_ge v b with hvb | hvb
        · exact hmono ⟨hua, hub⟩ ⟨hua.trans huv, hvb⟩ huv
        · rw [hright v hvb]
          exact (hbound u ⟨hua, hub⟩).2.trans (hF.monotone hvb)
      · rw [hright u hub, hright v (hub.trans huv)]
        exact hF.monotone huv
  · rcases lt_or_ge x a with hxa | hxa
    · exact (hF.continuousWithinAt_Ici x).congr_of_eventuallyEq
        (Eventually.mono (Ico_mem_nhdsGE hxa) fun y hy ↦ hleft y hy.2) (hleft x hxa)
    · rcases lt_or_ge x b with hxb | hxb
      · exact hrc x ⟨hxa, hxb⟩
      · exact (hF.continuousWithinAt_Ici x).congr_of_eventuallyEq
          (eventually_mem_nhdsWithin.mono fun y hy ↦ hright y (hxb.trans hy)) (hright x hxb)
  · exact hF.tendsto_atBot.congr' ((eventually_lt_atBot a).mono fun u hu ↦ (hleft u hu).symm)
  · exact hF.tendsto_atTop.congr' ((eventually_ge_atTop b).mono fun u hu ↦ (hright u hu).symm)

/-- Cumulative distribution function `u ↦ (u + u ^ 2) / 2` clamped to `[0, 1]`, providing a
non-uniform intended-domain witness with derivative ranging across `[1 / 2, 3 / 2]`. -/
noncomputable def quadCdfFun (u : ℝ) : ℝ :=
  let t := min (max u 0) 1; (t + t ^ 2) / 2

lemma quadCdfFun_def :
    quadCdfFun = fun u ↦ (min (max u 0) 1 + (min (max u 0) 1) ^ 2) / 2 := rfl

/-- `quadCdfFun` vanishes on `(-∞, 0]`. -/
theorem quadCdfFun_of_le_zero {u : ℝ} (hu : u ≤ 0) : quadCdfFun u = 0 := by
  rw [quadCdfFun_def]; dsimp only; rw [max_eq_right hu, min_eq_left zero_le_one]; norm_num

/-- `quadCdfFun` equals `1` on `[1, ∞)`. -/
theorem quadCdfFun_of_one_le {u : ℝ} (hu : 1 ≤ u) : quadCdfFun u = 1 := by
  rw [quadCdfFun_def]; dsimp only
  rw [max_eq_left (zero_le_one.trans hu), min_eq_right hu]; norm_num

/-- On `[0, 1]`, `quadCdfFun u` evaluates to `(u + u ^ 2) / 2`. -/
theorem quadCdfFun_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    quadCdfFun u = (u + u ^ 2) / 2 := by
  rw [quadCdfFun_def]; dsimp only; rw [max_eq_left hu.1, min_eq_left hu.2]

/-- Two-sided Lipschitz bounds
`(1 / 2) * |u - v| ≤ |quadCdfFun u - quadCdfFun v| ≤ (3 / 2) * |u - v|` on `[0, 1]`. -/
theorem quadCdfFun_twoSided {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * |u - v| ≤ |quadCdfFun u - quadCdfFun v| ∧
      |quadCdfFun u - quadCdfFun v| ≤ (3 / 2 : ℝ) * |u - v| := by
  rw [quadCdfFun_of_mem_Icc hu, quadCdfFun_of_mem_Icc hv,
    show (u + u ^ 2) / 2 - (v + v ^ 2) / 2 = (u - v) * ((1 + u + v) / 2) by ring, abs_mul,
    abs_of_nonneg (by linarith [hu.1, hv.1] : 0 ≤ (1 + u + v) / 2)]
  exact ⟨by nlinarith [hu.1, hv.1, abs_nonneg (u - v)],
    by nlinarith [hu.2, hv.2, abs_nonneg (u - v)]⟩

/-- `quadCdfFun` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_quadCdfFun : ProbabilityTheory.IsCdf quadCdfFun := by
  have hmono : Monotone quadCdfFun := fun u v huv ↦ by
    have hclamp : min (max u 0) 1 ≤ min (max v 0) 1 := min_le_min (max_le_max huv le_rfl) le_rfl
    have hsq : (min (max u 0) 1) ^ 2 ≤ (min (max v 0) 1) ^ 2 :=
      pow_le_pow_left₀ (le_min (le_max_right u 0) zero_le_one) hclamp 2
    rw [quadCdfFun_def]; dsimp only; linarith
  have hcont : Continuous quadCdfFun := by rw [quadCdfFun_def]; fun_prop
  refine ⟨hmono, fun x ↦ hcont.continuousAt.continuousWithinAt,
    tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun u hu ↦
      (quadCdfFun_of_le_zero hu).symm),
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun u hu ↦
      (quadCdfFun_of_one_le hu).symm)⟩

end Helpers

end Papers.arxiv_2609_08403
