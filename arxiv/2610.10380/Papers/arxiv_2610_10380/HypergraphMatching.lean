module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksa Milojević, Benny Sudakov, "Perfect
   matchings in hypergraphs and Feige's inequality", arXiv:2610.10380,
   https://arxiv.org/abs/2610.10380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10380.Defs
public import Papers.arxiv_2610_10380.FeigeInequality
public import Papers.arxiv_2610_10380.TwoValueReduction
public import Mathlib.Data.Nat.Factorial.Basic

import TauCeti.Probability.Distributions.Uniform.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Positivity

/-!
# Fractional Perfect Matchings from Minimum $d$-Degree (`arxiv-2610.10380`)

Formalization of the hypergraph fractional matching theorem (Theorem 1, `thm:fractional_matching`),
its asymptotic `((n - d).choose (k - d))` formulation, the integral `{0, 1}` matching
correspondence, Markov's lower bound with two-point tightness, and joint non-vacuity checks in
Aleksa Milojević and Benny Sudakov, *Perfect matchings in hypergraphs and Feige's inequality*
(`arXiv:2610.10380`), all proved under standard Lean axioms:

1. **Integral matchings and `{0, 1}` relaxation**: `IsIntegralMatching`,
   `IsPerfectIntegralMatching`, `HasPerfectIntegralMatching`, and equivalence with `{0, 1}`-valued
   fractional matchings (`isIntegralMatching_iff_isFracMatching_zero_one`,
   `isPerfectFracMatching_zero_one_iff`).
2. **Markov's lower bound and tightness**: `markov_lt_lower_bound` and
   `markov_lt_lower_bound_tight`.
3. **Theorem 1 (`thm_fractional_matching`)**: for `1 ≤ d ≤ k`, if
   `minCodegree H d > (1 - (1 - 1 / k) ^ (k - d)) * (n ^ (k - d) / (k - d)!)`, then `H` has a
   perfect fractional matching.
4. **Codegree bound and asymptotic version**: `codegree_le_choose`, `minCodegree_le_choose`, and
   `fractional_matching_asymptotic`.
5. **Joint non-vacuity**: concrete non-degenerate witnesses verifying all hypotheses of
   `thm_fractional_matching` and `thm_feige`.

## Main declarations

- `Papers.arxiv_2610_10380.IsIntegralMatching`, `IsPerfectIntegralMatching`,
  `HasPerfectIntegralMatching`, `isIntegralMatching_iff_isFracMatching_zero_one`,
  `isPerfectFracMatching_zero_one_iff`.
- `Papers.arxiv_2610_10380.markov_lt_lower_bound`, `markov_lt_lower_bound_tight`.
- `Papers.arxiv_2610_10380.thm_fractional_matching`.
- `Papers.arxiv_2610_10380.codegree_le_choose`, `minCodegree_le_choose`,
  `fractional_matching_asymptotic`.
- `Papers.arxiv_2610_10380.complete_hypergraph_nonvacuous_witness`,
  `feige_nonvacuous_witness`.

## Source correspondence

- `Feige-short-with-applications.tex` (`arXiv:2610.10380`):
  - Introduction (L33–40): `IsIntegralMatching`, `IsPerfectIntegralMatching`,
    `HasPerfectIntegralMatching`, `isIntegralMatching_iff_isFracMatching_zero_one`,
    `isPerfectFracMatching_zero_one_iff`.
  - Introduction, Theorem 1 (`thm:fractional_matching`, L41–43) and Section 1 proof (L64–88,
    `eq:expectation_X`, `eq:feige_applied`): `thm_fractional_matching`.
  - Introduction (L45): `codegree_le_choose`, `minCodegree_le_choose`,
    `fractional_matching_asymptotic`.
  - Introduction (L48): `markov_lt_lower_bound`, `markov_lt_lower_bound_tight`.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2610_10380

/-! ### Integral matchings and the `{0, 1}` relaxation -/

section IntegralMatchings

variable {k : ℕ} {V : Type*}

/-- An **integral matching** of a `k`-uniform hypergraph `H` is a pairwise-disjoint collection of
hyperedges `M ⊆ H.edges`. -/
def IsIntegralMatching (H : TauCeti.UniformHypergraph k V) (M : Finset (Finset V)) : Prop :=
  M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id

/-- Definitional unfolding of `IsIntegralMatching`. -/
lemma isIntegralMatching_def (H : TauCeti.UniformHypergraph k V) (M : Finset (Finset V)) :
    IsIntegralMatching H M = (M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id) := by
  rfl

/-- Characterization of `IsIntegralMatching`. -/
@[simp, grind =]
lemma isIntegralMatching_iff (H : TauCeti.UniformHypergraph k V) (M : Finset (Finset V)) :
    IsIntegralMatching H M ↔ M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id := Iff.rfl

/-- An integral matching `M` is **perfect** if it covers every vertex of `V`. -/
def IsPerfectIntegralMatching (H : TauCeti.UniformHypergraph k V)
    (M : Finset (Finset V)) : Prop :=
  IsIntegralMatching H M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e

/-- Definitional unfolding of `IsPerfectIntegralMatching`. -/
lemma isPerfectIntegralMatching_def (H : TauCeti.UniformHypergraph k V)
    (M : Finset (Finset V)) :
    IsPerfectIntegralMatching H M = (IsIntegralMatching H M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e) := by
  rfl

/-- Characterization of `IsPerfectIntegralMatching`. -/
@[simp, grind =]
lemma isPerfectIntegralMatching_iff (H : TauCeti.UniformHypergraph k V)
    (M : Finset (Finset V)) :
    IsPerfectIntegralMatching H M ↔ IsIntegralMatching H M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e := Iff.rfl

/-- `H` admits a perfect integral matching. -/
def HasPerfectIntegralMatching (H : TauCeti.UniformHypergraph k V) : Prop :=
  ∃ M : Finset (Finset V), IsPerfectIntegralMatching H M

/-- Definitional unfolding of `HasPerfectIntegralMatching`. -/
lemma hasPerfectIntegralMatching_def (H : TauCeti.UniformHypergraph k V) :
    HasPerfectIntegralMatching H = ∃ M : Finset (Finset V), IsPerfectIntegralMatching H M := by
  rfl

/-- Characterization of `HasPerfectIntegralMatching`. -/
@[simp, grind =]
lemma hasPerfectIntegralMatching_iff (H : TauCeti.UniformHypergraph k V) :
    HasPerfectIntegralMatching H ↔ ∃ M : Finset (Finset V), IsPerfectIntegralMatching H M :=
  Iff.rfl

/-- Every `{0, 1}`-valued edge weight `ν` on `H.edges` is a fractional matching iff its support
`H.edges.filter (fun e ↦ ν e = 1)` is an integral matching. -/
theorem isIntegralMatching_iff_isFracMatching_zero_one [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} {ν : Finset V → ℝ}
    (h01 : ∀ e ∈ H.edges, ν e = 0 ∨ ν e = 1) :
    IsFracMatching H ν ↔ IsIntegralMatching H (H.edges.filter fun e ↦ ν e = 1) := by
  classical
  rw [isFracMatching_iff, isIntegralMatching_iff]
  constructor
  · rintro ⟨_, hinc⟩
    refine ⟨Finset.filter_subset _ _, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    change Disjoint e₁ e₂
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hm₁ : e₁ ∈ H.incEdges v :=
      TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨he₁.1, hv₁⟩
    have hm₂ : e₂ ∈ H.incEdges v :=
      TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨he₂.1, hv₂⟩
    have hnn : ∀ e ∈ H.incEdges v, 0 ≤ ν e := fun e he ↦ by
      rcases h01 e (TauCeti.UniformHypergraph.mem_incEdges_iff.mp he).1 with h | h <;> linarith
    have hpair : ν e₁ + ν e₂ ≤ ∑ e ∈ H.incEdges v, ν e := by
      have hsub : ({e₁, e₂} : Finset (Finset V)) ⊆ H.incEdges v := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact hm₁
        · rw [Finset.mem_singleton.mp he']
          exact hm₂
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hnn e he
      rwa [Finset.sum_pair hne] at hle
    linarith [hinc v, he₁.2, he₂.2]
  · rintro ⟨_, hdisj⟩
    refine ⟨fun e he ↦ ?_, fun v ↦ ?_⟩
    · rcases h01 e he with h | h <;> constructor <;> linarith
    · let S := (H.incEdges v).filter fun e ↦ ν e = 1
      have hsum : ∑ e ∈ H.incEdges v, ν e = (S.card : ℝ) := by
        calc ∑ e ∈ H.incEdges v, ν e
            = ∑ e ∈ H.incEdges v, if ν e = 1 then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              rcases h01 e (TauCeti.UniformHypergraph.mem_incEdges_iff.mp he).1 with h | h
              · simp [h]
              · simp [h]
          _ = (S.card : ℝ) := by simp [S]
      have hcard : S.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
        by_contra hne
        have hf₁ : e₁ ∈ H.edges.filter fun e ↦ ν e = 1 := by
          rw [Finset.mem_filter] at he₁ ⊢
          exact ⟨(TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₁.1).1, he₁.2⟩
        have hf₂ : e₂ ∈ H.edges.filter fun e ↦ ν e = 1 := by
          rw [Finset.mem_filter] at he₂ ⊢
          exact ⟨(TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₂.1).1, he₂.2⟩
        have hv₁ : v ∈ e₁ :=
          (TauCeti.UniformHypergraph.mem_incEdges_iff.mp (Finset.mem_filter.mp he₁).1).2
        have hv₂ : v ∈ e₂ :=
          (TauCeti.UniformHypergraph.mem_incEdges_iff.mp (Finset.mem_filter.mp he₂).1).2
        exact Finset.disjoint_left.mp (hdisj hf₁ hf₂ hne) hv₁ hv₂
      rw [hsum]
      exact_mod_cast hcard

/-- For `1 ≤ k`, a `{0, 1}`-valued weight `ν` on `H.edges` is a perfect fractional matching iff its
support `H.edges.filter (fun e ↦ ν e = 1)` is a perfect integral matching. -/
theorem isPerfectFracMatching_zero_one_iff [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} (hk : 1 ≤ k) {ν : Finset V → ℝ}
    (h01 : ∀ e ∈ H.edges, ν e = 0 ∨ ν e = 1) :
    IsPerfectFracMatching H ν ↔ IsPerfectIntegralMatching H (H.edges.filter fun e ↦ ν e = 1) := by
  classical
  let M := H.edges.filter fun e ↦ ν e = 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hwt : fracMatchingWeight H ν = (M.card : ℝ) := by
    rw [fracMatchingWeight_def]
    calc ∑ e ∈ H.edges, ν e
        = ∑ e ∈ H.edges, if ν e = 1 then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rcases h01 e he with h | h <;> simp [h]
      _ = (M.card : ℝ) := by simp [M]
  have h_eq_card : ∀ (hdisj : (M : Set (Finset V)).PairwiseDisjoint id),
      (M.card : ℝ) = (Fintype.card V : ℝ) / (k : ℝ) ↔ ∀ v : V, ∃ e ∈ M, v ∈ e := by
    intro hdisj
    have hbiUnion_card : (M.biUnion id).card = M.card * k := by
      rw [Finset.card_biUnion hdisj]
      calc ∑ e ∈ M, e.card = ∑ _e ∈ M, k :=
            Finset.sum_congr rfl fun e he ↦ H.edge_card e (Finset.mem_filter.mp he).1
        _ = M.card * k := by simp
    have hcov_iff : (M.biUnion id).card = Fintype.card V ↔ ∀ v : V, ∃ e ∈ M, v ∈ e := by
      have hsub : M.biUnion id ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.card_univ]
      constructor
      · intro heq v
        have hmem : v ∈ M.biUnion id :=
          (Finset.eq_of_subset_of_card_le hsub heq.ge) ▸ Finset.mem_univ v
        simpa using hmem
      · intro hcov
        have huniv : M.biUnion id = Finset.univ := by
          ext v
          simpa using hcov v
        rw [huniv]
    rw [← hcov_iff, hbiUnion_card, eq_div_iff hk_pos.ne']
    exact_mod_cast Iff.rfl
  rw [isPerfectFracMatching_iff, isPerfectIntegralMatching_iff,
    isIntegralMatching_iff_isFracMatching_zero_one h01, hwt]
  constructor
  · rintro ⟨hM, hcard⟩
    exact ⟨hM, (h_eq_card hM.2).mp hcard⟩
  · rintro ⟨hM, hcov⟩
    exact ⟨hM, (h_eq_card hM.2).mpr hcov⟩

/-- Every perfect integral matching induces a perfect fractional matching via its indicator. -/
theorem IsPerfectIntegralMatching.hasPerfectFracMatching [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} {M : Finset (Finset V)} (hk : 1 ≤ k)
    (hM : IsPerfectIntegralMatching H M) :
    HasPerfectFracMatching H := by
  classical
  let ν : Finset V → ℝ := fun e ↦ if e ∈ M then 1 else 0
  have h01 : ∀ e ∈ H.edges, ν e = 0 ∨ ν e = 1 := fun e _ ↦ by
    by_cases he : e ∈ M <;> simp [ν, he]
  have hfilt : H.edges.filter (fun e ↦ ν e = 1) = M := by
    ext e
    simp only [Finset.mem_filter, ν]
    constructor
    · rintro ⟨_, h1⟩
      by_contra hne
      simp [hne] at h1
    · intro he
      exact ⟨hM.1.1 he, by simp [he]⟩
  rw [hasPerfectFracMatching_iff]
  refine ⟨ν, ?_⟩
  rw [isPerfectFracMatching_zero_one_iff hk h01, hfilt]
  exact hM

end IntegralMatchings

/-! ### Markov's inequality and two-value tightness -/

section MarkovMotivation

/-- **Markov's inequality lower bound**: if `X ≥ 0` a.e. is integrable with `𝔼[X] ≤ 1` and
`0 < λ`, then `1 - 1 / λ ≤ ℙ[X < λ]`. -/
theorem markov_lt_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {lam : ℝ}
    (h_int : Integrable X μ) (h_nn : 0 ≤ᵐ[μ] X) (h_mean : ∫ ω, X ω ∂μ ≤ 1) (hlam : 0 < lam) :
    1 - 1 / lam ≤ μ.real {ω | X ω < lam} := by
  let E : Set Ω := {ω | X ω < lam}
  have hE_null : NullMeasurableSet E μ := h_int.aemeasurable.nullMeasurable measurableSet_Iio
  have hcompl_le : lam * μ.real Eᶜ ≤ ∫ ω in Eᶜ, X ω ∂μ := by
    have hconst : IntegrableOn (fun _ : Ω ↦ lam) Eᶜ μ :=
      integrableOn_const (hs := measure_ne_top μ Eᶜ)
    have hae : ∀ᵐ ω ∂(μ.restrict Eᶜ), lam ≤ X ω := by
      filter_upwards [ae_restrict_mem₀ hE_null.compl] with ω hω
      exact not_lt.mp hω
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using
      setIntegral_mono_ae_restrict hconst h_int.integrableOn hae
  have hE_nonneg : 0 ≤ ∫ ω in E, X ω ∂μ :=
    setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae h_nn)
  have hsplit : ∫ ω in E, X ω ∂μ + ∫ ω in Eᶜ, X ω ∂μ = ∫ ω, X ω ∂μ :=
    integral_add_compl₀ hE_null h_int
  have hcompl_real : μ.real Eᶜ ≤ 1 / lam := by
    rw [le_div_iff₀ hlam, mul_comm]
    linarith
  have hmeas_sum : μ.real E + μ.real Eᶜ = 1 := by
    rw [measureReal_add_measureReal_compl₀ hE_null, probReal_univ]
  linarith

/-- **Markov tightness**: for `1 ≤ λ`, the two-point law `(1 - 1 / λ) δ_0 + (1 / λ) δ_λ` is a
nonnegative unit-mean probability measure attaining `ℙ[X < λ] = 1 - 1 / λ`. -/
theorem markov_lt_lower_bound_tight {lam : ℝ} (hlam : 1 ≤ lam) :
    let hp0 : 0 ≤ 1 / lam := by positivity
    let hp1 : 1 / lam ≤ 1 := div_le_one_of_le₀ hlam (by linarith)
    let ν := twoPointMeasure 0 lam (1 / lam) hp0 hp1
    IsProbabilityMeasure ν ∧ 0 ≤ᵐ[ν] id ∧ ∫ x : ℝ, x ∂ν = 1 ∧ ν ({0, lam}ᶜ) = 0 ∧
      ν.real {x : ℝ | x < lam} = 1 - 1 / lam := by
  have hlam_pos : 0 < lam := by linarith
  have hp0 : 0 ≤ 1 / lam := by positivity
  have hp1 : 1 / lam ≤ 1 := div_le_one_of_le₀ hlam hlam_pos.le
  let ν := twoPointMeasure 0 lam (1 / lam) hp0 hp1
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_twoPointMeasure 0 lam (1 / lam) hp0 hp1
  have hcompl : ν (Set.Ici 0)ᶜ = 0 := twoPointMeasure_Iic_compl_zero le_rfl hlam_pos.le
  have hnn : 0 ≤ᵐ[ν] id := by
    change ∀ᵐ a : ℝ ∂ν, 0 ≤ a
    rw [ae_iff]
    exact hcompl
  have hmean : ∫ x : ℝ, x ∂ν = 1 := by
    simpa only [id_eq] using (integral_twoPointMeasure id (hp0 := hp0) (hp1 := hp1)).trans
      (by simp [inv_mul_cancel₀ hlam_pos.ne'])
  have h_ae_eq : ({x : ℝ | x < lam} : Set ℝ) =ᵐ[ν] ({0} : Set ℝ) := by
    filter_upwards [mem_ae_iff.mpr (twoPointMeasure_compl_pair_eq_zero (hp0 := hp0)
      (hp1 := hp1))] with x hx
    refine ⟨fun hlt ↦ ?_, fun h0 ↦ ?_⟩
    · rcases hx with h0 | hlam_eq
      · exact h0
      · rw [hlam_eq] at hlt
        exact absurd hlt (lt_irrefl lam)
    · rw [Set.mem_singleton_iff.mp h0]
      exact hlam_pos
  have hν0 : ν ({0} : Set ℝ) = ENNReal.ofReal (1 - 1 / lam) := by
    have hmeas : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
    rw [show ν = twoPointMeasure 0 lam (1 / lam) hp0 hp1 from rfl, twoPointMeasure_def,
      add_apply, smul_apply, smul_apply, Measure.dirac_apply' 0 hmeas,
      Measure.dirac_apply' lam hmeas, Set.indicator_of_mem (Set.mem_singleton 0),
      Set.indicator_of_notMem hlam_pos.ne']
    simp
  have h_prob : ν.real {x : ℝ | x < lam} = 1 - 1 / lam := by
    rw [measureReal_congr h_ae_eq, Measure.real_def, hν0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  exact ⟨hprob, hnn, hmean, twoPointMeasure_compl_pair_eq_zero, h_prob⟩

end MarkovMotivation

/-! ### Proof of Theorem 1 (`thm:fractional_matching`) -/

section FractionalMatchingTheorem

/-- Selection of `d` vertices with smallest total weight (`T.card = d` and `w u ≤ w v` whenever
`u ∈ T` and `v ∉ T`). -/
private lemma exists_min_weight_subset {V : Type*} [Fintype V]
    (w : V → ℝ) {d : ℕ} (hdV : d ≤ Fintype.card V) :
    ∃ T : Finset V, T.card = d ∧ ∀ u ∈ T, ∀ v ∉ T, w u ≤ w v := by
  classical
  have hne : (Finset.univ.powersetCard d).Nonempty := Finset.powersetCard_nonempty.mpr hdV
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image (Finset.univ.powersetCard d)
    (fun S : Finset V ↦ ∑ v ∈ S, w v) hne
  have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT_mem).2
  refine ⟨T, hT_card, fun u hu v hv ↦ ?_⟩
  let T' : Finset V := insert v (T.erase u)
  have hv_not : v ∉ T.erase u := fun h ↦ hv (Finset.erase_subset u T h)
  have hT'_card : T'.card = d := by
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hu, hT_card]
    have h1 : 1 ≤ d := hT_card ▸ Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hT'_mem : T' ∈ Finset.univ.powersetCard d :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT'_card⟩
  have hsum_T' : ∑ x ∈ T', w x = w v + ∑ x ∈ T.erase u, w x :=
    Finset.sum_insert hv_not
  have hsum_T : w u + ∑ x ∈ T.erase u, w x = ∑ x ∈ T, w x :=
    Finset.add_sum_erase T w hu
  have hle := hT_min T' hT'_mem
  linarith

/-- Uniform product-space application of `thm_feige` on `Fin m → V`. -/
private lemma uniform_pi_feige_aux {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (m d : ℕ) (hd : 1 ≤ d) (X : V → ℝ) (hX_nn : ∀ v, 0 ≤ X v)
    (hX_mean : (Fintype.card V : ℝ)⁻¹ * ∑ v, X v ≤ 1) :
    (1 - 1 / ((m : ℝ) + (d : ℝ))) ^ m * (Fintype.card V : ℝ) ^ m ≤
      ((Finset.univ.filter fun f : Fin m → V ↦ ∑ j, X (f j) < (m : ℝ) + (d : ℝ)).card : ℝ) := by
  classical
  let ν₀ : Measure V := uniformOn (Set.univ : Set V)
  have hprob_ν₀ : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let ν : Fin m → Measure V := fun _ ↦ ν₀
  let π : Measure (Fin m → V) := Measure.pi ν
  let Y : Fin m → (Fin m → V) → ℝ := fun j f ↦ X (f j)
  have hX_meas : Measurable X := Measurable.of_discrete
  have h_indep : iIndepFun Y π := iIndepFun_pi fun _ ↦ hX_meas.aemeasurable
  have hX_int : Integrable X ν₀ := by
    dsimp only [ν₀]
    rw [← Finset.coe_univ]
    exact Finset.integrable_uniformOn_finset (Finset.univ : Finset V) X
  have h_int : ∀ j, Integrable (Y j) π := fun j ↦
    ((measurePreserving_eval ν j).integrable_comp hX_int.aestronglyMeasurable).mpr hX_int
  have h_nn : ∀ j, 0 ≤ᵐ[π] Y j := fun j ↦ Filter.Eventually.of_forall fun f ↦ hX_nn (f j)
  have h_mean : ∀ j, ∫ f, Y j f ∂π ≤ 1 := by
    intro j
    have heq : ∫ f, Y j f ∂π = ∫ v, X v ∂ν₀ := by
      have h1 := integral_map (μ := π) (measurable_pi_apply j).aemeasurable
        hX_meas.aestronglyMeasurable
      rw [(measurePreserving_eval ν j).map_eq] at h1
      exact h1.symm
    have h_univ : ∫ v, X v ∂ν₀ = (Fintype.card V : ℝ)⁻¹ * ∑ v, X v := by
      simpa [ν₀, smul_eq_mul] using TauCeti.Probability.integral_uniformOn_univ (α := V) X
    rw [heq, h_univ]
    exact hX_mean
  have hδ : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hfeige := thm_feige h_indep h_int h_nn h_mean hδ
  let S : Finset (Fin m → V) := Finset.univ.filter fun f ↦ ∑ j, X (f j) < (m : ℝ) + (d : ℝ)
  have hS_set : ({f : Fin m → V | ∑ j, Y j f < (m : ℝ) + (d : ℝ)} : Set (Fin m → V)) = S := by
    ext f
    simp [S, Y]
  have h_singleton : ∀ f : Fin m → V, π {f} = ((Fintype.card V : ℝ≥0∞)⁻¹) ^ m := by
    intro f
    rw [show π = Measure.pi ν from rfl, Measure.pi_singleton]
    have hterm : ∀ j : Fin m, ν j {f j} = (Fintype.card V : ℝ≥0∞)⁻¹ := fun j ↦ by
      change ν₀ {f j} = (Fintype.card V : ℝ≥0∞)⁻¹
      rw [show ν₀ = uniformOn (Finset.univ : Finset V) by simp [ν₀],
        Finset.uniformOn_coe_finset_apply_singleton]
      simp
    simp [hterm]
  have hπ_meas_S : π (S : Set (Fin m → V)) = (S.card : ℝ≥0∞) * ((Fintype.card V : ℝ≥0∞)⁻¹) ^ m := by
    have hUnion : (S : Set (Fin m → V)) = ⋃ f ∈ S, ({f} : Set (Fin m → V)) := by
      ext f
      simp
    rw [hUnion, measure_biUnion_finset (fun f _ g _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun f _ ↦ measurableSet_singleton f)]
    simp [h_singleton]
  have hπ_real_S : π.real (S : Set (Fin m → V)) = (S.card : ℝ) / (Fintype.card V : ℝ) ^ m := by
    rw [Measure.real_def, hπ_meas_S, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, inv_pow]
  rw [hS_set, hπ_real_S] at hfeige
  have hpow_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ m := by positivity
  exact (le_div_iff₀ hpow_pos).mp hfeige

/-- Ordered `(k - d)`-tuples extending a `d`-set `T` into hyperedges of `H`: at least
`H.codegree T * (k - d)!` distinct `(k - d)`-tuples are injective, avoid `T`, and form an edge of
`H` together with `T`. -/
private lemma card_extending_tuples_ge {k d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) {T : Finset V} (hT : T.card = d) :
    H.codegree T * (k - d).factorial ≤
      (Finset.univ.filter fun f : Fin (k - d) → V ↦
        Function.Injective f ∧ (∀ j, f j ∉ T) ∧ (T ∪ Finset.univ.image f) ∈ H.edges).card := by
  classical
  let m := k - d
  let E_T := H.edges.filter (T ⊆ ·)
  let good := Finset.univ.filter fun f : Fin m → V ↦
    Function.Injective f ∧ (∀ j, f j ∉ T) ∧ (T ∪ Finset.univ.image f) ∈ H.edges
  let Φ : (Σ e : E_T, Fin m ↪ ↥(e.1 \ T)) → {f : Fin m → V // f ∈ good} := fun ⟨e, φ⟩ ↦
    ⟨fun j ↦ (φ j : V), by
      have he_mem : e.1 ∈ H.edges := (Finset.mem_filter.mp e.2).1
      have hTe : T ⊆ e.1 := (Finset.mem_filter.mp e.2).2
      have hcard_sdiff : (e.1 \ T).card = m := by
        rw [Finset.card_sdiff_of_subset hTe, H.edge_card e.1 he_mem, hT]
      have hinj : Function.Injective (fun j ↦ (φ j : V)) :=
        Subtype.coe_injective.comp φ.injective
      have hnotT : ∀ j, (φ j : V) ∉ T := fun j ↦ (Finset.mem_sdiff.mp (φ j).2).2
      have himg_eq : Finset.univ.image (fun j ↦ (φ j : V)) = e.1 \ T := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
          exact (φ j).2
        · rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin,
            hcard_sdiff]
      have hunion : T ∪ Finset.univ.image (fun j ↦ (φ j : V)) = e.1 := by
        rw [himg_eq, Finset.union_sdiff_of_subset hTe]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hinj, hnotT, ?_⟩
      rw [hunion]
      exact he_mem⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨e₁, φ₁⟩ ⟨e₂, φ₂⟩ hEq
    have hfun : (fun j ↦ (φ₁ j : V)) = (fun j ↦ (φ₂ j : V)) := congrArg Subtype.val hEq
    have he₁_mem : e₁.1 ∈ H.edges := (Finset.mem_filter.mp e₁.2).1
    have hTe₁ : T ⊆ e₁.1 := (Finset.mem_filter.mp e₁.2).2
    have he₂_mem : e₂.1 ∈ H.edges := (Finset.mem_filter.mp e₂.2).1
    have hTe₂ : T ⊆ e₂.1 := (Finset.mem_filter.mp e₂.2).2
    have himg₁ : Finset.univ.image (fun j ↦ (φ₁ j : V)) = e₁.1 \ T := by
      refine Finset.eq_of_subset_of_card_le (fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩; exact (φ₁ j).2) ?_
      have hcard1 := Finset.card_image_of_injective (Finset.univ : Finset (Fin m))
        (Subtype.coe_injective.comp φ₁.injective)
      dsimp only [Function.comp_def] at hcard1
      rw [hcard1, Finset.card_univ, Fintype.card_fin, Finset.card_sdiff_of_subset hTe₁,
        H.edge_card e₁.1 he₁_mem, hT]
    have himg₂ : Finset.univ.image (fun j ↦ (φ₂ j : V)) = e₂.1 \ T := by
      refine Finset.eq_of_subset_of_card_le (fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩; exact (φ₂ j).2) ?_
      have hcard2 := Finset.card_image_of_injective (Finset.univ : Finset (Fin m))
        (Subtype.coe_injective.comp φ₂.injective)
      dsimp only [Function.comp_def] at hcard2
      rw [hcard2, Finset.card_univ, Fintype.card_fin, Finset.card_sdiff_of_subset hTe₂,
        H.edge_card e₂.1 he₂_mem, hT]
    have he_eq_val : e₁.1 = e₂.1 := by
      calc e₁.1 = T ∪ (e₁.1 \ T) := (Finset.union_sdiff_of_subset hTe₁).symm
        _ = T ∪ Finset.univ.image (fun j ↦ (φ₁ j : V)) := by rw [himg₁]
        _ = T ∪ Finset.univ.image (fun j ↦ (φ₂ j : V)) := by rw [hfun]
        _ = T ∪ (e₂.1 \ T) := by rw [himg₂]
        _ = e₂.1 := Finset.union_sdiff_of_subset hTe₂
    have he_eq : e₁ = e₂ := Subtype.ext he_eq_val
    subst he_eq
    refine congrArg (Sigma.mk e₁) ?_
    ext j
    exact congrFun hfun j
  have hcard_dom : Fintype.card (Σ e : E_T, Fin m ↪ ↥(e.1 \ T)) =
      H.codegree T * m.factorial := by
    rw [Fintype.card_sigma, TauCeti.UniformHypergraph.codegree_def]
    calc ∑ e : E_T, Fintype.card (Fin m ↪ ↥(e.1 \ T))
        = ∑ _e : E_T, m.factorial := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
            Finset.card_sdiff_of_subset (Finset.mem_filter.mp e.2).2,
            H.edge_card e.1 (Finset.mem_filter.mp e.2).1, hT, Nat.descFactorial_self]
      _ = E_T.card * m.factorial := by simp
  have hle := Fintype.card_le_of_injective Φ hΦ_inj
  rw [hcard_dom, Fintype.card_coe] at hle
  exact hle

/-- **Hypergraph fractional matching threshold**: for integers `1 ≤ d ≤ k`, if a `k`-uniform
hypergraph `H` on `n` vertices satisfies
`δ_d(H) > (1 - (1 - 1 / k) ^ (k - d)) * (n ^ (k - d) / (k - d)!)`, then `H` has a perfect
fractional matching. -/
theorem thm_fractional_matching {d k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) (hd : 1 ≤ d) (hdk : d ≤ k)
    (hdeg : (1 - (1 - 1 / (k : ℝ)) ^ (k - d)) *
      (((Fintype.card V : ℝ) ^ (k - d)) / ((k - d).factorial : ℝ)) < (minCodegree H d : ℝ)) :
    HasPerfectFracMatching H := by
  have hk : 1 ≤ k := hd.trans hdk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hbase_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) hk_pos.le
    linarith
  have hbase_le : 1 - 1 / (k : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have hrhs_nn : 0 ≤ (1 - (1 - 1 / (k : ℝ)) ^ (k - d)) *
      (((Fintype.card V : ℝ) ^ (k - d)) / ((k - d).factorial : ℝ)) := by
    have h1 : 0 ≤ 1 - (1 - 1 / (k : ℝ)) ^ (k - d) :=
      sub_nonneg.mpr (pow_le_one₀ hbase_nn hbase_le)
    positivity
  have hmin_pos : 0 < minCodegree H d := by
    exact_mod_cast hrhs_nn.trans_lt hdeg
  have hdV : d ≤ Fintype.card V := card_ge_of_minCodegree_pos hmin_pos
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hd hdV)
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le hd hdV)
  by_contra hno
  obtain ⟨w, hw_cov, hw_sum⟩ := exists_isFracVertexCover_lt_of_not_hasPerfectFracMatching hk hno
  obtain ⟨hw_nn, hw_edge⟩ := (isFracVertexCover_iff H w).mp hw_cov
  obtain ⟨T, hT_card, hT_min⟩ := exists_min_weight_subset w hdV
  let t : ℝ := (∑ v ∈ T, w v) / (d : ℝ)
  have ht_nn : 0 ≤ t := div_nonneg (Finset.sum_nonneg fun v _ ↦ hw_nn v) hd_pos.le
  have h_sum_cmp : (n : ℝ) * ∑ v ∈ T, w v ≤ (d : ℝ) * ∑ v : V, w v := by
    have h_le_double : ∑ u ∈ T, ∑ _v ∈ Tᶜ, w u ≤ ∑ _u ∈ T, ∑ v ∈ Tᶜ, w v :=
      Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
        hT_min u hu v (Finset.mem_compl.mp hv)
    have hlhs : ∑ u ∈ T, ∑ _v ∈ Tᶜ, w u = ((n - d : ℕ) : ℝ) * ∑ u ∈ T, w u := by
      calc ∑ u ∈ T, ∑ _v ∈ Tᶜ, w u
          = ∑ u ∈ T, ((n - d : ℕ) : ℝ) * w u :=
            Finset.sum_congr rfl fun u _ ↦ by
              simp [Finset.card_compl, n, hT_card, nsmul_eq_mul]
        _ = ((n - d : ℕ) : ℝ) * ∑ u ∈ T, w u := (Finset.mul_sum _ _ _).symm
    have hrhs : ∑ _u ∈ T, ∑ v ∈ Tᶜ, w v = (d : ℝ) * ∑ v ∈ Tᶜ, w v := by
      simp [Finset.sum_const, hT_card, nsmul_eq_mul]
    have h_cast : ((n - d : ℕ) : ℝ) * ∑ u ∈ T, w u ≤ (d : ℝ) * ∑ v ∈ Tᶜ, w v := by
      linarith
    have h_split : ∑ v : V, w v = ∑ u ∈ T, w u + ∑ v ∈ Tᶜ, w v :=
      (Finset.sum_add_sum_compl T w).symm
    have h_nd : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hdV
    rw [h_nd] at h_cast
    calc (n : ℝ) * ∑ v ∈ T, w v
        = (d : ℝ) * ∑ u ∈ T, w u + ((n : ℝ) - (d : ℝ)) * ∑ u ∈ T, w u := by ring
      _ ≤ (d : ℝ) * ∑ u ∈ T, w u + (d : ℝ) * ∑ v ∈ Tᶜ, w v := by linarith
      _ = (d : ℝ) * ∑ v : V, w v := by rw [h_split]; ring
  have ht_lt : t < 1 / (k : ℝ) := by
    have h1 : (n : ℝ) * ((d : ℝ) * t) < (d : ℝ) * ((n : ℝ) / (k : ℝ)) := by
      have hdt : (d : ℝ) * t = ∑ v ∈ T, w v := mul_div_cancel₀ _ hd_pos.ne'
      rw [hdt]
      exact h_sum_cmp.trans_lt (mul_lt_mul_of_pos_left hw_sum hd_pos)
    have hnd_pos : 0 < (n : ℝ) * (d : ℝ) := mul_pos hn_pos hd_pos
    have h2 : (n : ℝ) * (d : ℝ) * t < (n : ℝ) * (d : ℝ) * (1 / (k : ℝ)) := by
      calc (n : ℝ) * (d : ℝ) * t = (n : ℝ) * ((d : ℝ) * t) := by ring
        _ < (d : ℝ) * ((n : ℝ) / (k : ℝ)) := h1
        _ = (n : ℝ) * (d : ℝ) * (1 / (k : ℝ)) := by ring
    exact lt_of_mul_lt_mul_left h2 hnd_pos.le
  have h1kt_pos : 0 < 1 - (k : ℝ) * t := by
    have hkt_lt : (k : ℝ) * t < 1 := by
      calc (k : ℝ) * t < (k : ℝ) * (1 / (k : ℝ)) := mul_lt_mul_of_pos_left ht_lt hk_pos
        _ = 1 := mul_one_div_cancel hk_pos.ne'
    linarith
  have hT_le_w : ∀ v ∉ T, t ≤ w v := by
    intro v hv
    have hsum_le : ∑ u ∈ T, w u ≤ (d : ℝ) * w v := by
      calc ∑ u ∈ T, w u ≤ ∑ _u ∈ T, w v := Finset.sum_le_sum fun u hu ↦ hT_min u hu v hv
        _ = (d : ℝ) * w v := by simp [hT_card]
    exact (div_le_iff₀' hd_pos).mpr hsum_le
  let X : V → ℝ := fun v ↦ if v ∈ T then 0 else (k : ℝ) / (1 - (k : ℝ) * t) * (w v - t)
  have hX_nn : ∀ v, 0 ≤ X v := fun v ↦ by
    by_cases hv : v ∈ T
    · simp [X, hv]
    · simp only [X, hv, ↓reduceIte]
      exact mul_nonneg (div_nonneg hk_pos.le h1kt_pos.le) (sub_nonneg.mpr (hT_le_w v hv))
  have hX_mean : (n : ℝ)⁻¹ * ∑ v : V, X v ≤ 1 := by
    have hsum_T_zero : ∑ v ∈ T, (w v - t) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hT_card, nsmul_eq_mul]
      have hdt : ∑ v ∈ T, w v = (d : ℝ) * t := (mul_div_cancel₀ _ hd_pos.ne').symm
      linarith
    have hsum_compl : ∑ v ∈ Tᶜ, (w v - t) = (∑ v : V, w v) - (n : ℝ) * t := by
      calc ∑ v ∈ Tᶜ, (w v - t)
          = ∑ v ∈ T, (w v - t) + ∑ v ∈ Tᶜ, (w v - t) := by rw [hsum_T_zero, zero_add]
        _ = ∑ v : V, (w v - t) := Finset.sum_add_sum_compl T (fun v ↦ w v - t)
        _ = (∑ v : V, w v) - (n : ℝ) * t := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rfl
    have hsum_X : ∑ v : V, X v = (k : ℝ) / (1 - (k : ℝ) * t) * ((∑ v : V, w v) - (n : ℝ) * t) := by
      rw [← Finset.sum_add_sum_compl T X]
      have hzero : ∑ v ∈ T, X v = 0 := Finset.sum_eq_zero fun v hv ↦ by simp [X, hv]
      have hcompl_eq : ∑ v ∈ Tᶜ, X v =
          ∑ v ∈ Tᶜ, (k : ℝ) / (1 - (k : ℝ) * t) * (w v - t) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [X, Finset.mem_compl.mp hv]
      rw [hzero, zero_add, hcompl_eq, ← Finset.mul_sum, hsum_compl]
    have hlt_mul : (n : ℝ)⁻¹ * ∑ v : V, X v < 1 := by
      rw [hsum_X]
      have hnum_lt : (∑ v : V, w v) - (n : ℝ) * t < (n : ℝ) / (k : ℝ) - (n : ℝ) * t := by
        linarith
      have hpos_coeff : 0 < (n : ℝ)⁻¹ * ((k : ℝ) / (1 - (k : ℝ) * t)) := by positivity
      calc (n : ℝ)⁻¹ * ((k : ℝ) / (1 - (k : ℝ) * t) * ((∑ v : V, w v) - (n : ℝ) * t))
          = ((n : ℝ)⁻¹ * ((k : ℝ) / (1 - (k : ℝ) * t))) * ((∑ v : V, w v) - (n : ℝ) * t) := by ring
        _ < ((n : ℝ)⁻¹ * ((k : ℝ) / (1 - (k : ℝ) * t))) * ((n : ℝ) / (k : ℝ) - (n : ℝ) * t) :=
            mul_lt_mul_of_pos_left hnum_lt hpos_coeff
        _ = 1 := by field_simp [hn_pos.ne', hk_pos.ne', h1kt_pos.ne']
    exact hlt_mul.le
  let S_lt : Finset (Fin (k - d) → V) :=
    Finset.univ.filter fun f ↦ ∑ j, X (f j) < ((k - d : ℕ) : ℝ) + (d : ℝ)
  have h_feige_count :
      (1 - 1 / (k : ℝ)) ^ (k - d) * (n : ℝ) ^ (k - d) ≤ (S_lt.card : ℝ) := by
    have hsum_kd : ((k - d : ℕ) : ℝ) + (d : ℝ) = (k : ℝ) := by
      rw [Nat.cast_sub hdk]
      ring
    let mV : MeasurableSpace V := ⊤
    have hdmV : @DiscreteMeasurableSpace V mV := ⟨fun _ ↦ trivial⟩
    have hfc := @uniform_pi_feige_aux V _ hV_ne mV hdmV (k - d) d hd X hX_nn hX_mean
    simpa only [S_lt, n, hsum_kd] using hfc
  let S_bad : Finset (Fin (k - d) → V) :=
    Finset.univ.filter fun f ↦
      Function.Injective f ∧ (∀ j, f j ∉ T) ∧ (T ∪ Finset.univ.image f) ∈ H.edges
  have h_disj : Disjoint S_lt S_bad := by
    rw [Finset.disjoint_left]
    intro f hf_lt hf_bad
    rw [Finset.mem_filter] at hf_lt hf_bad
    rcases hf_bad.2 with ⟨hinj, hnotT, hedge⟩
    have hdisj_T : Disjoint T (Finset.univ.image f) := by
      rw [Finset.disjoint_left]
      intro v hvT hvimg
      rcases Finset.mem_image.mp hvimg with ⟨j, _, rfl⟩
      exact hnotT j hvT
    have hcov_edge : 1 ≤ ∑ v ∈ T ∪ Finset.univ.image f, w v := hw_edge _ hedge
    rw [Finset.sum_union hdisj_T, Finset.sum_image (fun a _ b _ h ↦ hinj h)] at hcov_edge
    have hT_sum : ∑ v ∈ T, w v = (d : ℝ) * t := (mul_div_cancel₀ _ hd_pos.ne').symm
    have h_sum_ge : 1 - (k : ℝ) * t ≤ ∑ j : Fin (k - d), (w (f j) - t) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hdk]
      linarith
    have hX_sum : ∑ j : Fin (k - d), X (f j) =
        (k : ℝ) / (1 - (k : ℝ) * t) * ∑ j : Fin (k - d), (w (f j) - t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [X, hnotT j]
    have h_ge_k : (k : ℝ) ≤ ∑ j : Fin (k - d), X (f j) := by
      rw [hX_sum]
      calc (k : ℝ) = (k : ℝ) / (1 - (k : ℝ) * t) * (1 - (k : ℝ) * t) := by
            field_simp [h1kt_pos.ne']
        _ ≤ (k : ℝ) / (1 - (k : ℝ) * t) * ∑ j : Fin (k - d), (w (f j) - t) :=
            mul_le_mul_of_nonneg_left h_sum_ge (div_nonneg hk_pos.le h1kt_pos.le)
    have hsum_kd : ((k - d : ℕ) : ℝ) + (d : ℝ) = (k : ℝ) := by
      rw [Nat.cast_sub hdk]
      ring
    linarith [hf_lt.2]
  have h_bad_ge :
      (1 - (1 - 1 / (k : ℝ)) ^ (k - d)) * (n : ℝ) ^ (k - d) < (S_bad.card : ℝ) := by
    have h_min_le : (minCodegree H d : ℝ) ≤ (H.codegree T : ℝ) := by
      exact_mod_cast minCodegree_le_codegree H hT_card
    have h_card_ge : ((H.codegree T * (k - d).factorial : ℕ) : ℝ) ≤ (S_bad.card : ℝ) := by
      exact_mod_cast card_extending_tuples_ge H hT_card
    have hfac_pos : (0 : ℝ) < ((k - d).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hdeg_mul : (1 - (1 - 1 / (k : ℝ)) ^ (k - d)) * (n : ℝ) ^ (k - d) <
        (minCodegree H d : ℝ) * ((k - d).factorial : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hdeg hfac_pos
      have hlhs_eq :
          ((1 - (1 - 1 / (k : ℝ)) ^ (k - d)) *
            ((n : ℝ) ^ (k - d) / ((k - d).factorial : ℝ))) * ((k - d).factorial : ℝ) =
          (1 - (1 - 1 / (k : ℝ)) ^ (k - d)) * (n : ℝ) ^ (k - d) := by
        field_simp [hfac_pos.ne']
      rwa [hlhs_eq] at h1
    have h2 : (minCodegree H d : ℝ) * ((k - d).factorial : ℝ) ≤
        (H.codegree T : ℝ) * ((k - d).factorial : ℝ) :=
      mul_le_mul_of_nonneg_right h_min_le hfac_pos.le
    rw [Nat.cast_mul] at h_card_ge
    exact hdeg_mul.trans_le (h2.trans h_card_ge)
  have h_union_le : S_lt.card + S_bad.card ≤ n ^ (k - d) := by
    calc S_lt.card + S_bad.card = (S_lt ∪ S_bad).card := (Finset.card_union_of_disjoint h_disj).symm
      _ ≤ (Finset.univ : Finset (Fin (k - d) → V)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = n ^ (k - d) := by simp [n]
  have h_union_real : (S_lt.card : ℝ) + (S_bad.card : ℝ) ≤ (n : ℝ) ^ (k - d) := by
    exact_mod_cast h_union_le
  linarith

end FractionalMatchingTheorem

/-! ### Codegree upper bound and asymptotic version -/

section AsymptoticVersion

/-- Every `d`-element subset `T` in a `k`-uniform hypergraph on `n` vertices has codegree at most
`(n - d).choose (k - d)`. -/
theorem codegree_le_choose {k d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) {T : Finset V} (hT : T.card = d) :
    H.codegree T ≤ (Fintype.card V - d).choose (k - d) := by
  classical
  by_cases hdk : d ≤ k
  · have hbij : (H.edges.filter (T ⊆ ·)).card ≤
        ((Finset.univ \ T).powersetCard (k - d)).card := by
      refine Finset.card_le_card_of_injOn (fun e ↦ e \ T) (fun e he ↦ ?_)
        (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_filter] at he
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset he.2, H.edge_card e he.1, hT]
      · rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
        dsimp only at heq
        calc e₁ = T ∪ (e₁ \ T) := (Finset.union_sdiff_of_subset he₁.2).symm
          _ = T ∪ (e₂ \ T) := by rw [heq]
          _ = e₂ := Finset.union_sdiff_of_subset he₂.2
    rw [TauCeti.UniformHypergraph.codegree_def]
    simpa [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T), hT]
      using hbij
  · have hkd : k < d := not_le.mp hdk
    have hempty : H.edges.filter (T ⊆ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hTe
      have hcard := Finset.card_le_card hTe
      rw [H.edge_card e he, hT] at hcard
      omega
    rw [TauCeti.UniformHypergraph.codegree_def, hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- The minimum `d`-degree of any `k`-uniform hypergraph on `n` vertices is at most
`(n - d).choose (k - d)`. -/
theorem minCodegree_le_choose {k d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) :
    minCodegree H d ≤ (Fintype.card V - d).choose (k - d) := by
  by_cases hdV : d ≤ Fintype.card V
  · obtain ⟨T, _, hT_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hdV
    exact (minCodegree_le_codegree H hT_card).trans (codegree_le_choose H hT_card)
  · rw [minCodegree_eq_zero_of_card_lt H (not_le.mp hdV)]
    exact Nat.zero_le _

/-- Lower bound `(n - r) ^ r ≤ n.choose r * r!` via falling factorials. -/
private lemma pow_sub_le_choose_mul_factorial_nat (n r : ℕ) :
    (n - r) ^ r ≤ n.choose r * r.factorial := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have hsub : n - (r + 1) ≤ n - r := by omega
    exact Nat.mul_le_mul hsub ((Nat.pow_le_pow_left hsub r).trans ih)

/-- **Asymptotic fractional matching threshold**: for every `ε > 0` and integers `1 ≤ d ≤ k`,
for all sufficiently large `n`, any `k`-uniform hypergraph on `n` vertices with
`δ_d(H) ≥ (1 - (1 - 1 / k) ^ (k - d) + ε) * (n - d).choose (k - d)` has a perfect fractional
matching. -/
theorem fractional_matching_asymptotic {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N ≤ Fintype.card V →
      ∀ H : TauCeti.UniformHypergraph k V,
        (1 - (1 - 1 / (k : ℝ)) ^ (k - d) + ε) * (((Fintype.card V - d).choose (k - d) : ℝ)) ≤
          (minCodegree H d : ℝ) →
        HasPerfectFracMatching H := by
  let c : ℝ := 1 - (1 - 1 / (k : ℝ)) ^ (k - d)
  rcases eq_or_lt_of_le hdk with rfl | hdk_lt
  · refine ⟨d, fun {V} _ _ _ H hdeg ↦ ?_⟩
    apply thm_fractional_matching H hd le_rfl
    have h0 : c = 0 := by simp [c]
    rw [show 1 - (1 - 1 / (d : ℝ)) ^ (d - d) = c from rfl, h0, zero_mul]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at hdeg
    linarith
  · have hk : 1 ≤ k := hd.trans hdk
    set r := k - d
    have hlim : Tendsto (fun n : ℕ ↦ (1 - (k : ℝ) / (n : ℝ)) ^ r) atTop (nhds 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).pow r
    have h_ev : ∀ᶠ n : ℕ in atTop, c < (c + ε) * (1 - (k : ℝ) / (n : ℝ)) ^ r := by
      have hlim2 : Tendsto (fun n : ℕ ↦ (c + ε) * (1 - (k : ℝ) / (n : ℝ)) ^ r) atTop
          (nhds ((c + ε) * 1)) := hlim.const_mul (c + ε)
      exact hlim2.eventually (Ioi_mem_nhds (by linarith))
    rw [eventually_atTop] at h_ev
    obtain ⟨N₀, hN₀⟩ := h_ev
    refine ⟨max N₀ k, fun {V} _ _ hcard H hdeg ↦ ?_⟩
    have hn0 : N₀ ≤ Fintype.card V := (le_max_left N₀ k).trans hcard
    have hnk : k ≤ Fintype.card V := (le_max_right N₀ k).trans hcard
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hk hnk)
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have h_ratio := hN₀ (Fintype.card V) hn0
    have h_nat : (Fintype.card V - k) ^ r ≤ (Fintype.card V - d).choose r * r.factorial := by
      have hsub_eq : Fintype.card V - d - r = Fintype.card V - k := by omega
      simpa [hsub_eq] using pow_sub_le_choose_mul_factorial_nat (Fintype.card V - d) r
    have h_pow_le : (Fintype.card V : ℝ) ^ r * (1 - (k : ℝ) / (Fintype.card V : ℝ)) ^ r ≤
        (((Fintype.card V - d).choose r : ℝ)) * (r.factorial : ℝ) := by
      have hsub_cast : ((Fintype.card V - k : ℕ) : ℝ) = (Fintype.card V : ℝ) - (k : ℝ) :=
        Nat.cast_sub hnk
      have hprod : (Fintype.card V : ℝ) * (1 - (k : ℝ) / (Fintype.card V : ℝ)) =
          (Fintype.card V : ℝ) - (k : ℝ) := by
        field_simp [hn_pos.ne']
      rw [← mul_pow, hprod, ← hsub_cast]
      exact_mod_cast h_nat
    have h_div_le : ((Fintype.card V : ℝ) ^ r / (r.factorial : ℝ)) *
          (1 - (k : ℝ) / (Fintype.card V : ℝ)) ^ r ≤
        ((Fintype.card V - d).choose r : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hfac_pos]
      exact h_pow_le
    have hc_nn : 0 ≤ c := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hb0 : 0 ≤ 1 - 1 / (k : ℝ) := by
        linarith [div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) hk_pos.le]
      have hb1 : 1 - 1 / (k : ℝ) ≤ 1 := by linarith [show 0 ≤ 1 / (k : ℝ) by positivity]
      exact sub_nonneg.mpr (pow_le_one₀ hb0 hb1)
    have h_strict : c * ((Fintype.card V : ℝ) ^ r / (r.factorial : ℝ)) <
        (c + ε) * ((Fintype.card V - d).choose r : ℝ) := by
      have hscale_pos : 0 < (Fintype.card V : ℝ) ^ r / (r.factorial : ℝ) := by positivity
      calc c * ((Fintype.card V : ℝ) ^ r / (r.factorial : ℝ))
          < ((c + ε) * (1 - (k : ℝ) / (Fintype.card V : ℝ)) ^ r) *
              ((Fintype.card V : ℝ) ^ r / (r.factorial : ℝ)) :=
            mul_lt_mul_of_pos_right h_ratio hscale_pos
        _ = (c + ε) * (((Fintype.card V : ℝ) ^ r / (r.factorial : ℝ)) *
              (1 - (k : ℝ) / (Fintype.card V : ℝ)) ^ r) := by ring
        _ ≤ (c + ε) * ((Fintype.card V - d).choose r : ℝ) :=
            mul_le_mul_of_nonneg_left h_div_le (by linarith)
    exact thm_fractional_matching H hd hdk (h_strict.trans_le hdeg)

end AsymptoticVersion

/-! ### Joint non-vacuity checks on concrete hypergraph and probability spaces -/

section NonVacuity

/-- Concrete non-vacuity check for `thm_fractional_matching`: the complete `3`-uniform
hypergraph on `Fin 6` satisfies all hypotheses of `thm_fractional_matching` with `d = 2, k = 3`,
and therefore admits a perfect fractional matching. -/
theorem complete_hypergraph_nonvacuous_witness :
    let H := TauCeti.UniformHypergraph.complete 3 (Fin 6)
    (1 - (1 - 1 / (3 : ℝ)) ^ (3 - 2)) *
        (((Fintype.card (Fin 6) : ℝ) ^ (3 - 2)) / ((3 - 2).factorial : ℝ)) <
      (minCodegree H 2 : ℝ) ∧
    HasPerfectFracMatching H := by
  have hcodeg : ∀ T : Finset (Fin 6), T.card = 2 →
      4 ≤ (TauCeti.UniformHypergraph.complete 3 (Fin 6)).codegree T := by
    intro T hT
    have hcard_compl : (Finset.univ \ T).card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
        Fintype.card_fin, hT]
    have hinj : Function.Injective (fun x : ↥(Finset.univ \ T) ↦ insert x.1 T) := by
      intro x y hxy
      dsimp only at hxy
      have hmem : x.1 ∈ insert y.1 T := by
        rw [← hxy]
        exact Finset.mem_insert_self x.1 T
      rcases Finset.mem_insert.mp hmem with h | h
      · exact Subtype.ext h
      · exact absurd h (Finset.mem_sdiff.mp x.2).2
    have hmap : ∀ x : ↥(Finset.univ \ T),
        insert x.1 T ∈ (TauCeti.UniformHypergraph.complete 3 (Fin 6)).edges.filter (T ⊆ ·) := by
      intro x
      have hxT : x.1 ∉ T := (Finset.mem_sdiff.mp x.2).2
      rw [Finset.mem_filter, TauCeti.UniformHypergraph.mem_edges_complete,
        Finset.card_insert_of_notMem hxT, hT]
      exact ⟨rfl, Finset.subset_insert x.1 T⟩
    have hle := Fintype.card_le_of_injective
      (fun x : ↥(Finset.univ \ T) ↦
        (⟨insert x.1 T, hmap x⟩ :
          ↥((TauCeti.UniformHypergraph.complete 3 (Fin 6)).edges.filter (T ⊆ ·))))
      (fun x y h ↦ hinj (congrArg Subtype.val h))
    simp only [Fintype.card_coe, hcard_compl] at hle
    rwa [TauCeti.UniformHypergraph.codegree_def]
  have hmin : 4 ≤ minCodegree (TauCeti.UniformHypergraph.complete 3 (Fin 6)) 2 :=
    le_minCodegree_of_forall_le_codegree (by decide) hcodeg
  have hdeg : (1 - (1 - 1 / (3 : ℝ)) ^ (3 - 2)) *
      (((Fintype.card (Fin 6) : ℝ) ^ (3 - 2)) / ((3 - 2).factorial : ℝ)) <
      (minCodegree (TauCeti.UniformHypergraph.complete 3 (Fin 6)) 2 : ℝ) := by
    have hmin_r : (4 : ℝ) ≤ (minCodegree (TauCeti.UniformHypergraph.complete 3 (Fin 6)) 2 : ℝ) := by
      exact_mod_cast hmin
    simp only [Fintype.card_fin]
    norm_num
    linarith
  exact ⟨hdeg, thm_fractional_matching _ (by decide) (by decide) hdeg⟩

/-- Concrete non-vacuity check for `thm_feige`: for `n = 3, δ = 1`, `feigeSharpIidMeasure 3 1`
jointly satisfies all hypotheses of `thm_feige` and attains the bound `(3 / 4) ^ 3`. -/
theorem feige_nonvacuous_witness :
    let π := feigeSharpIidMeasure 3 1 (by decide) zero_lt_one
    let X : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x ↦ x i
    iIndepFun X π ∧ (∀ i, Integrable (X i) π) ∧ (∀ i, 0 ≤ᵐ[π] X i) ∧
      (∀ i, ∫ x, X i x ∂π ≤ 1) ∧
      (1 - 1 / ((3 : ℝ) + 1)) ^ 3 ≤ π.real {x | ∑ i, X i x < (3 : ℝ) + 1} ∧
      π.real {x | ∑ i, X i x < (3 : ℝ) + 1} = (1 - 1 / ((3 : ℝ) + 1)) ^ 3 := by
  obtain ⟨h_indep, h_int, h_nn, h_mean, h_eq⟩ :=
    feige_sharpness_iid (n := 3) (δ := 1) (by decide) zero_lt_one
  have h_le : ∀ i, ∫ x, x i ∂(feigeSharpIidMeasure 3 1 (by decide) zero_lt_one) ≤ 1 :=
    fun i ↦ (h_mean i).le
  exact ⟨h_indep, h_int, h_nn, h_le,
    thm_feige h_indep h_int h_nn h_le le_rfl, h_eq⟩

end NonVacuity

end Papers.arxiv_2610_10380
