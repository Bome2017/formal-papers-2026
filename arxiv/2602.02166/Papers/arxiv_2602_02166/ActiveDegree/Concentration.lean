module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.DegreeProbs
public import Papers.arxiv_2602_02166.DegreeProbs.FactOne
public import Papers.arxiv_2602_02166.DegreeProbs.Products

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Active-Community Degree Concentration (`Lemma L1`)

This module proves the active-community degree concentration lemma (`Lemma \ref{L1}`) from
Section 2.3 of Mindaugas Bloznelis, *On the strength of connectedness of unions of random graphs*
(`arXiv:2602.02166`), including:

* pairwise overlap tail bounds (`HasCommonPairGeThree` and `NPrimeCount`),
* vanishing expectations and counts when `λ_n(k) → -∞`, and
* divergence and second-moment concentration of `N_{*k}` when `λ_n(k) → +∞`.

## Main declarations

* **Deterministic and measurability helpers**: `NPrimeCount_eq_zero_of_le_one`,
  `nullMeasurableSet_pi_simpleGraph`, `probReal_ge_one_le_integral_nat`,
  `exists_pos_eventually_lt_kappaVal`.
* **Pairwise overlap tail bounds**: `tendsto_probReal_hasCommonPairGeThree`,
  `tendsto_probReal_NPrimeCount_pos`.
* **Active community degree concentration (`Lemma L1`)**: `lemmaL1`,
  `tendsto_probReal_NStarCount_gt_of_lambda_atTop`, `lemmaL1_of_asymp`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 2.3 (`Lemma \ref{L1}`, `\ref{condition_X^2}`, `\ref{2026-01-14}`):
  `tendsto_probReal_hasCommonPairGeThree`, `tendsto_probReal_NPrimeCount_pos`, `lemmaL1`,
  `tendsto_probReal_NStarCount_gt_of_lambda_atTop`, `lemmaL1_of_asymp`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics Finset Topology

namespace Papers.arxiv_2602_02166

/-! ### 1. Deterministic and Measurability Helpers -/

section Helpers

/-- For `k ≤ 1`, no vertex can be active in `k` communities and share `≥ 2` active communities
with another vertex, so `NPrimeCount G k = 0`. -/
theorem NPrimeCount_eq_zero_of_le_one {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) {k : ℕ}
    (hk : k ≤ 1) : NPrimeCount G k = 0 := by
  rw [NPrimeCount_eq_zero_iff]
  intro v hv u _
  have hsub : (Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i) u ∧ 0 < vertDeg (G i) v) ⊆
      Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i) v := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
  have hle : commonActiveCommCount G u v ≤ activeCommCount G v := by
    rw [commonActiveCommCount_def, activeCommCount_def]; exact Finset.card_le_card hsub
  omega

private lemma measurableSet_pi_simpleGraph {n m : ℕ} (s : Set (Fin m → SimpleGraph (Fin n))) :
    MeasurableSet s := by
  classical
  have hs : s = ⋃ g ∈ (Set.toFinite s).toFinset, ({g} : Set (Fin m → SimpleGraph (Fin n))) := by
    ext x; simp
  rw [hs]
  refine Finset.measurableSet_biUnion _ fun g _ ↦ ?_
  have hg : ({g} : Set (Fin m → SimpleGraph (Fin n))) =
      ⋂ i : Fin m, (fun x : Fin m → SimpleGraph (Fin n) ↦ x i) ⁻¹' {g i} := by
    ext x; simp [funext_iff]
  rw [hg]
  exact MeasurableSet.iInter fun i ↦
    (Set.toFinite ({g i} : Set (SimpleGraph (Fin n)))).measurableSet.preimage
      (measurable_pi_apply i)

private lemma aemeasurable_pi_simpleGraph {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P) :
    AEMeasurable (fun ω i ↦ G i ω) P := by
  let G' : Fin m → Ω → SimpleGraph (Fin n) := fun i ↦ (hG i).mk (G i)
  refine ⟨fun ω i ↦ G' i ω, measurable_pi_iff.mpr fun i ↦ (hG i).measurable_mk, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin m, G' i ω = G i ω :=
    ae_all_iff.mpr fun i ↦ (hG i).ae_eq_mk.symm
  filter_upwards [hae] with ω hω
  funext i; exact (hω i).symm

/-- Every predicate on a finite tuple of a.e.-measurable finite simple graphs defines a
null-measurable event. -/
theorem nullMeasurableSet_pi_simpleGraph {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P)
    (Q : (Fin m → SimpleGraph (Fin n)) → Prop) :
    NullMeasurableSet {ω | Q (fun i ↦ G i ω)} P :=
  (aemeasurable_pi_simpleGraph hG).nullMeasurableSet_preimage
    (measurableSet_pi_simpleGraph {g | Q g})

private lemma integrable_of_aemeasurable_pi_simpleGraph {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) (f : (Fin m → SimpleGraph (Fin n)) → ℝ) :
    Integrable (fun ω ↦ f (fun i ↦ G i ω)) P := by
  classical
  have hf : Measurable f := fun s _ ↦ measurableSet_pi_simpleGraph (f ⁻¹' s)
  have hsm : AEStronglyMeasurable (fun ω ↦ f (fun i ↦ G i ω)) P :=
    (hf.aemeasurable.comp_aemeasurable (aemeasurable_pi_simpleGraph hG)).aestronglyMeasurable
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun g : Fin m → SimpleGraph (Fin n) ↦ ‖f g‖
  exact Integrable.of_bound hsm C (Eventually.of_forall fun ω ↦
    Finset.le_sup' (fun g : Fin m → SimpleGraph (Fin n) ↦ ‖f g‖) (Finset.mem_univ _))

private lemma probReal_iInter_simpleGraph {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin m → Ω → SimpleGraph (Fin n)} (hIndep : iIndepFun G P)
    (s : Fin m → Set (SimpleGraph (Fin n))) :
    P.real (⋂ i : Fin m, G i ⁻¹' s i) = ∏ i : Fin m, P.real (G i ⁻¹' s i) := by
  have hmeas : ∀ i, MeasurableSet[(inferInstance : MeasurableSpace (SimpleGraph (Fin n))).comap
      (G i)] (G i ⁻¹' s i) := fun i ↦ ⟨s i, (Set.toFinite (s i)).measurableSet, rfl⟩
  have h := hIndep.meas_iInter hmeas
  rw [measureReal_def, h, ENNReal.toReal_prod]
  rfl

private lemma measureReal_biUnion_finset_le {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset α) (E : α → Set Ω) :
    P.real (⋃ x ∈ s, E x) ≤ ∑ x ∈ s, P.real (E x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- Markov bound for nonnegative integer random variables on a finite measure space:
`P.real {ω | 1 ≤ Z ω} ≤ ∫ ω, (Z ω : ℝ) ∂P`. -/
theorem probReal_ge_one_le_integral_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℕ} (hZ_int : Integrable (fun ω ↦ (Z ω : ℝ)) P)
    (hZ_null : NullMeasurableSet {ω | 1 ≤ Z ω} P) :
    P.real {ω | 1 ≤ Z ω} ≤ ∫ ω, (Z ω : ℝ) ∂P := by
  calc P.real {ω | 1 ≤ Z ω}
      = ∫ ω, ({ω | 1 ≤ Z ω}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P := by
        rw [integral_indicator₀ hZ_null, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ ω, (Z ω : ℝ) ∂P := by
        refine integral_mono ((integrable_const (1 : ℝ)).indicator₀ hZ_null) hZ_int fun ω ↦ ?_
        by_cases hω : 1 ≤ Z ω
        · rw [Set.indicator_of_mem hω]; exact_mod_cast hω
        · rw [Set.indicator_of_notMem hω]; exact Nat.cast_nonneg _

private lemma exists_secondMoment_bound' {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, secondMomentVal (n N) (m N) (P N) (G N) ≤ C := by
  obtain ⟨C, hC⟩ := hX2
  exact ⟨max C 1, lt_max_of_lt_right zero_lt_one,
    (eventually_map.mp hC).mono fun N hN ↦ hN.trans (le_max_left _ _)⟩

/-- Under `1 ≤ a`, `E[X_{i_*}^2] = O(1)`, and `0 < liminf κ_a`, the rates `κ_a` and `κ` are
eventually bounded uniformly away from `0` and `∞`. -/
theorem exists_pos_eventually_lt_kappaVal {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N in atTop,
      c ≤ kappaDegVal (n N) (m N) (P N) (G N) a ∧
      kappaDegVal (n N) (m N) (P N) (G N) a ≤ kappaVal (n N) (m N) (P N) (G N) ∧
      kappaVal (n N) (m N) (P N) (G N) ≤ C := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_secondMoment_bound' hX2
  let c : ℝ := Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop / 2
  have hc_pos : 0 < c := half_pos hκa
  have hEv_c : ∀ᶠ N in atTop, c < kappaDegVal (n N) (m N) (P N) (G N) a :=
    Filter.eventually_lt_of_lt_liminf (half_lt_self hκa)
      ⟨0, eventually_map.mpr (Eventually.of_forall fun N ↦ kappaDegVal_nonneg _ _ _ _ _)⟩
  refine ⟨c, Real.sqrt C₂, hc_pos, Real.sqrt_pos.mpr hC₂_pos, ?_⟩
  filter_upwards [hEv_c, hC₂] with N hNc hNC₂
  exact ⟨hNc.le, kappaDegVal_le_kappaVal ha (hG N),
    (kappaVal_le_sqrt_secondMomentVal (hG N)).trans (Real.sqrt_le_sqrt hNC₂)⟩

end Helpers

/-! ### 2. Active-Community Concentration (`Lemma L1`) -/

section LemmaL1

private lemma tendsto_cubed_div_sub_one_sq_zero {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2)) :
    Tendsto (fun N ↦ (m N : ℝ) ^ 3 / ((n N : ℝ) * ((n N : ℝ) - 1)) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N ↦ ((m N : ℝ) / ((n N : ℝ) * Real.log (n N) ^ 2)) ^ 3) atTop (𝓝 0) := by
    simpa using (hm_upper.tendsto_div_nhds_zero).pow 3
  have hlog_pow : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 6 : ℝ)) ^ 6) atTop (𝓝 0) := by
    have hlog := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    simpa using hlog.tendsto_div_nhds_zero.pow 6
  have h2 : Tendsto (fun N ↦ Real.log (n N) ^ 6 / (n N : ℝ)) atTop (𝓝 0) := by
    refine (hlog_pow.comp (tendsto_natCast_atTop_atTop.comp hn)).congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with N hNn
    have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
    simp only [Function.comp_apply, div_pow]
    rw [← Real.rpow_natCast ((n N : ℝ) ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hn_pos.le]
    norm_num
  have h3 : Tendsto (fun N ↦ ((n N : ℝ) / ((n N : ℝ) - 1)) ^ 2) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N ↦ (1 - 1 / (n N : ℝ))⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hn))).inv₀ (by norm_num)
    rw [sub_zero, inv_one] at hinv
    refine (by simpa using hinv.pow 2 : Tendsto (fun N ↦ ((1 - 1 / (n N : ℝ))⁻¹) ^ 2)
        atTop (𝓝 1)).congr' ?_
    filter_upwards [hn.eventually_ge_atTop 2] with N hNn
    have hn0 : (n N : ℝ) ≠ 0 := by exact_mod_cast (by omega : n N ≠ 0)
    have hn1 : (n N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
      linarith
    congr 1; field_simp [hn0, hn1]
  have hprod : Tendsto (fun N ↦ ((m N : ℝ) / ((n N : ℝ) * Real.log (n N) ^ 2)) ^ 3 *
      (Real.log (n N) ^ 6 / (n N : ℝ)) * ((n N : ℝ) / ((n N : ℝ) - 1)) ^ 2) atTop (𝓝 0) := by
    simpa using (h1.mul h2).mul h3
  refine hprod.congr' ?_
  filter_upwards [hn.eventually_ge_atTop 2] with N hNn
  have hn0 : (n N : ℝ) ≠ 0 := by exact_mod_cast (by omega : n N ≠ 0)
  have hn1 : (n N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
    linarith
  have hlog_ne : Real.log (n N) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n N))).ne'
  field_simp [hn0, hn1, hlog_ne]

/-- Under `n → ∞`, `m = o(n * (log n)^2)`, independence, vertex-exchangeability, and
`E[X_{i_*}^2] = O(1)`, the probability that two distinct vertices share at least `3` active
communities tends to `0`. -/
theorem tendsto_probReal_hasCommonPairGeThree {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N))) :
    Tendsto (fun N ↦ (P N).real {ω | HasCommonPairGeThree (G N · ω)}) atTop (𝓝 0) := by
  classical
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_secondMoment_bound' hX2
  have hlim : Tendsto (fun N ↦
      (1 / 12 : ℝ) * C₂ ^ 3 * ((m N : ℝ) ^ 3 / ((n N : ℝ) * ((n N : ℝ) - 1)) ^ 2))
      atTop (𝓝 0) := by
    simpa using (tendsto_cubed_div_sub_one_sq_zero hn hm_upper).const_mul ((1 / 12 : ℝ) * C₂ ^ 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hC₂, hn.eventually_ge_atTop 2] with N hX hNn
  have hG : ∀ i, AEMeasurable (G N i) (P N) :=
    fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
    linarith
  have hdesc2 : (Nat.descFactorial (n N) 2 : ℝ) = (n N : ℝ) * ((n N : ℝ) - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_one]; ring
  have hdesc2_pos : (0 : ℝ) < (Nat.descFactorial (n N) 2 : ℝ) := by
    rw [hdesc2]; exact mul_pos hn_pos hn1_pos
  have hsub : {ω | HasCommonPairGeThree (G N · ω)} ⊆
      ⋃ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard 2,
        ⋃ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 3,
          ⋂ l : Fin (m N), G N l ⁻¹'
            (if l ∈ T then {H | U ⊆ nonIsolatedVerts H} else Set.univ) := by
    intro ω hω
    obtain ⟨u, v, huv, h3⟩ := hasCommonPairGeThree_iff.mp hω
    let S : Finset (Fin (m N)) :=
      Finset.univ.filter fun l ↦ 0 < vertDeg (G N l ω) u ∧ 0 < vertDeg (G N l ω) v
    have hS3 : 3 ≤ S.card := by simpa [commonActiveCommCount_def] using h3
    obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq hS3
    refine Set.mem_iUnion₂.mpr ⟨({u, v} : Finset (Fin (n N))),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩,
      Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT3⟩,
        Set.mem_iInter.mpr fun l ↦ ?_⟩⟩
    by_cases hl : l ∈ T
    · have hlS := (Finset.mem_filter.mp (hTS hl)).2
      simp only [ite_eq_left hl, Set.mem_preimage, Set.mem_ofPred_eq, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, mem_nonIsolatedVerts]
      exact hlS
    · simp [ite_eq_right hl]
  let z : Fin (m N) → ℝ := fun l ↦
    ∫ ω, (Nat.descFactorial (nonIsolatedCount (G N l ω)) 2 : ℝ) ∂(P N)
  have hz_nn : ∀ l, 0 ≤ z l := fun l ↦ integral_descFactorial_nonIsolatedCount_nonneg _ _ _
  have hterm : ∀ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard 2,
      ∀ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 3,
        (P N).real (⋂ l : Fin (m N), G N l ⁻¹'
          (if l ∈ T then {H | U ⊆ nonIsolatedVerts H} else Set.univ)) =
          (∏ l ∈ T, z l) / (Nat.descFactorial (n N) 2 : ℝ) ^ 3 := fun U hU T hT ↦ by
    rw [probReal_iInter_simpleGraph (hIndep N)]
    have hU2 : U.card = 2 := (Finset.mem_powersetCard.mp hU).2
    have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
    calc ∏ l : Fin (m N), (P N).real (G N l ⁻¹'
            (if l ∈ T then {H | U ⊆ nonIsolatedVerts H} else Set.univ))
        = (∏ l ∈ T, (P N).real (G N l ⁻¹'
              (if l ∈ T then {H | U ⊆ nonIsolatedVerts H} else Set.univ))) *
            (∏ l ∈ Finset.univ \ T, (P N).real (G N l ⁻¹'
              (if l ∈ T then {H | U ⊆ nonIsolatedVerts H} else Set.univ))) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l ↦ l ∈ T),
            show Finset.univ.filter (fun l : Fin (m N) ↦ l ∈ T) = T by ext; simp,
            show Finset.univ.filter (fun l : Fin (m N) ↦ l ∉ T) = Finset.univ \ T by ext; simp]
      _ = (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ)) *
            (∏ _ ∈ Finset.univ \ T, (1 : ℝ)) := by
          refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun l hl ↦ ?_)
            (Finset.prod_congr rfl fun l hl ↦ ?_)
          · simp only [ite_eq_left hl]
            change (P N).real {ω | U ⊆ nonIsolatedVerts (G N l ω)} = _
            rw [probReal_subset_nonIsolatedVerts_eq (hSymm N l) U, hU2]
          · have hl' : l ∉ T := (Finset.mem_sdiff.mp hl).2
            simp [ite_eq_right hl']
      _ = (∏ l ∈ T, z l) / (Nat.descFactorial (n N) 2 : ℝ) ^ 3 := by
          rw [Finset.prod_const_one, mul_one, Finset.prod_div_distrib, Finset.prod_const, hT3]
  have hsum_T : ∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 3,
      (∏ l ∈ T, z l) / (Nat.descFactorial (n N) 2 : ℝ) ^ 3 ≤
      ((m N : ℝ) * C₂) ^ 3 / (6 * (Nat.descFactorial (n N) 2 : ℝ) ^ 3) := by
    rw [← Finset.sum_div]
    have h1 := sum_powersetCard_prod_le (m N) 3 hz_nn
    have h2 : ∑ l : Fin (m N), z l ≤ (m N : ℝ) * C₂ :=
      (sum_integral_descFactorial_nonIsolatedCount_le hG).trans
        (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _))
    have hpow : (∑ l : Fin (m N), z l) ^ 3 / (Nat.factorial 3 : ℝ) ≤ ((m N : ℝ) * C₂) ^ 3 / 6 := by
      have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac3]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hz_nn _) h2 3) (by norm_num)
    calc (∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 3, ∏ l ∈ T, z l) /
            (Nat.descFactorial (n N) 2 : ℝ) ^ 3
        ≤ (((m N : ℝ) * C₂) ^ 3 / 6) / (Nat.descFactorial (n N) 2 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (h1.trans hpow) (pow_nonneg hdesc2_pos.le 3)
      _ = ((m N : ℝ) * C₂) ^ 3 / (6 * (Nat.descFactorial (n N) 2 : ℝ) ^ 3) := by ring
  calc (P N).real {ω | HasCommonPairGeThree (G N · ω)}
      ≤ (P N).real (⋃ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard 2,
          ⋃ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 3,
            ⋂ l : Fin (m N), G N l ⁻¹'
              (if l ∈ T then {H | U ⊆ nonIsolatedVerts H} else Set.univ)) :=
        measureReal_mono hsub (measure_ne_top (P N) _)
    _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard 2,
          (P N).real (⋃ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 3,
            ⋂ l : Fin (m N), G N l ⁻¹'
              (if l ∈ T then {H | U ⊆ nonIsolatedVerts H} else Set.univ)) :=
        measureReal_biUnion_finset_le (P N) _ _
    _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard 2,
          ∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 3,
            (P N).real (⋂ l : Fin (m N), G N l ⁻¹'
              (if l ∈ T then {H | U ⊆ nonIsolatedVerts H} else Set.univ)) :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le (P N) _ _
    _ = ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard 2,
          ∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 3,
            (∏ l ∈ T, z l) / (Nat.descFactorial (n N) 2 : ℝ) ^ 3 :=
        Finset.sum_congr rfl fun U hU ↦ Finset.sum_congr rfl fun T hT ↦ hterm U hU T hT
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (n N))).powersetCard 2,
          ((m N : ℝ) * C₂) ^ 3 / (6 * (Nat.descFactorial (n N) 2 : ℝ) ^ 3) :=
        Finset.sum_le_sum fun _ _ ↦ hsum_T
    _ = ((n N).choose 2 : ℝ) *
          (((m N : ℝ) * C₂) ^ 3 / (6 * (Nat.descFactorial (n N) 2 : ℝ) ^ 3)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ = (1 / 12 : ℝ) * C₂ ^ 3 * ((m N : ℝ) ^ 3 / ((n N : ℝ) * ((n N : ℝ) - 1)) ^ 2) := by
        have hch : (2 : ℝ) * ((n N).choose 2 : ℝ) = (Nat.descFactorial (n N) 2 : ℝ) := by
          exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n N) 2).symm
        rw [show ((n N).choose 2 : ℝ) = (Nat.descFactorial (n N) 2 : ℝ) / 2 by linarith, hdesc2]
        have hne : (n N : ℝ) * ((n N : ℝ) - 1) ≠ 0 := (mul_pos hn_pos hn1_pos).ne'
        field_simp [hne]; ring

private lemma tendsto_pow_mul_exp_neg_mul_zero (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-c * x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-u)) atTop (𝓝 0) := by
    simpa [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) 1 zero_lt_one
  have hcomp := hlim.comp (tendsto_id.const_mul_atTop hc)
  have hdiv : Tendsto (fun x : ℝ ↦ (c ^ k)⁻¹ * ((c * x) ^ k * Real.exp (-(c * x))))
      atTop (𝓝 0) := by
    simpa using hcomp.const_mul (c ^ k)⁻¹
  refine hdiv.congr fun x ↦ ?_
  rw [mul_pow, show -(c * x) = -c * x by ring]
  field_simp [hc.ne']

/-- For every `k : ℕ`, under `1 ≤ a`, `n → ∞`, `m = o(n * (log n)^2)`, `m / n → ∞`, independence,
vertex-exchangeability, `E[X_{i_*}^2] = O(1)`, and `0 < liminf κ_a`, the probability that at least
one vertex active in `k` communities shares `≥ 2` active communities with another vertex tends to
`0`. -/
theorem tendsto_probReal_NPrimeCount_pos {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (k : ℕ) :
    Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NPrimeCount (G N · ω) k}) atTop (𝓝 0) := by
  classical
  rcases le_or_gt k 1 with hk1 | hk2
  · refine tendsto_const_nhds.congr (fun N ↦ ?_)
    have h0 : {ω | 1 ≤ NPrimeCount (G N · ω) k} = (∅ : Set (Ω N)) := by
      ext ω; simp [NPrimeCount_eq_zero_of_le_one _ hk1]
    rw [h0, measureReal_empty]
  · have hA_lim := tendsto_probReal_hasCommonPairGeThree hn hm_upper hIndep hSymm hX2
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_secondMoment_bound' hX2
    obtain ⟨c, Cκ, hc_pos, hCκ_pos, hκ_bounds⟩ :=
      exists_pos_eventually_lt_kappaVal ha hSymm hX2 hκa
    have hUnif := tendsto_uniform_prod_one_sub_div hn
      (isLittleO_sq_of_isLittleO_mul_log_sq hn hm_upper) hSymm hX2 k 1 zero_lt_one
    let N'' : ∀ {n' m' : ℕ}, (Fin m' → SimpleGraph (Fin n')) → ℕ := fun H ↦
      ∑ v : Fin _, ∑ u ∈ Finset.univ.erase v,
        if activeCommCount H v = k ∧ commonActiveCommCount H u v = 2 then 1 else 0
    let M₂ : ℝ := 2 * C₂ ^ 2 * Cκ ^ (k - 2)
    have hdecay : Tendsto (fun N ↦
        M₂ * (((m N : ℝ) / n N) ^ k * Real.exp (-c * ((m N : ℝ) / n N)))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_mul_exp_neg_mul_zero k hc_pos).comp hm_div).const_mul M₂
    have hN''_lim : Tendsto (fun N ↦ ∫ ω, (N'' (G N · ω) : ℝ) ∂(P N)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_
      filter_upwards [hC₂, hκ_bounds, hUnif, hn.eventually_ge_atTop 2,
        hm_div.eventually_gt_atTop 0] with N hX hκ hUB hNn hmn
      have hG : ∀ i, AEMeasurable (G N i) (P N) :=
        fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
      have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
      have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
        linarith
      have hdesc2 : (Nat.descFactorial (n N) 2 : ℝ) = (n N : ℝ) * ((n N : ℝ) - 1) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_one]; ring
      have hdesc2_pos : (0 : ℝ) < (Nat.descFactorial (n N) 2 : ℝ) := by
        rw [hdesc2]; exact mul_pos hn_pos hn1_pos
      have hm_pos : (0 : ℝ) < (m N : ℝ) := by
        by_contra hm0; have h0 : (m N : ℝ) ≤ 0 := le_of_not_gt hm0
        have : (m N : ℝ) / (n N : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hn_pos.le
        linarith
      have hm1 : 1 ≤ m N := by exact_mod_cast (by
        by_contra hlt; have : m N = 0 := by omega
        simp [this] at hm_pos)
      let x : Fin (m N) → ℝ := fun l ↦ ∫ ω, (nonIsolatedCount (G N l ω) : ℝ) ∂(P N)
      let z : Fin (m N) → ℝ := fun l ↦
        ∫ ω, (Nat.descFactorial (nonIsolatedCount (G N l ω)) 2 : ℝ) ∂(P N)
      have hx_nn : ∀ l, 0 ≤ x l := fun l ↦ integral_nonIsolatedCount_nonneg _ _ _
      have hz_nn : ∀ l, 0 ≤ z l := fun l ↦ integral_descFactorial_nonIsolatedCount_nonneg _ _ _
      have hpair_le : ∀ (v : Fin (n N)) (u : Fin (n N)), u ≠ v →
          (P N).real {ω | activeCommCount (G N · ω) v = k ∧
            commonActiveCommCount (G N · ω) u v = 2} ≤
            2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) *
              (((m N : ℝ) * C₂) ^ 2 / (2 * (Nat.descFactorial (n N) 2 : ℝ) ^ 2)) *
              ((((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) ^ (k - 2) /
                ((k - 2).factorial : ℝ)) := fun v u huv ↦ by
        let Ev : Finset (Fin (m N)) → Finset (Fin (m N)) → Set (Ω N) := fun T B ↦
          ⋂ l : Fin (m N), G N l ⁻¹' (if l ∈ T then {H | ({u, v} : Finset (Fin (n N))) ⊆
            nonIsolatedVerts H} else if l ∈ B then {H | 0 < vertDeg H v} else {H | vertDeg H v = 0})
        have hsub_pair : {ω | activeCommCount (G N · ω) v = k ∧
              commonActiveCommCount (G N · ω) u v = 2} ⊆
            ⋃ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
              ⋃ B ∈ (Finset.univ \ T).powersetCard (k - 2), Ev T B := by
          intro ω ⟨hact, hcom⟩
          let S : Finset (Fin (m N)) := Finset.univ.filter fun l ↦ 0 < vertDeg (G N l ω) v
          let T : Finset (Fin (m N)) :=
            Finset.univ.filter fun l ↦ 0 < vertDeg (G N l ω) u ∧ 0 < vertDeg (G N l ω) v
          have hTS : T ⊆ S := fun l hl ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.2⟩
          have hSc : S.card = k := by simpa [S, activeCommCount_def] using hact
          have hTc : T.card = 2 := by simpa [T, commonActiveCommCount_def] using hcom
          let B : Finset (Fin (m N)) := S \ T
          have hBc : B.card = k - 2 := by rw [Finset.card_sdiff_of_subset hTS, hSc, hTc]
          refine Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩,
            Set.mem_iUnion₂.mpr ⟨B, Finset.mem_powersetCard.mpr
              ⟨fun l hl ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hl).2⟩,
              hBc⟩, Set.mem_iInter.mpr fun l ↦ ?_⟩⟩
          by_cases hlT : l ∈ T
          · have hl' := (Finset.mem_filter.mp hlT).2
            simp only [ite_eq_left hlT, Set.mem_preimage, Set.mem_ofPred_eq,
              Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_nonIsolatedVerts]
            exact hl'
          · by_cases hlB : l ∈ B
            · have hl' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hlB).1).2
              simp [ite_eq_right hlT, ite_eq_left hlB, hl']
            · have hlS : l ∉ S := fun hmem ↦ hlB (Finset.mem_sdiff.mpr ⟨hmem, hlT⟩)
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                Nat.le_zero] at hlS
              simp [ite_eq_right hlT, ite_eq_right hlB, hlS]
        have hterm_Ev : ∀ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
            ∀ B ∈ (Finset.univ \ T).powersetCard (k - 2),
              (P N).real (Ev T B) ≤
                (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ)) *
                  (∏ l ∈ B, x l / (n N : ℝ)) *
                  (2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N))) := by
          intro T hT B hB
          have hdisjTB : Disjoint T B := Finset.disjoint_left.mpr fun l hlT hlB ↦
            (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB).1 hlB)).2 hlT
          have hTc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
          have hBc : B.card = k - 2 := (Finset.mem_powersetCard.mp hB).2
          have hTBc : (T ∪ B).card = k := by
            rw [Finset.card_union_of_disjoint hdisjTB, hTc, hBc]; omega
          have hUB_TB := hUB (T ∪ B) hTBc.le
          have hK_pos : 0 < Real.exp (((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) :=
            Real.exp_pos _
          have hprod_le : ∏ j ∈ Finset.univ \ (T ∪ B), (1 - x j / (n N : ℝ)) ≤
              2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) := by
            have h1 := (abs_lt.mp hUB_TB).2
            have h2 : (∏ j ∈ Finset.univ \ (T ∪ B), (1 - x j / (n N : ℝ))) *
                Real.exp (((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) < 2 := by
              linarith
            rw [show -((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N) =
                -(((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) by ring, Real.exp_neg]
            exact ((lt_div_iff₀ hK_pos).mpr h2).le.trans_eq (div_eq_mul_inv _ _)
          have hpart : ∀ f : Fin (m N) → ℝ, ∏ l : Fin (m N), f l =
              (∏ l ∈ T, f l) * (∏ l ∈ B, f l) * (∏ l ∈ Finset.univ \ (T ∪ B), f l) := fun f ↦ by
            rw [← Finset.prod_union hdisjTB, ← Finset.prod_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.subset_univ _)]
          have hEv_eq : (P N).real (Ev T B) =
              (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ)) *
                (∏ l ∈ B, x l / (n N : ℝ)) *
                (∏ l ∈ Finset.univ \ (T ∪ B), (1 - x l / (n N : ℝ))) := by
            rw [show Ev T B = _ from rfl, probReal_iInter_simpleGraph (hIndep N), hpart]
            refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
              (Finset.prod_congr rfl fun l hl ↦ by
                simp only [ite_eq_left hl]
                change (P N).real {ω | ({u, v} : Finset (Fin (n N))) ⊆
                  nonIsolatedVerts (G N l ω)} = _
                rw [probReal_subset_nonIsolatedVerts_eq (hSymm N l), Finset.card_pair huv])
              (Finset.prod_congr rfl fun l hl ↦ by
                have hlT := Finset.disjoint_left.mp hdisjTB.symm hl
                simp only [ite_eq_right hlT, ite_eq_left hl]
                exact probReal_vertDeg_pos_eq_integral_nonIsolatedCount
                  (by omega : 1 ≤ n N) (hSymm N l) v))
              (Finset.prod_congr rfl fun l hl ↦ by
                have hls := (Finset.mem_sdiff.mp hl).2
                simp only [Finset.mem_union, not_or] at hls
                simp only [ite_eq_right hls.1, ite_eq_right hls.2]
                exact probReal_vertDeg_eq_zero (by omega : 1 ≤ n N) (hSymm N l) v)
          rw [hEv_eq]
          exact mul_le_mul_of_nonneg_left hprod_le (mul_nonneg
            (Finset.prod_nonneg fun l _ ↦ div_nonneg (hz_nn l) hdesc2_pos.le)
            (Finset.prod_nonneg fun l _ ↦ div_nonneg (hx_nn l) hn_pos.le))
        have hsum_B : ∀ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
            ∑ B ∈ (Finset.univ \ T).powersetCard (k - 2),
              (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ)) *
                (∏ l ∈ B, x l / (n N : ℝ)) *
                (2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N))) ≤
            2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) *
              (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ)) *
              ((((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) ^ (k - 2) /
                ((k - 2).factorial : ℝ)) := fun T _ ↦ by
          have hle_univ : ∑ B ∈ (Finset.univ \ T).powersetCard (k - 2),
                ∏ l ∈ B, x l / (n N : ℝ) ≤
              (((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) ^ (k - 2) /
                ((k - 2).factorial : ℝ) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.powersetCard_mono Finset.sdiff_subset)
              fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ div_nonneg (hx_nn _) hn_pos.le).trans ?_
            have h1 := sum_powersetCard_prod_le (m N) (k - 2)
              (fun l ↦ div_nonneg (hx_nn l) hn_pos.le)
            have hsum_eq : ∑ l : Fin (m N), x l / (n N : ℝ) =
                ((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N) := by
              rw [← Finset.sum_div, sum_integral_nonIsolatedCount_eq hm1]
              field_simp [hn_pos.ne']
            rwa [hsum_eq] at h1
          calc ∑ B ∈ (Finset.univ \ T).powersetCard (k - 2),
                  (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ)) *
                    (∏ l ∈ B, x l / (n N : ℝ)) *
                    (2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)))
              = (2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) *
                  (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ))) *
                  ∑ B ∈ (Finset.univ \ T).powersetCard (k - 2), ∏ l ∈ B, x l / (n N : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ ↦ by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hle_univ (mul_nonneg (by positivity)
                (Finset.prod_nonneg fun _ _ ↦ div_nonneg (hz_nn _) hdesc2_pos.le))
        have hsum_T : ∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
              (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ)) ≤
            ((m N : ℝ) * C₂) ^ 2 / (2 * (Nat.descFactorial (n N) 2 : ℝ) ^ 2) := by
          have h1 := sum_powersetCard_prod_le (m N) 2
            (fun l ↦ div_nonneg (hz_nn l) hdesc2_pos.le)
          have hsum_z : ∑ l : Fin (m N), z l / (Nat.descFactorial (n N) 2 : ℝ) ≤
              ((m N : ℝ) * C₂) / (Nat.descFactorial (n N) 2 : ℝ) := by
            rw [← Finset.sum_div]
            exact div_le_div_of_nonneg_right
              ((sum_integral_descFactorial_nonIsolatedCount_le hG).trans
                (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _))) hdesc2_pos.le
          have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
          calc ∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
                  (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ))
              ≤ (∑ l : Fin (m N), z l / (Nat.descFactorial (n N) 2 : ℝ)) ^ 2 / 2 := by
                rwa [hfac2] at h1
            _ ≤ (((m N : ℝ) * C₂) / (Nat.descFactorial (n N) 2 : ℝ)) ^ 2 / 2 :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀
                  (Finset.sum_nonneg fun _ _ ↦ div_nonneg (hz_nn _) hdesc2_pos.le) hsum_z 2)
                  (by norm_num)
            _ = ((m N : ℝ) * C₂) ^ 2 / (2 * (Nat.descFactorial (n N) 2 : ℝ) ^ 2) := by ring
        calc (P N).real {ω | activeCommCount (G N · ω) v = k ∧
                commonActiveCommCount (G N · ω) u v = 2}
            ≤ (P N).real (⋃ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
                ⋃ B ∈ (Finset.univ \ T).powersetCard (k - 2), Ev T B) :=
              measureReal_mono hsub_pair (measure_ne_top (P N) _)
          _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
                (P N).real (⋃ B ∈ (Finset.univ \ T).powersetCard (k - 2), Ev T B) :=
              measureReal_biUnion_finset_le (P N) _ _
          _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
                ∑ B ∈ (Finset.univ \ T).powersetCard (k - 2), (P N).real (Ev T B) :=
              Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le (P N) _ _
          _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
                ∑ B ∈ (Finset.univ \ T).powersetCard (k - 2),
                  (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ)) *
                    (∏ l ∈ B, x l / (n N : ℝ)) *
                    (2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N))) :=
              Finset.sum_le_sum fun T hT ↦ Finset.sum_le_sum fun B hB ↦ hterm_Ev T hT B hB
          _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
                2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) *
                  (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ)) *
                  ((((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) ^ (k - 2) /
                    ((k - 2).factorial : ℝ)) :=
              Finset.sum_le_sum fun T hT ↦ hsum_B T hT
          _ = 2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) *
                (∑ T ∈ (Finset.univ : Finset (Fin (m N))).powersetCard 2,
                  (∏ l ∈ T, z l / (Nat.descFactorial (n N) 2 : ℝ))) *
                ((((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) ^ (k - 2) /
                  ((k - 2).factorial : ℝ)) := by
              rw [← Finset.sum_mul, Finset.mul_sum]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsum_T (by positivity))
                (div_nonneg (pow_nonneg (mul_nonneg hmn.le
                  (kappaVal_nonneg _ _ _ _)) _) (Nat.cast_nonneg _))
      have hcard_off : ((n N : ℝ) * ((n N : ℝ) - 1)) =
          ∑ v : Fin (n N), ∑ _ ∈ (Finset.univ : Finset (Fin (n N))).erase v, (1 : ℝ) := by
        simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n N), Nat.cast_one]
      have hint_eq : ∫ ω, (N'' (G N · ω) : ℝ) ∂(P N) =
          ∑ v : Fin (n N), ∑ u ∈ Finset.univ.erase v,
            (P N).real {ω | activeCommCount (G N · ω) v = k ∧
              commonActiveCommCount (G N · ω) u v = 2} := by
        let indF : Fin (n N) → Fin (n N) → (Fin (m N) → SimpleGraph (Fin (n N))) → ℝ :=
          fun v u g ↦
            ({g' : Fin (m N) → SimpleGraph (Fin (n N)) |
              activeCommCount g' v = k ∧ commonActiveCommCount g' u v = 2}).indicator
              (fun _ ↦ (1 : ℝ)) g
        have hcast : (fun ω ↦ (N'' (G N · ω) : ℝ)) = fun ω ↦
            ∑ v : Fin (n N), ∑ u ∈ Finset.univ.erase v, indF v u (G N · ω) := by
          ext ω; simp only [N'', Nat.cast_sum]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hvu : activeCommCount (G N · ω) v = k ∧
              commonActiveCommCount (G N · ω) u v = 2 <;> simp [indF, hvu]
        rw [hcast, integral_finsetSum Finset.univ fun v _ ↦
          integrable_of_aemeasurable_pi_simpleGraph hG fun g ↦
            ∑ u ∈ Finset.univ.erase v, indF v u g]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [integral_finsetSum (Finset.univ.erase v) fun u _ ↦
          integrable_of_aemeasurable_pi_simpleGraph hG (indF v u)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        let Qset : Set (Ω N) :=
          {ω | activeCommCount (G N · ω) v = k ∧ commonActiveCommCount (G N · ω) u v = 2}
        have hnull : NullMeasurableSet Qset (P N) := nullMeasurableSet_pi_simpleGraph hG
          (fun g ↦ activeCommCount g v = k ∧ commonActiveCommCount g u v = 2)
        have hind : (fun ω ↦ indF v u (G N · ω)) = Qset.indicator (fun _ ↦ 1) := by
          ext ω
          by_cases hω : activeCommCount (G N · ω) v = k ∧
              commonActiveCommCount (G N · ω) u v = 2
          · simp [indF, Qset, hω]
          · simp [indF, Qset, hω]
        rw [hind, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
      have hfac_ge1 : (1 : ℝ) ≤ ((k - 2).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
      have hratio_le : (n N : ℝ) / ((n N : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hn1_pos]; linarith [show (2 : ℝ) ≤ (n N : ℝ) from by exact_mod_cast hNn]
      have hexp_le : Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) ≤
          Real.exp (-c * ((m N : ℝ) / n N)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hκ.1, hκ.2.1, hmn]
      have hpow_κ : kappaVal (n N) (m N) (P N) (G N) ^ (k - 2) ≤ Cκ ^ (k - 2) :=
        pow_le_pow_left₀ (kappaVal_nonneg _ _ _ _) hκ.2.2 (k - 2)
      have hpow_m : ((m N : ℝ) / n N) ^ 2 * ((m N : ℝ) / n N) ^ (k - 2) =
          ((m N : ℝ) / n N) ^ k := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      calc ∫ ω, (N'' (G N · ω) : ℝ) ∂(P N)
          ≤ ∑ v : Fin (n N), ∑ _ ∈ (Finset.univ : Finset (Fin (n N))).erase v,
              (2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) *
                (((m N : ℝ) * C₂) ^ 2 / (2 * (Nat.descFactorial (n N) 2 : ℝ) ^ 2)) *
                ((((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) ^ (k - 2) /
                  ((k - 2).factorial : ℝ))) := by
            rw [hint_eq]
            exact Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u hu ↦
              hpair_le v u (Finset.ne_of_mem_erase hu)
        _ = (Nat.descFactorial (n N) 2 : ℝ) *
              (2 * Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) *
                (((m N : ℝ) * C₂) ^ 2 / (2 * (Nat.descFactorial (n N) 2 : ℝ) ^ 2)) *
                ((((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) ^ (k - 2) /
                  ((k - 2).factorial : ℝ))) := by
            rw [hdesc2, hcard_off, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_mul]; simp only [one_mul]
        _ = C₂ ^ 2 * ((n N : ℝ) / ((n N : ℝ) - 1)) *
              (((m N : ℝ) / n N) ^ 2 * ((m N : ℝ) / n N) ^ (k - 2)) *
              kappaVal (n N) (m N) (P N) (G N) ^ (k - 2) *
              Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) /
              ((k - 2).factorial : ℝ) := by
            rw [hdesc2]
            simp only [mul_pow, div_pow]
            field_simp [hn_pos.ne', hn1_pos.ne']
        _ ≤ C₂ ^ 2 * 2 * ((m N : ℝ) / n N) ^ k * Cκ ^ (k - 2) *
              Real.exp (-c * ((m N : ℝ) / n N)) / 1 := by
            rw [hpow_m]
            refine div_le_div₀ (by positivity) ?_ zero_lt_one hfac_ge1
            refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
            refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (kappaVal_nonneg _ _ _ _) _)).trans
              (mul_le_mul_of_nonneg_left hpow_κ (by positivity))
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio_le (sq_nonneg _)) (pow_nonneg hmn.le k)
        _ = M₂ * (((m N : ℝ) / n N) ^ k * Real.exp (-c * ((m N : ℝ) / n N))) := by
            dsimp only [M₂]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hA_lim.add hN''_lim) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards with N
    have hG : ∀ i, AEMeasurable (G N i) (P N) :=
      fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
    have hsub : {ω | 1 ≤ NPrimeCount (G N · ω) k} ⊆
        {ω | HasCommonPairGeThree (G N · ω)} ∪ {ω | 1 ≤ N'' (G N · ω)} := by
      intro ω hω
      by_cases hA : HasCommonPairGeThree (G N · ω)
      · exact Or.inl hA
      · refine Or.inr ?_
        have hpos : 0 < NPrimeCount (G N · ω) k := hω
        rw [NPrimeCount_def, Finset.sum_pos_iff] at hpos
        obtain ⟨v, _, hv⟩ := hpos
        rw [Finset.sum_pos_iff] at hv
        obtain ⟨u, hu, huv⟩ := hv
        split_ifs at huv with hcond
        · have hu_ne : u ≠ v := Finset.ne_of_mem_erase hu
          have hle2 : commonActiveCommCount (G N · ω) u v ≤ 2 := by
            by_contra h3; push Not at h3
            exact hA (hasCommonPairGeThree_iff.mpr ⟨u, v, hu_ne, h3⟩)
          have heq2 : commonActiveCommCount (G N · ω) u v = 2 := by omega
          have h1 : 1 ≤ if activeCommCount (G N · ω) v = k ∧
              commonActiveCommCount (G N · ω) u v = 2 then 1 else 0 := by
            simp [hcond.1, heq2]
          exact h1.trans ((Finset.single_le_sum
            (f := fun u' ↦ if activeCommCount (G N · ω) v = k ∧
              commonActiveCommCount (G N · ω) u' v = 2 then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) hu).trans
            (Finset.single_le_sum
              (f := fun v' ↦ ∑ u' ∈ Finset.univ.erase v',
                if activeCommCount (G N · ω) v' = k ∧
                  commonActiveCommCount (G N · ω) u' v' = 2 then 1 else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)))
        · simp only [Nat.lt_irrefl] at huv
    have hmark := probReal_ge_one_le_integral_nat
      (integrable_of_aemeasurable_pi_simpleGraph hG fun g ↦ (N'' g : ℝ))
      (nullMeasurableSet_pi_simpleGraph hG fun g ↦ 1 ≤ N'' g)
    exact (measureReal_mono hsub (measure_ne_top (P N) _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl hmark))

private lemma exists_asymp_vertex_probs {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (k : ℕ) :
    ∃ err₁ err₂ err₃ : ℕ → ℝ,
      Tendsto err₁ atTop (𝓝 0) ∧ Tendsto err₂ atTop (𝓝 0) ∧ Tendsto err₃ atTop (𝓝 0) ∧
      ∀ᶠ N in atTop,
        (∀ v : Fin (n N),
          (P N).real {ω | activeCommCount (G N · ω) v = k} =
            (kappaVal (n N) (m N) (P N) (G N) ^ k / (k.factorial : ℝ)) *
              ((m N : ℝ) / n N) ^ k *
              Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) *
              (1 + err₁ N)) ∧
        (∀ v : Fin (n N),
          (P N).real {ω | minDegActiveCommCount (G N · ω) a v = k ∧
              activeCommCount (G N · ω) v = k} =
            (kappaDegVal (n N) (m N) (P N) (G N) a ^ k / (k.factorial : ℝ)) *
              ((m N : ℝ) / n N) ^ k *
              Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) *
              (1 + err₂ N)) ∧
        (∀ u v : Fin (n N), u ≠ v →
          (P N).real {ω | minDegActiveCommCount (G N · ω) a u = k ∧
              activeCommCount (G N · ω) u = k ∧
              minDegActiveCommCount (G N · ω) a v = k ∧
              activeCommCount (G N · ω) v = k} =
            (kappaDegVal (n N) (m N) (P N) (G N) a ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) *
              ((m N : ℝ) / n N) ^ (2 * k) *
              Real.exp (-2 * ((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) *
              (1 + err₃ N)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hn.eventually_ge_atTop 2)
  let n₁ : ℕ → ℕ := fun N ↦ n (N + N₀)
  let m₁ : ℕ → ℕ := fun N ↦ m (N + N₀)
  let Ω₁ : ℕ → Type _ := fun N ↦ Ω (N + N₀)
  let P₁ : ∀ N, Measure (Ω₁ N) := fun N ↦ P (N + N₀)
  let G₁ : ∀ N, Fin (m₁ N) → Ω₁ N → SimpleGraph (Fin (n₁ N)) := fun N ↦ G (N + N₀)
  let u₁ : ∀ N, Fin (n₁ N) := fun N ↦
    ⟨0, by dsimp only [n₁]; have := hN₀ (N + N₀) (Nat.le_add_left _ _); omega⟩
  let v₁ : ∀ N, Fin (n₁ N) := fun N ↦
    ⟨1, by dsimp only [n₁]; have := hN₀ (N + N₀) (Nat.le_add_left _ _); omega⟩
  have huv₁ : ∀ᶠ N in atTop, u₁ N ≠ v₁ N :=
    Eventually.of_forall fun N h ↦ by simp [u₁, v₁, Fin.ext_iff] at h
  have hshift : Tendsto (fun N : ℕ ↦ N + N₀) atTop atTop := tendsto_add_atTop_nat N₀
  have hn₁ : Tendsto n₁ atTop atTop := hn.comp hshift
  have hm_sq₁ : (fun N ↦ (m₁ N : ℝ)) =o[atTop] (fun N ↦ (n₁ N : ℝ) ^ 2) :=
    (isLittleO_sq_of_isLittleO_mul_log_sq hn hm_upper).comp_tendsto hshift
  have hm_div₁ : Tendsto (fun N ↦ (m₁ N : ℝ) / n₁ N) atTop atTop := hm_div.comp hshift
  have hX2₁ : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ secondMomentVal (n₁ N) (m₁ N) (P₁ N) (G₁ N)) := by
    obtain ⟨C, hC⟩ := hX2
    exact ⟨C, eventually_map.mpr (hshift.eventually (eventually_map.mp hC))⟩
  obtain ⟨c, Cκ, hc, _, hκb⟩ := exists_pos_eventually_lt_kappaVal ha hSymm hX2 hκa
  have hκb₁ : ∀ᶠ N in atTop, c ≤ kappaDegVal (n₁ N) (m₁ N) (P₁ N) (G₁ N) a ∧
      kappaDegVal (n₁ N) (m₁ N) (P₁ N) (G₁ N) a ≤ kappaVal (n₁ N) (m₁ N) (P₁ N) (G₁ N) ∧
      kappaVal (n₁ N) (m₁ N) (P₁ N) (G₁ N) ≤ Cκ := hshift.eventually hκb
  have hκ₁ : 0 < Filter.liminf (fun N ↦ kappaVal (n₁ N) (m₁ N) (P₁ N) (G₁ N)) atTop := by
    have hbdd : Filter.IsCoboundedUnder (· ≥ ·) atTop
        (fun N ↦ kappaVal (n₁ N) (m₁ N) (P₁ N) (G₁ N)) :=
      IsBoundedUnder.isCoboundedUnder_ge ⟨Cκ, eventually_map.mpr (hκb₁.mono fun _ h ↦ h.2.2)⟩
    exact lt_of_lt_of_le hc (Filter.le_liminf_of_le hbdd (hκb₁.mono fun _ h ↦ h.1.trans h.2.1))
  have hκa₁ : 0 < Filter.liminf (fun N ↦ kappaDegVal (n₁ N) (m₁ N) (P₁ N) (G₁ N) a) atTop := by
    have hbdd : Filter.IsCoboundedUnder (· ≥ ·) atTop
        (fun N ↦ kappaDegVal (n₁ N) (m₁ N) (P₁ N) (G₁ N) a) :=
      IsBoundedUnder.isCoboundedUnder_ge
        ⟨Cκ, eventually_map.mpr (hκb₁.mono fun _ h ↦ h.2.1.trans h.2.2)⟩
    exact lt_of_lt_of_le hc (Filter.le_liminf_of_le hbdd (hκb₁.mono fun _ h ↦ h.1))
  obtain ⟨err₁', herr₁', hEq₁⟩ := tendsto_probReal_activeCommCount_eq_of_div_atTop
    hn₁ hm_sq₁ (fun N ↦ hIndep (N + N₀)) (fun N ↦ hSymm (N + N₀)) hX2₁ u₁ k
    (Or.inr ⟨hm_div₁, hκ₁⟩)
  obtain ⟨err₂', herr₂', hEq₂⟩ := tendsto_probReal_minDegActiveCommCount_eq_of_div_atTop
    ha hn₁ hm_sq₁ (fun N ↦ hIndep (N + N₀)) (fun N ↦ hSymm (N + N₀)) hX2₁ u₁ k
    (Or.inr ⟨hm_div₁, hκa₁⟩)
  obtain ⟨err₃', herr₃', hEq₃⟩ := tendsto_probReal_pair_minDegActiveCommCount_eq_of_div_atTop
    ha hn₁ hm_sq₁ hm_div₁ (fun N ↦ hIndep (N + N₀)) (fun N ↦ hSymm (N + N₀)) hX2₁ hκa₁ huv₁ k
  let back : ℕ → ℕ := fun N ↦ N - N₀
  have hback : Tendsto back atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + N₀, fun N hN ↦ by dsimp only [back]; omega⟩
  refine ⟨fun N ↦ err₁' (N - N₀), fun N ↦ err₂' (N - N₀), fun N ↦ err₃' (N - N₀),
    herr₁'.comp hback, herr₂'.comp hback, herr₃'.comp hback, ?_⟩
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hEq₁
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hEq₂
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp hEq₃
  refine eventually_atTop.mpr ⟨N₀ + max M₁ (max M₂ M₃), fun N hN ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, N = j + N₀ := ⟨N - N₀, by omega⟩
  have hNn : 2 ≤ n (j + N₀) := hN₀ (j + N₀) (by omega)
  have h1 := hM₁ j (by omega)
  have h2 := hM₂ j (by omega)
  have h3 := hM₃ j (by omega)
  have hsub : j + N₀ - N₀ = j := Nat.add_sub_cancel j N₀
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [probReal_activeCommCount_eq (by omega : 1 ≤ n (j + N₀))
        (hIndep (j + N₀)) (hSymm (j + N₀)) v k,
      ← probReal_activeCommCount_eq (by omega : 1 ≤ n (j + N₀))
        (hIndep (j + N₀)) (hSymm (j + N₀)) (u₁ j) k]
    dsimp only; rw [hsub]; exact h1
  · rw [probReal_minDegActiveCommCount_eq (by omega : 1 ≤ n (j + N₀)) ha
        (hIndep (j + N₀)) (hSymm (j + N₀)) v k,
      ← probReal_minDegActiveCommCount_eq (by omega : 1 ≤ n (j + N₀)) ha
        (hIndep (j + N₀)) (hSymm (j + N₀)) (u₁ j) k]
    dsimp only; rw [hsub]; exact h2
  · have hne : u₁ j ≠ v₁ j := by simp [u₁, v₁, Fin.ext_iff]
    rw [probReal_pair_minDegActiveCommCount_eq hNn ha
        (hIndep (j + N₀)) (hSymm (j + N₀)) huv k,
      ← probReal_pair_minDegActiveCommCount_eq hNn ha
        (hIndep (j + N₀)) (hSymm (j + N₀)) hne k]
    dsimp only; rw [hsub]; exact h3

private lemma exp_lambdaVal_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < (m : ℝ) / n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (k : ℕ) :
    Real.exp (lambdaVal n m P G k) =
      (n : ℝ) * ((m : ℝ) / n) ^ k * Real.exp (-((m : ℝ) / n) * kappaVal n m P G) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [lambdaVal_def, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hn_pos,
    Real.exp_nat_mul, Real.exp_log hm, neg_mul]

private lemma integral_card_finset_eq {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P)
    (S : (Fin m → SimpleGraph (Fin n)) → Finset (Fin n)) :
    ∫ ω, ((S (G · ω)).card : ℝ) ∂P =
      ∑ v : Fin n, P.real {ω | v ∈ S (G · ω)} := by
  let indF : Fin n → (Fin m → SimpleGraph (Fin n)) → ℝ :=
    fun v g ↦ ({g' : Fin m → SimpleGraph (Fin n) | v ∈ S g'}).indicator (fun _ ↦ 1) g
  have hcast : (fun ω ↦ ((S (G · ω)).card : ℝ)) =
      fun ω ↦ ∑ v : Fin n, indF v (G · ω) := by
    ext ω
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    calc ∑ _ ∈ S (G · ω), (1 : ℝ)
        = ∑ v ∈ S (G · ω), indF v (G · ω) :=
          Finset.sum_congr rfl fun v hv ↦ by simp [indF, hv]
      _ = ∑ v : Fin n, indF v (G · ω) :=
          Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by simp [indF, hv]
  rw [hcast, integral_finsetSum Finset.univ fun v _ ↦
    integrable_of_aemeasurable_pi_simpleGraph hG (indF v)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let Qset : Set Ω := {ω | v ∈ S (G · ω)}
  have hnull : NullMeasurableSet Qset P := nullMeasurableSet_pi_simpleGraph hG (fun g ↦ v ∈ S g)
  have hind : (fun ω ↦ indF v (G · ω)) = Qset.indicator (fun _ ↦ 1) := by
    ext ω; by_cases hv : v ∈ S (G · ω) <;> simp [indF, Qset, hv]
  rw [hind, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]

private lemma integral_NStarCount_sq_eq {n m a : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P)
    (k : ℕ) :
    ∫ ω, (NStarCount (G · ω) a k : ℝ) ^ 2 ∂P =
      (∫ ω, (NStarCount (G · ω) a k : ℝ) ∂P) +
      ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v,
        P.real {ω | minDegActiveCommCount (G · ω) a v = k ∧ activeCommCount (G · ω) v = k ∧
          minDegActiveCommCount (G · ω) a u = k ∧ activeCommCount (G · ω) u = k} := by
  classical
  let indF : Fin n → Fin n → (Fin m → SimpleGraph (Fin n)) → ℝ := fun v u g ↦
    ({g' : Fin m → SimpleGraph (Fin n) |
      minDegActiveCommCount g' a v = k ∧ activeCommCount g' v = k ∧
      minDegActiveCommCount g' a u = k ∧ activeCommCount g' u = k}).indicator (fun _ ↦ 1) g
  have hcast : (fun ω ↦ (NStarCount (G · ω) a k : ℝ) ^ 2) = fun ω ↦
      (NStarCount (G · ω) a k : ℝ) +
        ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v, indF v u (G · ω) := by
    ext ω
    let I : Fin n → ℝ := fun v ↦
      if minDegActiveCommCount (G · ω) a v = k ∧ activeCommCount (G · ω) v = k then 1 else 0
    have hN : (NStarCount (G · ω) a k : ℝ) = ∑ v : Fin n, I v := by
      rw [NStarCount_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : minDegActiveCommCount (G · ω) a v = k ∧ activeCommCount (G · ω) v = k <;>
        simp [I, hv]
    rw [hN, sq, Fintype.sum_mul_sum]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, I i * I j =
        (∑ v : Fin n, I v) + ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v, I v * I u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun u ↦ I v * I u) (Finset.mem_univ v)]
      congr 1; dsimp only [I]; split_ifs <;> simp
    rw [hsplit]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [I, indF]
    by_cases hv : minDegActiveCommCount (G · ω) a v = k ∧ activeCommCount (G · ω) v = k <;>
      by_cases hu : minDegActiveCommCount (G · ω) a u = k ∧ activeCommCount (G · ω) u = k <;>
      simp [hv, hu]
  rw [hcast, integral_add
    (integrable_of_aemeasurable_pi_simpleGraph hG fun g ↦ (NStarCount g a k : ℝ))
    (integrable_of_aemeasurable_pi_simpleGraph hG
      fun g ↦ ∑ v : Fin n, ∑ u ∈ Finset.univ.erase v, indF v u g)]
  congr 1
  rw [integral_finsetSum Finset.univ fun v _ ↦
    integrable_of_aemeasurable_pi_simpleGraph hG fun g ↦ ∑ u ∈ Finset.univ.erase v, indF v u g]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_finsetSum (Finset.univ.erase v) fun u _ ↦
    integrable_of_aemeasurable_pi_simpleGraph hG (indF v u)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let Qset : Set Ω := {ω | minDegActiveCommCount (G · ω) a v = k ∧
    activeCommCount (G · ω) v = k ∧
    minDegActiveCommCount (G · ω) a u = k ∧ activeCommCount (G · ω) u = k}
  have hnull : NullMeasurableSet Qset P :=
    nullMeasurableSet_pi_simpleGraph hG
      (fun g ↦ minDegActiveCommCount g a v = k ∧ activeCommCount g v = k ∧
        minDegActiveCommCount g a u = k ∧ activeCommCount g u = k)
  have hind : (fun ω ↦ indF v u (G · ω)) = Qset.indicator (fun _ ↦ 1) := by
    ext ω
    by_cases hvu : minDegActiveCommCount (G · ω) a v = k ∧
        activeCommCount (G · ω) v = k ∧
        minDegActiveCommCount (G · ω) a u = k ∧ activeCommCount (G · ω) u = k <;>
      simp [indF, Qset, hvu]
  rw [hind, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]

private lemma eventually_abs_lt_half {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ N in atTop, 1 / 2 ≤ 1 + f N ∧ 1 + f N ≤ 2 := by
  have hlt : ∀ᶠ N in atTop, |f N| < 1 / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_atTop.mp hf (1 / 2) (by norm_num)
  exact hlt.mono fun N hN ↦ ⟨by linarith [(abs_lt.mp hN).1], by linarith [(abs_lt.mp hN).2]⟩

private lemma tendsto_probReal_ge_one_zero_of_integral_zero {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (f : ∀ {n' m' : ℕ}, (Fin m' → SimpleGraph (Fin n')) → ℕ)
    (hlim : Tendsto (fun N ↦ ∫ ω, (f (G N · ω) : ℝ) ∂(P N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P N).real {ω | 1 ≤ f (G N · ω)}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun N ↦ ?_)
  have hG : ∀ i, AEMeasurable (G N i) (P N) := fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  exact probReal_ge_one_le_integral_nat
    (integrable_of_aemeasurable_pi_simpleGraph hG fun g ↦ (f g : ℝ))
    (nullMeasurableSet_pi_simpleGraph hG fun g ↦ 1 ≤ f g)

/-- **Active-community degree concentration**: under `1 ≤ a`, `n → ∞`,
`m = o(n * (log n)^2)`, `m / n → ∞`, independence across communities, vertex-exchangeability,
`E[X_{i_*}^2] = O(1)`, and `0 < liminf κ_a`:
1. `P{HasCommonPairGeThree} → 0` and `P{1 ≤ NPrimeCount k} → 0`;
2. If `λ_n(k) → -∞`, then `E N_k → 0`, `E N_{*k} → 0`, `P{1 ≤ N_k} → 0`, and `P{1 ≤ N_{*k}} → 0`;
3. If `λ_n(k) → +∞`, then `E N_k → +∞`, `E N_{*k} → +∞`, `N_{*k} = (1 + o_P(1)) E N_{*k}`,
   and `P{1 ≤ N_{*k}} → 1`. -/
theorem lemmaL1 {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (k : ℕ) :
    Tendsto (fun N ↦ (P N).real {ω | HasCommonPairGeThree (G N · ω)}) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NPrimeCount (G N · ω) k}) atTop (𝓝 0) ∧
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot →
      Tendsto (fun N ↦ ∫ ω, (NCount (G N · ω) k : ℝ) ∂(P N)) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∫ ω, (NStarCount (G N · ω) a k : ℝ) ∂(P N)) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NCount (G N · ω) k}) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NStarCount (G N · ω) a k}) atTop (𝓝 0)) ∧
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atTop →
      Tendsto (fun N ↦ ∫ ω, (NCount (G N · ω) k : ℝ) ∂(P N)) atTop atTop ∧
      Tendsto (fun N ↦ ∫ ω, (NStarCount (G N · ω) a k : ℝ) ∂(P N)) atTop atTop ∧
      (∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω |
          ε * ∫ ω', (NStarCount (G N · ω') a k : ℝ) ∂(P N) <
            |(NStarCount (G N · ω) a k : ℝ) -
              ∫ ω', (NStarCount (G N · ω') a k : ℝ) ∂(P N)|})
        atTop (𝓝 0)) ∧
      Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NStarCount (G N · ω) a k}) atTop (𝓝 1)) := by
  refine ⟨tendsto_probReal_hasCommonPairGeThree hn hm_upper hIndep hSymm hX2,
    tendsto_probReal_NPrimeCount_pos ha hn hm_upper hm_div hIndep hSymm hX2 hκa k, ?_, ?_⟩
  · intro hlam
    obtain ⟨err₁, err₂, _, herr₁, herr₂, _, hEq⟩ :=
      exists_asymp_vertex_probs ha hn hm_upper hm_div hIndep hSymm hX2 hκa k
    obtain ⟨_, Cκ, _, _, hκ_bounds⟩ := exists_pos_eventually_lt_kappaVal ha hSymm hX2 hκa
    let C₁ : ℝ := Cκ ^ k / (k.factorial : ℝ) * 2
    have hexp_zero : Tendsto (fun N ↦ C₁ * Real.exp (lambdaVal (n N) (m N) (P N) (G N) k))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hlam).const_mul C₁
    have hEN_zero : Tendsto (fun N ↦ ∫ ω, (NCount (G N · ω) k : ℝ) ∂(P N)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_
      filter_upwards [hEq, hn.eventually_ge_atTop 1, hm_div.eventually_gt_atTop 0, hκ_bounds,
        eventually_abs_lt_half herr₁] with N hEv hNn hmn hκ herr
      have hG : ∀ i, AEMeasurable (G N i) (P N) :=
        fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
      simp_rw [NCount_def]
      rw [integral_card_finset_eq hG (fun g ↦ Finset.univ.filter fun v ↦ activeCommCount g v = k)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp_rw [hEv.1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (n N : ℝ) * (kappaVal (n N) (m N) (P N) (G N) ^ k / (k.factorial : ℝ) *
          ((m N : ℝ) / n N) ^ k *
          Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) * (1 + err₁ N)) =
          (kappaVal (n N) (m N) (P N) (G N) ^ k / (k.factorial : ℝ)) *
            Real.exp (lambdaVal (n N) (m N) (P N) (G N) k) * (1 + err₁ N) by
        rw [exp_lambdaVal_eq hNn hmn]; ring]
      have hκ_le : kappaVal (n N) (m N) (P N) (G N) ^ k ≤ Cκ ^ k :=
        pow_le_pow_left₀ (kappaVal_nonneg _ _ _ _) hκ.2.2 k
      calc _ ≤ (Cκ ^ k / (k.factorial : ℝ)) * Real.exp (lambdaVal (n N) (m N) (P N) (G N) k) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hκ_le (Nat.cast_nonneg _)) (Real.exp_pos _).le)
              herr.2 (by linarith [herr.1]) (by positivity)
        _ = C₁ * Real.exp (lambdaVal (n N) (m N) (P N) (G N) k) := by dsimp only [C₁]; ring
    have hENs_zero : Tendsto (fun N ↦ ∫ ω, (NStarCount (G N · ω) a k : ℝ) ∂(P N))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_
      filter_upwards [hEq, hn.eventually_ge_atTop 1, hm_div.eventually_gt_atTop 0, hκ_bounds,
        eventually_abs_lt_half herr₂] with N hEv hNn hmn hκ herr
      have hG : ∀ i, AEMeasurable (G N i) (P N) :=
        fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
      simp_rw [NStarCount_def]
      rw [integral_card_finset_eq hG (fun g ↦ Finset.univ.filter fun v ↦
        minDegActiveCommCount g a v = k ∧ activeCommCount g v = k)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp_rw [hEv.2.1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (n N : ℝ) * (kappaDegVal (n N) (m N) (P N) (G N) a ^ k / (k.factorial : ℝ) *
          ((m N : ℝ) / n N) ^ k *
          Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) * (1 + err₂ N)) =
          (kappaDegVal (n N) (m N) (P N) (G N) a ^ k / (k.factorial : ℝ)) *
            Real.exp (lambdaVal (n N) (m N) (P N) (G N) k) * (1 + err₂ N) by
        rw [exp_lambdaVal_eq hNn hmn]; ring]
      have hκ_le : kappaDegVal (n N) (m N) (P N) (G N) a ^ k ≤ Cκ ^ k :=
        pow_le_pow_left₀ (kappaDegVal_nonneg _ _ _ _ _) (hκ.2.1.trans hκ.2.2) k
      calc _ ≤ (Cκ ^ k / (k.factorial : ℝ)) * Real.exp (lambdaVal (n N) (m N) (P N) (G N) k) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hκ_le (Nat.cast_nonneg _)) (Real.exp_pos _).le)
              herr.2 (by linarith [herr.1]) (by positivity)
        _ = C₁ * Real.exp (lambdaVal (n N) (m N) (P N) (G N) k) := by dsimp only [C₁]; ring
    exact ⟨hEN_zero, hENs_zero,
      tendsto_probReal_ge_one_zero_of_integral_zero hSymm (fun g ↦ NCount g k) hEN_zero,
      tendsto_probReal_ge_one_zero_of_integral_zero hSymm (fun g ↦ NStarCount g a k) hENs_zero⟩
  · intro hlam
    obtain ⟨err₁, err₂, err₃, herr₁, herr₂, herr₃, hEq⟩ :=
      exists_asymp_vertex_probs ha hn hm_upper hm_div hIndep hSymm hX2 hκa k
    obtain ⟨c, _, hc_pos, _, hκ_bounds⟩ := exists_pos_eventually_lt_kappaVal ha hSymm hX2 hκa
    let c₀ : ℝ := c ^ k / (k.factorial : ℝ) * (1 / 2)
    have hc₀_pos : 0 < c₀ := by positivity
    have hexp_top : Tendsto (fun N ↦ c₀ * Real.exp (lambdaVal (n N) (m N) (P N) (G N) k))
        atTop atTop := (Real.tendsto_exp_atTop.comp hlam).const_mul_atTop hc₀_pos
    have hEN_top : Tendsto (fun N ↦ ∫ ω, (NCount (G N · ω) k : ℝ) ∂(P N)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hexp_top
      filter_upwards [hEq, hn.eventually_ge_atTop 1, hm_div.eventually_gt_atTop 0, hκ_bounds,
        eventually_abs_lt_half herr₁] with N hEv hNn hmn hκ herr
      have hG : ∀ i, AEMeasurable (G N i) (P N) :=
        fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
      simp_rw [NCount_def]
      rw [integral_card_finset_eq hG (fun g ↦ Finset.univ.filter fun v ↦ activeCommCount g v = k)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp_rw [hEv.1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        exp_lambdaVal_eq hNn hmn (P N) (G N) k]
      have hκ_ge : c ^ k ≤ kappaVal (n N) (m N) (P N) (G N) ^ k :=
        pow_le_pow_left₀ hc_pos.le (hκ.1.trans hκ.2.1) k
      have hfac_nn : 0 ≤ (n N : ℝ) * (((m N : ℝ) / n N) ^ k *
          Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N))) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hmn.le _) (Real.exp_pos _).le)
      calc c₀ * ((n N : ℝ) * ((m N : ℝ) / n N) ^ k *
              Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)))
          ≤ (kappaVal (n N) (m N) (P N) (G N) ^ k / (k.factorial : ℝ)) * (1 + err₁ N) *
              ((n N : ℝ) * (((m N : ℝ) / n N) ^ k *
                Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)))) := by
            dsimp only [c₀]; rw [mul_assoc (n N : ℝ)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul
              (div_le_div_of_nonneg_right hκ_ge (Nat.cast_nonneg k.factorial)) herr.1 (by norm_num)
              (div_nonneg (pow_nonneg (kappaVal_nonneg _ _ _ _) _)
                (Nat.cast_nonneg k.factorial))) hfac_nn
        _ = _ := by ring
    have hENs_top : Tendsto (fun N ↦ ∫ ω, (NStarCount (G N · ω) a k : ℝ) ∂(P N)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hexp_top
      filter_upwards [hEq, hn.eventually_ge_atTop 1, hm_div.eventually_gt_atTop 0, hκ_bounds,
        eventually_abs_lt_half herr₂] with N hEv hNn hmn hκ herr
      have hG : ∀ i, AEMeasurable (G N i) (P N) :=
        fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
      simp_rw [NStarCount_def]
      rw [integral_card_finset_eq hG (fun g ↦ Finset.univ.filter fun v ↦
        minDegActiveCommCount g a v = k ∧ activeCommCount g v = k)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simp_rw [hEv.2.1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        exp_lambdaVal_eq hNn hmn (P N) (G N) k]
      have hκ_ge : c ^ k ≤ kappaDegVal (n N) (m N) (P N) (G N) a ^ k :=
        pow_le_pow_left₀ hc_pos.le hκ.1 k
      have hfac_nn : 0 ≤ (n N : ℝ) * (((m N : ℝ) / n N) ^ k *
          Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N))) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hmn.le _) (Real.exp_pos _).le)
      calc c₀ * ((n N : ℝ) * ((m N : ℝ) / n N) ^ k *
              Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)))
          ≤ (kappaDegVal (n N) (m N) (P N) (G N) a ^ k / (k.factorial : ℝ)) * (1 + err₂ N) *
              ((n N : ℝ) * (((m N : ℝ) / n N) ^ k *
                Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)))) := by
            dsimp only [c₀]; rw [mul_assoc (n N : ℝ)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul
              (div_le_div_of_nonneg_right hκ_ge (Nat.cast_nonneg k.factorial)) herr.1 (by norm_num)
              (div_nonneg (pow_nonneg (kappaDegVal_nonneg _ _ _ _ _) _)
                (Nat.cast_nonneg k.factorial))) hfac_nn
        _ = _ := by ring
    have hconc : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω |
        ε * ∫ ω', (NStarCount (G N · ω') a k : ℝ) ∂(P N) <
          |(NStarCount (G N · ω) a k : ℝ) -
            ∫ ω', (NStarCount (G N · ω') a k : ℝ) ∂(P N)|}) atTop (𝓝 0) := by
      intro ε hε
      let ratio : ℕ → ℝ := fun N ↦
        (ε ^ 2)⁻¹ * ((∫ ω, (NStarCount (G N · ω) a k : ℝ) ∂(P N))⁻¹ +
          (1 - 1 / (n N : ℝ)) * ((1 + err₃ N) / (1 + err₂ N) ^ 2) - 1)
      have hratio_lim : Tendsto ratio atTop (𝓝 0) := by
        have hinvμ : Tendsto (fun N ↦ (∫ ω, (NStarCount (G N · ω) a k : ℝ) ∂(P N))⁻¹)
            atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hENs_top
        have hnrat : Tendsto (fun N ↦ (1 : ℝ) - 1 / (n N : ℝ)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun N ↦ (1 : ℝ) / (n N : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
        have herr_rat : Tendsto (fun N ↦ (1 + err₃ N) / (1 + err₂ N) ^ 2) atTop (𝓝 1) := by
          have hnum : Tendsto (fun N ↦ (1 : ℝ) + err₃ N) atTop (𝓝 1) := by
            simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add herr₃
          have hden : Tendsto (fun N ↦ ((1 : ℝ) + err₂ N) ^ 2) atTop (𝓝 1) := by
            simpa only [add_zero, one_pow] using
              ((tendsto_const_nhds (x := (1 : ℝ))).add herr₂).pow 2
          have hdiv := hnum.div hden one_ne_zero
          simp only [div_one] at hdiv; exact hdiv
        have hinner : Tendsto (fun N ↦ (∫ ω, (NStarCount (G N · ω) a k : ℝ) ∂(P N))⁻¹ +
            (1 - 1 / (n N : ℝ)) * ((1 + err₃ N) / (1 + err₂ N) ^ 2) - 1) atTop (𝓝 0) := by
          simpa using (hinvμ.add (hnrat.mul herr_rat)).sub_const 1
        simpa [ratio] using hinner.const_mul (ε ^ 2)⁻¹
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_lim
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hEq, hn.eventually_ge_atTop 2, hm_div.eventually_gt_atTop 0, hκ_bounds,
        hENs_top.eventually_gt_atTop 0, eventually_abs_lt_half herr₂] with
        N hEv hNn hmn hκ hμ_pos herr
      have hG : ∀ i, AEMeasurable (G N i) (P N) :=
        fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
      let Zℝ : Ω N → ℝ := fun ω ↦ (NStarCount (G N · ω) a k : ℝ)
      let μ : ℝ := ∫ ω, Zℝ ω ∂(P N)
      let S : Set (Ω N) := {ω | ε * μ < |Zℝ ω - μ|}
      have hS_null : NullMeasurableSet S (P N) :=
        nullMeasurableSet_pi_simpleGraph hG fun g ↦ ε * μ < |(NStarCount g a k : ℝ) - μ|
      have hZ_int : Integrable Zℝ (P N) :=
        integrable_of_aemeasurable_pi_simpleGraph hG fun g ↦ (NStarCount g a k : ℝ)
      have hZ2_int : Integrable (fun ω ↦ Zℝ ω ^ 2) (P N) :=
        integrable_of_aemeasurable_pi_simpleGraph hG fun g ↦ (NStarCount g a k : ℝ) ^ 2
      have h1_int : Integrable (fun ω ↦ Zℝ ω ^ 2 - 2 * μ * Zℝ ω) (P N) :=
        hZ2_int.sub (hZ_int.const_mul (2 * μ))
      have hsub_eq : (fun ω ↦ (Zℝ ω - μ) ^ 2) =
          fun ω ↦ (Zℝ ω ^ 2 - 2 * μ * Zℝ ω) + μ ^ 2 := by funext ω; ring
      have hvar_eq : ∫ ω, (Zℝ ω - μ) ^ 2 ∂(P N) = (∫ ω, Zℝ ω ^ 2 ∂(P N)) - μ ^ 2 := by
        rw [hsub_eq, integral_add h1_int (integrable_const _),
          integral_sub hZ2_int (hZ_int.const_mul (2 * μ)), integral_const_mul, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
        change (∫ ω, Zℝ ω ^ 2 ∂(P N)) - 2 * μ * μ + μ ^ 2 = (∫ ω, Zℝ ω ^ 2 ∂(P N)) - μ ^ 2; ring
      have hcheb : (ε * μ) ^ 2 * (P N).real S ≤ (∫ ω, Zℝ ω ^ 2 ∂(P N)) - μ ^ 2 := by
        rw [← hvar_eq, show (ε * μ) ^ 2 * (P N).real S =
            ∫ ω, S.indicator (fun _ ↦ (ε * μ) ^ 2) ω ∂(P N) by
          rw [integral_indicator₀ hS_null, setIntegral_const, smul_eq_mul, mul_comm]]
        refine integral_mono ((integrable_const _).indicator₀ hS_null)
          (hsub_eq ▸ h1_int.add (integrable_const _)) fun ω ↦ ?_
        by_cases hω : ω ∈ S
        · rw [Set.indicator_of_mem hω]
          simpa [sq_abs] using pow_le_pow_left₀ (mul_nonneg hε.le hμ_pos.le) hω.le 2
        · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
      let p₂ : ℝ := (kappaDegVal (n N) (m N) (P N) (G N) a ^ k / (k.factorial : ℝ)) *
        ((m N : ℝ) / n N) ^ k *
        Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) * (1 + err₂ N)
      let p₃ : ℝ := (kappaDegVal (n N) (m N) (P N) (G N) a ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) *
        ((m N : ℝ) / n N) ^ (2 * k) *
        Real.exp (-2 * ((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) * (1 + err₃ N)
      have hμ_eq : μ = (n N : ℝ) * p₂ := by
        dsimp only [μ, Zℝ]; simp_rw [NStarCount_def]
        rw [integral_card_finset_eq hG (fun g ↦ Finset.univ.filter fun v ↦
          minDegActiveCommCount g a v = k ∧ activeCommCount g v = k)]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simp_rw [hEv.2.1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hZ2_eq : ∫ ω, Zℝ ω ^ 2 ∂(P N) = μ + (n N : ℝ) * ((n N : ℝ) - 1) * p₃ := by
        dsimp only [Zℝ]; rw [integral_NStarCount_sq_eq hG k]; congr 1
        have hsum3 : ∀ v : Fin (n N), ∑ u ∈ Finset.univ.erase v,
            (P N).real {ω | minDegActiveCommCount (G N · ω) a v = k ∧
              activeCommCount (G N · ω) v = k ∧
              minDegActiveCommCount (G N · ω) a u = k ∧
              activeCommCount (G N · ω) u = k} = ((n N : ℝ) - 1) * p₃ := fun v ↦ by
          rw [Finset.sum_congr rfl fun u hu ↦ hEv.2.2 v u (Finset.ne_of_mem_erase hu).symm,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n N), Nat.cast_one]
        simp_rw [hsum3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have herr_pos : 0 < 1 + err₂ N := by linarith [herr.1]
      have hn0 : (n N : ℝ) ≠ 0 := by exact_mod_cast (by omega : n N ≠ 0)
      have hκa_ne : kappaDegVal (n N) (m N) (P N) (G N) a ≠ 0 := (hc_pos.trans_le hκ.1).ne'
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
      have hexp_ne : Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) ≠ 0 :=
        (Real.exp_pos _).ne'
      have hp₂_ne : p₂ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
        (div_ne_zero (pow_ne_zero _ hκa_ne) hfac_ne) (pow_ne_zero _ hmn.ne')) hexp_ne)
        herr_pos.ne'
      have hRHS_eq : ((∫ ω, Zℝ ω ^ 2 ∂(P N)) - μ ^ 2) / (ε * μ) ^ 2 = ratio N := by
        rw [hZ2_eq, hμ_eq]
        have hp_rat : p₃ / p₂ ^ 2 = (1 + err₃ N) / (1 + err₂ N) ^ 2 := by
          dsimp only [p₂, p₃]
          rw [show kappaDegVal (n N) (m N) (P N) (G N) a ^ (2 * k) =
                (kappaDegVal (n N) (m N) (P N) (G N) a ^ k) ^ 2 by rw [← pow_mul, mul_comm k 2],
              show ((m N : ℝ) / n N) ^ (2 * k) = (((m N : ℝ) / n N) ^ k) ^ 2 by
                rw [← pow_mul, mul_comm k 2],
              show Real.exp (-2 * ((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N)) =
                (Real.exp (-((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N))) ^ 2 by
                rw [← Real.exp_nat_mul]; congr 1; ring]
          field_simp [hκa_ne, hfac_ne, hmn.ne', hexp_ne, herr_pos.ne']
        dsimp only [ratio]
        change ((n N : ℝ) * p₂ + (n N : ℝ) * ((n N : ℝ) - 1) * p₃ - ((n N : ℝ) * p₂) ^ 2) /
            (ε * ((n N : ℝ) * p₂)) ^ 2 =
          (ε ^ 2)⁻¹ * (μ⁻¹ + (1 - 1 / (n N : ℝ)) * ((1 + err₃ N) / (1 + err₂ N) ^ 2) - 1)
        rw [← hp_rat, hμ_eq]; field_simp [hn0, hp₂_ne, hε.ne', herr_pos.ne']
      calc (P N).real S ≤ ((∫ ω, Zℝ ω ^ 2 ∂(P N)) - μ ^ 2) / (ε * μ) ^ 2 :=
            (le_div_iff₀ (sq_pos_of_pos (mul_pos hε hμ_pos))).mpr (by linarith [hcheb])
        _ = ratio N := hRHS_eq
    have hPNs_one : Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NStarCount (G N · ω) a k})
        atTop (𝓝 1) := by
      have hzero : Tendsto (fun N ↦ (P N).real {ω | NStarCount (G N · ω) a k = 0})
          atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (hconc (1 / 2) (by norm_num)) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        filter_upwards [hENs_top.eventually_gt_atTop 0] with N hμ_pos
        refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P N) _)
        rw [Set.mem_ofPred_eq] at hω ⊢
        rw [hω, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hμ_pos]; linarith
      have heq (N : ℕ) : (P N).real {ω | 1 ≤ NStarCount (G N · ω) a k} =
          1 - (P N).real {ω | NStarCount (G N · ω) a k = 0} := by
        have hG : ∀ i, AEMeasurable (G N i) (P N) :=
          fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
        have hnull : NullMeasurableSet {ω | NStarCount (G N · ω) a k = 0} (P N) :=
          nullMeasurableSet_pi_simpleGraph hG fun g ↦ NStarCount g a k = 0
        rw [show {ω | 1 ≤ NStarCount (G N · ω) a k} =
            {ω | NStarCount (G N · ω) a k = 0}ᶜ by ext ω; simp; omega,
          measureReal_compl₀ hnull, probReal_univ]
      simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
    exact ⟨hEN_top, hENs_top, hconc, hPNs_one⟩

/-- When `λ_n(k) → +∞` under the active-degree concentration hypotheses, for any fixed bound
`M : ℝ`, `P{M < N_{*k}} → 1`. -/
theorem tendsto_probReal_NStarCount_gt_of_lambda_atTop {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    {k : ℕ} (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atTop)
    (M : ℝ) :
    Tendsto (fun N ↦ (P N).real {ω | M < (NStarCount (G N · ω) a k : ℝ)}) atTop (𝓝 1) := by
  obtain ⟨_, hENs_top, hconc, _⟩ :=
    (lemmaL1 ha hn hm_upper hm_div hIndep hSymm hX2 hκa k).2.2.2 hlam
  have hle_zero : Tendsto (fun N ↦ (P N).real {ω | (NStarCount (G N · ω) a k : ℝ) ≤ M})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hconc (1 / 2) (by norm_num)) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hENs_top.eventually_gt_atTop (2 * max M 0)] with N hμ
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P N) _)
    rw [Set.mem_ofPred_eq] at hω ⊢
    have hdiff : (1 / 2 : ℝ) * ∫ ω', (NStarCount (G N · ω') a k : ℝ) ∂(P N) <
        (∫ ω', (NStarCount (G N · ω') a k : ℝ) ∂(P N)) - (NStarCount (G N · ω) a k : ℝ) := by
      linarith [le_max_left M 0, le_max_right M 0]
    have hneg := neg_le_abs ((NStarCount (G N · ω) a k : ℝ) -
      ∫ ω', (NStarCount (G N · ω') a k : ℝ) ∂(P N))
    rw [neg_sub] at hneg; exact hdiff.trans_le hneg
  have heq (N : ℕ) : (P N).real {ω | M < (NStarCount (G N · ω) a k : ℝ)} =
      1 - (P N).real {ω | (NStarCount (G N · ω) a k : ℝ) ≤ M} := by
    have hG : ∀ i, AEMeasurable (G N i) (P N) :=
      fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
    have hnull : NullMeasurableSet {ω | (NStarCount (G N · ω) a k : ℝ) ≤ M} (P N) :=
      nullMeasurableSet_pi_simpleGraph hG fun g ↦ (NStarCount g a k : ℝ) ≤ M
    rw [show {ω | M < (NStarCount (G N · ω) a k : ℝ)} =
        {ω | (NStarCount (G N · ω) a k : ℝ) ≤ M}ᶜ by ext ω; simp,
      measureReal_compl₀ hnull, probReal_univ]
  simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hle_zero

/-- Exact `n log n ≍ m` specialization of active-community degree concentration. -/
theorem lemmaL1_of_asymp {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (k : ℕ) :
    Tendsto (fun N ↦ (P N).real {ω | HasCommonPairGeThree (G N · ω)}) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NPrimeCount (G N · ω) k}) atTop (𝓝 0) ∧
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot →
      Tendsto (fun N ↦ ∫ ω, (NCount (G N · ω) k : ℝ) ∂(P N)) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∫ ω, (NStarCount (G N · ω) a k : ℝ) ∂(P N)) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NCount (G N · ω) k}) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NStarCount (G N · ω) a k}) atTop (𝓝 0)) ∧
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atTop →
      Tendsto (fun N ↦ ∫ ω, (NCount (G N · ω) k : ℝ) ∂(P N)) atTop atTop ∧
      Tendsto (fun N ↦ ∫ ω, (NStarCount (G N · ω) a k : ℝ) ∂(P N)) atTop atTop ∧
      (∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω |
          ε * ∫ ω', (NStarCount (G N · ω') a k : ℝ) ∂(P N) <
            |(NStarCount (G N · ω) a k : ℝ) -
              ∫ ω', (NStarCount (G N · ω') a k : ℝ) ∂(P N)|})
        atTop (𝓝 0)) ∧
      Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NStarCount (G N · ω) a k}) atTop (𝓝 1)) := by
  have hm_o : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2) := by
    refine hm_upper.trans_isLittleO ((Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_)
    · filter_upwards [hn.eventually_ge_atTop 2] with N hNn hzero
      have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
      have hlog_pos : 0 < Real.log (n N) := Real.log_pos (by exact_mod_cast (by omega : 1 < n N))
      exact absurd hzero (by positivity)
    · have hlog_top : Tendsto (fun N ↦ (Real.log (n N))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.comp hn))
      refine hlog_top.congr' ?_
      filter_upwards [hn.eventually_ge_atTop 2] with N hNn
      have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
      have hlog_pos : 0 < Real.log (n N) := Real.log_pos (by exact_mod_cast (by omega : 1 < n N))
      field_simp [hn_pos.ne', hlog_pos.ne']
  exact lemmaL1 ha hn hm_o (tendsto_div_atTop_of_isBigO_mul_log hn hm_lower).1
    hIndep hSymm hX2 hκa k

end LemmaL1

end Papers.arxiv_2602_02166

end
