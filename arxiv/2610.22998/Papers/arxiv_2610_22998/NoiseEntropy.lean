module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Kumar, Nandyala Hemachandra, "A Label
   Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution",
   arXiv:2610.22998 (v1), https://arxiv.org/abs/2610.22998. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22998.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators

/-!
# Neighborhood Label Distribution Smoothing and Entropy Increase under Label Noise

Formalization of the NLD transformation, smoothing contraction, entropy increase under SLN, PWN,
and general doubly stochastic label noise, and the counterexamples showing necessity of double
stochasticity and node independence from Kumar and Hemachandra (`arXiv:2610.22998v1`).

## Main declarations

- **SLN NLD transformation & binomial split (`thm:sln_nld`, `eq:sln_main`, `proof:nldsln`)**:
  `sln_expectedNLDVec`, `stayCount`, `influxCount`, `classCount_eq_stayCount_add_influxCount`,
  `stayCount_hasLaw_binomial`, `influxCount_hasLaw_binomial`, `stayCount_indepFun_influxCount`,
  `sln_integral_nldVec`, `sln_smoothing_factor`, and `sln_contraction_lt_one`.
- **Entropy monotonicity (`thm:doubly_stochastic`, `cor:sln_entropy`, `thm:pwn_nld`)**:
  `sum_negMulLog_vecMul_le_of_doublyStochastic`, `doubly_stochastic_entropy_le`,
  `sln_entropy_le`, `sln_entropy_le_of_le_sub_one_div`, `pwn_expectedNLDVec`,
  `pwn_integral_nldVec`, and `pwn_entropy_le`.
- **Counterexamples & joint witness (`rem:counterexamples`)**:
  `counterexample_non_doubly_stochastic`, `counterexample_node_dependent`, and
  `sln_pwn_joint_entropy_witness`.

## Source correspondence

Read against `log_2026.tex` (`arXiv:2610.22998v1`):
- Section 3.1 (`thm:sln_nld`, `eq:sln_main`, `cor:sln_entropy`, `eq:nldchangesln`) and Appendix
  A.1 (`proof:nldsln`).
- Section 3.2 (`thm:pwn_nld`, `eq:pwn_main`) and Appendix A.2 (`proof:nldpwn`).
- Section 3.3 (`thm:doubly_stochastic`, `rem:counterexamples`) and Appendices A.3–A.4
  (`app:proof_arbitrary`, `app:counterexamples`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open Finset Matrix MeasureTheory InformationTheory ProbabilityTheory

namespace Papers.arxiv_2610_22998

section SymmetricLabelNoise

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}

/-- Expected noisy NLD under symmetric label noise (`SLN`) with rate `p` on a `K`-class graph
with `K ≥ 2` at any positive-degree vertex `v`. -/
theorem sln_expectedNLDVec (hK : 2 ≤ K) (y : V → Fin K) (p : ℝ) {v : V} (hv : 0 < G.degree v)
    (i : Fin K) :
    expectedNoisyNLDVec G y (slnMatrix K p) v i =
      nldVec G y v i * (1 - p * (K : ℝ) / ((K : ℝ) - 1)) + p / ((K : ℝ) - 1) := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  rw [expectedNoisyNLDVec_def, slnMatrix_eq_smul_one_add_smul_uniform hK p, Matrix.vecMul_add,
    Pi.add_apply, Matrix.vecMul_smul, Pi.smul_apply, Matrix.vecMul_one, Matrix.vecMul_smul,
    Pi.smul_apply, vecMul_uniformMatrix_eq_const (sum_nldVec_eq_one G y hv), smul_eq_mul,
    smul_eq_mul]
  field_simp
  ring

/-- Count of neighbors of `v` whose clean label is `i` and whose noisy label remains `i`. -/
def stayCount (y : V → Fin K) (v : V) (i : Fin K) (ŷ : V → Fin K) : ℕ :=
  #{u ∈ G.neighborFinset v | y u = i ∧ ŷ u = i}

lemma stayCount_def (y : V → Fin K) (v : V) (i : Fin K) (ŷ : V → Fin K) :
    stayCount G y v i ŷ = #{u ∈ G.neighborFinset v | y u = i ∧ ŷ u = i} := by rw [stayCount]

/-- Count of neighbors of `v` whose clean label differs from `i` and whose noisy label flips to
`i`. -/
def influxCount (y : V → Fin K) (v : V) (i : Fin K) (ŷ : V → Fin K) : ℕ :=
  #{u ∈ G.neighborFinset v | y u ≠ i ∧ ŷ u = i}

lemma influxCount_def (y : V → Fin K) (v : V) (i : Fin K) (ŷ : V → Fin K) :
    influxCount G y v i ŷ = #{u ∈ G.neighborFinset v | y u ≠ i ∧ ŷ u = i} := by rw [influxCount]

/-- Every noisy neighbor count decomposes into retained nodes (`stayCount`) plus influx nodes
(`influxCount`). -/
theorem classCount_eq_stayCount_add_influxCount (y ŷ : V → Fin K) (v : V) (i : Fin K) :
    classCount G ŷ v i = stayCount G y v i ŷ + influxCount G y v i ŷ := by
  classical
  rw [classCount_def, stayCount_def, influxCount_def]
  have hpart : {u ∈ G.neighborFinset v | ŷ u = i} =
      {u ∈ G.neighborFinset v | y u = i ∧ ŷ u = i} ∪
        {u ∈ G.neighborFinset v | y u ≠ i ∧ ŷ u = i} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hdisj : Disjoint {u ∈ G.neighborFinset v | y u = i ∧ ŷ u = i}
      {u ∈ G.neighborFinset v | y u ≠ i ∧ ŷ u = i} := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂; simp only [Finset.mem_filter] at hu₁ hu₂; exact hu₂.2.1 hu₁.2.1
  rw [hpart, Finset.card_union_of_disjoint hdisj]

/-- `slnMatrix K p` is row-stochastic whenever `K ≥ 2` and `p ∈ [0, 1]`. -/
lemma slnMatrix_mem_rowStochastic {p : ℝ} (hK : 2 ≤ K) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    slnMatrix K p ∈ Matrix.rowStochastic ℝ (Fin K) :=
  (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
    (slnMatrix_mem_doublyStochastic hK hp)).1

private lemma hasLaw_filter_count_binomial (S : Finset V) (y : V → Fin K)
    (Q : V → Matrix (Fin K) (Fin K) ℝ) (hQ : ∀ u, Q u ∈ Matrix.rowStochastic ℝ (Fin K))
    (i : Fin K) (q : unitInterval) (hSq : ∀ u ∈ S, Q u (y u) i = (q : ℝ)) :
    HasLaw (fun ŷ : V → Fin K ↦ #{u ∈ S | ŷ u = i})
      (ProbabilityTheory.binomial S.card q) (noisyLabelMeasure y Q hQ) := by
  classical
  let μ : Measure (V → Fin K) := noisyLabelMeasure y Q hQ
  let X : (V → Fin K) → ℕ := fun ŷ ↦ #{u ∈ S | ŷ u = i}
  have hXmeas : Measurable X := measurable_of_finite X
  refine ⟨hXmeas.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply hXmeas (measurableSet_singleton k), ProbabilityTheory.binomial_singleton]
  have hpre : X ⁻¹' {k} = ⋃ T ∈ S.powersetCard k,
      (S : Set V).pi (fun u ↦ if u ∈ T then ({i} : Set (Fin K)) else {i}ᶜ) := by
    ext ŷ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_powersetCard,
      Set.mem_pi, Finset.mem_coe, X]
    constructor
    · intro hk
      refine ⟨{u ∈ S | ŷ u = i}, ⟨Finset.filter_subset _ _, hk⟩, fun u hu ↦ ?_⟩
      by_cases hŷ : ŷ u = i <;> simp [Finset.mem_filter, hu, hŷ]
    · rintro ⟨T, ⟨hTS, hTcard⟩, hpi⟩
      suffices {u ∈ S | ŷ u = i} = T by rw [this, hTcard]
      ext u; simp only [Finset.mem_filter]
      refine ⟨fun ⟨huS, hŷ⟩ ↦ by_contra fun huT ↦ ?_,
        fun huT ↦ ⟨hTS huT, by simpa [huT] using hpi u (hTS huT)⟩⟩
      have hnot := hpi u huS
      simp only [huT, ite_false, Set.mem_compl_iff, Set.mem_singleton_iff] at hnot
      exact hnot hŷ
  have hdisj : (S.powersetCard k : Set (Finset V)).PairwiseDisjoint (fun T ↦
      (S : Set V).pi fun u ↦ if u ∈ T then ({i} : Set (Fin K)) else {i}ᶜ) := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ŷ h₁ h₂; apply hne; ext u
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
    simp only [Set.mem_pi, Finset.mem_coe] at h₁ h₂
    have hmem : ∀ {A B : Finset V}, A ⊆ S →
        (∀ x ∈ S, ŷ x ∈ if x ∈ A then ({i} : Set (Fin K)) else {i}ᶜ) →
        (∀ x ∈ S, ŷ x ∈ if x ∈ B then ({i} : Set (Fin K)) else {i}ᶜ) →
        u ∈ A → u ∈ B := by
      intro A B hAS hA hB huA
      have hŷ := hA u (hAS huA); simp only [huA, ite_true, Set.mem_singleton_iff] at hŷ
      by_contra huB
      have hnot := hB u (hAS huA)
      simp only [huB, ite_false, Set.mem_compl_iff, Set.mem_singleton_iff] at hnot
      exact hnot hŷ
    exact ⟨hmem hT₁.1 h₁ h₂, hmem hT₂.1 h₂ h₁⟩
  have hmeas_pi : ∀ T ∈ S.powersetCard k,
      MeasurableSet ((S : Set V).pi fun u ↦ if u ∈ T then ({i} : Set (Fin K)) else {i}ᶜ) :=
    fun T _ ↦ MeasurableSet.pi (Finset.countable_toSet S) fun _ _ ↦ .of_discrete
  rw [hpre, MeasureTheory.measure_biUnion_finset hdisj hmeas_pi]
  have hterm : ∀ T ∈ S.powersetCard k,
      μ ((S : Set V).pi fun u ↦ if u ∈ T then ({i} : Set (Fin K)) else {i}ᶜ) =
        ENNReal.ofReal ((q : ℝ) ^ k * (1 - (q : ℝ)) ^ (S.card - k)) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    dsimp only [μ]; rw [noisyLabelMeasure_def, Measure.pi_pi_finset]
    have hcoord : ∀ u ∈ S,
        (rowTransitionPMF (Q u) (hQ u) (y u)).toMeasure
          (if u ∈ T then ({i} : Set (Fin K)) else {i}ᶜ) =
          if u ∈ T then ENNReal.ofReal (q : ℝ) else ENNReal.ofReal (1 - (q : ℝ)) := by
      intro u hu
      have hi_meas : (rowTransitionPMF (Q u) (hQ u) (y u)).toMeasure {i} =
          ENNReal.ofReal (q : ℝ) := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), rowTransitionPMF_apply,
          hSq u hu]
      by_cases huT : u ∈ T
      · simp [huT, hi_meas]
      · simp only [huT, ite_false]
        rw [measure_compl (measurableSet_singleton i) (measure_ne_top _ _), measure_univ, hi_meas,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ q.2.1]
    rw [Finset.prod_congr rfl hcoord, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      show Finset.filter (· ∈ T) S = T from
        by ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT.1 h, h⟩⟩,
      show Finset.filter (· ∉ T) S = S \ T from by ext u; simp [Finset.mem_sdiff],
      hT.2, Finset.card_sdiff_of_subset hT.1, hT.2, ← ENNReal.ofReal_pow q.2.1,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr q.2.2), ← ENNReal.ofReal_mul (pow_nonneg q.2.1 _)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

/-- Under SLN, the retained neighbor count `stayCount G y v i` has distribution
`Binomial(c_{v,i}, 1 - p)`. -/
theorem stayCount_hasLaw_binomial (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (v : V) (i : Fin K) :
    HasLaw (stayCount G y v i)
      (ProbabilityTheory.binomial (classCount G y v i)
        ⟨1 - p, sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩)
      (noisyLabelMeasure y (fun _ ↦ slnMatrix K p)
        (fun _ ↦ slnMatrix_mem_rowStochastic hK hp)) := by
  let S : Finset V := {u ∈ G.neighborFinset v | y u = i}
  have hfun : stayCount G y v i = fun ŷ : V → Fin K ↦ #{u ∈ S | ŷ u = i} := by
    ext ŷ; rw [stayCount_def]; congr 1; ext u; simp only [S, Finset.mem_filter]; tauto
  rw [hfun, ← show S.card = classCount G y v i from by rw [classCount_def]]
  refine hasLaw_filter_count_binomial S y _ _ i _ fun u hu ↦ ?_
  simp only [S, Finset.mem_filter] at hu
  rw [hu.2, slnMatrix_apply_diag]

/-- For `K ≥ 2` and `p ∈ [0, 1]`, the SLN off-diagonal rate `p / (K - 1)` lies in `[0, 1]`. -/
lemma div_sub_one_mem_unitInterval {K : ℕ} (hK : 2 ≤ K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : p / ((K : ℝ) - 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK; linarith
  refine ⟨div_nonneg hp.1 (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  exact hp.2.trans hK1

/-- Under SLN, the influx neighbor count `influxCount G y v i` has distribution
`Binomial(d_v - c_{v,i}, p / (K - 1))`. -/
theorem influxCount_hasLaw_binomial (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (v : V) (i : Fin K) :
    HasLaw (influxCount G y v i)
      (ProbabilityTheory.binomial (G.degree v - classCount G y v i)
        ⟨p / ((K : ℝ) - 1), div_sub_one_mem_unitInterval hK hp⟩)
      (noisyLabelMeasure y (fun _ ↦ slnMatrix K p)
        (fun _ ↦ slnMatrix_mem_rowStochastic hK hp)) := by
  classical
  let S : Finset V := {u ∈ G.neighborFinset v | y u ≠ i}
  have hfun : influxCount G y v i = fun ŷ : V → Fin K ↦ #{u ∈ S | ŷ u = i} := by
    ext ŷ; rw [influxCount_def]; congr 1; ext u; simp only [S, Finset.mem_filter]; tauto
  have hcard : S.card = G.degree v - classCount G y v i := by
    have hunion : {u ∈ G.neighborFinset v | y u = i} ∪ {u ∈ G.neighborFinset v | y u ≠ i} =
        G.neighborFinset v := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint {u ∈ G.neighborFinset v | y u = i}
        {u ∈ G.neighborFinset v | y u ≠ i} :=
      Finset.disjoint_left.mpr fun u h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsplit := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, ← classCount_def,
      G.card_neighborFinset_eq_degree] at hsplit
    change #{u ∈ G.neighborFinset v | y u ≠ i} = G.degree v - classCount G y v i
    omega
  rw [hfun, ← hcard]
  refine hasLaw_filter_count_binomial S y _ _ i _ fun u hu ↦ ?_
  simp only [S, Finset.mem_filter] at hu
  rw [slnMatrix_apply_ne K p hu.2]

private lemma card_subtype_filter_eq {α : Type*} (S : Finset α)
    (P : α → Prop) [DecidablePred P] :
    #{u : S | P u.1} = #{u ∈ S | P u} := by
  refine Finset.card_nbij (fun u ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨u.2, hu⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at hu
    exact ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩

/-- Under independent node corruption, `stayCount G y v i` and `influxCount G y v i` are independent
random variables because they depend on disjoint neighbor sets. -/
theorem stayCount_indepFun_influxCount (y : V → Fin K) (Q : V → Matrix (Fin K) (Fin K) ℝ)
    (hQ : ∀ u, Q u ∈ Matrix.rowStochastic ℝ (Fin K)) (v : V) (i : Fin K) :
    stayCount G y v i ⟂ᵢ[noisyLabelMeasure y Q hQ] influxCount G y v i := by
  classical
  let S₁ : Finset V := {u ∈ G.neighborFinset v | y u = i}
  let S₂ : Finset V := {u ∈ G.neighborFinset v | y u ≠ i}
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
    (Finset.mem_filter.mp hu₂).2 (Finset.mem_filter.mp hu₁).2
  let ν : V → Measure (Fin K) := fun u ↦ (rowTransitionPMF (Q u) (hQ u) (y u)).toMeasure
  have hindep_coord : iIndepFun (fun u (ŷ : V → Fin K) ↦ ŷ u) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hindep_fin := hindep_coord.indepFun_finset S₁ S₂ hdisj (fun u ↦ measurable_pi_apply u)
  let f₁ : (S₁ → Fin K) → ℕ := fun g ↦ #{u : S₁ | g u = i}
  let f₂ : (S₂ → Fin K) → ℕ := fun g ↦ #{u : S₂ | g u = i}
  have hcomp := hindep_fin.comp (measurable_of_finite f₁) (measurable_of_finite f₂)
  have h₁ : f₁ ∘ (fun ŷ (u : S₁) ↦ ŷ u.1) = stayCount G y v i := by
    ext ŷ; rw [Function.comp_apply, stayCount_def]; dsimp only [f₁]
    rw [card_subtype_filter_eq S₁ (fun u ↦ ŷ u = i)]
    congr 1; ext u; simp only [S₁, Finset.mem_filter]; tauto
  have h₂ : f₂ ∘ (fun ŷ (u : S₂) ↦ ŷ u.1) = influxCount G y v i := by
    ext ŷ; rw [Function.comp_apply, influxCount_def]; dsimp only [f₂]
    rw [card_subtype_filter_eq S₂ (fun u ↦ ŷ u = i)]
    congr 1; ext u; simp only [S₂, Finset.mem_filter]; tauto
  rw [h₁, h₂] at hcomp
  rwa [noisyLabelMeasure_def]

private lemma integral_cast_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {q : unitInterval} (hX : HasLaw X (ProbabilityTheory.binomial n q) P) :
    ∫ ω, (X ω : ℝ) ∂P = (q : ℝ) * (n : ℝ) := by
  have hcast : HasLaw ((Nat.cast : ℕ → ℝ) ∘ X)
      ((ProbabilityTheory.binomial n q).map (Nat.cast : ℕ → ℝ)) P :=
    { aemeasurable := measurable_from_top.comp_aemeasurable hX.aemeasurable
      map_eq := by
        rw [← AEMeasurable.map_map_of_aemeasurable measurable_from_top.aemeasurable hX.aemeasurable,
          hX.map_eq] }
  exact ProbabilityTheory.integral_of_hasLaw_binomial hcast

/-- Expected noisy NLD under SLN via direct integration over `noisyLabelMeasure` and the binomial
stay/influx decomposition (`proof:nldsln`). -/
theorem sln_integral_nldVec (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {v : V} (hv : 0 < G.degree v) (i : Fin K) :
    ∫ ŷ, nldVec G ŷ v i ∂(noisyLabelMeasure y (fun _ ↦ slnMatrix K p)
      (fun _ ↦ slnMatrix_mem_rowStochastic hK hp)) =
      nldVec G y v i * (1 - p * (K : ℝ) / ((K : ℝ) - 1)) + p / ((K : ℝ) - 1) := by
  let μ := noisyLabelMeasure y (fun _ ↦ slnMatrix K p) (fun _ ↦ slnMatrix_mem_rowStochastic hK hp)
  have hstay : ∫ ŷ, (stayCount G y v i ŷ : ℝ) ∂μ = (1 - p) * (classCount G y v i : ℝ) :=
    integral_cast_of_hasLaw_binomial (stayCount_hasLaw_binomial G hK y hp v i)
  have hinf : ∫ ŷ, (influxCount G y v i ŷ : ℝ) ∂μ =
      (p / ((K : ℝ) - 1)) * ((G.degree v : ℝ) - (classCount G y v i : ℝ)) := by
    have := integral_cast_of_hasLaw_binomial (influxCount_hasLaw_binomial G hK y hp v i)
    rwa [Nat.cast_sub (classCount_le_degree G y v i)] at this
  have hint_eq : ∫ ŷ, nldVec G ŷ v i ∂μ =
      ∫ ŷ, (G.degree v : ℝ)⁻¹ * ((stayCount G y v i ŷ : ℝ) + (influxCount G y v i ŷ : ℝ)) ∂μ := by
    congr 1; ext ŷ
    rw [nldVec_def, classCount_eq_stayCount_add_influxCount G y ŷ v i, Nat.cast_add, div_eq_inv_mul]
  rw [hint_eq, integral_const_mul,
    integral_add (Integrable.of_finite) (Integrable.of_finite), hstay, hinf]
  have hd : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
  have hK1 : (K : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK; linarith
  rw [nldVec_def G y v i]; field_simp; ring

/-- Smoothing factor identity (`sec:nld_res`): SLN scales every pairwise gap between class masses
by `|1 - p * K / (K - 1)|`. -/
theorem sln_smoothing_factor (hK : 2 ≤ K) (y : V → Fin K) (p : ℝ) {v : V} (hv : 0 < G.degree v)
    (i j : Fin K) :
    |expectedNoisyNLDVec G y (slnMatrix K p) v i - expectedNoisyNLDVec G y (slnMatrix K p) v j| =
      |nldVec G y v i - nldVec G y v j| * |1 - p * (K : ℝ) / ((K : ℝ) - 1)| := by
  rw [sln_expectedNLDVec G hK y p hv i, sln_expectedNLDVec G hK y p hv j]
  have hring : (nldVec G y v i * (1 - p * (K : ℝ) / ((K : ℝ) - 1)) + p / ((K : ℝ) - 1)) -
      (nldVec G y v j * (1 - p * (K : ℝ) / ((K : ℝ) - 1)) + p / ((K : ℝ) - 1)) =
      (nldVec G y v i - nldVec G y v j) * (1 - p * (K : ℝ) / ((K : ℝ) - 1)) := by ring
  rw [hring, abs_mul]

/-- For nontrivial SLN rate `0 < p < 1` and `K ≥ 2`, the SLN smoothing multiplier is a strict
contraction: `|1 - p * K / (K - 1)| < 1`. -/
theorem sln_contraction_lt_one (hK : 2 ≤ K) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    |1 - p * (K : ℝ) / ((K : ℝ) - 1)| < 1 := by
  have hK_real : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hfrac_pos : 0 < p * (K : ℝ) / ((K : ℝ) - 1) := by positivity
  have hfrac_lt_two : p * (K : ℝ) / ((K : ℝ) - 1) < 2 := by
    rw [div_lt_iff₀ hK1_pos]
    have hK_le : (K : ℝ) ≤ 2 * ((K : ℝ) - 1) := by linarith
    nlinarith
  rw [abs_lt]; constructor <;> linarith

end SymmetricLabelNoise

section DoublyStochasticEntropy

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}

/-- Applying any doubly stochastic matrix on the right does not decrease `∑ i, negMulLog (l i)` for
any entrywise-nonnegative vector `l`. -/
theorem sum_negMulLog_vecMul_le_of_doublyStochastic {l : Fin K → ℝ} (hl₀ : ∀ i, 0 ≤ l i)
    {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q ∈ doublyStochastic ℝ (Fin K)) :
    ∑ i : Fin K, Real.negMulLog (l i) ≤ ∑ i : Fin K, Real.negMulLog ((l ᵥ* Q) i) := by
  obtain ⟨w, hw₀, hw₁, hwQ⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hQ
  have hvecMul : ∀ i : Fin K, (l ᵥ* Q) i = ∑ σ : Equiv.Perm (Fin K), w σ • l (σ.symm i) := by
    intro i
    have hwQ' : ∀ m : Fin K, Q m i = ∑ σ : Equiv.Perm (Fin K), w σ * (σ.permMatrix ℝ) m i := by
      intro m; rw [← hwQ]; simp [Matrix.sum_apply, smul_eq_mul]
    simp only [Matrix.vecMul, dotProduct, hwQ', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hpm : (l ᵥ* σ.permMatrix ℝ) i = l (σ.symm i) := by
      rw [Matrix.vecMul_permMatrix, Function.comp_apply]
    simpa [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm, mul_comm, smul_eq_mul]
      using congrArg (w σ * ·) hpm
  have hpoint : ∀ i : Fin K,
      ∑ σ : Equiv.Perm (Fin K), w σ * Real.negMulLog (l (σ.symm i)) ≤
        Real.negMulLog ((l ᵥ* Q) i) := fun i ↦ by
    rw [hvecMul i]
    simpa [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
      (fun σ _ ↦ hw₀ σ) hw₁ (fun σ _ ↦ hl₀ (σ.symm i))
  calc ∑ i : Fin K, Real.negMulLog (l i)
      = ∑ σ : Equiv.Perm (Fin K), w σ * ∑ i : Fin K, Real.negMulLog (l (σ.symm i)) := by
        have hperm : ∀ σ : Equiv.Perm (Fin K),
            ∑ i : Fin K, Real.negMulLog (l (σ.symm i)) = ∑ i : Fin K, Real.negMulLog (l i) :=
          fun σ ↦ Equiv.sum_comp σ.symm (fun i ↦ Real.negMulLog (l i))
        simp_rw [hperm, ← Finset.sum_mul, hw₁, one_mul]
    _ = ∑ i : Fin K, ∑ σ : Equiv.Perm (Fin K), w σ * Real.negMulLog (l (σ.symm i)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ i : Fin K, Real.negMulLog ((l ᵥ* Q) i) := Finset.sum_le_sum fun i _ ↦ hpoint i

/-- Under any doubly stochastic noise transition matrix `Q`, the expected noisy NLD entropy is at
least the clean NLD entropy (`thm:doubly_stochastic`). -/
theorem doubly_stochastic_entropy_le (y : V → Fin K) {v : V} (hv : 0 < G.degree v)
    {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q ∈ doublyStochastic ℝ (Fin K)) :
    pmfShannonEntropyReal (nldPMF G y hv) ≤
      pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv Q
        (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hQ).1) := by
  rw [pmfShannonEntropyReal_nldPMF, pmfShannonEntropyReal_def]
  simp only [expectedNoisyNLDPMF_toReal, expectedNoisyNLDVec_def]
  exact sum_negMulLog_vecMul_le_of_doublyStochastic (fun i ↦ nldVec_nonneg G y v i) hQ

/-- Under SLN at any noise rate `p ∈ [0, 1]`, the expected noisy NLD entropy is at least the clean
NLD entropy (`cor:sln_entropy`). -/
theorem sln_entropy_le (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {v : V} (hv : 0 < G.degree v) :
    pmfShannonEntropyReal (nldPMF G y hv) ≤
      pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv (slnMatrix K p)
        (slnMatrix_mem_rowStochastic hK hp)) :=
  doubly_stochastic_entropy_le G y hv (slnMatrix_mem_doublyStochastic hK hp)

private lemma sln_expectedNoisyNLDPMF_eq_mix [NeZero K] (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {v : V} (hv : 0 < G.degree v) {a b : ℝ≥0}
    (ha : (a : ℝ) = 1 - p * (K : ℝ) / ((K : ℝ) - 1))
    (hb : (b : ℝ) = p * (K : ℝ) / ((K : ℝ) - 1)) (hab : a + b = 1) :
    expectedNoisyNLDPMF G y hv (slnMatrix K p) (slnMatrix_mem_rowStochastic hK hp) =
      (nldPMF G y hv).mix hab (PMF.uniformFintype (Fin K)) := by
  ext i
  conv_lhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ i)]
  conv_rhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ i)]
  congr 1
  rw [expectedNoisyNLDPMF_toReal, sln_expectedNLDVec G hK y p hv i, PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ i))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ i)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    nldPMF_toReal, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_fin, ha, hb]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hK1 : (K : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK; linarith
  field_simp

/-- Direct convex-combination derivation of SLN entropy increase for `0 ≤ p ≤ (K - 1) / K` via the
mixture with the uniform distribution (`eq:nldchangesln`). -/
theorem sln_entropy_le_of_le_sub_one_div (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ ((K : ℝ) - 1) / (K : ℝ)) {v : V} (hv : 0 < G.degree v) :
    let hp_unit : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀, hp₁.trans (by
      have hK_pos : (0 : ℝ) < K := by positivity
      rw [div_le_one hK_pos]; linarith)⟩
    pmfShannonEntropyReal (nldPMF G y hv) ≤
      pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv (slnMatrix K p)
        (slnMatrix_mem_rowStochastic hK hp_unit)) := by
  intro hp_unit
  have : NeZero K := ⟨by omega⟩
  have hK_real : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hα_nn : 0 ≤ 1 - p * (K : ℝ) / ((K : ℝ) - 1) := by
    rw [sub_nonneg, div_le_one hK1_pos]
    exact (mul_le_mul_of_nonneg_right hp₁ hK_pos.le).trans_eq (div_mul_cancel₀ _ hK_pos.ne')
  let a : ℝ≥0 := ⟨1 - p * (K : ℝ) / ((K : ℝ) - 1), hα_nn⟩
  let b : ℝ≥0 := ⟨p * (K : ℝ) / ((K : ℝ) - 1), by positivity⟩
  have hab : a + b = 1 := by
    ext; change (1 - p * (K : ℝ) / ((K : ℝ) - 1)) + p * (K : ℝ) / ((K : ℝ) - 1) = 1; ring
  have hmix := sln_expectedNoisyNLDPMF_eq_mix G hK y hp_unit hv (a := a) (b := b) rfl rfl hab
  have hunif : pmfShannonEntropyReal (nldPMF G y hv) ≤
      pmfShannonEntropyReal (PMF.uniformFintype (Fin K)) :=
    (pmfShannonEntropyReal_le_log_card _).trans_eq
      ((pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl).symm
  have hconc := add_mul_pmfShannonEntropyReal_le_mix hab (nldPMF G y hv)
    (PMF.uniformFintype (Fin K))
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rw [hmix]
  calc pmfShannonEntropyReal (nldPMF G y hv)
      = (a : ℝ) * pmfShannonEntropyReal (nldPMF G y hv) +
          (b : ℝ) * pmfShannonEntropyReal (nldPMF G y hv) := by rw [← add_mul, hab_r, one_mul]
    _ ≤ (a : ℝ) * pmfShannonEntropyReal (nldPMF G y hv) +
          (b : ℝ) * pmfShannonEntropyReal (PMF.uniformFintype (Fin K)) := by gcongr
    _ ≤ pmfShannonEntropyReal ((nldPMF G y hv).mix hab (PMF.uniformFintype (Fin K))) := hconc

/-- Expected noisy NLD under pairwise label noise (`PWN`) with rate `p` (`eq:pwn_main`). -/
theorem pwn_expectedNLDVec [NeZero K] (hK : 2 ≤ K) (y : V → Fin K) (p : ℝ) (v : V) (i : Fin K) :
    expectedNoisyNLDVec G y (pwnMatrix K p) v i =
      nldVec G y v i * (1 - p) + nldVec G y v (i - 1) * p := by
  rw [expectedNoisyNLDVec_def, vecMul_pwnMatrix_apply hK]

/-- `pwnMatrix K p` is row-stochastic whenever `K ≥ 2` and `p ∈ [0, 1]`. -/
lemma pwnMatrix_mem_rowStochastic {p : ℝ} (hK : 2 ≤ K) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    pwnMatrix K p ∈ Matrix.rowStochastic ℝ (Fin K) :=
  (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
    (pwnMatrix_mem_doublyStochastic hK hp)).1

/-- Expected noisy NLD under PWN via direct integration over `noisyLabelMeasure`. -/
theorem pwn_integral_nldVec [NeZero K] (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (v : V) (i : Fin K) :
    ∫ ŷ, nldVec G ŷ v i ∂(noisyLabelMeasure y (fun _ ↦ pwnMatrix K p)
      (fun _ ↦ pwnMatrix_mem_rowStochastic hK hp)) =
      nldVec G y v i * (1 - p) + nldVec G y v (i - 1) * p := by
  rw [integral_nldVec_eq_vecMul, pwn_expectedNLDVec G hK y p v i]

private lemma pwn_lShift_apply [NeZero K] (y : V → Fin K) {v : V} (hv : 0 < G.degree v)
    (i : Fin K) : ((nldPMF G y hv).map (· + 1)) i = nldPMF G y hv (i - 1) := by
  simp only [PMF.map_apply]
  rw [tsum_eq_single (i - 1)]
  · simp
  · intro j hj
    have hne : i ≠ j + 1 := fun h ↦ hj (by rw [h, add_sub_cancel_right])
    simp [hne]

private lemma pwn_expectedNoisyNLDPMF_eq_mix [NeZero K] (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {v : V} (hv : 0 < G.degree v) {a b : ℝ≥0}
    (ha : (a : ℝ) = 1 - p) (hb : (b : ℝ) = p) (hab : a + b = 1) :
    expectedNoisyNLDPMF G y hv (pwnMatrix K p) (pwnMatrix_mem_rowStochastic hK hp) =
      (nldPMF G y hv).mix hab ((nldPMF G y hv).map (· + 1)) := by
  ext i
  conv_lhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ i)]
  conv_rhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ i)]
  congr 1
  rw [expectedNoisyNLDPMF_toReal, pwn_expectedNLDVec G hK y p v i, PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ i))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ i)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    nldPMF_toReal, pwn_lShift_apply, nldPMF_toReal, ha, hb]
  ring

/-- Under PWN at any noise rate `p ∈ [0, 1]`, the expected noisy NLD is a convex mixture of the
clean NLD and its cyclic shift, hence has entropy at least the clean NLD entropy (`thm:pwn_nld`,
`proof:nldpwn`). -/
theorem pwn_entropy_le [NeZero K] (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {v : V} (hv : 0 < G.degree v) :
    pmfShannonEntropyReal (nldPMF G y hv) ≤
      pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv (pwnMatrix K p)
        (pwnMatrix_mem_rowStochastic hK hp)) := by
  let a : ℝ≥0 := ⟨1 - p, sub_nonneg.mpr hp.2⟩
  let b : ℝ≥0 := ⟨p, hp.1⟩
  have hab : a + b = 1 := by ext; change (1 - p) + p = 1; ring
  let lShift : PMF (Fin K) := (nldPMF G y hv).map (· + 1)
  have hmix := pwn_expectedNoisyNLDPMF_eq_mix G hK y hp hv (a := a) (b := b) rfl rfl hab
  have hshift_ent : pmfShannonEntropyReal lShift = pmfShannonEntropyReal (nldPMF G y hv) :=
    pmfShannonEntropyReal_map_of_injective (nldPMF G y hv) (add_left_injective 1)
  have hconc := add_mul_pmfShannonEntropyReal_le_mix hab (nldPMF G y hv) lShift
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rw [hmix]
  calc pmfShannonEntropyReal (nldPMF G y hv)
      = (a : ℝ) * pmfShannonEntropyReal (nldPMF G y hv) +
          (b : ℝ) * pmfShannonEntropyReal lShift := by
        rw [hshift_ent, ← add_mul, hab_r, one_mul]
    _ ≤ pmfShannonEntropyReal ((nldPMF G y hv).mix hab lShift) := hconc

end DoublyStochasticEntropy

section CounterexamplesAndWitnesses

private def starGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private instance instDecidableStarGraphAdj (n : ℕ) : DecidableRel (starGraph n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ = 0 ∧ _ ≠ 0) ∨ (_ = 0 ∧ _ ≠ 0)))

private lemma starGraph_neighborFinset_zero (n : ℕ) :
    (starGraph n).neighborFinset 0 = Finset.univ.erase 0 := by
  ext u; rw [SimpleGraph.mem_neighborFinset]; simp [starGraph]

private lemma starGraph_degree_zero (n : ℕ) : (starGraph n).degree 0 = n := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, starGraph_neighborFinset_zero,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
  omega

/-- Counterexample 1 (`rem:counterexamples`, `app:counterexamples`): a row-stochastic transition
matrix that is not doubly stochastic can strictly decrease NLD entropy from `log 3`. -/
theorem counterexample_non_doubly_stochastic :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (y : Fin 4 → Fin 3)
      (hv : 0 < G.degree 0) (Q : Matrix (Fin 3) (Fin 3) ℝ)
      (hQrow : Q ∈ Matrix.rowStochastic ℝ (Fin 3)),
      Q ∉ doublyStochastic ℝ (Fin 3) ∧
      (∀ i : Fin 3, expectedNoisyNLDVec G y Q 0 i = ![1 / 2, 1 / 3, 1 / 6] i) ∧
      pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv Q hQrow) <
        pmfShannonEntropyReal (nldPMF G y hv) := by
  let G := starGraph 3
  let y : Fin 4 → Fin 3 := fun u ↦ match u with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
  have hv : 0 < G.degree 0 := by rw [show G.degree 0 = 3 from starGraph_degree_zero 3]; omega
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => 1 / 2 | 0, 2 => 0
    | 1, 0 => 1 / 2 | 1, 1 => 1 / 2 | 1, 2 => 0
    | 2, 0 => 1 / 2 | 2, 1 => 0 | 2, 2 => 1 / 2
  have hQrow : Q ∈ Matrix.rowStochastic ℝ (Fin 3) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [Q]
    · fin_cases i <;> norm_num [Fin.sum_univ_three, Q]
  have hQnot : Q ∉ doublyStochastic ℝ (Fin 3) := fun hds ↦ by
    have hcol := sum_col_of_mem_doublyStochastic hds 0
    norm_num [Fin.sum_univ_three, Q] at hcol
  have hnld : ∀ j : Fin 3, nldVec G y 0 j = 1 / 3 := fun j ↦ by
    have hdeg : (G.degree 0 : ℝ) = 3 := by
      rw [show G.degree 0 = 3 from starGraph_degree_zero 3]; norm_num
    have hnbr : G.neighborFinset 0 = {1, 2, 3} := by rw [starGraph_neighborFinset_zero]; decide
    have hc : ∀ k : Fin 3, #{u ∈ ({1, 2, 3} : Finset (Fin 4)) | y u = k} = 1 := by decide
    rw [nldVec_def, classCount_def, hdeg, hnbr, hc j]; norm_num
  have hexp : ∀ i : Fin 3, expectedNoisyNLDVec G y Q 0 i = ![1 / 2, 1 / 3, 1 / 6] i := fun i ↦ by
    rw [expectedNoisyNLDVec_def]; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hnld]
    fin_cases i <;> norm_num [Q]
  have hunif : nldPMF G y hv = PMF.uniformFintype (Fin 3) := by
    ext j
    conv_lhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)]
    conv_rhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)]
    congr 1
    rw [nldPMF_toReal, hnld, PMF.uniformFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_fin]
    norm_num
  have hmax : pmfShannonEntropyReal (nldPMF G y hv) = Real.log (Fintype.card (Fin 3)) :=
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr hunif
  have hne : pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv Q hQrow) ≠
      Real.log (Fintype.card (Fin 3)) := fun heq ↦ by
    have hpeq := (pmfShannonEntropyReal_eq_log_card_iff
      (expectedNoisyNLDPMF G y hv Q hQrow)).mp heq
    have h0 := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) hpeq
    rw [expectedNoisyNLDPMF_toReal, hexp 0, PMF.uniformFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_fin] at h0
    norm_num at h0
  exact ⟨G, inferInstance, y, hv, Q, hQrow, hQnot, hexp,
    lt_of_le_of_ne ((pmfShannonEntropyReal_le_log_card _).trans_eq hmax.symm)
      (fun h ↦ hne (h.trans hmax))⟩

/-- Counterexample 2 (`rem:counterexamples`, `app:counterexamples`): node-dependent
(class-dependent) noise can collapse an initial `[0.9, 0.1]` NLD to `[1, 0]` (entropy `0`), even
when every node's transition matrix is doubly stochastic. -/
theorem counterexample_node_dependent :
    ∃ (G : SimpleGraph (Fin 11)) (_ : DecidableRel G.Adj) (y : Fin 11 → Fin 2)
      (hv : 0 < G.degree 0) (Q : Fin 11 → Matrix (Fin 2) (Fin 2) ℝ)
      (hQrow : ∀ u, Q u ∈ Matrix.rowStochastic ℝ (Fin 2)),
      (∀ u, Q u ∈ doublyStochastic ℝ (Fin 2)) ∧
      (∀ i : Fin 2, nldVec G y 0 i = ![9 / 10, 1 / 10] i) ∧
      (∀ i : Fin 2,
        (∑ u ∈ G.neighborFinset 0, Q u (y u) i) / (G.degree 0 : ℝ) = ![1, 0] i) ∧
      (∀ i : Fin 2,
        ∫ ŷ, nldVec G ŷ 0 i ∂(noisyLabelMeasure y Q hQrow) = ![1, 0] i) ∧
      pmfShannonEntropyReal (PMF.pure (0 : Fin 2)) <
        pmfShannonEntropyReal (nldPMF G y hv) := by
  let G := starGraph 10
  let y : Fin 11 → Fin 2 := fun u ↦ if u.val = 10 then 1 else 0
  have hv : 0 < G.degree 0 := by rw [show G.degree 0 = 10 from starGraph_degree_zero 10]; omega
  let swapMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let Q : Fin 11 → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ if y u = 0 then 1 else swapMat
  have hQds : ∀ u, Q u ∈ doublyStochastic ℝ (Fin 2) := fun u ↦ by
    by_cases hy : y u = 0
    · simp [Q, hy]
    · simp only [Q, hy, ite_false]; rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> norm_num [swapMat]
      · fin_cases i <;> norm_num [Fin.sum_univ_two, swapMat]
      · fin_cases j <;> norm_num [Fin.sum_univ_two, swapMat]
  have hQrow : ∀ u, Q u ∈ Matrix.rowStochastic ℝ (Fin 2) := fun u ↦
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp (hQds u)).1
  have hnbr : G.neighborFinset 0 = Finset.univ.erase 0 := starGraph_neighborFinset_zero 10
  have hdeg : (G.degree 0 : ℝ) = 10 := by
    rw [show G.degree 0 = 10 from starGraph_degree_zero 10]; norm_num
  have hnld : ∀ i : Fin 2, nldVec G y 0 i = ![9 / 10, 1 / 10] i := fun i ↦ by
    have hc : ∀ k : Fin 2, #{u ∈ Finset.univ.erase (0 : Fin 11) | y u = k} = ![9, 1] k := by
      decide
    rw [nldVec_def, classCount_def, hdeg, hnbr, hc i]
    fin_cases i <;> norm_num
  have hnode_exp : ∀ i : Fin 2,
      (∑ u ∈ G.neighborFinset 0, Q u (y u) i) / (G.degree 0 : ℝ) = ![1, 0] i := fun i ↦ by
    have hq0 : ∀ u : Fin 11, Q u (y u) 0 = 1 := fun u ↦ by
      by_cases hu10 : u.val = 10 <;> simp [Q, y, hu10, swapMat]
    have hq1 : ∀ u : Fin 11, Q u (y u) 1 = 0 := fun u ↦ by
      by_cases hu10 : u.val = 10 <;> simp [Q, y, hu10, swapMat]
    rw [hnbr, hdeg]
    fin_cases i
    · change (∑ u ∈ Finset.univ.erase (0 : Fin 11), Q u (y u) 0) / 10 = ![1, 0] 0
      have hs : ∑ u ∈ Finset.univ.erase (0 : Fin 11), Q u (y u) 0 = 10 := by
        simp [hq0, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [hs]; norm_num
    · change (∑ u ∈ Finset.univ.erase (0 : Fin 11), Q u (y u) 1) / 10 = ![1, 0] 1
      have hs : ∑ u ∈ Finset.univ.erase (0 : Fin 11), Q u (y u) 1 = 0 := by simp [hq1]
      rw [hs]; norm_num
  have hint : ∀ i : Fin 2, ∫ ŷ, nldVec G ŷ 0 i ∂(noisyLabelMeasure y Q hQrow) = ![1, 0] i :=
    fun i ↦ by rw [integral_nldVec_nodeDependent_eq, hnode_exp i]
  have hpos : pmfShannonEntropyReal (PMF.pure (0 : Fin 2)) <
      pmfShannonEntropyReal (nldPMF G y hv) := by
    rw [pmfShannonEntropyReal_pure]
    refine lt_of_le_of_ne (pmfShannonEntropyReal_nonneg _) fun h0 ↦ ?_
    obtain ⟨a, ha⟩ := (pmfShannonEntropyReal_eq_zero_iff _).1 h0.symm
    have ha0 := congrArg (fun r : PMF (Fin 2) ↦ (r 0).toReal) ha
    have ha1 := congrArg (fun r : PMF (Fin 2) ↦ (r 1).toReal) ha
    rw [nldPMF_toReal, hnld 0] at ha0; rw [nldPMF_toReal, hnld 1] at ha1
    fin_cases a <;> simp [PMF.pure_apply] at ha0 ha1
  exact ⟨G, inferInstance, y, hv, Q, hQrow, hQds, hnld, hnode_exp, hint, hpos⟩

/-- Joint non-vacuity witness on a nontrivial `K = 3` graph demonstrating strict entropy increase
under both SLN and PWN (`p = 1 / 4`), together with strict SLN smoothing contraction. -/
theorem sln_pwn_joint_entropy_witness :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (y : Fin 5 → Fin 3)
      (hv : 0 < G.degree 0) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1),
      0 < p ∧ p < 1 ∧ p ≤ ((3 : ℝ) - 1) / 3 ∧
      |1 - p * (3 : ℝ) / ((3 : ℝ) - 1)| < 1 ∧
      pmfShannonEntropyReal (nldPMF G y hv) <
        pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv (slnMatrix 3 p)
          (slnMatrix_mem_rowStochastic (by omega) hp)) ∧
      pmfShannonEntropyReal (nldPMF G y hv) <
        pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv (pwnMatrix 3 p)
          (pwnMatrix_mem_rowStochastic (by omega) hp)) := by
  let G := starGraph 4
  let y : Fin 5 → Fin 3 := fun u ↦ match u with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 2
  have hv : 0 < G.degree 0 := by rw [show G.degree 0 = 4 from starGraph_degree_zero 4]; omega
  let p : ℝ := 1 / 4
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [p], by norm_num [p]⟩
  have hK : 2 ≤ 3 := by omega
  have hdeg : (G.degree 0 : ℝ) = 4 := by
    rw [show G.degree 0 = 4 from starGraph_degree_zero 4]; norm_num
  have hnbr : G.neighborFinset 0 = {1, 2, 3, 4} := by rw [starGraph_neighborFinset_zero]; decide
  have hc : ∀ j : Fin 3, #{u ∈ ({1, 2, 3, 4} : Finset (Fin 5)) | y u = j} = ![2, 1, 1] j := by
    decide
  have hnld0 : nldVec G y 0 0 = 1 / 2 := by
    rw [nldVec_def, classCount_def, hdeg, hnbr, hc 0]; norm_num
  have hnld1 : nldVec G y 0 1 = 1 / 4 := by
    rw [nldVec_def, classCount_def, hdeg, hnbr, hc 1]; norm_num
  have hsln_lt : pmfShannonEntropyReal (nldPMF G y hv) <
      pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv (slnMatrix 3 p)
        (slnMatrix_mem_rowStochastic hK hp)) := by
    refine lt_of_le_of_ne (sln_entropy_le G hK y hp hv) fun heq ↦ ?_
    let a : ℝ≥0 := ⟨1 - p * 3 / (3 - 1), by norm_num [p]⟩
    let b : ℝ≥0 := ⟨p * 3 / (3 - 1), by norm_num [p]⟩
    have hab : a + b = 1 := by ext; change (1 - p * 3 / (3 - 1)) + p * 3 / (3 - 1) = 1; ring
    have hmix := sln_expectedNoisyNLDPMF_eq_mix G hK y hp hv (a := a) (b := b) rfl rfl hab
    have hnld_ne : nldPMF G y hv ≠ PMF.uniformFintype (Fin 3) := fun h ↦ by
      have h0 := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) h
      rw [nldPMF_toReal, hnld0, PMF.uniformFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Fintype.card_fin] at h0
      norm_num at h0
    have hunif_max : pmfShannonEntropyReal (nldPMF G y hv) <
        pmfShannonEntropyReal (PMF.uniformFintype (Fin 3)) :=
      lt_of_le_of_ne ((pmfShannonEntropyReal_le_log_card _).trans_eq
        ((pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl).symm) fun h0 ↦ hnld_ne <| by
          rwa [(pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
            pmfShannonEntropyReal_eq_log_card_iff] at h0
    have hconc := add_mul_pmfShannonEntropyReal_le_mix hab (nldPMF G y hv)
      (PMF.uniformFintype (Fin 3))
    have ha_val : (a : ℝ) = 5 / 8 := by change 1 - p * 3 / (3 - 1) = 5 / 8; norm_num [p]
    have hb_val : (b : ℝ) = 3 / 8 := by change p * 3 / (3 - 1) = 3 / 8; norm_num [p]
    rw [hmix] at heq; rw [ha_val, hb_val] at hconc; linarith
  have hpwn_lt : pmfShannonEntropyReal (nldPMF G y hv) <
      pmfShannonEntropyReal (expectedNoisyNLDPMF G y hv (pwnMatrix 3 p)
        (pwnMatrix_mem_rowStochastic hK hp)) := by
    refine lt_of_le_of_ne (pwn_entropy_le G hK y hp hv) fun heq ↦ ?_
    let a : ℝ≥0 := ⟨1 - p, by norm_num [p]⟩
    let b : ℝ≥0 := ⟨p, by norm_num [p]⟩
    have hab : a + b = 1 := by ext; change (1 - p) + p = 1; ring
    let lShift : PMF (Fin 3) := (nldPMF G y hv).map (· + 1)
    have hmix := pwn_expectedNoisyNLDPMF_eq_mix G hK y hp hv (a := a) (b := b) rfl rfl hab
    have hshift_ent : pmfShannonEntropyReal lShift = pmfShannonEntropyReal (nldPMF G y hv) :=
      pmfShannonEntropyReal_map_of_injective (nldPMF G y hv) (add_left_injective 1)
    have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    have hmix_eq : (a : ℝ) * pmfShannonEntropyReal (nldPMF G y hv) +
        (b : ℝ) * pmfShannonEntropyReal lShift =
        pmfShannonEntropyReal ((nldPMF G y hv).mix hab lShift) := by
      rw [hshift_ent, ← add_mul, hab_r, one_mul, ← hmix, heq]
    have hpeq := (add_mul_pmfShannonEntropyReal_eq_mix_iff
      (Subtype.mk_lt_mk.mpr (by norm_num [p])) (Subtype.mk_lt_mk.mpr (by norm_num [p])) hab
      (nldPMF G y hv) lShift).mp hmix_eq
    have h1 := congrArg (fun r : PMF (Fin 3) ↦ (r 1).toReal) hpeq
    rw [nldPMF_toReal, hnld1, pwn_lShift_apply G y hv 1, sub_self, nldPMF_toReal, hnld0] at h1
    norm_num at h1
  exact ⟨G, inferInstance, y, hv, p, hp, by norm_num [p], by norm_num [p], by norm_num [p],
    sln_contraction_lt_one hK (by norm_num [p]) (by norm_num [p]), hsln_lt, hpwn_lt⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2610_22998
