module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, Fedor Noskov, Georgy
   Sokolov, Nikolai Terekhov, "Families that intersect in an arithmetic progression",
   arXiv:2610.26243 (v1), https://arxiv.org/abs/2610.26243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_26243/README.md.
-/

public import Papers.arxiv_2610_26243.Supermartingale

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Union Bound, Reduction to 4-APs, and Completion of the Proof

Formalizes Section 5 of Andrey Kupavskii, Fedor Noskov, Georgy Sokolov, and Nikolai Terekhov,
*Families that intersect in an arithmetic progression* (`arXiv:2610.26243v1`):

- Defines the conditional inclusion product `APIntersecting.inclusionProd`
  `P_S = E[I(S ⊆ Z) | ℱ_n] = ∏ j ∈ S, p_j(X)`.
- Combines Lemma `lem:master` with the union bound over `k`-APs.
- Proves Claim 1: for `k ≥ 4`, each `k`-AP term
  reduces to `4^{-(k - 4)}` times the corresponding `firstFourAP` `4`-AP term, yielding
  .
- Proves Lemma 5.1: via `firstPairAP` and
  `lastPairAP` injectivity plus Corollary `cor:tail-energy` and ,
  `∑_{R ∈ 𝒫_4(n)} E[L_{max R + 1} P_R] ≤ 4`.
- Concludes the product-measure bound `μ_n(𝒜) * μ_n(𝒞) ≤ 1024 * 4^{-k}` for any down-set `𝒞`
  such that every `A \ C` contains a `k`-AP (`k ≥ 4`).

## Main declarations

- `APIntersecting.inclusionProd`, `APIntersecting.inclusionProd_def`,
  `APIntersecting.inclusionProd_empty`, `APIntersecting.inclusionProd_nonneg`,
  `APIntersecting.inclusionProd_eq_condExp`, `APIntersecting.inclusionProd_stronglyMeasurable`.
- `APIntersecting.master_weighted_bound`, `APIntersecting.weighted_union_bound`,
  `APIntersecting.claim_k_to_four_term`, `APIntersecting.weighted_k_to_four`,
  `APIntersecting.sum_four_ap_weighted_le`, `APIntersecting.product_measure_bound_reduced`.

## Source correspondence

From `Families_that_intersect_in_an_arithmetic_progression.tex`
(`arXiv:2610.26243v1`, , lines 457–580):

- Conditional inclusion product `P_S` (lines 470–475): `APIntersecting.inclusionProd`,
  `APIntersecting.inclusionProd_eq_condExp`, `APIntersecting.inclusionProd_stronglyMeasurable`.
-  (lines 460–469): `APIntersecting.master_weighted_bound`.
-  (lines 476–483): `APIntersecting.weighted_union_bound`.
- Claim 1  and
  (lines 486–521): `APIntersecting.claim_k_to_four_term`, `APIntersecting.weighted_k_to_four`.
- ,  (lines 524–567):
  `APIntersecting.sum_four_ap_weighted_le`.
- Section 5 conclusion for Theorem  (lines 571–579):
  `APIntersecting.product_measure_bound_reduced`.

## Formalization Notes

None.
-/

@[expose] public section

namespace APIntersecting

open MeasureTheory

/-! ### 1. Conditional inclusion products `P_S` and master / union bounds -/

section InclusionProducts

/-- Conditional inclusion product `P_S(ω) = ∏ j ∈ S, p_j(X(ω))`. -/
noncomputable def inclusionProd {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) (ω : AdaptiveOutcome n) : ℝ :=
  ∏ j ∈ S, coordDelProb n 𝒞 j.1 (sampleSet ω)

/-- Definitional unfolding of `APIntersecting.inclusionProd`. -/
theorem inclusionProd_def {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) (ω : AdaptiveOutcome n) :
    inclusionProd 𝒞 S ω = ∏ j ∈ S, coordDelProb n 𝒞 j.1 (sampleSet ω) := rfl

/-- On `∅`, `inclusionProd 𝒞 ∅ ω = 1`. -/
@[simp]
theorem inclusionProd_empty {n : ℕ} (𝒞 : Finset (Finset (Fin n))) (ω : AdaptiveOutcome n) :
    inclusionProd 𝒞 ∅ ω = 1 := by
  simp [inclusionProd_def]

/-- Nonnegativity of `inclusionProd` for nonempty lower sets `𝒞`. -/
theorem inclusionProd_nonneg {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (S : Finset (Fin n)) (ω : AdaptiveOutcome n) : 0 ≤ inclusionProd 𝒞 S ω := by
  rw [inclusionProd_def]
  exact Finset.prod_nonneg fun j _ ↦ coordDelProb_nonneg h𝒞_low h𝒞_ne j.1 (sampleSet ω)

/-- `P_S = E[I(S ⊆ Z) | ℱ_n]` everywhere on `AdaptiveOutcome n`. -/
theorem inclusionProd_eq_condExp {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (S : Finset (Fin n)) :
    (adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
        if S ⊆ deletionSet ω' then (1 : ℝ) else 0 | cubeFiltration n n] =
      inclusionProd 𝒞 S := by
  ext ω
  exact congrFun (condExp_subset_deletionSet_eq h𝒞_low h𝒞_ne S) ω

/-- `inclusionProd 𝒞 S` is `cubeFiltration n m`-strongly measurable whenever `j.1 < m` for
every `j ∈ S`. -/
theorem inclusionProd_stronglyMeasurable {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {S : Finset (Fin n)} {m : ℕ} (hm : ∀ j ∈ S, j.1 < m) :
    StronglyMeasurable[cubeFiltration n m] (inclusionProd 𝒞 S) := by
  have heq : inclusionProd 𝒞 S = fun ω ↦
      ∏ j ∈ S, coordDelProb n 𝒞 j.1 (prefixFilter m (sampleSet ω)) := by
    funext ω
    rw [inclusionProd_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact (coordDelProb_congr_prefix h𝒞_low h𝒞_ne j.1
      (prefixFilter_prefixFilter (hm j hj) (sampleSet ω))).symm
  rw [heq]
  exact stronglyMeasurable_prefixFilter m (fun p ↦ ∏ j ∈ S, coordDelProb n 𝒞 j.1 p)

private lemma integral_mul_le_of_condExp_le {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {m : ℕ} {f g h : AdaptiveOutcome n → ℝ}
    (hf_sm : StronglyMeasurable[cubeFiltration n m] f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hcond : ∀ ω, ((adaptiveMeasure h𝒞_low h𝒞_ne)[g | cubeFiltration n m]) ω ≤ h ω) :
    ∫ ω, f ω * g ω ∂(adaptiveMeasure h𝒞_low h𝒞_ne) ≤
      ∫ ω, f ω * h ω ∂(adaptiveMeasure h𝒞_low h𝒞_ne) := by
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  have hpull := condExp_mul_of_stronglyMeasurable_left hf_sm
    (integrable_adaptiveMeasure h𝒞_low h𝒞_ne (f * g))
    (integrable_adaptiveMeasure h𝒞_low h𝒞_ne g)
  calc ∫ ω, f ω * g ω ∂μ
      = ∫ ω, μ[f * g | cubeFiltration n m] ω ∂μ := (integral_condExp ((cubeFiltration n).le m)).symm
    _ = ∫ ω, f ω * μ[g | cubeFiltration n m] ω ∂μ := integral_congr_ae hpull
    _ ≤ ∫ ω, f ω * h ω ∂μ := integral_mono (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)
        (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)
        fun ω ↦ mul_le_mul_of_nonneg_left (hcond ω) (hf_nn ω)

/-- Equation `\eqref{eq:master}`: for any families `𝒜, 𝒞` satisfying the `k`-AP difference
condition with `𝒞` a nonempty down-set,
`μ_n(𝒜) * μ_n(𝒞) ≤ E[L_n * P(Z contains a k-AP | X)]`. -/
theorem master_weighted_bound {n k : ℕ} {𝒜 𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (hdiff : ∀ A ∈ 𝒜, ∀ C ∈ 𝒞, ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A \ C) :
    Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n 𝒞 ≤
      ∫ ω : AdaptiveOutcome n,
        invWeight 𝒞 n ω *
          condAPProb (adaptiveMeasure h𝒞_low h𝒞_ne) k sampleSet deletionSet ω
        ∂(adaptiveMeasure h𝒞_low h𝒞_ne) := by
  have hmaster := random_deletion_inequality (adaptiveMeasure h𝒞_low h𝒞_ne) hdiff
    (sampleSet_measurable n) (deletionSet_measurable n)
    (adaptiveMeasure_real_sampleSet_singleton h𝒞_low h𝒞_ne) deletionSet_subset
    (ae_of_all _ fun ω ↦ condSurviveProb_pos h𝒞_low h𝒞_ne ω)
  have heq : (fun ω : AdaptiveOutcome n ↦
      (Finset.uniformCubeMeasure n 𝒞 /
          condSurviveProb (adaptiveMeasure h𝒞_low h𝒞_ne) sampleSet deletionSet 𝒞 ω) *
        condAPProb (adaptiveMeasure h𝒞_low h𝒞_ne) k sampleSet deletionSet ω) =
      fun ω : AdaptiveOutcome n ↦
        invWeight 𝒞 n ω * condAPProb (adaptiveMeasure h𝒞_low h𝒞_ne) k sampleSet deletionSet ω := by
    funext ω; rw [invWeight_n h𝒞_low h𝒞_ne ω]
  rwa [heq] at hmaster

/-- Equation `\eqref{eq:union}`: union bound over all `k`-term arithmetic progressions,
`E[L_n * P(Z contains a k-AP | X)] ≤ ∑_{Q ∈ 𝒫_k(n)} E[L_n * P_Q]`. -/
theorem weighted_union_bound {n k : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    ∫ ω : AdaptiveOutcome n,
        invWeight 𝒞 n ω *
          condAPProb (adaptiveMeasure h𝒞_low h𝒞_ne) k sampleSet deletionSet ω
        ∂(adaptiveMeasure h𝒞_low h𝒞_ne) ≤
      ∑ Q ∈ Finset.arithProgsFin n k,
        ∫ ω : AdaptiveOutcome n, invWeight 𝒞 n ω * inclusionProd 𝒞 Q ω
          ∂(adaptiveMeasure h𝒞_low h𝒞_ne) := by
  classical
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  let indAP : AdaptiveOutcome n → ℝ := fun ω' ↦
    if ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ deletionSet ω' then (1 : ℝ) else 0
  let indSub : Finset (Fin n) → AdaptiveOutcome n → ℝ := fun Q ω' ↦
    if Q ⊆ deletionSet ω' then (1 : ℝ) else 0
  have hind_le : ∀ ω' : AdaptiveOutcome n,
      indAP ω' ≤ ∑ Q ∈ Finset.arithProgsFin n k, indSub Q ω' := fun ω' ↦ by
    dsimp [indAP, indSub]
    by_cases hEx : ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ deletionSet ω'
    · rcases hEx with ⟨Q, hQ, hQsub⟩
      rw [ite_eq_left ⟨Q, hQ, hQsub⟩]
      calc (1 : ℝ) = if Q ⊆ deletionSet ω' then (1 : ℝ) else 0 := (ite_eq_left hQsub).symm
        _ ≤ ∑ R ∈ Finset.arithProgsFin n k, if R ⊆ deletionSet ω' then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun R ↦ if R ⊆ deletionSet ω' then (1 : ℝ) else 0)
              (fun _ _ ↦ by split_ifs <;> norm_num) hQ
    · rw [ite_eq_right hEx]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hcond_ae : μ[indAP | cubeFiltration n n] ≤ᵐ[μ]
      ∑ Q ∈ Finset.arithProgsFin n k, μ[indSub Q | cubeFiltration n n] := by
    have hmono := condExp_mono (m := cubeFiltration n n)
      (integrable_adaptiveMeasure h𝒞_low h𝒞_ne indAP)
      (integrable_adaptiveMeasure h𝒞_low h𝒞_ne (∑ Q ∈ Finset.arithProgsFin n k, indSub Q))
      (ae_of_all μ fun ω' ↦ by simpa using hind_le ω')
    have hlin := condExp_finsetSum (μ := μ) (s := Finset.arithProgsFin n k)
      (fun Q _ ↦ integrable_adaptiveMeasure h𝒞_low h𝒞_ne (indSub Q)) (cubeFiltration n n)
    exact hmono.trans_eq hlin
  have hsub_eq : ∀ Q : Finset (Fin n),
      μ[indSub Q | cubeFiltration n n] = inclusionProd 𝒞 Q :=
    inclusionProd_eq_condExp h𝒞_low h𝒞_ne
  have hrhs_sm : StronglyMeasurable[cubeFiltration n n]
      (fun ω ↦ ∑ Q ∈ Finset.arithProgsFin n k, inclusionProd 𝒞 Q ω) := by
    have heq : (fun ω ↦ ∑ Q ∈ Finset.arithProgsFin n k, inclusionProd 𝒞 Q ω) =
        fun ω ↦ ∑ Q ∈ Finset.arithProgsFin n k, μ[indSub Q | cubeFiltration n n] ω := by
      funext ω
      simp_rw [hsub_eq]
    rw [heq]
    exact Finset.stronglyMeasurable_fun_sum (Finset.arithProgsFin n k)
      fun _ _ ↦ stronglyMeasurable_condExp
  have hcond_pt : ∀ ω : AdaptiveOutcome n,
      condAPProb μ k sampleSet deletionSet ω ≤
        ∑ Q ∈ Finset.arithProgsFin n k, inclusionProd 𝒞 Q ω := fun ω ↦ by
    have hpt := le_of_ae_le_prefixFilter h𝒞_low h𝒞_ne stronglyMeasurable_condExp hrhs_sm
      (by
        filter_upwards [hcond_ae] with ω' hω'
        have hsum_eq : (∑ Q ∈ Finset.arithProgsFin n k, μ[indSub Q | cubeFiltration n n]) ω' =
            ∑ Q ∈ Finset.arithProgsFin n k, inclusionProd 𝒞 Q ω' := by
          simp only [Finset.sum_apply, hsub_eq]
        exact hω'.trans_eq hsum_eq) ω
    rwa [condAPProb_def, ← cubeFiltration_eq_comap_sampleSet (le_refl n)]
  have hint_mono : ∫ ω, invWeight 𝒞 n ω * condAPProb μ k sampleSet deletionSet ω ∂μ ≤
      ∫ ω, ∑ Q ∈ Finset.arithProgsFin n k, invWeight 𝒞 n ω * inclusionProd 𝒞 Q ω ∂μ := by
    refine integral_mono (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)
      (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _) fun ω ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcond_pt ω) (invWeight_nonneg h𝒞_low h𝒞_ne n ω)
  have hint_sum : ∫ ω, ∑ Q ∈ Finset.arithProgsFin n k, invWeight 𝒞 n ω * inclusionProd 𝒞 Q ω ∂μ =
      ∑ Q ∈ Finset.arithProgsFin n k, ∫ ω, invWeight 𝒞 n ω * inclusionProd 𝒞 Q ω ∂μ :=
    MeasureTheory.integral_finsetSum (Finset.arithProgsFin n k)
      (f := fun Q ω ↦ invWeight 𝒞 n ω * inclusionProd 𝒞 Q ω)
      fun Q _ ↦ integrable_adaptiveMeasure h𝒞_low h𝒞_ne _
  exact hint_mono.trans_eq hint_sum

end InclusionProducts

/-! ### 2. Claim 1: reduction from `k`-APs to length-4 progressions (`k ≥ 4`) -/

section ClaimOne

private lemma max'_arithProgFin_four {n a d : ℕ} (han : a + 3 * d < n)
    (h : (Finset.arithProgFin n a d 4).Nonempty) :
    ((Finset.arithProgFin n a d 4).max' h).1 = a + 3 * d := by
  have hmem : (⟨a + 3 * d, han⟩ : Fin n) ∈ Finset.arithProgFin n a d 4 :=
    Finset.mem_arithProgFin.mpr ⟨3, by omega, rfl⟩
  refine le_antisymm ?_ (Finset.le_max' _ _ hmem)
  have hle := Finset.max'_mem (Finset.arithProgFin n a d 4) h
  rcases Finset.mem_arithProgFin.mp hle with ⟨t, ht, hval⟩
  rw [hval]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : t ≤ 3)) a

private lemma arithProgFin_succ_eq_insert {n a d s : ℕ} (hd : 1 ≤ d)
    (hsn : a + s * d < n) :
    let q : Fin n := ⟨a + s * d, hsn⟩
    Finset.arithProgFin n a d (s + 1) = insert q (Finset.arithProgFin n a d s) ∧
      q ∉ Finset.arithProgFin n a d s := by
  let q : Fin n := ⟨a + s * d, hsn⟩
  constructor
  · ext i
    simp only [Finset.mem_arithProgFin, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨t, ht, hit⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hts | rfl
      · exact Or.inr ⟨t, hts, hit⟩
      · exact Or.inl hit
    · rintro (hiq | ⟨t, hts, hit⟩)
      · exact ⟨s, Nat.lt_succ_self s, hiq⟩
      · exact ⟨t, Nat.lt_succ_of_lt hts, hit⟩
  · intro hmem
    rcases Finset.mem_arithProgFin.mp hmem with ⟨t, hts, hqt⟩
    dsimp [q] at hqt
    have hlt : a + t * d < a + s * d :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hts hd) a
    omega

private lemma claim_peel_step {n a d s : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (hd : 1 ≤ d) (hs1 : 1 ≤ s) (hsn : a + s * d < n) :
    ∫ ω : AdaptiveOutcome n,
        invWeight 𝒞 (a + s * d + 1) ω *
          inclusionProd 𝒞 (Finset.arithProgFin n a d (s + 1)) ω
        ∂(adaptiveMeasure h𝒞_low h𝒞_ne) ≤
      (4 : ℝ)⁻¹ * ∫ ω : AdaptiveOutcome n,
        invWeight 𝒞 (a + (s - 1) * d + 1) ω *
          inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω
        ∂(adaptiveMeasure h𝒞_low h𝒞_ne) := by
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  let q : Fin n := ⟨a + s * d, hsn⟩
  obtain ⟨hins, hnot⟩ := arithProgFin_succ_eq_insert hd hsn
  have hprod_eq : ∀ ω : AdaptiveOutcome n,
      invWeight 𝒞 (a + s * d + 1) ω *
          inclusionProd 𝒞 (Finset.arithProgFin n a d (s + 1)) ω =
        inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
          (invWeight 𝒞 (a + s * d + 1) ω * coordDelProb n 𝒞 (a + s * d) (sampleSet ω)) := by
    intro ω
    rw [inclusionProd_def, hins, Finset.prod_insert hnot]
    change invWeight 𝒞 (a + s * d + 1) ω *
        (coordDelProb n 𝒞 (a + s * d) (sampleSet ω) *
          inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω) = _
    ring
  simp_rw [hprod_eq]
  have hm₁ : ∀ j ∈ Finset.arithProgFin n a d s, j.1 < a + s * d := fun j hj ↦ by
    rcases Finset.mem_arithProgFin.mp hj with ⟨t, hts, hjt⟩
    rw [hjt]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hts hd) a
  have hm₂ : ∀ j ∈ Finset.arithProgFin n a d s, j.1 < a + (s - 1) * d + 1 := fun j hj ↦ by
    rcases Finset.mem_arithProgFin.mp hj with ⟨t, hts, hjt⟩
    rw [hjt]
    have hle : t ≤ s - 1 := by omega
    have hmul := Nat.mul_le_mul_right d hle
    omega
  have hf_sm₁ := inclusionProd_stronglyMeasurable h𝒞_low h𝒞_ne hm₁
  have hf_sm₂ := inclusionProd_stronglyMeasurable h𝒞_low h𝒞_ne hm₂
  have hf_nn : ∀ ω : AdaptiveOutcome n,
      0 ≤ inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω :=
    fun ω ↦ inclusionProd_nonneg h𝒞_low h𝒞_ne _ ω
  have hstep₁ : ∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
        (invWeight 𝒞 (a + s * d + 1) ω * coordDelProb n 𝒞 (a + s * d) (sampleSet ω)) ∂μ ≤
      ∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
        ((1 / 4 : ℝ) * invWeight 𝒞 (a + s * d) ω) ∂μ :=
    integral_mul_le_of_condExp_le h𝒞_low h𝒞_ne hf_sm₁ hf_nn
      (fun ω ↦ invWeight_one_mark_le h𝒞_low h𝒞_ne hsn ω)
  have hle_idx : a + (s - 1) * d + 1 ≤ a + s * d := by
    have hs_eq : s = (s - 1) + 1 := by omega
    conv_rhs => rw [hs_eq, Nat.add_mul, one_mul]
    omega
  have hstep₂ : ∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
        invWeight 𝒞 (a + s * d) ω ∂μ ≤
      ∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
        invWeight 𝒞 (a + (s - 1) * d + 1) ω ∂μ :=
    integral_mul_le_of_condExp_le h𝒞_low h𝒞_ne hf_sm₂ hf_nn
      (fun ω ↦ invWeight_condExp_le h𝒞_low h𝒞_ne hle_idx ω)
  have hpull_quarter : (∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
        ((1 / 4 : ℝ) * invWeight 𝒞 (a + s * d) ω) ∂μ) =
      (4 : ℝ)⁻¹ * ∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
        invWeight 𝒞 (a + s * d) ω ∂μ := by
    have hfn : (fun ω ↦ inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
        ((1 / 4 : ℝ) * invWeight 𝒞 (a + s * d) ω)) =
        fun ω ↦ (4 : ℝ)⁻¹ * (inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
          invWeight 𝒞 (a + s * d) ω) := by
      funext ω; ring
    rw [hfn, integral_const_mul]
  have hcomm : (∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
        invWeight 𝒞 (a + (s - 1) * d + 1) ω ∂μ) =
      ∫ ω, invWeight 𝒞 (a + (s - 1) * d + 1) ω *
        inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω ∂μ := by
    congr 1; funext ω; ring
  calc ∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
        (invWeight 𝒞 (a + s * d + 1) ω * coordDelProb n 𝒞 (a + s * d) (sampleSet ω)) ∂μ
      ≤ ∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
          ((1 / 4 : ℝ) * invWeight 𝒞 (a + s * d) ω) ∂μ := hstep₁
    _ = (4 : ℝ)⁻¹ * ∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
          invWeight 𝒞 (a + s * d) ω ∂μ := hpull_quarter
    _ ≤ (4 : ℝ)⁻¹ * ∫ ω, inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω *
          invWeight 𝒞 (a + (s - 1) * d + 1) ω ∂μ :=
        mul_le_mul_of_nonneg_left hstep₂ (by norm_num)
    _ = (4 : ℝ)⁻¹ * ∫ ω, invWeight 𝒞 (a + (s - 1) * d + 1) ω *
          inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω ∂μ := by rw [hcomm]

/-- Claim 1: for `k ≥ 4` and any `k`-AP
`Q ∈ 𝒫_k(n)`, `E[L_n P_Q] ≤ 4^{-(k-4)} E[L_{max(firstFourAP Q) + 1} P_{firstFourAP Q}]`. -/
theorem claim_k_to_four_term {n k : ℕ} (hk : 4 ≤ k) {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {Q : Finset (Fin n)} (hQ : Q ∈ Finset.arithProgsFin n k) :
    ∫ ω : AdaptiveOutcome n, invWeight 𝒞 n ω * inclusionProd 𝒞 Q ω
        ∂(adaptiveMeasure h𝒞_low h𝒞_ne) ≤
      (4 : ℝ)⁻¹ ^ (k - 4) *
        ∫ ω : AdaptiveOutcome n,
          invWeight 𝒞 (((Finset.firstFourAP n Q).max'
            (Finset.nonempty_of_mem_arithProgsFin
              (Finset.firstFourAP_mem_arithProgsFin hk hQ))).1 + 1) ω *
            inclusionProd 𝒞 (Finset.firstFourAP n Q) ω
          ∂(adaptiveMeasure h𝒞_low h𝒞_ne) := by
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  rcases Finset.mem_arithProgsFin.mp hQ with ⟨_, a, d, hd, han, rfl⟩
  have hm_top : ∀ j ∈ Finset.arithProgFin n a d k, j.1 < a + (k - 1) * d + 1 := fun j hj ↦ by
    rcases Finset.mem_arithProgFin.mp hj with ⟨t, ht, hjt⟩
    rw [hjt]
    have hle := Nat.mul_le_mul_right d (by omega : t ≤ k - 1)
    omega
  have htop : ∫ ω, invWeight 𝒞 n ω * inclusionProd 𝒞 (Finset.arithProgFin n a d k) ω ∂μ ≤
      ∫ ω, invWeight 𝒞 (a + (k - 1) * d + 1) ω *
        inclusionProd 𝒞 (Finset.arithProgFin n a d k) ω ∂μ := by
    have hcomm₁ : (fun ω ↦ invWeight 𝒞 n ω * inclusionProd 𝒞 (Finset.arithProgFin n a d k) ω) =
        fun ω ↦ inclusionProd 𝒞 (Finset.arithProgFin n a d k) ω * invWeight 𝒞 n ω := by
      funext ω; ring
    have hcomm₂ : (fun ω ↦ invWeight 𝒞 (a + (k - 1) * d + 1) ω *
          inclusionProd 𝒞 (Finset.arithProgFin n a d k) ω) =
        fun ω ↦ inclusionProd 𝒞 (Finset.arithProgFin n a d k) ω *
          invWeight 𝒞 (a + (k - 1) * d + 1) ω := by
      funext ω; ring
    rw [hcomm₁, hcomm₂]
    exact integral_mul_le_of_condExp_le h𝒞_low h𝒞_ne
      (inclusionProd_stronglyMeasurable h𝒞_low h𝒞_ne hm_top)
      (fun ω ↦ inclusionProd_nonneg h𝒞_low h𝒞_ne _ ω)
      (fun ω ↦ invWeight_condExp_le h𝒞_low h𝒞_ne (by omega : a + (k - 1) * d + 1 ≤ n) ω)
  have hind : ∀ s : ℕ, 4 ≤ s → s ≤ k →
      ∫ ω, invWeight 𝒞 (a + (s - 1) * d + 1) ω *
          inclusionProd 𝒞 (Finset.arithProgFin n a d s) ω ∂μ ≤
        (4 : ℝ)⁻¹ ^ (s - 4) *
          ∫ ω, invWeight 𝒞 (a + 3 * d + 1) ω *
            inclusionProd 𝒞 (Finset.arithProgFin n a d 4) ω ∂μ := by
    intro s hs4 hsk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs4
    clear hs4
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le : 4 + m ≤ k := Nat.le_of_succ_le hsk
      have hsn : a + (4 + m) * d < n := lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : 4 + m ≤ k - 1)) a) han
      have hpeel := claim_peel_step h𝒞_low h𝒞_ne hd (by omega : 1 ≤ 4 + m) hsn
      have ih' := ih hm_le
      have hpow : (4 : ℝ)⁻¹ ^ (4 + (m + 1) - 4) = (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ (4 + m - 4) := by
        rw [show 4 + (m + 1) - 4 = (4 + m - 4) + 1 by omega, pow_succ']
      rw [show 4 + (m + 1) - 1 = 4 + m by omega]
      calc ∫ ω, invWeight 𝒞 (a + (4 + m) * d + 1) ω *
              inclusionProd 𝒞 (Finset.arithProgFin n a d (4 + (m + 1))) ω ∂μ
          ≤ (4 : ℝ)⁻¹ * ∫ ω, invWeight 𝒞 (a + (4 + m - 1) * d + 1) ω *
              inclusionProd 𝒞 (Finset.arithProgFin n a d (4 + m)) ω ∂μ := hpeel
        _ ≤ (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹ ^ (4 + m - 4) *
              ∫ ω, invWeight 𝒞 (a + 3 * d + 1) ω *
                inclusionProd 𝒞 (Finset.arithProgFin n a d 4) ω ∂μ) :=
            mul_le_mul_of_nonneg_left ih' (by norm_num)
        _ = (4 : ℝ)⁻¹ ^ (4 + (m + 1) - 4) *
              ∫ ω, invWeight 𝒞 (a + 3 * d + 1) ω *
                inclusionProd 𝒞 (Finset.arithProgFin n a d 4) ω ∂μ := by rw [hpow, mul_assoc]
  have hmax : ((Finset.firstFourAP n (Finset.arithProgFin n a d k)).max'
      (Finset.nonempty_of_mem_arithProgsFin
        (Finset.firstFourAP_mem_arithProgsFin hk hQ))).1 = a + 3 * d := by
    have han4 : a + 3 * d < n := lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : 3 ≤ k - 1)) a) han
    have h4eq := Finset.firstFourAP_arithProgFin hk hd han
    have hmax_congr : ∀ {A B : Finset (Fin n)} (hAB : A = B) (hA : A.Nonempty) (hB : B.Nonempty),
        (A.max' hA).1 = (B.max' hB).1 := fun hAB _ _ ↦ by subst hAB; rfl
    rw [hmax_congr h4eq _ ⟨⟨a, by omega⟩, Finset.mem_arithProgFin.mpr ⟨0, by omega, by simp⟩⟩]
    exact max'_arithProgFin_four han4 _
  rw [hmax, Finset.firstFourAP_arithProgFin hk hd han]
  exact htop.trans (hind k hk le_rfl)

/-- Equation `\eqref{eq:k-to-four}`: for `k ≥ 4`,
`∑_{Q ∈ 𝒫_k(n)} E[L_n P_Q] ≤ 4^{-(k-4)} ∑_{R ∈ 𝒫_4(n)} E[L_{max R + 1} P_R]`. -/
theorem weighted_k_to_four {n k : ℕ} (hk : 4 ≤ k) {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    ∑ Q ∈ Finset.arithProgsFin n k,
        ∫ ω : AdaptiveOutcome n, invWeight 𝒞 n ω * inclusionProd 𝒞 Q ω
          ∂(adaptiveMeasure h𝒞_low h𝒞_ne) ≤
      (4 : ℝ)⁻¹ ^ (k - 4) *
        ∑ R ∈ Finset.arithProgsFin n 4,
          ∫ ω : AdaptiveOutcome n,
            invWeight 𝒞
              (if hR : R.Nonempty then (R.max' hR).1 + 1 else 0) ω * inclusionProd 𝒞 R ω
            ∂(adaptiveMeasure h𝒞_low h𝒞_ne) := by
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  let g : Finset (Fin n) → ℝ := fun R ↦
    ∫ ω : AdaptiveOutcome n,
      invWeight 𝒞 (if hR : R.Nonempty then (R.max' hR).1 + 1 else 0) ω *
        inclusionProd 𝒞 R ω ∂μ
  have hg_nn : ∀ R : Finset (Fin n), 0 ≤ g R := fun R ↦
    integral_nonneg fun ω ↦
      mul_nonneg (invWeight_nonneg h𝒞_low h𝒞_ne _ ω) (inclusionProd_nonneg h𝒞_low h𝒞_ne R ω)
  have hterm : ∑ Q ∈ Finset.arithProgsFin n k,
        ∫ ω, invWeight 𝒞 n ω * inclusionProd 𝒞 Q ω ∂μ ≤
      (4 : ℝ)⁻¹ ^ (k - 4) *
        ∑ Q ∈ Finset.arithProgsFin n k, g (Finset.firstFourAP n Q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Q hQ ↦ ?_
    have hmem4 := Finset.firstFourAP_mem_arithProgsFin hk hQ
    have hne4 := Finset.nonempty_of_mem_arithProgsFin hmem4
    have hc := claim_k_to_four_term hk h𝒞_low h𝒞_ne hQ
    dsimp [g]
    rwa [dite_eq_left hne4]
  have himg : ∑ Q ∈ Finset.arithProgsFin n k, g (Finset.firstFourAP n Q) =
      ∑ R ∈ (Finset.arithProgsFin n k).image (Finset.firstFourAP n), g R :=
    (Finset.sum_image (Finset.firstFourAP_injOn hk)).symm
  have hsub : (Finset.arithProgsFin n k).image (Finset.firstFourAP n) ⊆
      Finset.arithProgsFin n 4 :=
    Finset.image_subset_iff.mpr fun _ hQ ↦ Finset.firstFourAP_mem_arithProgsFin hk hQ
  have hsum_le : ∑ R ∈ (Finset.arithProgsFin n k).image (Finset.firstFourAP n), g R ≤
      ∑ R ∈ Finset.arithProgsFin n 4, g R :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun R _ _ ↦ hg_nn R
  exact hterm.trans (mul_le_mul_of_nonneg_left (himg ▸ hsum_le) (by positivity))

end ClaimOne

/-! ### 3. Lemma 5.1 (`lem:four`) and reduced Theorem 2.1 (`thm:reduced`) -/

section FourAPBound

private lemma inclusionProd_four_eq {n : ℕ} [NeZero n] (𝒞 : Finset (Finset (Fin n)))
    {R : Finset (Fin n)} (hR : R ∈ Finset.arithProgsFin n 4) (ω : AdaptiveOutcome n) :
    inclusionProd 𝒞 R ω =
      coordDelProb n 𝒞 (Finset.firstPairAP n R).1.1 (sampleSet ω) *
        coordDelProb n 𝒞 (Finset.firstPairAP n R).2.1 (sampleSet ω) *
        (coordDelProb n 𝒞 (Finset.lastPairAP n R).1.1 (sampleSet ω) *
          coordDelProb n 𝒞 (Finset.lastPairAP n R).2.1 (sampleSet ω)) := by
  let a₁ := (Finset.firstPairAP n R).1
  let a₂ := (Finset.firstPairAP n R).2
  let a₃ := (Finset.lastPairAP n R).1
  let a₄ := (Finset.lastPairAP n R).2
  have h12 : a₁ < a₂ := Finset.firstPairAP_lt hR
  have h23 : a₂ < a₃ := Finset.firstPairAP_snd_lt_lastPairAP_fst hR
  have h34 : a₃ < a₄ := Finset.lastPairAP_lt hR
  have hEq : R = {a₁, a₂, a₃, a₄} := Finset.eq_of_mem_arithProgsFin_four hR
  have h1n : a₁ ∉ ({a₂, a₃, a₄} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact (ne_of_lt h12) h
    · exact (ne_of_lt (h12.trans h23)) h
    · exact (ne_of_lt ((h12.trans h23).trans h34)) h
  have h2n : a₂ ∉ ({a₃, a₄} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact (ne_of_lt h23) h
    · exact (ne_of_lt (h23.trans h34)) h
  have h3n : a₃ ∉ ({a₄} : Finset (Fin n)) := by
    simp only [Finset.mem_singleton]
    exact ne_of_lt h34
  conv_lhs =>
    rw [inclusionProd_def, hEq, Finset.prod_insert h1n, Finset.prod_insert h2n,
      Finset.prod_insert h3n, Finset.prod_singleton]
  dsimp [a₁, a₂, a₃, a₄]
  ring

private lemma pair_sum_bound {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ∫ ω : AdaptiveOutcome n,
          invWeight 𝒞 (p.2.1 + 1) ω *
            (coordDelProb n 𝒞 p.1.1 (sampleSet ω) ^ 2 *
              coordDelProb n 𝒞 p.2.1 (sampleSet ω) ^ 2)
          ∂(adaptiveMeasure h𝒞_low h𝒞_ne) ≤ 4 := by
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  let g : Fin n × Fin n → ℝ := fun p ↦
    ∫ ω : AdaptiveOutcome n,
      invWeight 𝒞 (p.2.1 + 1) ω *
        (coordDelProb n 𝒞 p.1.1 (sampleSet ω) ^ 2 *
          coordDelProb n 𝒞 p.2.1 (sampleSet ω) ^ 2) ∂μ
  have hsplit : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), g p) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), g (i, j) := by
    calc (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), g p)
        = ∑ s ∈ (Finset.univ : Finset (Fin n)).sigma
            (fun i ↦ Finset.univ.filter (fun j : Fin n ↦ i < j)), g (s.1, s.2) := by
          refine Finset.sum_nbij' (fun p ↦ ⟨p.1, p.2⟩) (fun s ↦ (s.1, s.2)) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2⟩⟩)
          · intro s hs
            have hsf := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hs)).2
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf.2⟩)
          · intro _ _; rfl
          · intro _ _; rfl
          · intro _ _; rfl
      _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), g (i, j) :=
          (Finset.sum_sigma' (Finset.univ : Finset (Fin n))
            (fun i ↦ Finset.univ.filter (fun j : Fin n ↦ i < j)) (fun i j ↦ g (i, j))).symm
  have hinner_eq : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), g (i, j)) =
        ∫ ω, coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2 *
          (∑ j ∈ Finset.Ico (i.1 + 1) n,
            invWeight 𝒞 (j + 1) ω * coordDelProb n 𝒞 j (sampleSet ω) ^ 2) ∂μ := fun i ↦ by
    have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), g (i, j)) =
        ∑ j ∈ Finset.Ico (i.1 + 1) n,
          ∫ ω, coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2 *
            (invWeight 𝒞 (j + 1) ω * coordDelProb n 𝒞 j (sampleSet ω) ^ 2) ∂μ := by
      refine Finset.sum_nbij' (fun j : Fin n ↦ j.1)
        (fun k ↦ if hk : k < n then ⟨k, hk⟩ else i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have hij : i < j := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hij, j.isLt⟩)
      · intro k hk
        have hk' := Finset.mem_Ico.mp (Finset.mem_coe.mp hk)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [dite_eq_left hk'.2, Fin.lt_def]
        exact hk'.1
      · intro j _; exact Fin.ext (by simp)
      · intro k hk
        have hk' := Finset.mem_Ico.mp (Finset.mem_coe.mp hk)
        simp [dite_eq_left hk'.2]
      · intro j _
        dsimp [g]; congr 1; funext ω; ring
    rw [hbij, ← MeasureTheory.integral_finsetSum (Finset.Ico (i.1 + 1) n)
      (fun j _ ↦ integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)]
    congr 1; funext ω; rw [← Finset.mul_sum]
  have hi_le : ∀ i : Fin n,
      (∫ ω, coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2 *
          (∑ j ∈ Finset.Ico (i.1 + 1) n,
            invWeight 𝒞 (j + 1) ω * coordDelProb n 𝒞 j (sampleSet ω) ^ 2) ∂μ) ≤
        2 * ∫ ω, invWeight 𝒞 (i.1 + 1) ω *
          coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2 ∂μ := fun i ↦ by
    have hf_sm : StronglyMeasurable[cubeFiltration n (i.1 + 1)]
        (fun ω ↦ coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2) := by
      have heq : (fun ω ↦ coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2) =
          fun ω ↦ coordDelProb n 𝒞 i.1 (prefixFilter (i.1 + 1) (sampleSet ω)) ^ 2 := by
        funext ω
        rw [coordDelProb_congr_prefix h𝒞_low h𝒞_ne i.1
          (prefixFilter_prefixFilter le_rfl (sampleSet ω))]
      rw [heq]
      exact stronglyMeasurable_prefixFilter (i.1 + 1) (fun p ↦ coordDelProb n 𝒞 i.1 p ^ 2)
    have hle := integral_mul_le_of_condExp_le h𝒞_low h𝒞_ne hf_sm (fun ω ↦ sq_nonneg _)
      (fun ω ↦ tail_energy_condExp_le h𝒞_low h𝒞_ne (Nat.succ_le_of_lt i.isLt) ω)
    have hconst : (∫ ω, coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2 *
          (2 * invWeight 𝒞 (i.1 + 1) ω) ∂μ) =
        2 * ∫ ω, invWeight 𝒞 (i.1 + 1) ω * coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2 ∂μ := by
      rw [← integral_const_mul]
      congr 1; funext ω; ring
    exact hle.trans_eq hconst
  calc (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), g p)
      = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), g (i, j) := hsplit
    _ = ∑ i : Fin n, ∫ ω, coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2 *
          (∑ j ∈ Finset.Ico (i.1 + 1) n,
            invWeight 𝒞 (j + 1) ω * coordDelProb n 𝒞 j (sampleSet ω) ^ 2) ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ hinner_eq i
    _ ≤ ∑ i : Fin n, 2 * ∫ ω, invWeight 𝒞 (i.1 + 1) ω *
          coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2 ∂μ := Finset.sum_le_sum fun i _ ↦ hi_le i
    _ = 2 * ∑ i : Fin n, ∫ ω, invWeight 𝒞 (i.1 + 1) ω *
          coordDelProb n 𝒞 i.1 (sampleSet ω) ^ 2 ∂μ := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (total_energy_le h𝒞_low h𝒞_ne) (by norm_num)
    _ = 4 := by norm_num

private lemma sum_four_ap_weighted_le_neZero {n : ℕ} [NeZero n] {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    ∑ R ∈ Finset.arithProgsFin n 4,
        ∫ ω : AdaptiveOutcome n,
          invWeight 𝒞 (if hR : R.Nonempty then (R.max' hR).1 + 1 else 0) ω *
            inclusionProd 𝒞 R ω
          ∂(adaptiveMeasure h𝒞_low h𝒞_ne) ≤ 4 := by
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  let pairFn : Fin n × Fin n → ℝ := fun p ↦
    ∫ ω : AdaptiveOutcome n,
      invWeight 𝒞 (p.2.1 + 1) ω *
        (coordDelProb n 𝒞 p.1.1 (sampleSet ω) ^ 2 *
          coordDelProb n 𝒞 p.2.1 (sampleSet ω) ^ 2) ∂μ
  have hpair_nn : ∀ p : Fin n × Fin n, 0 ≤ pairFn p := fun p ↦
    integral_nonneg fun ω ↦ mul_nonneg (invWeight_nonneg h𝒞_low h𝒞_ne _ ω)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hterm_le : ∀ R ∈ Finset.arithProgsFin n 4,
      (∫ ω, invWeight 𝒞 (if hR' : R.Nonempty then (R.max' hR').1 + 1 else 0) ω *
          inclusionProd 𝒞 R ω ∂μ) ≤
        (1 / 2 : ℝ) * (pairFn (Finset.firstPairAP n R) + pairFn (Finset.lastPairAP n R)) := by
    intro R hR
    have hRne := Finset.nonempty_of_mem_arithProgsFin hR
    have hmax := Finset.lastPairAP_snd_eq_max' hR
    rw [dite_eq_left hRne, ← hmax]
    have hpt : ∀ ω : AdaptiveOutcome n,
        invWeight 𝒞 ((Finset.lastPairAP n R).2.1 + 1) ω * inclusionProd 𝒞 R ω ≤
          (1 / 2 : ℝ) * (invWeight 𝒞 ((Finset.lastPairAP n R).2.1 + 1) ω *
            (coordDelProb n 𝒞 (Finset.firstPairAP n R).1.1 (sampleSet ω) ^ 2 *
              coordDelProb n 𝒞 (Finset.firstPairAP n R).2.1 (sampleSet ω) ^ 2) +
            invWeight 𝒞 ((Finset.lastPairAP n R).2.1 + 1) ω *
              (coordDelProb n 𝒞 (Finset.lastPairAP n R).1.1 (sampleSet ω) ^ 2 *
                coordDelProb n 𝒞 (Finset.lastPairAP n R).2.1 (sampleSet ω) ^ 2)) := fun ω ↦ by
      rw [inclusionProd_four_eq 𝒞 hR ω]
      let x := coordDelProb n 𝒞 (Finset.firstPairAP n R).1.1 (sampleSet ω) *
        coordDelProb n 𝒞 (Finset.firstPairAP n R).2.1 (sampleSet ω)
      let y := coordDelProb n 𝒞 (Finset.lastPairAP n R).1.1 (sampleSet ω) *
        coordDelProb n 𝒞 (Finset.lastPairAP n R).2.1 (sampleSet ω)
      have hsq : x * y ≤ (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) := by
        linarith [two_mul_le_add_sq x y]
      have hmul := mul_le_mul_of_nonneg_left hsq
        (invWeight_nonneg h𝒞_low h𝒞_ne ((Finset.lastPairAP n R).2.1 + 1) ω)
      have hrhs : invWeight 𝒞 ((Finset.lastPairAP n R).2.1 + 1) ω *
            ((1 / 2 : ℝ) * (x ^ 2 + y ^ 2)) =
          (1 / 2 : ℝ) * (invWeight 𝒞 ((Finset.lastPairAP n R).2.1 + 1) ω *
            (coordDelProb n 𝒞 (Finset.firstPairAP n R).1.1 (sampleSet ω) ^ 2 *
              coordDelProb n 𝒞 (Finset.firstPairAP n R).2.1 (sampleSet ω) ^ 2) +
            invWeight 𝒞 ((Finset.lastPairAP n R).2.1 + 1) ω *
              (coordDelProb n 𝒞 (Finset.lastPairAP n R).1.1 (sampleSet ω) ^ 2 *
                coordDelProb n 𝒞 (Finset.lastPairAP n R).2.1 (sampleSet ω) ^ 2)) := by
        dsimp [x, y]; ring
      exact hmul.trans_eq hrhs
    have hint₁ := integral_mono (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)
      (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _) hpt
    rw [integral_const_mul, integral_add (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)
      (integrable_adaptiveMeasure h𝒞_low h𝒞_ne _)] at hint₁
    have hfirst_le : (∫ ω, invWeight 𝒞 ((Finset.lastPairAP n R).2.1 + 1) ω *
          (coordDelProb n 𝒞 (Finset.firstPairAP n R).1.1 (sampleSet ω) ^ 2 *
            coordDelProb n 𝒞 (Finset.firstPairAP n R).2.1 (sampleSet ω) ^ 2) ∂μ) ≤
        pairFn (Finset.firstPairAP n R) := by
      have h12 : (Finset.firstPairAP n R).1.1 < (Finset.firstPairAP n R).2.1 + 1 :=
        Nat.lt_succ_of_lt (Finset.firstPairAP_lt hR)
      have h22 : (Finset.firstPairAP n R).2.1 < (Finset.firstPairAP n R).2.1 + 1 :=
        Nat.lt_succ_self _
      have hf_sm : StronglyMeasurable[cubeFiltration n ((Finset.firstPairAP n R).2.1 + 1)]
          (fun ω ↦ coordDelProb n 𝒞 (Finset.firstPairAP n R).1.1 (sampleSet ω) ^ 2 *
            coordDelProb n 𝒞 (Finset.firstPairAP n R).2.1 (sampleSet ω) ^ 2) := by
        have heq : (fun ω ↦ coordDelProb n 𝒞 (Finset.firstPairAP n R).1.1 (sampleSet ω) ^ 2 *
              coordDelProb n 𝒞 (Finset.firstPairAP n R).2.1 (sampleSet ω) ^ 2) =
            fun ω ↦ coordDelProb n 𝒞 (Finset.firstPairAP n R).1.1
                (prefixFilter ((Finset.firstPairAP n R).2.1 + 1) (sampleSet ω)) ^ 2 *
              coordDelProb n 𝒞 (Finset.firstPairAP n R).2.1
                (prefixFilter ((Finset.firstPairAP n R).2.1 + 1) (sampleSet ω)) ^ 2 := by
          funext ω
          rw [coordDelProb_congr_prefix h𝒞_low h𝒞_ne (Finset.firstPairAP n R).1.1
              (prefixFilter_prefixFilter h12 (sampleSet ω)),
            coordDelProb_congr_prefix h𝒞_low h𝒞_ne (Finset.firstPairAP n R).2.1
              (prefixFilter_prefixFilter h22 (sampleSet ω))]
        rw [heq]
        exact stronglyMeasurable_prefixFilter ((Finset.firstPairAP n R).2.1 + 1)
          (fun p ↦ coordDelProb n 𝒞 (Finset.firstPairAP n R).1.1 p ^ 2 *
            coordDelProb n 𝒞 (Finset.firstPairAP n R).2.1 p ^ 2)
      have h24 : (Finset.firstPairAP n R).2.1 + 1 ≤ (Finset.lastPairAP n R).2.1 + 1 := by
        have h23 := Finset.firstPairAP_snd_lt_lastPairAP_fst hR
        have h34 := Finset.lastPairAP_lt hR
        omega
      have hmul_comm : ∀ (a : Fin n × Fin n) (F : AdaptiveOutcome n → ℝ),
          (∫ ω, invWeight 𝒞 (a.2.1 + 1) ω * F ω ∂μ) =
          ∫ ω, F ω * invWeight 𝒞 (a.2.1 + 1) ω ∂μ := fun _ _ ↦ by
        congr 1; funext ω; ring
      rw [hmul_comm (Finset.lastPairAP n R)]
      dsimp [pairFn]
      rw [hmul_comm (Finset.firstPairAP n R)]
      exact integral_mul_le_of_condExp_le h𝒞_low h𝒞_ne hf_sm
        (fun ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun ω ↦ invWeight_condExp_le h𝒞_low h𝒞_ne h24 ω)
    exact hint₁.trans (mul_le_mul_of_nonneg_left (add_le_add_left hfirst_le _) (by norm_num))
  let pairSet := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hsum_pair₁ : ∑ R ∈ Finset.arithProgsFin n 4, pairFn (Finset.firstPairAP n R) ≤
      ∑ p ∈ pairSet, pairFn p := by
    have himg : ∑ R ∈ Finset.arithProgsFin n 4, pairFn (Finset.firstPairAP n R) =
        ∑ p ∈ (Finset.arithProgsFin n 4).image (Finset.firstPairAP n), pairFn p :=
      (Finset.sum_image (Finset.firstPairAP_injOn n)).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ hpair_nn p
    rw [Finset.image_subset_iff]
    intro R hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.firstPairAP_lt hR⟩
  have hsum_pair₂ : ∑ R ∈ Finset.arithProgsFin n 4, pairFn (Finset.lastPairAP n R) ≤
      ∑ p ∈ pairSet, pairFn p := by
    have himg : ∑ R ∈ Finset.arithProgsFin n 4, pairFn (Finset.lastPairAP n R) =
        ∑ p ∈ (Finset.arithProgsFin n 4).image (Finset.lastPairAP n), pairFn p :=
      (Finset.sum_image (Finset.lastPairAP_injOn n)).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ hpair_nn p
    rw [Finset.image_subset_iff]
    intro R hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.lastPairAP_lt hR⟩
  calc ∑ R ∈ Finset.arithProgsFin n 4,
        ∫ ω, invWeight 𝒞 (if hR' : R.Nonempty then (R.max' hR').1 + 1 else 0) ω *
          inclusionProd 𝒞 R ω ∂μ
      ≤ ∑ R ∈ Finset.arithProgsFin n 4,
          (1 / 2 : ℝ) * (pairFn (Finset.firstPairAP n R) + pairFn (Finset.lastPairAP n R)) :=
        Finset.sum_le_sum hterm_le
    _ = (1 / 2 : ℝ) * (∑ R ∈ Finset.arithProgsFin n 4, pairFn (Finset.firstPairAP n R) +
          ∑ R ∈ Finset.arithProgsFin n 4, pairFn (Finset.lastPairAP n R)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (1 / 2 : ℝ) * (∑ p ∈ pairSet, pairFn p + ∑ p ∈ pairSet, pairFn p) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum_pair₁ hsum_pair₂) (by norm_num)
    _ = ∑ p ∈ pairSet, pairFn p := by ring
    _ ≤ 4 := pair_sum_bound h𝒞_low h𝒞_ne

/-- Lemma 5.1:
`∑_{R ∈ 𝒫_4(n)} E[L_{max R + 1} P_R] ≤ 4`. -/
theorem sum_four_ap_weighted_le {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    ∑ R ∈ Finset.arithProgsFin n 4,
        ∫ ω : AdaptiveOutcome n,
          invWeight 𝒞 (if hR : R.Nonempty then (R.max' hR).1 + 1 else 0) ω *
            inclusionProd 𝒞 R ω
          ∂(adaptiveMeasure h𝒞_low h𝒞_ne) ≤ 4 := by
  by_cases hn : n = 0
  · subst hn
    have hempty : Finset.arithProgsFin 0 4 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro R hR
      rcases Finset.mem_arithProgsFin.mp hR with ⟨_, a, d, _, han, _⟩
      omega
    rw [hempty, Finset.sum_empty]
    norm_num
  · let _inst : NeZero n := ⟨hn⟩
    exact sum_four_ap_weighted_le_neZero h𝒞_low h𝒞_ne

/-- Reduced product-measure bound (Section 5 conclusion for Theorem ):
for `k ≥ 4`, any family `𝒜` and down-set `𝒞` on `Fin n` such that `A \ C` contains a `k`-AP
for all `A ∈ 𝒜` and `C ∈ 𝒞` satisfy `μ_n(𝒜) * μ_n(𝒞) ≤ 1024 * 4^{-k}`. -/
theorem product_measure_bound_reduced {n k : ℕ} (hk : 4 ≤ k)
    {𝒜 𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n))))
    (hdiff : ∀ A ∈ 𝒜, ∀ C ∈ 𝒞, ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A \ C) :
    Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n 𝒞 ≤ 1024 * (4 : ℝ)⁻¹ ^ k := by
  by_cases h𝒞_ne : 𝒞.Nonempty
  · have h1 := master_weighted_bound h𝒞_low h𝒞_ne hdiff
    have h2 := weighted_union_bound (k := k) h𝒞_low h𝒞_ne
    have h3 := weighted_k_to_four hk h𝒞_low h𝒞_ne
    have h4 := sum_four_ap_weighted_le h𝒞_low h𝒞_ne
    have h4eq : (4 : ℝ) = (4 : ℝ)⁻¹ ^ 4 * 1024 := by norm_num
    have hpow : (4 : ℝ)⁻¹ ^ (k - 4) * 4 = 1024 * (4 : ℝ)⁻¹ ^ k := by
      have hk4 : k = (k - 4) + 4 := (Nat.sub_add_cancel hk).symm
      calc (4 : ℝ)⁻¹ ^ (k - 4) * 4
          = (4 : ℝ)⁻¹ ^ (k - 4) * ((4 : ℝ)⁻¹ ^ 4 * 1024) := by conv_lhs => rhs; rw [h4eq]
        _ = 1024 * ((4 : ℝ)⁻¹ ^ (k - 4) * (4 : ℝ)⁻¹ ^ 4) := by ring
        _ = 1024 * (4 : ℝ)⁻¹ ^ ((k - 4) + 4) := by rw [← pow_add]
        _ = 1024 * (4 : ℝ)⁻¹ ^ k := by rw [← hk4]
    calc Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n 𝒞
        ≤ ∫ ω, invWeight 𝒞 n ω *
            condAPProb (adaptiveMeasure h𝒞_low h𝒞_ne) k sampleSet deletionSet ω
            ∂(adaptiveMeasure h𝒞_low h𝒞_ne) := h1
      _ ≤ ∑ Q ∈ Finset.arithProgsFin n k,
            ∫ ω, invWeight 𝒞 n ω * inclusionProd 𝒞 Q ω
              ∂(adaptiveMeasure h𝒞_low h𝒞_ne) := h2
      _ ≤ (4 : ℝ)⁻¹ ^ (k - 4) *
            ∑ R ∈ Finset.arithProgsFin n 4,
              ∫ ω, invWeight 𝒞 (if hR : R.Nonempty then (R.max' hR).1 + 1 else 0) ω *
                  inclusionProd 𝒞 R ω
                ∂(adaptiveMeasure h𝒞_low h𝒞_ne) := h3
      _ ≤ (4 : ℝ)⁻¹ ^ (k - 4) * 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 1024 * (4 : ℝ)⁻¹ ^ k := hpow
  · rw [Finset.not_nonempty_iff_eq_empty.mp h𝒞_ne, Finset.uniformCubeMeasure_empty, mul_zero]
    positivity

end FourAPBound

end APIntersecting
