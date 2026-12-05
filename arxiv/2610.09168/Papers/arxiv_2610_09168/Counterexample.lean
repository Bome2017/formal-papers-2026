module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiahua Chen,
"Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality",
arXiv:2610.09168 (v1), https://arxiv.org/abs/2610.09168v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Statistics.SurveySampling.BlockDesign
public import PaperLib.Statistics.SurveySampling.CentralLimit
public import Papers.arxiv_2610_09168.BlockDesignSampling
public import Papers.arxiv_2610_09168.ExponentialQuantile
public import Papers.arxiv_2610_09168.PermutationConcentration
public import Papers.arxiv_2610_09168.ProjectivePlaneBIBD

/-!
# Main Counterexample Theorem: Low-Order Inclusion Equivalence with Distinct Limit Laws

This module formalizes Subsection 4.4 (`\label{thm:counterexample}`, Theorem 4.1) and the
unconditional $r = 2$ (and $r = 1$) resolution of the higher-order inclusion insufficiency
problem from Section 1 and Section 6 of Jiahua Chen,
"Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality", `arXiv:2610.09168v1`.

Combining the projective-plane symmetric BIBD sampling plan `pg2SamplingMeasure (F k)` on
$PG(2, F_k)$ (`N_k = q_k ^ 2 + q_k + 1`, `n_k = q_k + 1`, `q_k = Fintype.card (F k) → ∞`) with the
permuted inverse-incidence population `pg2CounterexamplePop (F k)`:

1. **Weak convergence to centered exponential under BIBD sampling**:
   `tendsto_probabilityMeasure_sampleTotal_bibd_pg2CounterexamplePop` and
   `tendstoInDistribution_sampleTotal_bibd_pg2CounterexamplePop` prove that the sample total
   $T_{\mathrm{BIBD}}$ under `pg2SamplingMeasure (F k)` converges weakly to $E - 1$
   (`centeredStdExpMeasure`, $E \sim \mathrm{Exp}(1)$).
2. **Weak convergence to standard normal under SRSWOR**:
   `tendsto_probabilityMeasure_sampleTotal_srswor_pg2CounterexamplePop` and
   `tendstoInDistribution_sampleTotal_srswor_pg2CounterexamplePop` prove that the sample total
   $T_{\mathrm{SRS}}$ under simple random sampling without replacement of size $q_k + 1$ converges
   weakly to $N(0, 1)$ (`gaussianReal 0 1`).
3. **Complete counterexample theorem**:
   `theorem_counterexample_of_fieldSeq` (for any sequence of finite fields with $q_k \to \infty$)
   and `theorem_counterexample` (existential statement realized via $F_k = \mathrm{GF}(2^{k+1})$)
   establish simultaneously:
   - fixed-size $(q_k + 1)$-subset support with $n_k = q_k + 1 \to \infty$ and
     $N_k = q_k^2 + q_k + 1 \to \infty$;
   - exact agreement of first- and second-order inclusion probabilities
     $\pi_i = n_k / N_k$ and $\pi_{ij} = n_k (n_k - 1) / (N_k (N_k - 1))$ ($i \ne j$);
   - exact equality of sample-total expectations ($= 0$) and variances ($\to 1$) at every stage;
   - $T_{\mathrm{BIBD}} \xrightarrow{d} E - 1$ while $T_{\mathrm{SRS}} \xrightarrow{d} N(0, 1)$,
     with $\mathrm{Law}(E - 1) \ne N(0, 1)$.
4. **Unconditional order-2 and order-1 insufficiency**:
   `higherOrderInclusionInsufficiencyAt_two` and `higherOrderInclusionInsufficiencyAt_one` deduce
   `ProbabilityTheory.HigherOrderInclusionInsufficiencyAt 2` and
   `ProbabilityTheory.HigherOrderInclusionInsufficiencyAt 1` unconditionally under standard Lean
   axioms.

## Main declarations

- `Papers.arxiv_2610_09168.card_pg2_add_one_lt`
- `Papers.arxiv_2610_09168.tendsto_probabilityMeasure_sampleTotal_bibd_pg2CounterexamplePop`
- `Papers.arxiv_2610_09168.tendstoInDistribution_sampleTotal_bibd_pg2CounterexamplePop`
- `Papers.arxiv_2610_09168.tendsto_probabilityMeasure_sampleTotal_srswor_pg2CounterexamplePop`
- `Papers.arxiv_2610_09168.tendstoInDistribution_sampleTotal_srswor_pg2CounterexamplePop`
- `Papers.arxiv_2610_09168.theorem_counterexample_of_fieldSeq`
- `Papers.arxiv_2610_09168.theorem_counterexample`
- `Papers.arxiv_2610_09168.higherOrderInclusionInsufficiencyAt_two`
- `Papers.arxiv_2610_09168.higherOrderInclusionInsufficiencyAt_one`

## Source correspondence

- `main_2026Oct6.tex` (`arXiv:2610.09168v1`):
  - Section 4, Subsection 4.4 (*Different limiting distributions*, lines 1013–1137):
    `tendsto_probabilityMeasure_sampleTotal_bibd_pg2CounterexamplePop`,
    `tendstoInDistribution_sampleTotal_bibd_pg2CounterexamplePop`,
    `tendsto_probabilityMeasure_sampleTotal_srswor_pg2CounterexamplePop`,
    `tendstoInDistribution_sampleTotal_srswor_pg2CounterexamplePop`,
    `theorem_counterexample_of_fieldSeq`, `theorem_counterexample`.
  - Section 1 & Section 6 (`\label{sec:discussion}`, lines 225–231 and 1263–1272):
    `higherOrderInclusionInsufficiencyAt_two`, `higherOrderInclusionInsufficiencyAt_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Projectivization GaloisField Set
open scoped ENNReal NNReal ProbabilityTheory Topology Papers.arxiv_2610_09168

namespace Papers.arxiv_2610_09168

section LimitingDistributions

/-- Strict inequality `q + 1 < Fintype.card (Projectivization F (Fin 3 → F))` for any finite
field `F` of cardinality `q = Fintype.card F`. -/
theorem card_pg2_add_one_lt {F : Type*} [Field F] [Fintype F] :
    Fintype.card F + 1 < Fintype.card (Projectivization F (Fin 3 → F)) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [card_pg2]
  nlinarith

/-- **BIBD sample-total weak convergence (`ProbabilityMeasure ℝ`)**: along any family of finite
fields `F k` with `Fintype.card (F k) → ∞`, the pushforward of `pg2SamplingMeasure (F k)` under
`sampleTotal id (pg2CounterexamplePop (F k))` converges weakly to `centeredStdExpMeasure`. -/
theorem tendsto_probabilityMeasure_sampleTotal_bibd_pg2CounterexamplePop
    {ι : Type*} {l : Filter ι} {F : ι → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (hq : Tendsto (fun k ↦ Fintype.card (F k)) l atTop) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ProbabilityMeasure.map ⟨pg2SamplingMeasure (F k), inferInstance⟩
        (sampleTotal id (pg2CounterexamplePop (F k))))
      l (𝓝 centeredStdExpMeasure.toProbabilityMeasure) := by
  let N : ι → ℕ := fun k ↦ Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1
  have hN_pos : ∀ k, 1 ≤ N k := fun k ↦ by dsimp [N]; omega
  have hN : Tendsto N l atTop := tendsto_atTop_mono (fun k ↦ by dsimp [N]; nlinarith) hq
  refine (tendsto_probabilityMeasure_empiricalExpQuantileMeasure_comp hN_pos hN).congr fun k ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  change empiricalExpQuantileMeasure (N k) =
    (pg2SamplingMeasure (F k)).map (sampleTotal id (pg2CounterexamplePop (F k)))
  rw [pg2SamplingMeasure_def, map_sampleTotal_uniformBlockMeasure_pg2CounterexamplePop]

/-- **BIBD sample-total weak convergence (`TendstoInDistribution`)**: along any family of finite
fields `F k` with `Fintype.card (F k) → ∞`, the sample total of `pg2CounterexamplePop (F k)` under
`pg2SamplingMeasure (F k)` converges in distribution to `centeredStdExpMeasure` ($E - 1$). -/
theorem tendstoInDistribution_sampleTotal_bibd_pg2CounterexamplePop
    {ι : Type*} {l : Filter ι} {F : ι → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (hq : Tendsto (fun k ↦ Fintype.card (F k)) l atTop) :
    @TendstoInDistribution ι ℝ ℝ
      (fun k ↦ Finset (Projectivization (F k) (Fin 3 → F k))) _ _ _ _ _
      (fun k S ↦ sampleTotal id (pg2CounterexamplePop (F k)) S) l (id : ℝ → ℝ)
      (fun k ↦ pg2SamplingMeasure (F k)) (fun _ ↦ inferInstance)
      centeredStdExpMeasure inferInstance := by
  let N : ι → ℕ := fun k ↦ Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1
  have hN : Tendsto N l atTop := tendsto_atTop_mono (fun k ↦ by dsimp [N]; nlinarith) hq
  refine tendstoInDistribution_centeredStdExpMeasure_of_map_eq
    (fun k ↦ (measurable_sampleTotal_id (pg2CounterexamplePop (F k))).aemeasurable) hN ?_
  filter_upwards with k
  rw [pg2SamplingMeasure_def, map_sampleTotal_uniformBlockMeasure_pg2CounterexamplePop]

/-- **SRSWOR sample-total weak convergence (`ProbabilityMeasure ℝ`)**: along any family of finite
fields `F k` with `Fintype.card (F k) → ∞`, the pushforward of SRSWOR of size
`Fintype.card (F k) + 1` under `sampleTotal id (pg2CounterexamplePop (F k))` converges weakly to
`gaussianReal 0 1`. -/
theorem tendsto_probabilityMeasure_sampleTotal_srswor_pg2CounterexamplePop
    {ι : Type*} {l : Filter ι} {F : ι → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (hq : Tendsto (fun k ↦ Fintype.card (F k)) l atTop) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ProbabilityMeasure.map
        ⟨uniformSubsetMeasure (Projectivization (F k) (Fin 3 → F k)) (Fintype.card (F k) + 1),
          isProbabilityMeasure_uniformSubsetMeasure (card_pg2_add_one_lt (F := F k)).le⟩
        (sampleTotal id (pg2CounterexamplePop (F k))))
      l (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have hn1 : ∀ k, 1 ≤ Fintype.card (F k) + 1 := fun _ ↦ by omega
  have hnN : ∀ k, Fintype.card (F k) + 1 <
      Fintype.card (Projectivization (F k) (Fin 3 → F k)) := fun k ↦ card_pg2_add_one_lt
  have hvar : Tendsto
      (fun k ↦ Var[fun S : Finset (Projectivization (F k) (Fin 3 → F k)) ↦
        ∑ P ∈ S, pg2CounterexamplePop (F k) P;
        uniformSubsetMeasure (Projectivization (F k) (Fin 3 → F k)) (Fintype.card (F k) + 1)])
      l (𝓝 1) :=
    tendsto_variance_sampleTotal_srswor_pg2PermutedPop
      (fun k ↦ pg2EquivFin (F k)) (fun k ↦ pg2GoodPerm (F k)) hq
  have hclt := tendsto_probabilityMeasure_sum_uniformSubsetMeasure_of_sum_eq_zero
    hn1 hnN (fun _ ↦ sum_pg2CounterexamplePop)
    (fun k P ↦ abs_pg2CounterexamplePop_le P)
    (tendsto_pg2MaxThreshold_atTop.comp hq) hvar
  refine hclt.congr fun k ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  rfl

/-- **SRSWOR sample-total weak convergence (`TendstoInDistribution`)**: along any family of finite
fields `F k` with `Fintype.card (F k) → ∞`, the sample total of `pg2CounterexamplePop (F k)` under
SRSWOR of size `Fintype.card (F k) + 1` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_sampleTotal_srswor_pg2CounterexamplePop
    {ι : Type*} {l : Filter ι} {F : ι → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (hq : Tendsto (fun k ↦ Fintype.card (F k)) l atTop) :
    @TendstoInDistribution ι ℝ ℝ
      (fun k ↦ Finset (Projectivization (F k) (Fin 3 → F k))) _ _ _ _ _
      (fun k S ↦ sampleTotal id (pg2CounterexamplePop (F k)) S) l (id : ℝ → ℝ)
      (fun k ↦ uniformSubsetMeasure (Projectivization (F k) (Fin 3 → F k))
        (Fintype.card (F k) + 1))
      (fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (card_pg2_add_one_lt (F := F k)).le)
      (gaussianReal 0 1) inferInstance := by
  have hn1 : ∀ k, 1 ≤ Fintype.card (F k) + 1 := fun _ ↦ by omega
  have hnN : ∀ k, Fintype.card (F k) + 1 <
      Fintype.card (Projectivization (F k) (Fin 3 → F k)) := fun k ↦ card_pg2_add_one_lt
  have hvar : Tendsto
      (fun k ↦ Var[fun S : Finset (Projectivization (F k) (Fin 3 → F k)) ↦
        ∑ P ∈ S, pg2CounterexamplePop (F k) P;
        uniformSubsetMeasure (Projectivization (F k) (Fin 3 → F k)) (Fintype.card (F k) + 1)])
      l (𝓝 1) :=
    tendsto_variance_sampleTotal_srswor_pg2PermutedPop
      (fun k ↦ pg2EquivFin (F k)) (fun k ↦ pg2GoodPerm (F k)) hq
  exact tendstoInDistribution_sum_uniformSubsetMeasure_of_sum_eq_zero
    hn1 hnN (fun _ ↦ sum_pg2CounterexamplePop)
    (fun k P ↦ abs_pg2CounterexamplePop_le P)
    (tendsto_pg2MaxThreshold_atTop.comp hq) hvar

/-- **Main Counterexample Theorem (parameterized by any sequence of finite fields `F k` with
`q_k = Fintype.card (F k) → ∞`)**: on `U k := Projectivization (F k) (Fin 3 → F k)` of size
`N_k = q_k ^ 2 + q_k + 1` with sample size `n_k = q_k + 1` and constructed population
`y_k := pg2CounterexamplePop (F k)`, the projective-plane BIBD sampling plan
`pg2SamplingMeasure (F k)` and SRSWOR of size `n_k` are both fixed-size-`n_k` probability sampling
plans with:
1. identical first- and second-order inclusion probabilities
   `π_i = n_k / N_k` and `π_{ij} = n_k (n_k - 1) / (N_k (N_k - 1))` (`i ≠ j`);
2. identical expectations (`= 0`) and variances (`→ 1`) of the sample total at every stage `k`;
3. `T_BIBD →ᵈ E - 1` (`centeredStdExpMeasure`) while `T_SRS →ᵈ N(0, 1)` (`gaussianReal 0 1`),
   with `centeredStdExpMeasure ≠ gaussianReal 0 1`. -/
theorem theorem_counterexample_of_fieldSeq
    (F : ℕ → Type*) [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (hq : Tendsto (fun k ↦ Fintype.card (F k)) atTop atTop) :
    let U : ℕ → Type _ := fun k ↦ Projectivization (F k) (Fin 3 → F k)
    let q : ℕ → ℕ := fun k ↦ Fintype.card (F k)
    let N : ℕ → ℕ := fun k ↦ q k ^ 2 + q k + 1
    let n : ℕ → ℕ := fun k ↦ q k + 1
    let y : ∀ k, U k → ℝ := fun k ↦ pg2CounterexamplePop (F k)
    let μ_BIBD : ∀ k, Measure (Finset (U k)) := fun k ↦ pg2SamplingMeasure (F k)
    let μ_SRS : ∀ k, Measure (Finset (U k)) := fun k ↦ uniformSubsetMeasure (U k) (n k)
    (∀ k, Fintype.card (U k) = N k) ∧
      (∀ k, 1 ≤ n k ∧ n k < N k) ∧
      Tendsto n atTop atTop ∧
      Tendsto N atTop atTop ∧
      (∀ k, IsProbabilityMeasure (μ_BIBD k)) ∧
      (∀ k, IsProbabilityMeasure (μ_SRS k)) ∧
      (∀ k, μ_BIBD k (((Finset.univ : Finset (U k)).powersetCard (n k) :
          Finset (Finset (U k))) : Set (Finset (U k))) = 1) ∧
      (∀ k (i : U k),
        inclusionProb (μ_BIBD k) id i = (n k : ℝ) / (N k : ℝ) ∧
          inclusionProb (μ_BIBD k) id i = inclusionProb (μ_SRS k) id i) ∧
      (∀ k (i j : U k), i ≠ j →
        pairInclusionProb (μ_BIBD k) id i j =
            ((n k : ℝ) * ((n k : ℝ) - 1)) / ((N k : ℝ) * ((N k : ℝ) - 1)) ∧
          pairInclusionProb (μ_BIBD k) id i j = pairInclusionProb (μ_SRS k) id i j) ∧
      (∀ k, ∫ S, sampleTotal id (y k) S ∂(μ_BIBD k) =
          ∫ S, sampleTotal id (y k) S ∂(μ_SRS k) ∧
        ∫ S, sampleTotal id (y k) S ∂(μ_BIBD k) = 0) ∧
      (∀ k, Var[sampleTotal id (y k); μ_BIBD k] = Var[sampleTotal id (y k); μ_SRS k]) ∧
      Tendsto (fun k ↦ Var[sampleTotal id (y k); μ_SRS k]) atTop (𝓝 1) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun k ↦ ProbabilityMeasure.map ⟨μ_BIBD k, inferInstance⟩ (sampleTotal id (y k)))
        atTop (𝓝 centeredStdExpMeasure.toProbabilityMeasure) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun k ↦ ProbabilityMeasure.map
          ⟨μ_SRS k, isProbabilityMeasure_uniformSubsetMeasure (card_pg2_add_one_lt (F := F k)).le⟩
          (sampleTotal id (y k)))
        atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) ∧
      centeredStdExpMeasure ≠ gaussianReal 0 1 := by
  intro U q N n y μ_BIBD μ_SRS
  have hn1 : ∀ k, 1 ≤ n k := fun _ ↦ by dsimp [n]; omega
  have h_le : ∀ k, n k ≤ Fintype.card (U k) := fun k ↦ (card_pg2_add_one_lt (F := F k)).le
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right (q k) 1) hq
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp [N, n, q]; nlinarith) hn
  refine ⟨fun k ↦ card_pg2,
    fun k ↦ ⟨hn1 k, by simpa only [U, N, card_pg2] using (card_pg2_add_one_lt (F := F k))⟩,
    hn, hN,
    fun k ↦ inferInstance,
    fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (h_le k),
    fun k ↦ pg2SamplingMeasure_powersetCard_eq_one,
    fun k i ↦ ?_,
    fun k i j hij ↦ ?_,
    fun k ↦ ?_,
    fun k ↦ variance_sampleTotal_pg2SamplingMeasure_eq_uniformSubsetMeasure (y k),
    tendsto_variance_sampleTotal_srswor_pg2PermutedPop
      (fun k ↦ pg2EquivFin (F k)) (fun k ↦ pg2GoodPerm (F k)) hq,
    tendsto_probabilityMeasure_sampleTotal_bibd_pg2CounterexamplePop hq,
    tendsto_probabilityMeasure_sampleTotal_srswor_pg2CounterexamplePop hq,
    centeredStdExpMeasure_ne_gaussianReal⟩
  · refine ⟨?_, inclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure i⟩
    rw [inclusionProb_pg2SamplingMeasure]
    dsimp [n, N, q]; push_cast; ring
  · refine ⟨?_, pairInclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure i j⟩
    rw [pairInclusionProb_pg2SamplingMeasure_of_ne hij]
    dsimp [n, N, q]; push_cast; ring
  · have hmean_eq : ∫ S, sampleTotal id (y k) S ∂(μ_BIBD k) =
        ∫ S, sampleTotal id (y k) S ∂(μ_SRS k) :=
      integral_sampleTotal_pg2SamplingMeasure_eq_uniformSubsetMeasure (y k)
    have hmean_zero : ∫ S, sampleTotal id (y k) S ∂(μ_SRS k) = 0 := by
      rw [integral_sampleTotal_uniformSubsetMeasure (hn1 k) (h_le k)]
      dsimp only [y]
      rw [sum_pg2CounterexamplePop, mul_zero]
    exact ⟨hmean_eq, hmean_eq.trans hmean_zero⟩

/-- **Existential Counterexample Theorem**: there exist a sequence
of finite populations `U k` of sizes `N k = q k ^ 2 + q k + 1` (`q k → ∞`), sample sizes
`n k = q k + 1`, population values `y k : U k → ℝ`, and fixed-size-`n k` probability sampling plans
`μ_BIBD k` (from symmetric projective-plane BIBDs) and `μ_SRS k` (SRSWOR) having identical first-
and second-order inclusion probabilities, identical expectations and variances at every stage, and
distinct weak limits `E - 1` (`centeredStdExpMeasure`) versus `N(0, 1)` (`gaussianReal 0 1`). -/
theorem theorem_counterexample :
    ∃ (U : ℕ → Type) (_ : ∀ k, Fintype (U k)) (q N n : ℕ → ℕ)
      (y : ∀ k, U k → ℝ) (μ_BIBD μ_SRS : ∀ k, Measure (Finset (U k)))
      (_ : ∀ k, IsProbabilityMeasure (μ_BIBD k))
      (_ : ∀ k, IsProbabilityMeasure (μ_SRS k))
      (_ : ∀ k, n k ≤ Fintype.card (U k)),
      Tendsto q atTop atTop ∧
      Tendsto n atTop atTop ∧
      Tendsto N atTop atTop ∧
      (∀ k, Fintype.card (U k) = N k ∧ N k = q k ^ 2 + q k + 1 ∧ n k = q k + 1) ∧
      (∀ k, μ_BIBD k (((Finset.univ : Finset (U k)).powersetCard (n k) :
          Finset (Finset (U k))) : Set (Finset (U k))) = 1) ∧
      (∀ k (i : U k),
        inclusionProb (μ_BIBD k) id i = (n k : ℝ) / (N k : ℝ) ∧
          inclusionProb (μ_BIBD k) id i = inclusionProb (μ_SRS k) id i) ∧
      (∀ k (i j : U k), i ≠ j →
        pairInclusionProb (μ_BIBD k) id i j =
            ((n k : ℝ) * ((n k : ℝ) - 1)) / ((N k : ℝ) * ((N k : ℝ) - 1)) ∧
          pairInclusionProb (μ_BIBD k) id i j = pairInclusionProb (μ_SRS k) id i j) ∧
      (∀ k, ∫ S, sampleTotal id (y k) S ∂(μ_BIBD k) =
          ∫ S, sampleTotal id (y k) S ∂(μ_SRS k) ∧
        ∫ S, sampleTotal id (y k) S ∂(μ_BIBD k) = 0) ∧
      (∀ k, Var[sampleTotal id (y k); μ_BIBD k] = Var[sampleTotal id (y k); μ_SRS k]) ∧
      Tendsto (fun k ↦ Var[sampleTotal id (y k); μ_SRS k]) atTop (𝓝 1) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun k ↦ ProbabilityMeasure.map ⟨μ_BIBD k, inferInstance⟩ (sampleTotal id (y k)))
        atTop (𝓝 centeredStdExpMeasure.toProbabilityMeasure) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun k ↦ ProbabilityMeasure.map ⟨μ_SRS k, inferInstance⟩ (sampleTotal id (y k)))
        atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) ∧
      centeredStdExpMeasure ≠ gaussianReal 0 1 := by
  let F : ℕ → Type := fun k ↦ GaloisField 2 (k + 1)
  have hq : Tendsto (fun k ↦ Fintype.card (F k)) atTop atTop := by
    have hcard : (fun k ↦ Fintype.card (F k)) = fun k ↦ 2 ^ (k + 1) := by
      ext k
      dsimp [F]
      rw [Fintype.card_eq_nat_card, GaloisField.card 2 (k + 1) (by omega)]
    rw [hcard]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).comp
      (tendsto_add_atTop_nat 1)
  have hmain := theorem_counterexample_of_fieldSeq F hq
  dsimp only at hmain
  rcases hmain with
    ⟨hcardU, hnN_lt, hn, hN, hProbBIBD, hProbSRS, hsupp, hπ₁, hπ₂,
      hmean, hvar_eq, hvar_lim, hlim_BIBD, hlim_SRS, hne⟩
  refine ⟨fun k ↦ Projectivization (F k) (Fin 3 → F k), fun k ↦ inferInstance,
    fun k ↦ Fintype.card (F k),
    fun k ↦ Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1,
    fun k ↦ Fintype.card (F k) + 1,
    fun k ↦ pg2CounterexamplePop (F k),
    fun k ↦ pg2SamplingMeasure (F k),
    fun k ↦ uniformSubsetMeasure (Projectivization (F k) (Fin 3 → F k))
      (Fintype.card (F k) + 1),
    hProbBIBD, hProbSRS,
    fun k ↦ by rw [hcardU k]; exact (hnN_lt k).2.le,
    hq, hn, hN, fun k ↦ ⟨hcardU k, rfl, rfl⟩,
    hsupp, hπ₁, hπ₂, hmean, hvar_eq, hvar_lim, hlim_BIBD, hlim_SRS, hne⟩

/-- **Unconditional Resolution for Order $r = 2$**: agreement of all first- and second-order
inclusion probabilities with SRSWOR does not determine asymptotic normality
(`ProbabilityTheory.HigherOrderInclusionInsufficiencyAt 2`). -/
theorem higherOrderInclusionInsufficiencyAt_two :
    HigherOrderInclusionInsufficiencyAt 2 := by
  let F : ℕ → Type := fun k ↦ GaloisField 2 (k + 1)
  have hq : Tendsto (fun k ↦ Fintype.card (F k)) atTop atTop := by
    have hcard : (fun k ↦ Fintype.card (F k)) = fun k ↦ 2 ^ (k + 1) := by
      ext k; dsimp [F]; rw [Fintype.card_eq_nat_card, GaloisField.card 2 (k + 1) (by omega)]
    rw [hcard]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).comp
      (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun k ↦ Fintype.card (F k) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ 1) hq
  have hbibd : ∀ k, (pg2Blocks (F k)).IsTDesign 2
      (Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1) (Fintype.card (F k) + 1) 1 := fun k ↦
    (Finset.isBIBD_def _ _ _ _).mp (isBIBD_pg2Blocks (F := F k))
  have htN : ∀ k, 2 ≤ Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1 := fun k ↦ by
    have hq2 : 2 ≤ Fintype.card (F k) := Fintype.one_lt_card
    nlinarith
  have hBlk : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ProbabilityMeasure.map
        ⟨uniformBlockMeasure (pg2Blocks (F k)),
          isProbabilityMeasure_uniformBlockMeasure ((hbibd k).nonempty (htN k))⟩
        (sampleTotal id (pg2CounterexamplePop (F k))))
      atTop (𝓝 centeredStdExpMeasure.toProbabilityMeasure) := by
    refine (tendsto_probabilityMeasure_sampleTotal_bibd_pg2CounterexamplePop hq).congr fun k ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    change (uniformBlockMeasure (pg2Blocks (F k))).map
        (sampleTotal id (pg2CounterexamplePop (F k))) =
      (pg2SamplingMeasure (F k)).map (sampleTotal id (pg2CounterexamplePop (F k)))
    rw [pg2SamplingMeasure_def]
  exact higherOrderInclusionInsufficiencyAt_of_isTDesign_seq hbibd htN hn
    (tendsto_probabilityMeasure_sampleTotal_srswor_pg2CounterexamplePop hq)
    hBlk centeredStdExpMeasure_ne_gaussianReal

/-- **Unconditional Resolution for Order $r = 1$**: agreement of first-order inclusion
probabilities with SRSWOR does not determine asymptotic normality
(`ProbabilityTheory.HigherOrderInclusionInsufficiencyAt 1`). -/
theorem higherOrderInclusionInsufficiencyAt_one :
    HigherOrderInclusionInsufficiencyAt 1 :=
  higherOrderInclusionInsufficiencyAt_two.mono (by decide : 1 ≤ 2)

end LimitingDistributions

end Papers.arxiv_2610_09168
