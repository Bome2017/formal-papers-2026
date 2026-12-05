module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Shib Sankar Saha,
   "Characterizing uniform hypergraphs via Seidel matrix and Seidel energy", arXiv:2606.17817 (v1),
   https://arxiv.org/abs/2606.17817v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_17817/README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.RandomEnergy
public import PaperLib.Probability.Combinatorics.RandomHypergraph.CodegreeConcentration
public import Papers.arxiv_2606_17817.SeidelEnergyBounds

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic

/-!
# Random Uniform Hypergraphs and Seidel Non-Hypoenergeticity

This module formalizes Section 5 (*Random uniform hypergraphs and Seidel non-hypoenergeticity*,
`DM.tex` lines 976–1387) of *Characterizing uniform hypergraphs via Seidel matrix and Seidel
energy* by Alexander Guterman and Shib Sankar Saha (`arXiv:2606.17817v1`,
`DM.tex`) under standard Lean axioms.

## Main declarations

- **Three-vertex Erdős–Rényi benchmark and Seidel hypoenergeticity**:
  `natCard_simpleGraph_fin_three_and_uniform_prob`, `IsHypergraphSeidelHypoenergetic`,
  `IsHypergraphSeidelNonHypoenergetic`, `IsSeidelHypoenergetic`, `IsSeidelNonHypoenergetic`,
  `isSeidelHypoenergetic_iff_of_iso`, `isSeidelNonHypoenergetic_iff_of_iso`,
  `AlmostAllSeidelNonHypoenergetic`, `isSeidelHypoenergetic_empty_fin_one`,
  `isSeidelNonHypoenergetic_complete_fin_four`,
  `isHypoenergetic_and_isSeidelNonHypoenergetic_bot_fin_three`.
- **Codegree concentration and deterministic Frobenius–Seidel bounds**:
  `tendsto_binomialRandomMeasure_abs_codegree_sub_le_of_mem_Ioo`,
  `tendsto_binomialRandomMeasure_half_forall_abs_codegree_sub_le`,
  `frobenius_norm_seidelMatrix_ge_of_abs_codegree_sub_le`,
  `frobenius_norm_seidelMatrix_le_of_abs_codegree_sub_le`,
  `abs_frobenius_norm_seidelMatrix_sub_le_of_abs_codegree_sub_le`,
  `seidelEnergy_ge_of_abs_codegree_sub_le`.
- **Asymptotic Frobenius concentration and Seidel non-hypoenergeticity (`k ≥ 3`)**:
  `tendsto_binomialRandomMeasure_frobenius_norm_seidelMatrix_div_sub_lt`,
  `tendsto_binomialRandomMeasure_frobenius_norm_seidelMatrix_div_sub_lt_of_mem_Ioo`,
  `tendsto_binomialRandomMeasure_seidelEnergy_ge_pow`,
  `tendsto_binomialRandomMeasure_seidelEnergy_ge_pow_of_mem_Ioo`,
  `tendsto_binomialRandomMeasure_seidelEnergy_gt_card`,
  `tendsto_binomialRandomMeasure_seidelEnergy_gt_card_of_mem_Ioo`,
  `tendsto_binomialRandomMeasure_isSeidelNonHypoenergetic`,
  `tendsto_binomialRandomMeasure_isSeidelNonHypoenergetic_of_mem_Ioo`,
  `tendsto_binomialRandomMeasure_half_isSeidelNonHypoenergetic`,
  `almostAllSeidelNonHypoenergetic`,
  `tendsto_ncard_isSeidelNonHypoenergetic_div_natCard`,
  `tendsto_ncard_isSeidelNonHypoenergetic_div_card`.

## Source correspondence

- Definitions 5.1, 5.2, & 5.4 (`DM.tex` lines 985–1005, 1021–1032):
  `ProbabilityTheory.bernoulliMeasure`, `SimpleGraph.binomialRandom`,
  `SimpleGraph.binomialRandom_singleton`, `SimpleGraph.hasLaw_adjMatrix_binomialRandom`,
  `SimpleGraph.binomialRandom_real_adj`, `SimpleGraph.binomialRandom_real_not_adj`,
  `SimpleGraph.iIndepFun_decide_adj_binomialRandom`.
- Example 5.3 (lines 1009–1017): `SimpleGraph.binomialRandom_half_real_singleton_fin_three`,
  `natCard_simpleGraph_fin_three_and_uniform_prob`.
- Lemma 5.5 (Nikiforov 2007, lines 1037–1043) & Remark 5.6 (lines 1045–1055):
  `SimpleGraph.tendsto_binomialRandom_half_energy_div_rpow_lt_one`,
  `SimpleGraph.tendsto_binomialRandom_half_energy_div_rpow_sub_ge_zero`,
  `SimpleGraph.tendsto_binomialRandom_energy_div_rpow_lt_one`,
  `SimpleGraph.tendsto_binomialRandom_energy_div_rpow_sub_ge_zero`.
- Definition 5.7 (`\label{dr}`, lines 1058–1060) & Theorem 5.8 (`\label{Gutrman}`, Gutman 2011,
  lines 1063–1065): `SimpleGraph.IsHypoenergetic`, `SimpleGraph.IsNonHypoenergetic`,
  `SimpleGraph.tendsto_binomialRandom_isNonHypoenergetic`,
  `SimpleGraph.tendsto_binomialRandom_half_isNonHypoenergetic`,
  `SimpleGraph.tendsto_ncard_isNonHypoenergetic_div_card`.
- Definition 5.9 (lines 1070–1072) & Question 5.10 (`\label{trtrtr}`, lines 1077–1080):
  `IsHypergraphSeidelHypoenergetic`, `IsHypergraphSeidelNonHypoenergetic`,
  `IsSeidelHypoenergetic`, `IsSeidelNonHypoenergetic`, `isSeidelHypoenergetic_iff_of_iso`,
  `isSeidelNonHypoenergetic_iff_of_iso`, `AlmostAllSeidelNonHypoenergetic`,
  `isSeidelHypoenergetic_empty_fin_one`, `isSeidelNonHypoenergetic_complete_fin_four`,
  `isHypoenergetic_and_isSeidelNonHypoenergetic_bot_fin_three`.
- Definition 5.11 (`\label{eq:hyperprob}`, lines 1085–1092) & Example 5.12 (lines 1098–1115):
  `TauCeti.UniformHypergraph.binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_real_singleton`,
  `TauCeti.UniformHypergraph.map_toUniformHypergraphEquiv_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.card_uniformHypergraph_three_fin_four`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_three_fin_four_half_singleton`.
- Definitions 5.13–5.14, Remark 5.15 (`\label{reeee}`, lines 1118–1156), & Definition 5.16
  (lines 1159–1175): `ProbabilityTheory.binomial`,
  `TauCeti.Probability.variance_id_map_cast_binomial`,
  `TauCeti.UniformHypergraph.hasLaw_codegree_pair_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.hasLaw_cast_codegree_pair_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.integral_codegree_pair_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.variance_codegree_pair_binomialRandomMeasure`,
  `Asymptotics.IsBigO`, `Asymptotics.IsLittleO`.
- Lemmas 5.17 (`\label{newla}`, lines 1180–1196), 5.18 (`\label{ll}`, lines 1201–1247), & 5.19
  (`\label{C1}`, lines 1253–1258): `Real.choose_sub_two_eq_pow_div_factorial_mul_prod`,
  `Real.isBigO_choose_sub_two_div_sub_one`, `Real.tendsto_choose_sub_two_div_pow_div_factorial`,
  `Real.isEquivalent_choose_sub_two`,
  `ProbabilityTheory.measureReal_abs_sub_gt_le_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.measureReal_abs_sub_gt_le_of_hasLaw_binomial`,
  `ProbabilityTheory.exists_binomial_abs_sub_gt_gt_two_mul_exp_of_one_lt`.
- Lemma 5.20 (`\label{AA1}`, lines 1266–1329):
  `TauCeti.UniformHypergraph.tendsto_binomialRandomMeasure_forall_abs_codegree_sub_le`,
  `tendsto_binomialRandomMeasure_abs_codegree_sub_le_of_mem_Ioo`,
  `tendsto_binomialRandomMeasure_half_forall_abs_codegree_sub_le`.
- Theorem 5.21 (`\label{new}`, lines 1333–1386, including `\label{is}`):
  `frobenius_norm_seidelMatrix_ge_of_abs_codegree_sub_le`,
  `frobenius_norm_seidelMatrix_le_of_abs_codegree_sub_le`,
  `abs_frobenius_norm_seidelMatrix_sub_le_of_abs_codegree_sub_le`,
  `seidelEnergy_ge_of_abs_codegree_sub_le`,
  `tendsto_binomialRandomMeasure_frobenius_norm_seidelMatrix_div_sub_lt`,
  `tendsto_binomialRandomMeasure_frobenius_norm_seidelMatrix_div_sub_lt_of_mem_Ioo`,
  `tendsto_binomialRandomMeasure_seidelEnergy_ge_pow`,
  `tendsto_binomialRandomMeasure_seidelEnergy_ge_pow_of_mem_Ioo`,
  `tendsto_binomialRandomMeasure_seidelEnergy_gt_card`,
  `tendsto_binomialRandomMeasure_seidelEnergy_gt_card_of_mem_Ioo`,
  `tendsto_binomialRandomMeasure_isSeidelNonHypoenergetic`,
  `tendsto_binomialRandomMeasure_isSeidelNonHypoenergetic_of_mem_Ioo`,
  `tendsto_binomialRandomMeasure_half_isSeidelNonHypoenergetic`,
  `almostAllSeidelNonHypoenergetic`,
  `tendsto_ncard_isSeidelNonHypoenergetic_div_natCard`,
  `tendsto_ncard_isSeidelNonHypoenergetic_div_card`.

## Formalization Notes

- **Lemma 5.19 (`\label{C1}`, `arXiv:2606.17817v1`, `DM.tex` lines 1253–1258)**: The two-sided
  multiplicative Chernoff inequality
  $\mathbb{P}(|X - \mu| > \epsilon \mu) \le 2 \exp(-\epsilon^2 \mu / 3)$ for a binomial random
  variable $X \sim \mathrm{Binomial}(M, p)$ with mean $\mu = M p$ is stated for arbitrary
  $\epsilon > 0$, whereas the quadratic exponent $-\epsilon^2 \mu / 3$ requires
  $\epsilon \in (0, 1]$ (`ProbabilityTheory.measureReal_abs_sub_gt_le_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.measureReal_abs_sub_gt_le_of_hasLaw_binomial`). For $\epsilon > 1$ the upper
  tail decays as $\exp(-\Omega(\mu \epsilon \log \epsilon))$ rather than
  $\exp(-\epsilon^2 \mu / 3)$; concretely, at $M = 1$, $p = 1/100$, and $\epsilon = 50 > 1$,
  $\mathbb{P}(|X - \mu| > \epsilon \mu) = 1/100 > 2 \exp(-25/3)$
  (`ProbabilityTheory.exists_binomial_abs_sub_gt_gt_two_mul_exp_of_one_lt`). Lemma 5.20 and
  Theorem 5.21 are unaffected, because Lemma 5.20 applies the
  bound at $\epsilon_n = \sqrt{9 \log n / (p \binom{n-2}{k-2})} \to 0$, which satisfies
  $\epsilon_n \le 1$ for all sufficiently large $n$ (and uniformly for fixed $\delta > 0$ via
  $\min(\delta, 1) \in (0, 1]$).
-/

public section

namespace Papers.arxiv_2606_17817

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology unitInterval Hypergraph
open scoped TauCeti.UniformHypergraph

/-! ### 1. Seidel Hypoenergeticity, Question 5.10, and Witnesses -/

/-- On `3` labelled vertices (`Fin 3`), there are `2 ^ 3 = 8` simple graphs and each graph has
probability `1 / 8` under `SimpleGraph.binomialRandom (Fin 3) (1 / 2)`. -/
theorem natCard_simpleGraph_fin_three_and_uniform_prob :
    Nat.card (SimpleGraph (Fin 3)) = 8 ∧
      ∀ G : SimpleGraph (Fin 3),
        (SimpleGraph.binomialRandom (Fin 3) ⟨1 / 2, by norm_num, by norm_num⟩).real {G} = 1 / 8 :=
  ⟨by rw [SimpleGraph.natCard_simpleGraph, Fintype.card_fin]; norm_num,
    SimpleGraph.binomialRandom_half_real_singleton_fin_three⟩

section SeidelHypoenergetic

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite set-based hypergraph `H` on `V` is *Seidel hypoenergetic* if its Seidel energy is
strictly smaller than its order: $\mathcal{E}(\mathcal{S}(\mathcal{H})) < |V|$. -/
def IsHypergraphSeidelHypoenergetic (H : Hypergraph V) : Prop :=
  hypergraphSeidelEnergy H < (Fintype.card V : ℝ)

/-- A finite set-based hypergraph `H` on `V` is *Seidel non-hypoenergetic* if its Seidel energy is
at least its order: $|V| \le \mathcal{E}(\mathcal{S}(\mathcal{H}))$. -/
def IsHypergraphSeidelNonHypoenergetic (H : Hypergraph V) : Prop :=
  (Fintype.card V : ℝ) ≤ hypergraphSeidelEnergy H

theorem isHypergraphSeidelHypoenergetic_def (H : Hypergraph V) :
    IsHypergraphSeidelHypoenergetic H ↔ hypergraphSeidelEnergy H < (Fintype.card V : ℝ) := by rfl

theorem isHypergraphSeidelNonHypoenergetic_def (H : Hypergraph V) :
    IsHypergraphSeidelNonHypoenergetic H ↔ (Fintype.card V : ℝ) ≤ hypergraphSeidelEnergy H := by
  rfl

@[simp, grind =]
theorem isHypergraphSeidelHypoenergetic_iff {H : Hypergraph V} :
    IsHypergraphSeidelHypoenergetic H ↔ hypergraphSeidelEnergy H < (Fintype.card V : ℝ) := by rfl

@[simp, grind =]
theorem isHypergraphSeidelNonHypoenergetic_iff {H : Hypergraph V} :
    IsHypergraphSeidelNonHypoenergetic H ↔ (Fintype.card V : ℝ) ≤ hypergraphSeidelEnergy H := by
  rfl

/-- A finite hypergraph is not Seidel hypoenergetic if and only if it is Seidel
non-hypoenergetic. -/
theorem not_isHypergraphSeidelHypoenergetic_iff_isHypergraphSeidelNonHypoenergetic
    {H : Hypergraph V} :
    ¬ IsHypergraphSeidelHypoenergetic H ↔ IsHypergraphSeidelNonHypoenergetic H := by
  rw [isHypergraphSeidelHypoenergetic_iff, isHypergraphSeidelNonHypoenergetic_iff, not_lt]

/-- A finite hypergraph is not Seidel non-hypoenergetic if and only if it is Seidel
hypoenergetic. -/
theorem not_isHypergraphSeidelNonHypoenergetic_iff_isHypergraphSeidelHypoenergetic
    {H : Hypergraph V} :
    ¬ IsHypergraphSeidelNonHypoenergetic H ↔ IsHypergraphSeidelHypoenergetic H := by
  rw [isHypergraphSeidelHypoenergetic_iff, isHypergraphSeidelNonHypoenergetic_iff, not_le]

/-- A finite `k`-uniform hypergraph `H` on `V` is *Seidel hypoenergetic* if its underlying
set-based hypergraph `H.toHypergraph` is Seidel hypoenergetic
($\mathcal{E}(\mathcal{S}(\mathcal{H})) < |V|$). -/
def IsSeidelHypoenergetic (H : UniformHypergraph k V) : Prop :=
  IsHypergraphSeidelHypoenergetic H.toHypergraph

/-- A finite `k`-uniform hypergraph `H` on `V` is *Seidel non-hypoenergetic* if its underlying
set-based hypergraph `H.toHypergraph` is Seidel non-hypoenergetic
($|V| \le \mathcal{E}(\mathcal{S}(\mathcal{H}))$). -/
def IsSeidelNonHypoenergetic (H : UniformHypergraph k V) : Prop :=
  IsHypergraphSeidelNonHypoenergetic H.toHypergraph

theorem isSeidelHypoenergetic_def (H : UniformHypergraph k V) :
    IsSeidelHypoenergetic H ↔ IsHypergraphSeidelHypoenergetic H.toHypergraph := by rfl

theorem isSeidelNonHypoenergetic_def (H : UniformHypergraph k V) :
    IsSeidelNonHypoenergetic H ↔ IsHypergraphSeidelNonHypoenergetic H.toHypergraph := by rfl

@[simp, grind =]
theorem isSeidelHypoenergetic_iff {H : UniformHypergraph k V} :
    IsSeidelHypoenergetic H ↔ seidelEnergy H < (Fintype.card V : ℝ) := by
  rw [isSeidelHypoenergetic_def, isHypergraphSeidelHypoenergetic_iff,
    hypergraphSeidelEnergy_toHypergraph]

@[simp, grind =]
theorem isSeidelNonHypoenergetic_iff {H : UniformHypergraph k V} :
    IsSeidelNonHypoenergetic H ↔ (Fintype.card V : ℝ) ≤ seidelEnergy H := by
  rw [isSeidelNonHypoenergetic_def, isHypergraphSeidelNonHypoenergetic_iff,
    hypergraphSeidelEnergy_toHypergraph]

/-- A finite `k`-uniform hypergraph is not Seidel hypoenergetic if and only if it is Seidel
non-hypoenergetic. -/
theorem not_isSeidelHypoenergetic_iff_isSeidelNonHypoenergetic {H : UniformHypergraph k V} :
    ¬ IsSeidelHypoenergetic H ↔ IsSeidelNonHypoenergetic H := by
  rw [isSeidelHypoenergetic_iff, isSeidelNonHypoenergetic_iff, not_lt]

/-- A finite `k`-uniform hypergraph is not Seidel non-hypoenergetic if and only if it is Seidel
hypoenergetic. -/
theorem not_isSeidelNonHypoenergetic_iff_isSeidelHypoenergetic {H : UniformHypergraph k V} :
    ¬ IsSeidelNonHypoenergetic H ↔ IsSeidelHypoenergetic H := by
  rw [isSeidelHypoenergetic_iff, isSeidelNonHypoenergetic_iff, not_le]

/-- Isomorphism invariance of `IsSeidelHypoenergetic`. -/
theorem isSeidelHypoenergetic_iff_of_iso {U : Type*} [Fintype U] [DecidableEq U]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) :
    IsSeidelHypoenergetic F ↔ IsSeidelHypoenergetic H := by
  rw [isSeidelHypoenergetic_iff, isSeidelHypoenergetic_iff, seidelEnergy_eq_of_iso φ,
    Fintype.card_congr φ.toEquiv]

/-- Isomorphism invariance of `IsSeidelNonHypoenergetic`. -/
theorem isSeidelNonHypoenergetic_iff_of_iso {U : Type*} [Fintype U] [DecidableEq U]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) :
    IsSeidelNonHypoenergetic F ↔ IsSeidelNonHypoenergetic H := by
  rw [isSeidelNonHypoenergetic_iff, isSeidelNonHypoenergetic_iff, seidelEnergy_eq_of_iso φ,
    Fintype.card_congr φ.toEquiv]

end SeidelHypoenergetic

/-- Asymptotic counting-density predicate stating that almost all labelled `k`-uniform hypergraphs
on `Fin n` are Seidel non-hypoenergetic as `n → ∞`. -/
def AlmostAllSeidelNonHypoenergetic (k : ℕ) : Prop :=
  Tendsto (fun n : ℕ ↦ ({H : UniformHypergraph k (Fin n) | IsSeidelNonHypoenergetic H}.ncard : ℝ) /
    (Nat.card (UniformHypergraph k (Fin n)) : ℝ)) atTop (𝓝 1)

theorem almostAllSeidelNonHypoenergetic_def (k : ℕ) :
    AlmostAllSeidelNonHypoenergetic k ↔
      Tendsto (fun n : ℕ ↦
        ({H : UniformHypergraph k (Fin n) | IsSeidelNonHypoenergetic H}.ncard : ℝ) /
          (Nat.card (UniformHypergraph k (Fin n)) : ℝ)) atTop (𝓝 1) := by rfl

@[simp, grind =]
theorem almostAllSeidelNonHypoenergetic_iff {k : ℕ} :
    AlmostAllSeidelNonHypoenergetic k ↔
      Tendsto (fun n : ℕ ↦
        ({H : UniformHypergraph k (Fin n) | IsSeidelNonHypoenergetic H}.ncard : ℝ) /
          (Nat.card (UniformHypergraph k (Fin n)) : ℝ)) atTop (𝓝 1) := by rfl

/-- Positive witness for `IsSeidelHypoenergetic`: for every `k : ℕ`, the empty `k`-uniform
hypergraph on `Fin 1` has Seidel energy `0 < 1`, hence is Seidel hypoenergetic. -/
theorem isSeidelHypoenergetic_empty_fin_one (k : ℕ) :
    IsSeidelHypoenergetic (UniformHypergraph.empty k (Fin 1)) := by
  rw [isSeidelHypoenergetic_iff, Fintype.card_fin, Nat.cast_one]
  have hmat : seidelMatrix (UniformHypergraph.empty k (Fin 1)) ℝ = 0 := by
    ext i j; rw [Subsingleton.elim i j, seidelMatrix_apply_self, Matrix.zero_apply]
  have hle := seidelEnergy_le_sqrt_card_mul_frobenius_norm (UniformHypergraph.empty k (Fin 1))
  rw [hmat, norm_zero, mul_zero] at hle
  linarith [seidelEnergy_nonneg (UniformHypergraph.empty k (Fin 1))]

/-- Positive witness for `IsSeidelNonHypoenergetic` (and negative witness for
`IsSeidelHypoenergetic`): the complete `3`-uniform hypergraph on `Fin 4` has Frobenius norm
$\sqrt{108} \ge 4$, hence is Seidel non-hypoenergetic. -/
theorem isSeidelNonHypoenergetic_complete_fin_four :
    IsSeidelNonHypoenergetic (UniformHypergraph.complete 3 (Fin 4)) := by
  rw [isSeidelNonHypoenergetic_iff]
  have hfrob := frobenius_norm_seidelMatrix_complete (V := Fin 4) (k := 3) (by decide) (by decide)
  have hle := frobenius_norm_seidelMatrix_le_seidelEnergy (UniformHypergraph.complete 3 (Fin 4))
  rw [hfrob, ← Real.sqrt_eq_rpow] at hle
  have h16 : (Fintype.card (Fin 4) : ℝ) = Real.sqrt 16 := by
    rw [Fintype.card_fin, Nat.cast_ofNat, show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact (h16.trans_le (Real.sqrt_le_sqrt (by norm_num [Fintype.card_fin]))).trans hle

/-- Separation between classical graph hypoenergeticity and `2`-uniform Seidel hypoenergeticity on
`Fin 3`: the edgeless graph `⊥ : SimpleGraph (Fin 3)` is classically hypoenergetic
(`energy = 0 < 3`), whereas its `2`-uniform hypergraph `SimpleGraph.toUniformHypergraphEquiv ⊥`
has Seidel energy `4 ≥ 3` and is therefore Seidel non-hypoenergetic. -/
theorem isHypoenergetic_and_isSeidelNonHypoenergetic_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).IsHypoenergetic ∧
      IsSeidelNonHypoenergetic
        (SimpleGraph.toUniformHypergraphEquiv (⊥ : SimpleGraph (Fin 3))) := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isHypoenergetic_iff, SimpleGraph.energy_bot, Fintype.card_fin]; norm_num
  · rw [SimpleGraph.toUniformHypergraphEquiv_eq_toUniformHypergraph, isSeidelNonHypoenergetic_iff,
      seidelEnergy_toUniformHypergraph, graphSeidelEnergy_def, seidelEnergy_eq_nuclearNorm,
      seidelMatrix_toUniformHypergraph]
    have hneg : (⊥ : SimpleGraph (Fin 3)).seidelMatrix ℝ =
        -((⊤ : SimpleGraph (Fin 3)).seidelMatrix ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have htop := graphSeidelEnergy_top (V := Fin 3)
    rw [graphSeidelEnergy_def, seidelEnergy_eq_nuclearNorm, seidelMatrix_toUniformHypergraph,
      Fintype.card_fin] at htop
    rw [hneg, Matrix.nuclearNorm_neg, htop, Fintype.card_fin]; norm_num

/-! ### 2. Uniform Pairwise Codegree Concentration Specializations -/

/-- **Uniform pairwise codegree concentration for `p ∈ (0, 1)`**: for fixed `k ≥ 3`,
`p ∈ (0, 1)`, and `δ > 0`, with probability tending to `1` as `n → ∞` under
`UniformHypergraph.binomialRandomMeasure k (Fin n) p`, every pair of distinct vertices `i ≠ j` in
`Fin n` satisfies `|(H.codegree {i, j} : ℝ) - p * (n - 2).choose (k - 2)| ≤
δ * (p * (n - 2).choose (k - 2))`. -/
theorem tendsto_binomialRandomMeasure_abs_codegree_sub_le_of_mem_Ioo {k : ℕ} (hk : 3 ≤ k)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (UniformHypergraph.binomialRandomMeasure k (Fin n) p).real
      {H : UniformHypergraph k (Fin n) | ∀ i j : Fin n, i ≠ j →
        |(H.codegree {i, j} : ℝ) - (p : ℝ) * ((n - 2).choose (k - 2) : ℝ)| ≤
          δ * ((p : ℝ) * ((n - 2).choose (k - 2) : ℝ))}) atTop (𝓝 1) :=
  UniformHypergraph.tendsto_binomialRandomMeasure_forall_abs_codegree_sub_le hk hp.1 hδ

/-- **Uniform pairwise codegree concentration at `p = 1 / 2`**: for fixed `k ≥ 3` and `δ > 0`,
with probability tending to `1` as `n → ∞` under the uniform random hypergraph measure
`UniformHypergraph.binomialRandomMeasure k (Fin n) (1 / 2)`, every pair of distinct vertices `i ≠ j`
in `Fin n` satisfies `|(H.codegree {i, j} : ℝ) - (1 / 2) * (n - 2).choose (k - 2)| ≤
δ * ((1 / 2) * (n - 2).choose (k - 2))`. -/
theorem tendsto_binomialRandomMeasure_half_forall_abs_codegree_sub_le {k : ℕ} (hk : 3 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      (UniformHypergraph.binomialRandomMeasure k (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩).real
        {H : UniformHypergraph k (Fin n) | ∀ i j : Fin n, i ≠ j →
          |(H.codegree {i, j} : ℝ) - (1 / 2 : ℝ) * ((n - 2).choose (k - 2) : ℝ)| ≤
            δ * ((1 / 2 : ℝ) * ((n - 2).choose (k - 2) : ℝ))}) atTop (𝓝 1) :=
  UniformHypergraph.tendsto_binomialRandomMeasure_forall_abs_codegree_sub_le
    (p := ⟨1 / 2, by norm_num, by norm_num⟩) hk (by norm_num) hδ

/-! ### 3. Deterministic Frobenius Norm and Seidel Energy Concentration Bounds -/

section DeterministicFrobeniusBounds

private lemma card_mul_card_sub_one_nonneg {V : Type*} [Fintype V] :
    0 ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hpos))

private lemma sum_ones_offDiag_univ {V : Type*} [Fintype V] :
    ∑ _p ∈ (Finset.univ : Finset V).offDiag, (1 : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  classical
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.offDiag_card, Finset.card_univ]
  rcases eq_or_ne (Fintype.card V) 0 with h0 | _
  · simp [h0]
  · rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring

private lemma abs_seidel_entry_bounds_of_abs_sub_le {c μ δ : ℝ} (hc : |c - μ| ≤ δ * μ) :
    |2 * μ - 1| - 2 * δ * μ ≤ |1 - 2 * c| ∧ |1 - 2 * c| ≤ |2 * μ - 1| + 2 * δ * μ := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  have hlo : |2 * μ - 1| ≤ |1 - 2 * c| + 2 * δ * μ :=
    abs_le.mpr ⟨by linarith [le_abs_self (1 - 2 * c)], by linarith [neg_le_abs (1 - 2 * c)]⟩
  exact ⟨by linarith,
    abs_le.mpr ⟨by linarith [le_abs_self (2 * μ - 1)], by linarith [neg_le_abs (2 * μ - 1)]⟩⟩

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- **Deterministic Frobenius norm lower bound under pairwise codegree concentration**: if every
pair of distinct vertices `i ≠ j` in a finite `k`-uniform hypergraph `H` satisfies
`|(H.codegree {i, j} : ℝ) - μ| ≤ δ * μ`, then
$(|2\mu - 1| - 2\delta\mu)\sqrt{|V|(|V| - 1)} \le \|\mathcal{S}(\mathcal{H})\|_F$. -/
theorem frobenius_norm_seidelMatrix_ge_of_abs_codegree_sub_le {H : UniformHypergraph k V}
    {μ δ : ℝ} (h : ∀ i j : V, i ≠ j → |(H.codegree {i, j} : ℝ) - μ| ≤ δ * μ) :
    (|2 * μ - 1| - 2 * δ * μ) *
        Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤ ‖seidelMatrix H ℝ‖ := by
  set A : ℝ := |2 * μ - 1| - 2 * δ * μ
  rcases le_or_gt A 0 with hA | hA
  · exact (mul_nonpos_of_nonpos_of_nonneg hA (Real.sqrt_nonneg _)).trans (norm_nonneg _)
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt card_mul_card_sub_one_nonneg,
      frobenius_norm_sq_seidelMatrix_eq_sum_offDiag H, ← sum_ones_offDiag_univ, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [mul_one, ← sq_abs (1 - 2 * (H.codegree {p.1, p.2} : ℝ))]
    exact pow_le_pow_left₀ hA.le
      (abs_seidel_entry_bounds_of_abs_sub_le (h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)).1 2

/-- **Deterministic Frobenius norm upper bound under pairwise codegree concentration**: if every
pair of distinct vertices `i ≠ j` in a finite `k`-uniform hypergraph `H` satisfies
`|(H.codegree {i, j} : ℝ) - μ| ≤ δ * μ`, then
$\|\mathcal{S}(\mathcal{H})\|_F \le (|2\mu - 1| + 2\delta\mu)\sqrt{|V|(|V| - 1)}$. -/
theorem frobenius_norm_seidelMatrix_le_of_abs_codegree_sub_le {H : UniformHypergraph k V}
    {μ δ : ℝ} (h : ∀ i j : V, i ≠ j → |(H.codegree {i, j} : ℝ) - μ| ≤ δ * μ) :
    ‖seidelMatrix H ℝ‖ ≤ (|2 * μ - 1| + 2 * δ * μ) *
      Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rcases le_or_gt (Fintype.card V) 1 with hcard | hcard
  · have hoff : (Finset.univ : Finset V).offDiag = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ (not_lt_of_ge hcard)
        (Fintype.one_lt_card_iff.mpr ⟨p.1, p.2, (Finset.mem_offDiag.mp hp).2.2⟩)
    have hnorm0 : ‖seidelMatrix H ℝ‖ = 0 := sq_eq_zero_iff.mp <| by
      rw [frobenius_norm_sq_seidelMatrix_eq_sum_offDiag H, hoff, Finset.sum_empty]
    have hprod0 : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) = 0 := by
      interval_cases Fintype.card V <;> norm_num
    rw [hnorm0, hprod0, Real.sqrt_zero, mul_zero]
  · obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.mp hcard
    have hδμ_nn : 0 ≤ δ * μ := (abs_nonneg _).trans (h i₀ j₀ hij₀)
    have hB_nn : 0 ≤ |2 * μ - 1| + 2 * δ * μ := by linarith [abs_nonneg (2 * μ - 1)]
    refine le_of_sq_le_sq ?_ (mul_nonneg hB_nn (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt card_mul_card_sub_one_nonneg,
      frobenius_norm_sq_seidelMatrix_eq_sum_offDiag H, ← sum_ones_offDiag_univ, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [mul_one, ← sq_abs (1 - 2 * (H.codegree {p.1, p.2} : ℝ))]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_seidel_entry_bounds_of_abs_sub_le (h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)).2 2

/-- **Deterministic Frobenius norm deviation bound under pairwise codegree concentration**: if
every pair of distinct vertices `i ≠ j` in a finite `k`-uniform hypergraph `H` satisfies
`|(H.codegree {i, j} : ℝ) - μ| ≤ δ * μ`, then
$\big|\|\mathcal{S}(\mathcal{H})\|_F - |2\mu - 1|\sqrt{|V|(|V| - 1)}\big| \le
2\delta\mu\sqrt{|V|(|V| - 1)}$. -/
theorem abs_frobenius_norm_seidelMatrix_sub_le_of_abs_codegree_sub_le {H : UniformHypergraph k V}
    {μ δ : ℝ} (h : ∀ i j : V, i ≠ j → |(H.codegree {i, j} : ℝ) - μ| ≤ δ * μ) :
    |‖seidelMatrix H ℝ‖ -
        |2 * μ - 1| * Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))| ≤
      2 * δ * μ * Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  have hlo := frobenius_norm_seidelMatrix_ge_of_abs_codegree_sub_le h
  have hhi := frobenius_norm_seidelMatrix_le_of_abs_codegree_sub_le h
  rw [abs_sub_le_iff]; constructor <;> linarith

/-- **Deterministic Seidel energy lower bound under pairwise codegree concentration**: if every
pair of distinct vertices `i ≠ j` in a finite `k`-uniform hypergraph `H` satisfies
`|(H.codegree {i, j} : ℝ) - μ| ≤ δ * μ`, then
$(|2\mu - 1| - 2\delta\mu)\sqrt{|V|(|V| - 1)} \le \mathcal{E}(\mathcal{S}(\mathcal{H}))$. -/
theorem seidelEnergy_ge_of_abs_codegree_sub_le {H : UniformHypergraph k V}
    {μ δ : ℝ} (h : ∀ i j : V, i ≠ j → |(H.codegree {i, j} : ℝ) - μ| ≤ δ * μ) :
    (|2 * μ - 1| - 2 * δ * μ) *
        Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤ seidelEnergy H :=
  (frobenius_norm_seidelMatrix_ge_of_abs_codegree_sub_le h).trans
    (frobenius_norm_seidelMatrix_le_seidelEnergy H)

end DeterministicFrobeniusBounds

/-! ### 4. Asymptotic Frobenius Concentration and Seidel Non-Hypoenergeticity -/

private lemma eventually_choose_sub_two_ge_half_pow {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * ((n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ)) ≤
        ((n - 2).choose (k - 2) : ℝ) := by
  filter_upwards [(Real.tendsto_choose_sub_two_div_pow_div_factorial hk).eventually
    (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  exact (le_div_iff₀ (by positivity)).mp hn

/-- **Asymptotic Frobenius norm concentration in `binomialRandomMeasure k (Fin n) p`**: for fixed
`k ≥ 3`, `p ∈ (0, 1]` (`0 < (p : ℝ)`), and `ε > 0`, with probability tending to `1` as `n → ∞`
under `UniformHypergraph.binomialRandomMeasure k (Fin n) p`,
$\left|\frac{\|\mathcal{S}(\mathcal{H})\|_F}{|2 p \binom{n-2}{k-2} - 1| \sqrt{n(n - 1)}} - 1\right|
< \varepsilon$. -/
theorem tendsto_binomialRandomMeasure_frobenius_norm_seidelMatrix_div_sub_lt {k : ℕ} (hk : 3 ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (UniformHypergraph.binomialRandomMeasure k (Fin n) p).real
      {H : UniformHypergraph k (Fin n) |
        |‖seidelMatrix H ℝ‖ / (|2 * (p : ℝ) * ((n - 2).choose (k - 2) : ℝ) - 1| *
          Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) - 1| < ε}) atTop (𝓝 1) := by
  have hconc := UniformHypergraph.tendsto_binomialRandomMeasure_forall_abs_codegree_sub_le hk hp0
    (by positivity : 0 < ε / 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_choose_sub_two_ge_half_pow hk, eventually_ge_atTop 2,
    (tendsto_atTop.mp tendsto_natCast_atTop_atTop) (2 * ((k - 2).factorial : ℝ) / (p : ℝ))]
    with n hchoose hn2 hn_gt_bound
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (k - 2) :=
    (pow_one (n : ℝ)).symm.trans_le (pow_le_pow_right₀ hn_ge1 (by omega : 1 ≤ k - 2))
  set μ : ℝ := (p : ℝ) * ((n - 2).choose (k - 2) : ℝ)
  have hμ_ge_one : 1 ≤ μ := by
    have hmul : 2 * ((k - 2).factorial : ℝ) ≤ (n : ℝ) * (p : ℝ) :=
      (div_le_iff₀ hp0).mp hn_gt_bound
    have hdiv : 1 ≤ ((n : ℝ) * (p : ℝ)) / (2 * ((k - 2).factorial : ℝ)) :=
      (one_le_div (by positivity : 0 < 2 * ((k - 2).factorial : ℝ))).mpr hmul
    have h1 : 1 ≤ (p : ℝ) * ((1 / 2 : ℝ) * ((n : ℝ) / ((k - 2).factorial : ℝ))) := by
      linarith [show ((n : ℝ) * (p : ℝ)) / (2 * ((k - 2).factorial : ℝ)) =
        (p : ℝ) * ((1 / 2 : ℝ) * ((n : ℝ) / ((k - 2).factorial : ℝ))) by ring]
    have h2 : (1 / 2 : ℝ) * ((n : ℝ) / ((k - 2).factorial : ℝ)) ≤
        ((n - 2).choose (k - 2) : ℝ) :=
      (show (1 / 2 : ℝ) * ((n : ℝ) / ((k - 2).factorial : ℝ)) ≤
        (1 / 2 : ℝ) * ((n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ)) by gcongr).trans hchoose
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hp0.le)
  have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := Real.sqrt_pos.mpr (by nlinarith)
  have habs_ge_μ : μ ≤ |2 * μ - 1| := by rw [abs_of_pos (by linarith)]; linarith
  set D : ℝ := |2 * μ - 1| * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))
  have hD_pos : 0 < D := mul_pos (by linarith) hsqrt_pos
  refine measureReal_mono (fun H hH ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hH ⊢
  have hdev := abs_frobenius_norm_seidelMatrix_sub_le_of_abs_codegree_sub_le hH
  rw [Fintype.card_fin] at hdev
  have hμ_rw : 2 * (p : ℝ) * ((n - 2).choose (k - 2) : ℝ) = 2 * μ := by dsimp only [μ]; ring
  rw [hμ_rw, show |2 * μ - 1| * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) = D from rfl,
    div_sub_one hD_pos.ne', abs_div, abs_of_pos hD_pos]
  have hnum : |‖seidelMatrix H ℝ‖ - D| ≤ (ε / 2) * D := calc
    |‖seidelMatrix H ℝ‖ - D|
        ≤ 2 * (ε / 4) * μ * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := hdev
    _ = (ε / 2) * (μ * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) := by ring
    _ ≤ (ε / 2) * D := by dsimp only [D]; gcongr
  exact ((div_le_div_iff_of_pos_right hD_pos).mpr hnum).trans_lt
    (by rw [mul_div_cancel_right₀ (ε / 2) hD_pos.ne']; exact half_lt_self hε)

/-- Explicit `p ∈ (0, 1)` specialization of
`tendsto_binomialRandomMeasure_frobenius_norm_seidelMatrix_div_sub_lt`. -/
theorem tendsto_binomialRandomMeasure_frobenius_norm_seidelMatrix_div_sub_lt_of_mem_Ioo {k : ℕ}
    (hk : 3 ≤ k) {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (UniformHypergraph.binomialRandomMeasure k (Fin n) p).real
      {H : UniformHypergraph k (Fin n) |
        |‖seidelMatrix H ℝ‖ / (|2 * (p : ℝ) * ((n - 2).choose (k - 2) : ℝ) - 1| *
          Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) - 1| < ε}) atTop (𝓝 1) :=
  tendsto_binomialRandomMeasure_frobenius_norm_seidelMatrix_div_sub_lt hk hp.1 hε

/-- **Asymptotic `n ^ (k - 1)` lower bound on Seidel energy in
`binomialRandomMeasure k (Fin n) p`**: for fixed `k ≥ 3`, `p ∈ (0, 1]` (`0 < (p : ℝ)`), and
`ε > 0`, with probability tending to `1` as `n → ∞` under
`UniformHypergraph.binomialRandomMeasure k (Fin n) p`,
$\frac{(2 - \varepsilon) p}{(k - 2)!} n^{k - 1} \le \mathcal{E}(\mathcal{S}(\mathcal{H}))$. -/
theorem tendsto_binomialRandomMeasure_seidelEnergy_ge_pow {k : ℕ} (hk : 3 ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (UniformHypergraph.binomialRandomMeasure k (Fin n) p).real
      {H : UniformHypergraph k (Fin n) |
        (2 - ε) * (p : ℝ) / ((k - 2).factorial : ℝ) * (n : ℝ) ^ (k - 1) ≤ seidelEnergy H})
      atTop (𝓝 1) := by
  rcases le_or_gt 2 ε with hε2 | hε2
  · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    have huniv : {H : UniformHypergraph k (Fin n) |
        (2 - ε) * (p : ℝ) / ((k - 2).factorial : ℝ) * (n : ℝ) ^ (k - 1) ≤ seidelEnergy H} =
        Set.univ := Set.eq_univ_of_forall fun H ↦ (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le)
        (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)).trans (seidelEnergy_nonneg H)
    dsimp only; rw [huniv, probReal_univ]
  · set η : ℝ := ε / 8
    have hη_pos : 0 < η := by positivity
    have hη_lt : η < 1 / 4 := by dsimp only [η]; linarith
    have h1_sub_pos : 0 < 1 - η := by linarith
    have hfac_pos : (0 : ℝ) < ((k - 2).factorial : ℝ) := by positivity
    have hconc := UniformHypergraph.tendsto_binomialRandomMeasure_forall_abs_codegree_sub_le
      hk hp0 hη_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [(Real.tendsto_choose_sub_two_div_pow_div_factorial hk).eventually
      (Ici_mem_nhds (by linarith : 1 - η < 1)), eventually_ge_atTop 2,
      (tendsto_atTop.mp tendsto_natCast_atTop_atTop) (1 / η),
      (tendsto_atTop.mp tendsto_natCast_atTop_atTop)
        (((k - 2).factorial : ℝ) / (2 * η * (1 - η) * (p : ℝ)))]
      with n hchoose hn2 hn_eta hn_ge_frac
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hchoose_ge : (1 - η) * ((n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ)) ≤
        ((n - 2).choose (k - 2) : ℝ) := (le_div_iff₀ (by positivity)).mp hchoose
    set μ : ℝ := (p : ℝ) * ((n - 2).choose (k - 2) : ℝ)
    have hμ_ge_pow : (1 - η) * ((p : ℝ) / ((k - 2).factorial : ℝ)) * (n : ℝ) ^ (k - 2) ≤ μ := by
      linarith [mul_le_mul_of_nonneg_left hchoose_ge hp0.le,
        show (p : ℝ) * ((1 - η) * ((n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ))) =
          (1 - η) * ((p : ℝ) / ((k - 2).factorial : ℝ)) * (n : ℝ) ^ (k - 2) by ring]
    have h2ημ_ge_one : 1 ≤ 2 * η * μ := by
      have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (k - 2) :=
        (pow_one (n : ℝ)).symm.trans_le (pow_le_pow_right₀ hn_ge1 (by omega : 1 ≤ k - 2))
      have hprod_ge : ((k - 2).factorial : ℝ) ≤ (n : ℝ) * (2 * η * (1 - η) * (p : ℝ)) :=
        (div_le_iff₀ (by positivity)).mp hn_ge_frac
      have hbase : 1 ≤ 2 * η * ((1 - η) * ((p : ℝ) / ((k - 2).factorial : ℝ)) * (n : ℝ)) := by
        rw [show 2 * η * ((1 - η) * ((p : ℝ) / ((k - 2).factorial : ℝ)) * (n : ℝ)) =
          ((n : ℝ) * (2 * η * (1 - η) * (p : ℝ))) / ((k - 2).factorial : ℝ) by ring]
        exact (one_le_div hfac_pos).mpr hprod_ge
      have hstep : (1 - η) * ((p : ℝ) / ((k - 2).factorial : ℝ)) * (n : ℝ) ≤ μ :=
        (mul_le_mul_of_nonneg_left hpow_ge (by positivity)).trans hμ_ge_pow
      exact hbase.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
    have hsqrt_ge : (1 - η) * (n : ℝ) ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := by
      have h1_le_ηn : 1 ≤ η * (n : ℝ) := by linarith [(div_le_iff₀ hη_pos).mp hn_eta]
      have hsq_le : ((1 - η) * (n : ℝ)) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        have h2 : ((1 - η) * (n : ℝ)) ^ 2 ≤ (1 - η) * (n : ℝ) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        have h3 := mul_le_mul_of_nonneg_right h1_le_ηn hn_pos.le
        exact h2.trans (by nlinarith)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 - η) * (n : ℝ))]
      exact Real.sqrt_le_sqrt hsq_le
    have hcoef_ge : 2 - ε ≤ (2 - 4 * η) * (1 - η) ^ 2 := by
      dsimp only [η]; nlinarith [sq_nonneg (ε / 8)]
    have hfactor_ge : (2 - 4 * η) * μ ≤ |2 * μ - 1| - 2 * η * μ := by
      rw [abs_of_pos (by nlinarith : 0 < 2 * μ - 1)]; linarith
    refine measureReal_mono (fun H hH ↦ ?_) (measure_ne_top _ _)
    rw [Set.mem_ofPred_eq] at hH ⊢
    have hseidel := seidelEnergy_ge_of_abs_codegree_sub_le hH
    rw [Fintype.card_fin] at hseidel
    have hk_pow : (n : ℝ) ^ (k - 2) * (n : ℝ) = (n : ℝ) ^ (k - 1) := by
      rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
    calc (2 - ε) * (p : ℝ) / ((k - 2).factorial : ℝ) * (n : ℝ) ^ (k - 1)
        = (2 - ε) * ((p : ℝ) / ((k - 2).factorial : ℝ) * (n : ℝ) ^ (k - 1)) := by ring
      _ ≤ ((2 - 4 * η) * (1 - η) ^ 2) *
            ((p : ℝ) / ((k - 2).factorial : ℝ) * (n : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right hcoef_ge (by positivity)
      _ = ((2 - 4 * η) * ((1 - η) * ((p : ℝ) / ((k - 2).factorial : ℝ)) * (n : ℝ) ^ (k - 2))) *
            ((1 - η) * (n : ℝ)) := by rw [← hk_pow]; ring
      _ ≤ ((2 - 4 * η) * μ) * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hμ_ge_pow (by linarith)) hsqrt_ge
            (by positivity) (mul_nonneg (by linarith) (by positivity))
      _ ≤ (|2 * μ - 1| - 2 * η * μ) * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hfactor_ge (Real.sqrt_nonneg _)
      _ ≤ seidelEnergy H := hseidel

/-- Explicit `p ∈ (0, 1)` specialization of `tendsto_binomialRandomMeasure_seidelEnergy_ge_pow`. -/
theorem tendsto_binomialRandomMeasure_seidelEnergy_ge_pow_of_mem_Ioo {k : ℕ} (hk : 3 ≤ k)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (UniformHypergraph.binomialRandomMeasure k (Fin n) p).real
      {H : UniformHypergraph k (Fin n) |
        (2 - ε) * (p : ℝ) / ((k - 2).factorial : ℝ) * (n : ℝ) ^ (k - 1) ≤ seidelEnergy H})
      atTop (𝓝 1) :=
  tendsto_binomialRandomMeasure_seidelEnergy_ge_pow hk hp.1 hε

/-- **Strict Seidel energy growth above order in `binomialRandomMeasure k (Fin n) p`**: for fixed
`k ≥ 3` and `p ∈ (0, 1]` (`0 < (p : ℝ)`), with probability tending to `1` as `n → ∞` under
`UniformHypergraph.binomialRandomMeasure k (Fin n) p`, $\mathcal{E}(\mathcal{S}(\mathcal{H})) > n$.
-/
theorem tendsto_binomialRandomMeasure_seidelEnergy_gt_card {k : ℕ} (hk : 3 ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦ (UniformHypergraph.binomialRandomMeasure k (Fin n) p).real
      {H : UniformHypergraph k (Fin n) | (n : ℝ) < seidelEnergy H}) atTop (𝓝 1) := by
  have hpow := tendsto_binomialRandomMeasure_seidelEnergy_ge_pow hk hp0 zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpow tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp tendsto_natCast_atTop_atTop)
    (((k - 2).factorial : ℝ) / (p : ℝ) + 1)] with n hn1 hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hfac_pos : (0 : ℝ) < ((k - 2).factorial : ℝ) := by positivity
  have hcoef_gt_one : 1 < (p : ℝ) / ((k - 2).factorial : ℝ) * (n : ℝ) := by
    have hmul : ((k - 2).factorial : ℝ) < (n : ℝ) * (p : ℝ) :=
      (div_lt_iff₀ hp0).mp (by linarith)
    rw [div_mul_eq_mul_div, one_lt_div hfac_pos]; linarith
  have hpow_ge_sq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (k - 1) :=
    pow_le_pow_right₀ hn_ge1 (by omega : 2 ≤ k - 1)
  refine measureReal_mono (fun H hH ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hH ⊢
  calc (n : ℝ)
      = 1 * (n : ℝ) := (one_mul _).symm
    _ < ((p : ℝ) / ((k - 2).factorial : ℝ) * (n : ℝ)) * (n : ℝ) :=
        mul_lt_mul_of_pos_right hcoef_gt_one hn_pos
    _ = (p : ℝ) / ((k - 2).factorial : ℝ) * (n : ℝ) ^ 2 := by ring
    _ ≤ (2 - 1) * (p : ℝ) / ((k - 2).factorial : ℝ) * (n : ℝ) ^ (k - 1) := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
        exact mul_le_mul_of_nonneg_left hpow_ge_sq (by positivity)
    _ ≤ seidelEnergy H := hH

/-- Explicit `p ∈ (0, 1)` specialization of `tendsto_binomialRandomMeasure_seidelEnergy_gt_card`.
-/
theorem tendsto_binomialRandomMeasure_seidelEnergy_gt_card_of_mem_Ioo {k : ℕ} (hk : 3 ≤ k)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ (UniformHypergraph.binomialRandomMeasure k (Fin n) p).real
      {H : UniformHypergraph k (Fin n) | (n : ℝ) < seidelEnergy H}) atTop (𝓝 1) :=
  tendsto_binomialRandomMeasure_seidelEnergy_gt_card hk hp.1

/-- **Almost all `k`-uniform hypergraphs in `binomialRandomMeasure k (Fin n) p` are Seidel
non-hypoenergetic**: for fixed `k ≥ 3` and `p ∈ (0, 1]` (`0 < (p : ℝ)`), a random `k`-uniform
hypergraph `H ~ UniformHypergraph.binomialRandomMeasure k (Fin n) p` satisfies
`IsSeidelNonHypoenergetic H` with probability tending to `1` as `n → ∞`. -/
theorem tendsto_binomialRandomMeasure_isSeidelNonHypoenergetic {k : ℕ} (hk : 3 ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦ (UniformHypergraph.binomialRandomMeasure k (Fin n) p).real
      {H : UniformHypergraph k (Fin n) | IsSeidelNonHypoenergetic H}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_binomialRandomMeasure_seidelEnergy_gt_card hk hp0) tendsto_const_nhds
    (Filter.Eventually.of_forall fun n ↦ measureReal_mono (fun H hH ↦ ?_) (measure_ne_top _ _))
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  rw [Set.mem_ofPred_eq] at hH ⊢
  rw [isSeidelNonHypoenergetic_iff, Fintype.card_fin]
  exact hH.le

/-- Explicit `p ∈ (0, 1)` specialization of
`tendsto_binomialRandomMeasure_isSeidelNonHypoenergetic`. -/
theorem tendsto_binomialRandomMeasure_isSeidelNonHypoenergetic_of_mem_Ioo {k : ℕ} (hk : 3 ≤ k)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ (UniformHypergraph.binomialRandomMeasure k (Fin n) p).real
      {H : UniformHypergraph k (Fin n) | IsSeidelNonHypoenergetic H}) atTop (𝓝 1) :=
  tendsto_binomialRandomMeasure_isSeidelNonHypoenergetic hk hp.1

/-- **Half-probability (`p = 1 / 2`) Seidel non-hypoenergeticity**: for every `k ≥ 3`, with
probability tending to `1` as `n → ∞` under the uniform probability measure
`UniformHypergraph.binomialRandomMeasure k (Fin n) (1 / 2)`, a `k`-uniform hypergraph `H` on
`Fin n` is Seidel non-hypoenergetic. -/
theorem tendsto_binomialRandomMeasure_half_isSeidelNonHypoenergetic {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ ↦
      (UniformHypergraph.binomialRandomMeasure k (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩).real
        {H : UniformHypergraph k (Fin n) | IsSeidelNonHypoenergetic H}) atTop (𝓝 1) :=
  tendsto_binomialRandomMeasure_isSeidelNonHypoenergetic hk (by norm_num)

/-- **Asymptotic `Nat.card` counting density `1` of Seidel non-hypoenergetic `k`-uniform
hypergraphs**: for every `k ≥ 3`, the `Nat.card`-normalized proportion of labelled `k`-uniform
hypergraphs on `Fin n` that are Seidel non-hypoenergetic tends to `1` as `n → ∞`. -/
theorem tendsto_ncard_isSeidelNonHypoenergetic_div_natCard {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ ↦
      ({H : UniformHypergraph k (Fin n) | IsSeidelNonHypoenergetic H}.ncard : ℝ) /
        (Nat.card (UniformHypergraph k (Fin n)) : ℝ)) atTop (𝓝 1) :=
  (tendsto_binomialRandomMeasure_half_isSeidelNonHypoenergetic hk).congr fun _ ↦
    UniformHypergraph.binomialRandomMeasure_half_real_apply_natCard _

/-- **Affirmative answer to whether almost all `k`-uniform hypergraphs are Seidel
non-hypoenergetic**: for every `k ≥ 3`, `AlmostAllSeidelNonHypoenergetic k` holds. -/
theorem almostAllSeidelNonHypoenergetic {k : ℕ} (hk : 3 ≤ k) :
    AlmostAllSeidelNonHypoenergetic k :=
  almostAllSeidelNonHypoenergetic_iff.mpr (tendsto_ncard_isSeidelNonHypoenergetic_div_natCard hk)

/-- **Asymptotic `Fintype.card` counting density `1` of Seidel non-hypoenergetic `k`-uniform
hypergraphs**: for every `k ≥ 3`, the `Fintype.card`-normalized proportion of labelled `k`-uniform
hypergraphs on `Fin n` that are Seidel non-hypoenergetic tends to `1` as `n → ∞`. -/
theorem tendsto_ncard_isSeidelNonHypoenergetic_div_card {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ ↦
      ({H : UniformHypergraph k (Fin n) | IsSeidelNonHypoenergetic H}.ncard : ℝ) /
        (Fintype.card (UniformHypergraph k (Fin n)) : ℝ)) atTop (𝓝 1) :=
  (tendsto_binomialRandomMeasure_half_isSeidelNonHypoenergetic hk).congr fun _ ↦
    UniformHypergraph.binomialRandomMeasure_half_real_apply _

end Papers.arxiv_2606_17817
