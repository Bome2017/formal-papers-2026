module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, Ugo Vaccaro, "An Information
   Theoretic Treatment of Yager's Probability Distribution Negation", arXiv:2608.00594 (v1),
   https://arxiv.org/abs/2608.00594, DOI: https://doi.org/10.1007/s00500-026-11413-9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2608_00594.Preliminaries

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Maximal Mutual Information of Yager's Probability Distribution Negation

Formalization of Section 5 of Roberto Bruno and Ugo
Vaccaro, *"An Information Theoretic Treatment of Yager's Probability Distribution Negation"*
(`arXiv:2608.00594v1`).

We construct the discrete memoryless communication channel associated with each independent
negator $N_\alpha$ ($\alpha \in [0, 1]$), verify that its output law under an input distribution
$\mathbf{p} \in \mathcal{P}_n$ coincides with the negated distribution
$\mathcal{N}_\alpha(\mathbf{p})$, decompose the channel as a convex mixture of the uniform channel
($\alpha = 1$) and Yager's channel ($\alpha = 0$), prove that the uniform channel has zero mutual
information, and establish that Yager's channel maximizes the input-output mutual information across
all independent negators.

## Main declarations

- Transition kernels & channels: `negationTransition`, `negationTransition_def`,
  `negationTransition_apply_diag`, `negationTransition_apply_offDiag`,
  `negationTransition_eq_indepNegation_single`, `negationTransition_mem_probSimplex`,
  `negationChannel`, `negationChannel_def`, `negationChannel_apply`,
  `toReal_negationChannel_apply`, `yagerChannel`, `yagerChannel_def`, `uniformChannel`,
  `uniformChannel_def`, `toReal_yagerChannel_apply`, `toReal_uniformChannel_apply`,
  `uniformChannel_apply_eq_uniformFintype`.
- Output consistency & convex mixture: `channelOutputPMF_negationChannel`,
  `toReal_channelOutputPMF_negationChannel_apply`, `negationChannel_eq_channelMix`.
- Mutual information identities & uniform-channel vanishing:
  `channelMutualInfo_negationChannel_eq_sum`, `channelMutualInfo_negationChannel_eq_mutualInfoRV`,
  `channelMutualInfo_uniformChannel`, `mutualInfoRV_uniformChannel`.
- Maximum mutual information & witness: `channelMutualInfo_negationChannel_le_convex`,
  `channelMutualInfo_negationChannel_le_yagerChannel`,
  `isGreatest_channelMutualInfo_negationChannel`, `mutualInfoRV_negationChannel_le_yagerChannel`,
  `channelMutualInfo_uniformDist_yagerChannel_fin_two`.

## Source correspondence

In `arXiv.tex` (`\label{sec:maximal_mutual_information}`,
lines 604–691):
- Eq. (28): `negationTransition`,
  `negationTransition_eq_indepNegation_single`, `negationTransition_mem_probSimplex`,
  `negationChannel`.
- Output distribution consistency (lines 622–631): `channelOutputPMF_negationChannel`,
  `toReal_channelOutputPMF_negationChannel_apply`.
- Eq. (29): `channelMutualInfo_negationChannel_eq_sum`,
  `channelMutualInfo_negationChannel_eq_mutualInfoRV`.
- Eq. (29b): `isGreatest_channelMutualInfo_negationChannel`.
- `\label{th:max_mutual_information}` (Eqs. (30)–(34)): `yagerChannel`, `uniformChannel`,
  `toReal_yagerChannel_apply`, `toReal_uniformChannel_apply`,
  `uniformChannel_apply_eq_uniformFintype`, `negationChannel_eq_channelMix`,
  `channelMutualInfo_negationChannel_le_convex`, `channelMutualInfo_uniformChannel`,
  `mutualInfoRV_uniformChannel`, `channelMutualInfo_negationChannel_le_yagerChannel`,
  `mutualInfoRV_negationChannel_le_yagerChannel`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_00594

/-! ### 1. Negation channel transition kernel and boundary channels -/

section NegationChannel

/-- Transition probability kernel $P(Y = y_j \mid X = x_i)$ associated with the independent
negator $N_\alpha$, assigning $\alpha / n$ on the diagonal $j = i$ and
$\alpha / n + (1 - \alpha) / (n - 1)$ off the diagonal $j \neq i$. -/
def negationTransition (n : ℕ) (α : ℝ) (i j : Fin n) : ℝ :=
  if j = i then α / (n : ℝ) else α / (n : ℝ) + (1 - α) / ((n : ℝ) - 1)

lemma negationTransition_def (n : ℕ) (α : ℝ) (i j : Fin n) :
    negationTransition n α i j =
      if j = i then α / (n : ℝ) else α / (n : ℝ) + (1 - α) / ((n : ℝ) - 1) := rfl

@[simp, grind =] lemma negationTransition_apply_diag (n : ℕ) (α : ℝ) (i : Fin n) :
    negationTransition n α i i = α / (n : ℝ) := by
  simp [negationTransition_def]

@[simp, grind =] lemma negationTransition_apply_offDiag (n : ℕ) (α : ℝ) {i j : Fin n}
    (hji : j ≠ i) :
    negationTransition n α i j = α / (n : ℝ) + (1 - α) / ((n : ℝ) - 1) := by
  simp [negationTransition_def, hji]

/-- Row $i$ of `negationTransition n α` equals the independent negation `indepNegation n α`
applied to the $i$-th standard basis point mass `Pi.single i 1`. -/
theorem negationTransition_eq_indepNegation_single (n : ℕ) (α : ℝ) (i : Fin n) :
    negationTransition n α i = indepNegation n α (Pi.single i 1) := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp [indepNegation_apply, div_eq_mul_inv]
  · simp [indepNegation_apply, hji, div_eq_mul_inv]

/-- For $n \ge 2$ and $\alpha \in [0, 1]$, every row of `negationTransition n α` belongs to
`ProbSimplex n`. -/
theorem negationTransition_mem_probSimplex {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    negationTransition n α i ∈ ProbSimplex n := by
  rw [negationTransition_eq_indepNegation_single]
  exact indepNegation_mem_probSimplex hn hα (ProbabilityTheory.isProbDist_pi_single i)

/-- Discrete memoryless communication channel on `Fin n` associated with the independent negator
$N_\alpha$ for $n \ge 2$ and $\alpha \in [0, 1]$. -/
def negationChannel (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    InformationTheory.DiscreteChannel (Fin n) (Fin n) :=
  fun i ↦ pmfOfProbSimplex (negationTransition_mem_probSimplex hn hα i)

lemma negationChannel_def (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    negationChannel n hn α hα =
      fun i ↦ pmfOfProbSimplex (negationTransition_mem_probSimplex hn hα i) := rfl

lemma negationChannel_apply (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (i j : Fin n) :
    negationChannel n hn α hα i j = ENNReal.ofReal (negationTransition n α i j) := rfl

@[simp, grind =] theorem toReal_negationChannel_apply (n : ℕ) (hn : 2 ≤ n) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (i j : Fin n) :
    (negationChannel n hn α hα i j).toReal = negationTransition n α i j :=
  toReal_pmfOfProbSimplex_apply (negationTransition_mem_probSimplex hn hα i) j

/-- Discrete memoryless communication channel associated with Yager's negator ($\alpha = 0$). -/
def yagerChannel (n : ℕ) (hn : 2 ≤ n) : InformationTheory.DiscreteChannel (Fin n) (Fin n) :=
  negationChannel n hn 0 ⟨le_rfl, zero_le_one⟩

lemma yagerChannel_def (n : ℕ) (hn : 2 ≤ n) :
    yagerChannel n hn = negationChannel n hn 0 ⟨le_rfl, zero_le_one⟩ := rfl

/-- Discrete memoryless communication channel associated with the uniform negator ($\alpha = 1$).
-/
def uniformChannel (n : ℕ) (hn : 2 ≤ n) : InformationTheory.DiscreteChannel (Fin n) (Fin n) :=
  negationChannel n hn 1 ⟨zero_le_one, le_rfl⟩

lemma uniformChannel_def (n : ℕ) (hn : 2 ≤ n) :
    uniformChannel n hn = negationChannel n hn 1 ⟨zero_le_one, le_rfl⟩ := rfl

/-- Transition probabilities of `yagerChannel n hn`: $0$ on the diagonal $j = i$ and
$1 / (n - 1)$ off the diagonal $j \neq i$. -/
@[simp, grind =] theorem toReal_yagerChannel_apply (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) :
    (yagerChannel n hn i j).toReal = if j = i then 0 else 1 / ((n : ℝ) - 1) :=
  (toReal_negationChannel_apply n hn 0 ⟨le_rfl, zero_le_one⟩ i j).trans
    (by simp [negationTransition_def])

/-- Transition probabilities of `uniformChannel n hn`: identically $1 / n$ for all $(i, j)$. -/
@[simp, grind =] theorem toReal_uniformChannel_apply (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) :
    (uniformChannel n hn i j).toReal = 1 / (n : ℝ) :=
  (toReal_negationChannel_apply n hn 1 ⟨zero_le_one, le_rfl⟩ i j).trans
    (by simp [negationTransition_def])

/-- Every input symbol $i$ of `uniformChannel n hn` transitions to the uniform distribution
`PMF.uniformFintype (Fin n)`. -/
theorem uniformChannel_apply_eq_uniformFintype (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    uniformChannel n hn i = @PMF.uniformFintype (Fin n) _ ⟨⟨0, by omega⟩⟩ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ext j
  apply (ENNReal.toReal_eq_toReal_iff' ((uniformChannel n hn i).apply_ne_top j)
    ((PMF.uniformFintype (Fin n)).apply_ne_top j)).mp
  rw [toReal_uniformChannel_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_fin, one_div]

end NegationChannel

/-! ### 2. Output distribution consistency and convex mixture decomposition -/

section OutputAndMixture

/-- Sending an input distribution $\mathbf{p} \in \mathcal{P}_n$ through `negationChannel n hn α hα`
produces the negated output distribution $\mathcal{N}_\alpha(\mathbf{p})$. -/
theorem channelOutputPMF_negationChannel {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) :
    InformationTheory.channelOutputPMF (pmfOfProbSimplex hp) (negationChannel n hn α hα) =
      pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα hp) := by
  ext j
  apply (ENNReal.toReal_eq_toReal_iff'
    ((InformationTheory.channelOutputPMF (pmfOfProbSimplex hp)
      (negationChannel n hn α hα)).apply_ne_top j)
    ((pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα hp)).apply_ne_top j)).mp
  rw [InformationTheory.toReal_channelOutputPMF_apply, toReal_pmfOfProbSimplex_apply,
    indepNegation_apply]
  have hterm : ∀ i : Fin n,
      (pmfOfProbSimplex hp i).toReal * (negationChannel n hn α hα i j).toReal =
        bp i * (α / (n : ℝ)) +
          if i = j then 0 else bp i * ((1 - α) / ((n : ℝ) - 1)) := fun i ↦ by
    rw [toReal_pmfOfProbSimplex_apply, toReal_negationChannel_apply, negationTransition_def]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, mul_add]
  have herase : ∑ i ∈ Finset.univ.erase j, bp i = 1 - bp j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), sum_eq_one_of_mem_probSimplex hp]
  have hoff : ∑ i : Fin n, (if i = j then (0 : ℝ) else bp i * ((1 - α) / ((n : ℝ) - 1))) =
      (1 - bp j) * ((1 - α) / ((n : ℝ) - 1)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, zero_add]
    rw [show ∑ i ∈ Finset.univ.erase j,
          (if i = j then (0 : ℝ) else bp i * ((1 - α) / ((n : ℝ) - 1))) =
          ∑ i ∈ Finset.univ.erase j, bp i * ((1 - α) / ((n : ℝ) - 1)) from
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right fun h ↦ absurd h (Finset.mem_erase.mp hi).1,
      ← Finset.sum_mul, herase]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_eq_one_of_mem_probSimplex hp,
    one_mul, hoff]
  ring

/-- Pointwise real-valued output probability under `negationChannel n hn α hα`. -/
@[simp, grind =] theorem toReal_channelOutputPMF_negationChannel_apply {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n)
    (j : Fin n) :
    (InformationTheory.channelOutputPMF (pmfOfProbSimplex hp)
      (negationChannel n hn α hα) j).toReal = indepNegation n α bp j := by
  rw [channelOutputPMF_negationChannel hn hα hp, toReal_pmfOfProbSimplex_apply]

/-- Convex mixture decomposition of `negationChannel n hn α hα` into `uniformChannel n hn` (weight
$\alpha$) and `yagerChannel n hn` (weight $1 - \alpha$). -/
theorem negationChannel_eq_channelMix {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    negationChannel n hn α hα =
      InformationTheory.channelMix (a := ⟨α, (Set.mem_Icc.mp hα).1⟩)
        (b := ⟨1 - α, sub_nonneg.mpr (Set.mem_Icc.mp hα).2⟩)
        (Subtype.ext (add_sub_cancel α 1)) (uniformChannel n hn) (yagerChannel n hn) := by
  let a : ℝ≥0 := ⟨α, (Set.mem_Icc.mp hα).1⟩
  let b : ℝ≥0 := ⟨1 - α, sub_nonneg.mpr (Set.mem_Icc.mp hα).2⟩
  let hab : a + b = 1 := Subtype.ext (add_sub_cancel α 1)
  have ha : (a : ℝ) = α := rfl
  have hb : (b : ℝ) = 1 - α := rfl
  funext i
  ext j
  apply (ENNReal.toReal_eq_toReal_iff' ((negationChannel n hn α hα i).apply_ne_top j)
    ((InformationTheory.channelMix hab (uniformChannel n hn) (yagerChannel n hn) i).apply_ne_top
      j)).mp
  rw [toReal_negationChannel_apply, negationTransition_def, InformationTheory.channelMix_apply,
    PMF.mix_apply,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((uniformChannel n hn i).apply_ne_top j))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((yagerChannel n hn i).apply_ne_top j)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    toReal_uniformChannel_apply, toReal_yagerChannel_apply, ha, hb]
  split_ifs <;> ring

end OutputAndMixture

/-! ### 3. Mutual information formulas and vanishing for the uniform channel -/

section MutualInformationFormulas

/-- Double-sum formula for the base-$2$ mutual information between input
$\mathbf{p} \in \mathcal{P}_n$ and the output of `negationChannel n hn α hα`. -/
theorem channelMutualInfo_negationChannel_eq_sum {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) :
    InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (negationChannel n hn α hα) =
      ∑ i : Fin n, ∑ j : Fin n,
        bp i * negationTransition n α i j *
          Real.logb 2 (negationTransition n α i j / indepNegation n α bp j) := by
  rw [InformationTheory.channelMutualInfo_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toReal_pmfOfProbSimplex_apply, toReal_negationChannel_apply,
    toReal_channelOutputPMF_negationChannel_apply]

/-- Bridge between `InformationTheory.channelMutualInfo` and measure-theoretic random-variable
mutual information `InformationTheory.mutualInfoRV` on `channelJointPMF`. -/
theorem channelMutualInfo_negationChannel_eq_mutualInfoRV {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) :
    InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (negationChannel n hn α hα) =
      (InformationTheory.mutualInfoRV Prod.fst Prod.snd
        (InformationTheory.channelJointPMF (pmfOfProbSimplex hp)
          (negationChannel n hn α hα)).toMeasure).toReal / Real.log 2 := by
  rw [InformationTheory.mutualInfoRV_def,
    show (fun ω : Fin n × Fin n ↦ (ω.1, ω.2)) = id from rfl,
    MeasureTheory.Measure.map_id, InformationTheory.toReal_mutualInfo_channelJointPMF]

/-- The uniform channel ($\alpha = 1$) has zero base-$2$ mutual information for every input
distribution $\mathbf{p} \in \mathcal{P}_n$. -/
theorem channelMutualInfo_uniformChannel {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) :
    InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (uniformChannel n hn) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hinv_ne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero hn_pos.ne'
  rw [uniformChannel_def, channelMutualInfo_negationChannel_eq_sum hn ⟨zero_le_one, le_rfl⟩ hp]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [show negationTransition n 1 i j = 1 / (n : ℝ) by
        rw [← toReal_negationChannel_apply n hn 1 ⟨zero_le_one, le_rfl⟩ i j,
          ← uniformChannel_def, toReal_uniformChannel_apply],
    indepNegation_one, uniformNegation_eq_uniformDist, uniformDist_apply,
    div_self hinv_ne, Real.logb_one, mul_zero]

/-- Measure-theoretic random-variable mutual information `InformationTheory.mutualInfoRV` vanishes
identically for the uniform channel ($\alpha = 1$). -/
theorem mutualInfoRV_uniformChannel {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) :
    InformationTheory.mutualInfoRV Prod.fst Prod.snd
      (InformationTheory.channelJointPMF (pmfOfProbSimplex hp)
        (uniformChannel n hn)).toMeasure = 0 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have htr : (InformationTheory.mutualInfoRV Prod.fst Prod.snd
      (InformationTheory.channelJointPMF (pmfOfProbSimplex hp)
        (uniformChannel n hn)).toMeasure).toReal / Real.log 2 = 0 := by
    rw [uniformChannel_def, ← channelMutualInfo_negationChannel_eq_mutualInfoRV hn
      ⟨zero_le_one, le_rfl⟩ hp, ← uniformChannel_def, channelMutualInfo_uniformChannel hn hp]
  have htoReal : (InformationTheory.mutualInfoRV Prod.fst Prod.snd
      (InformationTheory.channelJointPMF (pmfOfProbSimplex hp)
        (uniformChannel n hn)).toMeasure).toReal = 0 :=
    (div_eq_zero_iff.mp htr).resolve_right hlog2.ne'
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right
    (InformationTheory.mutualInfoRV_ne_top_of_fintype Prod.fst Prod.snd _)

end MutualInformationFormulas

/-! ### 4. Maximality of Yager's negator for channel mutual information -/

section MaximalMutualInformation

/-- Convexity upper bound on the mutual information of `negationChannel n hn α hα`:
$I(p, W_\alpha) \le \alpha I(p, W_1) + (1 - \alpha) I(p, W_0)$. -/
theorem channelMutualInfo_negationChannel_le_convex {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) :
    InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (negationChannel n hn α hα) ≤
      α * InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (uniformChannel n hn) +
        (1 - α) * InformationTheory.channelMutualInfo (pmfOfProbSimplex hp)
          (yagerChannel n hn) := by
  rw [negationChannel_eq_channelMix hn hα]
  exact InformationTheory.channelMutualInfo_channelMix_le
    (a := ⟨α, hα.1⟩) (b := ⟨1 - α, sub_nonneg.mpr hα.2⟩)
    (Subtype.ext (add_sub_cancel α 1)) (pmfOfProbSimplex hp)
    (uniformChannel n hn) (yagerChannel n hn)

/-- **Yager's negator maximizes channel mutual information**: for every input distribution
$\mathbf{p} \in \mathcal{P}_n$ ($n \ge 2$) and every $\alpha \in [0, 1]$, the mutual information
of `negationChannel n hn α hα` is at most that of `yagerChannel n hn`. -/
theorem channelMutualInfo_negationChannel_le_yagerChannel {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) :
    InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (negationChannel n hn α hα) ≤
      InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (yagerChannel n hn) := by
  calc InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (negationChannel n hn α hα)
      ≤ α * InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (uniformChannel n hn) +
          (1 - α) * InformationTheory.channelMutualInfo (pmfOfProbSimplex hp)
            (yagerChannel n hn) :=
        channelMutualInfo_negationChannel_le_convex hn hα hp
    _ = (1 - α) * InformationTheory.channelMutualInfo (pmfOfProbSimplex hp)
          (yagerChannel n hn) := by
        rw [channelMutualInfo_uniformChannel hn hp, mul_zero, zero_add]
    _ ≤ InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (yagerChannel n hn) :=
        mul_le_of_le_one_left
          (InformationTheory.channelMutualInfo_nonneg (pmfOfProbSimplex hp) (yagerChannel n hn))
          (sub_le_self 1 hα.1)

/-- Variational attainment of the maximum mutual information across all independent negators
$\alpha \in [0, 1]$ at Yager's channel ($\alpha = 0$). -/
theorem isGreatest_channelMutualInfo_negationChannel {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) :
    IsGreatest
      {r : ℝ | ∃ (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1),
        InformationTheory.channelMutualInfo (pmfOfProbSimplex hp)
          (negationChannel n hn α hα) = r}
      (InformationTheory.channelMutualInfo (pmfOfProbSimplex hp) (yagerChannel n hn)) :=
  ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
    by rintro _ ⟨α, hα, rfl⟩; exact channelMutualInfo_negationChannel_le_yagerChannel hn hα hp⟩

/-- Measure-theoretic random-variable form of mutual-information maximality at Yager's channel. -/
theorem mutualInfoRV_negationChannel_le_yagerChannel {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) :
    InformationTheory.mutualInfoRV Prod.fst Prod.snd
        (InformationTheory.channelJointPMF (pmfOfProbSimplex hp)
          (negationChannel n hn α hα)).toMeasure ≤
      InformationTheory.mutualInfoRV Prod.fst Prod.snd
        (InformationTheory.channelJointPMF (pmfOfProbSimplex hp)
          (yagerChannel n hn)).toMeasure := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hle := channelMutualInfo_negationChannel_le_yagerChannel hn hα hp
  rw [channelMutualInfo_negationChannel_eq_mutualInfoRV hn hα hp, yagerChannel_def,
    channelMutualInfo_negationChannel_eq_mutualInfoRV hn ⟨le_rfl, zero_le_one⟩ hp,
    div_le_div_iff_of_pos_right hlog2] at hle
  exact (ENNReal.toReal_le_toReal
    (InformationTheory.mutualInfoRV_ne_top_of_fintype Prod.fst Prod.snd _)
    (InformationTheory.mutualInfoRV_ne_top_of_fintype Prod.fst Prod.snd _)).mp hle

/-- Non-vacuity benchmark on `Fin 2` with uniform input: Yager's channel achieves $1$ bit of
mutual information, strictly exceeding the $0$ bits of the uniform channel. -/
theorem channelMutualInfo_uniformDist_yagerChannel_fin_two :
    InformationTheory.channelMutualInfo
      (pmfOfProbSimplex (uniformDist_mem_probSimplex (n := 2) (by omega)))
      (yagerChannel 2 le_rfl) = 1 := by
  rw [yagerChannel_def, channelMutualInfo_negationChannel_eq_sum le_rfl ⟨le_rfl, zero_le_one⟩
    (uniformDist_mem_probSimplex (n := 2) (by omega))]
  simp only [Fin.sum_univ_two, Fin.isValue, uniformDist_apply, Nat.cast_ofNat,
    negationTransition_apply_diag, zero_div, mul_zero,
    negationTransition_apply_offDiag 2 0 (by decide : (1 : Fin 2) ≠ 0),
    negationTransition_apply_offDiag 2 0 (by decide : (0 : Fin 2) ≠ 1),
    indepNegation_zero, yagerNegation_apply]
  norm_num

end MaximalMutualInformation

end Papers.arxiv_2608_00594

end
