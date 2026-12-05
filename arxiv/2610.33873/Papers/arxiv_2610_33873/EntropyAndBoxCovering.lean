module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Daniel Tamayo-Castro, Aldo
   Ramirez-Arellano, Juan Bory-Reyes, "Exploring topological features of a complex network of
   prime factors and composite numbers", arXiv:2610.33873 (v1),
   https://arxiv.org/abs/2610.33873v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.QDeformed
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2610_33873.ConnectivityAndDiameter

import Mathlib.Tactic.Linarith

/-!
# Shannon Entropy, Tsallis Entropy, Graph Box Coverings, and Information Dimension

This module formalizes the information-theoretic definitions, derivative representations, graph
box-covering framework, information dimension equations, and worked $R(10)$ verification from
Section III.B ("Information Dimension") of the paper.

## Main declarations

- **Shannon and Tsallis entropies and $q$-calculus (Equations 1–3)**:
  - `Papers.arxiv_2610_33873.hasDerivAt_sum_rpow_neg`,
    `Papers.arxiv_2610_33873.deriv_sum_rpow_neg_at_neg_one`,
    `Papers.arxiv_2610_33873.tendsto_deriv_sum_rpow_neg_at_neg_one`: Equation (1)
    (`#ShannonEntropy`), proving $\lim_{t \to -1} \frac{d}{dt} \sum_i p_i^{-t} =
    -\sum_i p_i \ln(p_i) = \mathrm{InformationTheory.finiteShannonEntropy}(p)$.
  - `Papers.arxiv_2610_33873.qLogReal`,
    `Papers.arxiv_2610_33873.qLogReal_eq_toReal_qLog`,
    `Papers.arxiv_2610_33873.tendsto_qLogReal_one`: Equation (2) (`#shannonentropy`), defining
    $\ln_q(x) = (x^{1-q} - 1)/(1 - q)$ for $q \ne 1$ and $\ln_1(x) = \ln(x)$, bridging to
    `InformationTheory.qLog`, and proving $\lim_{q \to 1} \ln_q(x) = \ln(x)$ for $x > 0$.
  - `Papers.arxiv_2610_33873.jacksonDeriv`,
    `Papers.arxiv_2610_33873.tendsto_jacksonDeriv_sum_rpow_neg_at_neg_one`,
    `Papers.arxiv_2610_33873.tsallisEntropy_eq_neg_sum_rpow_qLogReal`,
    `Papers.arxiv_2610_33873.neg_sum_mul_qLogReal_eq_tsallisEntropy_two_sub`,
    `Papers.arxiv_2610_33873.not_neg_sum_mul_qLogReal_eq_tsallisEntropy`: Equation (3)
    (`#tsallisentropy`), proving $\lim_{t \to -1} D^t_q \sum_i p_i^{-t} =
    \mathrm{InformationTheory.tsallisEntropy}\ q\ p = -\sum_i p_i^q \ln_q(p_i)$ and disproving
    the literal right-hand expression $-\sum_i p_i \ln_q(p_i) = T_q(p)$ (which instead equals
    $T_{2-q}(p)$).
- **Box coverings, entropic index $q_\varepsilon$, and information dimension (Equations 4–6)**:
  - `Papers.arxiv_2610_33873.IsBoxCovering`,
    `Papers.arxiv_2610_33873.boxProbability`,
    `Papers.arxiv_2610_33873.isProbDist_boxProbability`: disjoint nonempty box partitions of a
    finite graph with pairwise distance strictly less than $\varepsilon$ and induced probability
    distribution $p_i = |B_i| / |V|$.
  - `Papers.arxiv_2610_33873.tsallisEntropicIndex`: Equation (4) (`#qepsilon`),
    $q_\varepsilon = (\Delta - 1) N_b(\varepsilon) / \sum_{k=1}^{\Delta+1} N_b(k)$.
  - `Papers.arxiv_2610_33873.HasInformationDimension`,
    `Papers.arxiv_2610_33873.informationDimensionAffineModel`: Equations (5)–(6)
    (`#informationdimension`, `#idf`).
- **Worked verification on $R(10)$ (Figure 1 and Table 1)**:
  - `Papers.arxiv_2610_33873.card_node_ten`,
    `Papers.arxiv_2610_33873.diam_primeFactorGraph_ten`,
    `Papers.arxiv_2610_33873.nodeTen`,
    `Papers.arxiv_2610_33873.isBoxCovering_ten_four`,
    `Papers.arxiv_2610_33873.shannonEntropy_ten_four`,
    `Papers.arxiv_2610_33873.isBoxCovering_ten_five`,
    `Papers.arxiv_2610_33873.shannonEntropy_ten_five`,
    `Papers.arxiv_2610_33873.tsallisEntropicIndex_ten_values`: exact verification of the
    box coverings $B_1, \dots, B_4$ for $\varepsilon = 4$ (Figure 1a) and $B_1, B_2$ for
    $\varepsilon = 5$ (Figure 1b), and all six entropic indices $q_1, \dots, q_6$ in Table 1.

## Source correspondence

Corresponds to Carlos Daniel Tamayo-Castro, Aldo Ramirez-Arellano, and Juan Bory-Reyes,
*Exploring topological features of a complex network of prime factors and composite numbers*,
`arXiv:2610.33873v1` (`apssamp.tex`):

- **Section III.B, Equations (1)–(3) (lines 398–413)**: `tendsto_deriv_sum_rpow_neg_at_neg_one`,
  `qLogReal`, `jacksonDeriv`, `tendsto_jacksonDeriv_sum_rpow_neg_at_neg_one`,
  `tsallisEntropy_eq_neg_sum_rpow_qLogReal`, `neg_sum_mul_qLogReal_eq_tsallisEntropy_two_sub`.
- **Section III.B, Equations (4)–(6) (lines 415–438)**: `IsBoxCovering`, `boxProbability`,
  `tsallisEntropicIndex`, `HasInformationDimension`, `informationDimensionAffineModel`.
- **Section III.B, Figure 1 & Table 1 (lines 440–466)**: `isBoxCovering_ten_four`,
  `shannonEntropy_ten_four`, `isBoxCovering_ten_five`, `shannonEntropy_ten_five`,
  `tsallisEntropicIndex_ten_values`.

## Formalization Notes

- **Section III.B, Equation (3) (`\label{tsallisentropy}`, line 411 of `apssamp.tex`,
  `arXiv:2610.33873v1`)**: The formula writes
  $T_q = \lim_{t \to -1} D_q^t \sum_{i=1}^N p_i^{-t} = -\sum_{i=1}^N p_i \ln_q p_i$.
  While the Jackson $q$-derivative limit at $t \to -1$ equals the Tsallis entropy
  $T_q = (1 - \sum_{i=1}^N p_i^q) / (q - 1)$ (`tendsto_jacksonDeriv_sum_rpow_neg_at_neg_one`),
  the $q$-logarithmic sum $-\sum_{i=1}^N p_i \ln_q p_i$ evaluates to $T_{2-q}$
  (`neg_sum_mul_qLogReal_eq_tsallisEntropy_two_sub`), which differs from $T_q$ for $q \ne 1$ on
  non-degenerate distributions (`not_neg_sum_mul_qLogReal_eq_tsallisEntropy`). The exact
  $q$-logarithmic identity for $T_q$ is $T_q = -\sum_{i=1}^N p_i^q \ln_q p_i$
  (`tsallisEntropy_eq_neg_sum_rpow_qLogReal`), matching the numerical values of $T_{q_\varepsilon}$
  reported in Table 1.
-/

@[expose] public section

open scoped Topology
open Filter

namespace Papers.arxiv_2610_33873

/-! ### 1. Shannon Entropy Derivative Limit, $q$-Logarithm, and Jackson $q$-Derivative -/

section EntropyCalculus

variable {ι : Type*}

private lemma tendsto_sum_univ {α : Type*} [Fintype α] {f : α → ℝ → ℝ} {a : ℝ} {L : α → ℝ}
    (hf : ∀ i, Tendsto (f i) (𝓝 a) (𝓝 (L i))) :
    Tendsto (fun t ↦ ∑ i : α, f i t) (𝓝 a) (𝓝 (∑ i : α, L i)) := by
  classical
  suffices h : ∀ s : Finset α, Tendsto (fun t ↦ ∑ i ∈ s, f i t) (𝓝 a) (𝓝 (∑ i ∈ s, L i)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x).add ih

private lemma hasDerivAt_rpow_neg {p : ℝ} (hp : 0 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p ^ (-s)) (-(p ^ (-t) * Real.log p)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
  have h2 := h1.const_rpow hp
  convert h2 using 1
  ring

/-- **Equation (1) (`#ShannonEntropy`) derivative**: for any strictly positive weights `p : ι → ℝ`
on a finite index type, $t \mapsto \sum_i p_i^{-t}$ is differentiable on $\mathbb{R}$ with
derivative $-\sum_i p_i^{-t} \ln(p_i)$. -/
theorem hasDerivAt_sum_rpow_neg [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : ι, p i ^ (-s)) (-∑ i : ι, p i ^ (-t) * Real.log (p i)) t := by
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦
    hasDerivAt_rpow_neg (hp i) t
  simpa [Finset.sum_neg_distrib] using hsum

/-- Evaluation of $\frac{d}{dt} \sum_i p_i^{-t}$ at $t = -1$ equals
`InformationTheory.finiteShannonEntropy p`. -/
theorem deriv_sum_rpow_neg_at_neg_one [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    deriv (fun s : ℝ ↦ ∑ i : ι, p i ^ (-s)) (-1) = InformationTheory.finiteShannonEntropy p := by
  rw [(hasDerivAt_sum_rpow_neg hp (-1)).deriv, InformationTheory.finiteShannonEntropy_def]
  simp only [neg_neg, Real.rpow_one]

/-- **Equation (1) (`#ShannonEntropy`) limit**: as $t \to -1$, the derivative
$\frac{d}{dt} \sum_i p_i^{-t}$ converges to `InformationTheory.finiteShannonEntropy p`. -/
theorem tendsto_deriv_sum_rpow_neg_at_neg_one [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    Tendsto (deriv fun s : ℝ ↦ ∑ i : ι, p i ^ (-s)) (𝓝 (-1))
      (𝓝 (InformationTheory.finiteShannonEntropy p)) := by
  have h_eq : deriv (fun s : ℝ ↦ ∑ i : ι, p i ^ (-s)) =
      fun t : ℝ ↦ -∑ i : ι, p i ^ (-t) * Real.log (p i) := by
    ext t
    exact (hasDerivAt_sum_rpow_neg hp t).deriv
  rw [h_eq, InformationTheory.finiteShannonEntropy_def]
  refine Tendsto.neg (tendsto_sum_univ fun i ↦ ?_)
  have hcont : Continuous (fun t : ℝ ↦ p i ^ (-t) * Real.log (p i)) :=
    (continuous_const.rpow continuous_neg fun _ ↦ Or.inl (hp i).ne').mul continuous_const
  simpa using hcont.tendsto (-1)

/-- **Equation (2) (`#shannonentropy`)**: the $q$-logarithm $\ln_q(x) = (x^{1-q} - 1)/(1 - q)$
for $q \ne 1$, and $\ln_1(x) = \ln(x)$ at $q = 1$. -/
noncomputable def qLogReal (q x : ℝ) : ℝ :=
  if q = 1 then Real.log x else (x ^ (1 - q) - 1) / (1 - q)

/-- Unfolding lemma for `qLogReal`. -/
lemma qLogReal_def (q x : ℝ) :
    qLogReal q x = if q = 1 then Real.log x else (x ^ (1 - q) - 1) / (1 - q) :=
  rfl

/-- Evaluation of `qLogReal` at $q = 1$. -/
@[simp, grind =]
lemma qLogReal_one (x : ℝ) : qLogReal 1 x = Real.log x := by
  simp [qLogReal_def]

/-- Evaluation of `qLogReal` for $q \ne 1$. -/
@[simp, grind =]
lemma qLogReal_of_ne_one {q : ℝ} (hq : q ≠ 1) (x : ℝ) :
    qLogReal q x = (x ^ (1 - q) - 1) / (1 - q) := by
  simp [qLogReal_def, hq]

/-- Bridge between `qLogReal q x` and `InformationTheory.qLog q (ENNReal.ofReal x)` for `0 < x`. -/
theorem qLogReal_eq_toReal_qLog (q : ℝ) {x : ℝ} (hx : 0 < x) :
    qLogReal q x = (InformationTheory.qLog q (ENNReal.ofReal x)).toReal := by
  by_cases hq : q = 1
  · subst hq
    rw [qLogReal_one, InformationTheory.qLog_one, ENNReal.log_ofReal_of_pos hx, EReal.toReal_coe]
  · rw [qLogReal_of_ne_one hq, InformationTheory.qLog_ofReal_of_pos hq hx, EReal.toReal_coe]

/-- Continuity at $q = 1$: for every $x > 0$, $\lim_{q \to 1} \ln_q(x) = \ln(x)$. -/
theorem tendsto_qLogReal_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun q : ℝ ↦ qLogReal q x) (𝓝 1) (𝓝 (Real.log x)) := by
  have h1 : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) 1 := (hasDerivAt_id (1 : ℝ)).const_sub 1
  have h2 := h1.const_rpow hx
  have hderiv : HasDerivAt (fun q : ℝ ↦ x ^ (1 - q)) (-Real.log x) 1 := by
    convert h2 using 1
    simp [Real.rpow_zero]
  have hslope : Tendsto (fun q : ℝ ↦ (x ^ (1 - q) - 1) / (q - 1))
      (𝓝[≠] 1) (𝓝 (-Real.log x)) := by
    have hs : Tendsto (fun q : ℝ ↦ (q - 1)⁻¹ • (x ^ (1 - q) - x ^ (1 - (1 : ℝ))))
        (𝓝[≠] 1) (𝓝 (-Real.log x)) :=
      hasDerivAt_iff_tendsto_slope.mp hderiv
    simpa [smul_eq_mul, div_eq_inv_mul, Real.rpow_zero] using hs
  have hneg : Tendsto (fun q : ℝ ↦ (x ^ (1 - q) - 1) / (1 - q)) (𝓝[≠] 1) (𝓝 (Real.log x)) := by
    have hcongr : ∀ᶠ q in 𝓝[≠] (1 : ℝ),
        (x ^ (1 - q) - 1) / (1 - q) = -((x ^ (1 - q) - 1) / (q - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' : q ∈ ({1} : Set ℝ)ᶜ := hq
      have hne1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq'
      have hne2 : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq')
      field_simp [hne1, hne2]
      ring
    rw [tendsto_congr' hcongr]
    simpa using hslope.neg
  rw [Metric.tendsto_nhdsWithin_nhds] at hneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hneg ε hε
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ] with q hq
  by_cases hq1 : q = 1
  · subst hq1
    simpa using hε
  · rw [qLogReal_of_ne_one hq1]
    exact hball hq1 hq

/-- Jackson $q$-derivative $D_q^t f(t) = (f(q t) - f(t)) / ((q - 1) t)$. -/
noncomputable def jacksonDeriv (q : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f (q * t) - f t) / ((q - 1) * t)

/-- Unfolding lemma for `jacksonDeriv`. -/
lemma jacksonDeriv_def (q : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    jacksonDeriv q f t = (f (q * t) - f t) / ((q - 1) * t) :=
  rfl

/-- **Equation (3) (`#tsallisentropy`) Jackson $q$-derivative limit**: for any $q \ne 1$ and
strictly positive probability distribution $p : \iota \to \mathbb{R}$ ($\sum_i p_i = 1$),
$\lim_{t \to -1} D_q^t \sum_i p_i^{-t} = \mathrm{InformationTheory.tsallisEntropy}\ q\ p$. -/
theorem tendsto_jacksonDeriv_sum_rpow_neg_at_neg_one [Fintype ι] {q : ℝ} (hq : q ≠ 1)
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i : ι, p i = 1) :
    Tendsto (jacksonDeriv q fun s : ℝ ↦ ∑ i : ι, p i ^ (-s)) (𝓝 (-1))
      (𝓝 (InformationTheory.tsallisEntropy q p)) := by
  have hnum1 : Tendsto (fun t : ℝ ↦ ∑ i : ι, p i ^ (-(q * t))) (𝓝 (-1))
      (𝓝 (∑ i : ι, p i ^ (-(q * (-1 : ℝ))))) := by
    refine tendsto_sum_univ fun i ↦ ?_
    have hc : Continuous (fun t : ℝ ↦ p i ^ (-(q * t))) :=
      continuous_const.rpow (continuous_const.mul continuous_id).neg fun _ ↦ Or.inl (hp i).ne'
    exact hc.tendsto (-1)
  have hnum2 : Tendsto (fun t : ℝ ↦ ∑ i : ι, p i ^ (-t)) (𝓝 (-1))
      (𝓝 (∑ i : ι, p i ^ (-(-1 : ℝ)))) := by
    refine tendsto_sum_univ fun i ↦ ?_
    have hc : Continuous (fun t : ℝ ↦ p i ^ (-t)) :=
      continuous_const.rpow continuous_neg fun _ ↦ Or.inl (hp i).ne'
    exact hc.tendsto (-1)
  have hden : Tendsto (fun t : ℝ ↦ (q - 1) * t) (𝓝 (-1)) (𝓝 ((q - 1) * (-1 : ℝ))) :=
    (continuous_const.mul continuous_id).tendsto (-1)
  have hden_ne : (q - 1) * (-1 : ℝ) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hq) (by norm_num)
  have hdiv := (hnum1.sub hnum2).div hden hden_ne
  have hval : ((∑ i : ι, p i ^ (-(q * (-1 : ℝ)))) - ∑ i : ι, p i ^ (-(-1 : ℝ))) /
      ((q - 1) * (-1 : ℝ)) = InformationTheory.tsallisEntropy q p := by
    simp only [mul_neg, mul_one, neg_neg, Real.rpow_one, hsum]
    rw [InformationTheory.tsallisEntropy_of_ne_one hq]
    have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    field_simp [hne]
    ring
  rw [hval] at hdiv
  exact hdiv

/-- Exact $q$-logarithmic representation of Tsallis entropy (repaired Equation 3):
$T_q(p) = -\sum_i p_i^q \ln_q(p_i)$ for every strictly positive probability distribution `p`. -/
theorem tsallisEntropy_eq_neg_sum_rpow_qLogReal [Fintype ι] (q : ℝ) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : ι, p i = 1) :
    InformationTheory.tsallisEntropy q p = -∑ i : ι, p i ^ q * qLogReal q (p i) := by
  have hprob : ProbabilityTheory.IsProbDist p :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ (hp i).le, hsum⟩
  rw [InformationTheory.tsallisEntropy_eq_neg_sum_rpow_qLog hprob (Or.inr hp)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qLogReal_eq_toReal_qLog q (hp i)]

/-- Dual-order identity for the expression $-\sum_i p_i \ln_q(p_i)$ written in Equation (3):
it evaluates to $T_{2-q}(p)$ rather than $T_q(p)$. -/
theorem neg_sum_mul_qLogReal_eq_tsallisEntropy_two_sub [Fintype ι] (q : ℝ) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : ι, p i = 1) :
    (-∑ i : ι, p i * qLogReal q (p i)) = InformationTheory.tsallisEntropy (2 - q) p := by
  have hprob : ProbabilityTheory.IsProbDist p :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ (hp i).le, hsum⟩
  have h := InformationTheory.tsallisEntropy_eq_neg_sum_mul_qLog_two_sub
    (q := 2 - q) hprob (Or.inr hp)
  have h2 : 2 - (2 - q) = q := by ring
  rw [h2] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qLogReal_eq_toReal_qLog q (hp i)]

/-- Counterexample to the literal right-hand equality $-\sum_i p_i \ln_q(p_i) = T_q(p)$ in
Equation (3): for the uniform probability distribution on `Fin 2` at $q = 2$,
$-\sum_i p_i \ln_2(p_i) = 1 \ne 1/2 = T_2(p)$. -/
theorem not_neg_sum_mul_qLogReal_eq_tsallisEntropy :
    ¬ ∀ (q : ℝ) (p : Fin 2 → ℝ), (∀ i, 0 < p i) → ∑ i, p i = 1 →
      (-∑ i : Fin 2, p i * qLogReal q (p i)) = InformationTheory.tsallisEntropy q p := by
  intro hall
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : ∀ i : Fin 2, 0 < p i := fun _ ↦ by norm_num [p]
  have hsum : ∑ i : Fin 2, p i = 1 := by simp [p]
  have h := hall 2 p hp hsum
  rw [neg_sum_mul_qLogReal_eq_tsallisEntropy_two_sub 2 hp hsum,
    show (2 : ℝ) - 2 = 0 by ring, InformationTheory.tsallisEntropy_zero,
    InformationTheory.tsallisEntropy_of_ne_one (by norm_num : (2 : ℝ) ≠ 1)] at h
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, p] at h
  norm_num at h

end EntropyCalculus

/-! ### 2. Box Coverings, Entropic Index $q_\varepsilon$, and Information Dimension -/

section BoxCoveringAndDimension

variable {V : Type*}

/-- A valid box covering of a simple graph `G` at box size `ε : ℕ` (in the Song–Havlin–Makse
convention where every box has diameter strictly less than `ε`, i.e. at most `ε - 1`): a list of
nonempty, pairwise-disjoint vertex subsets covering `V` such that `G.edist u v < ε` for all
`u, v` in the same box. -/
def IsBoxCovering (G : SimpleGraph V) (ε : ℕ) (boxes : List (Finset V)) : Prop :=
  (∀ B ∈ boxes, B.Nonempty) ∧
  (∀ B ∈ boxes, ∀ u ∈ B, ∀ v ∈ B, G.edist u v < ε) ∧
  boxes.Pairwise Disjoint ∧
  ∀ v : V, ∃ B ∈ boxes, v ∈ B

/-- Unfolding lemma for `IsBoxCovering`. -/
lemma isBoxCovering_def (G : SimpleGraph V) (ε : ℕ) (boxes : List (Finset V)) :
    IsBoxCovering G ε boxes =
      ((∀ B ∈ boxes, B.Nonempty) ∧
        (∀ B ∈ boxes, ∀ u ∈ B, ∀ v ∈ B, G.edist u v < ε) ∧
        boxes.Pairwise Disjoint ∧
        ∀ v : V, ∃ B ∈ boxes, v ∈ B) :=
  rfl

/-- Box-mass probability $p_i = |B_i| / |V|$ induced by a box covering `boxes` of a finite vertex
type `V`. -/
noncomputable def boxProbability [Fintype V] (boxes : List (Finset V)) (i : Fin boxes.length) : ℝ :=
  (boxes[i].card : ℝ) / (Fintype.card V : ℝ)

/-- Unfolding lemma for `boxProbability`. -/
lemma boxProbability_def [Fintype V] (boxes : List (Finset V)) (i : Fin boxes.length) :
    boxProbability (V := V) boxes i = (boxes[i].card : ℝ) / (Fintype.card V : ℝ) :=
  rfl

/-- Every box probability in a valid box covering is strictly positive. -/
lemma boxProbability_pos [Fintype V] {G : SimpleGraph V} {ε : ℕ} {boxes : List (Finset V)}
    (hcov : IsBoxCovering G ε boxes) (i : Fin boxes.length) :
    0 < boxProbability (V := V) boxes i := by
  rw [boxProbability_def]
  have hneB : boxes[i].Nonempty := hcov.1 boxes[i] (List.getElem_mem i.2)
  have hcardB : 0 < boxes[i].card := Finset.card_pos.mpr hneB
  obtain ⟨v, _⟩ := hneB
  have hcardV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  positivity

private lemma mem_foldr_union_iff [DecidableEq V] (v : V) :
    ∀ (boxes : List (Finset V)),
      v ∈ boxes.foldr (fun A B : Finset V ↦ A ∪ B) (∅ : Finset V) ↔ ∃ B ∈ boxes, v ∈ B
  | [] => by simp
  | B :: rest => by
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp,
      mem_foldr_union_iff v rest]

private lemma card_foldr_union_of_pairwise_disjoint [DecidableEq V] :
    ∀ {boxes : List (Finset V)}, boxes.Pairwise Disjoint →
      (boxes.foldr (fun A B : Finset V ↦ A ∪ B) (∅ : Finset V)).card =
        (boxes.map Finset.card).sum
  | [], _ => by simp
  | B :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have hdisj : Disjoint B (rest.foldr (fun A B : Finset V ↦ A ∪ B) (∅ : Finset V)) := by
      rw [Finset.disjoint_left]
      intro x hxB hxU
      rw [mem_foldr_union_iff] at hxU
      rcases hxU with ⟨C, hC, hxC⟩
      exact Finset.disjoint_left.mp (hpw.1 C hC) hxB hxC
    rw [Finset.card_union_of_disjoint hdisj, card_foldr_union_of_pairwise_disjoint hpw.2]

/-- The box probabilities $p_i = |B_i| / |V|$ of any valid box covering of a nonempty finite
graph form a finite probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_boxProbability [Fintype V] [Nonempty V] {G : SimpleGraph V} {ε : ℕ}
    {boxes : List (Finset V)} (hcov : IsBoxCovering G ε boxes) :
    ProbabilityTheory.IsProbDist (boxProbability (V := V) boxes) := by
  classical
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ (boxProbability_pos hcov i).le, ?_⟩
  have huniv : boxes.foldr (fun A B : Finset V ↦ A ∪ B) (∅ : Finset V) = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true, mem_foldr_union_iff]
    exact hcov.2.2.2 v
  have hsum_card : (boxes.map Finset.card).sum = Fintype.card V := by
    rw [← card_foldr_union_of_pairwise_disjoint hcov.2.2.1, huniv, Finset.card_univ]
  have hfin_sum : ∑ i : Fin boxes.length, (boxes[i].card : ℝ) = (Fintype.card V : ℝ) := by
    have hnat : ∑ i : Fin boxes.length, boxes[i].card = (boxes.map Finset.card).sum := by
      rw [← Fin.sum_ofFn]
      congr 1
      ext i
      simp
    exact_mod_cast hnat.trans hsum_card
  simp only [boxProbability_def, ← Finset.sum_div, hfin_sum]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- **Equation (4) (`#qepsilon`)**: empirical entropic index
$q_\varepsilon = \frac{(\Delta - 1) N_b(\varepsilon)}{\sum_{k=1}^{\Delta+1} N_b(k)}$
from box counts $N_b(1), \dots, N_b(\Delta + 1)$. -/
noncomputable def tsallisEntropicIndex (Δ : ℕ) (nb : ℕ → ℕ) (ε : ℕ) : ℝ :=
  ((Δ : ℝ) - 1) * (nb ε : ℝ) / (∑ k ∈ Finset.Icc 1 (Δ + 1), (nb k : ℝ))

/-- Unfolding lemma for `tsallisEntropicIndex`. -/
lemma tsallisEntropicIndex_def (Δ : ℕ) (nb : ℕ → ℕ) (ε : ℕ) :
    tsallisEntropicIndex Δ nb ε =
      ((Δ : ℝ) - 1) * (nb ε : ℝ) / (∑ k ∈ Finset.Icc 1 (Δ + 1), (nb k : ℝ)) :=
  rfl

/-- **Equation (5) (`#informationdimension`)**: asymptotic information dimension
$d_I = -\lim_{\varepsilon \to 0^+} \frac{I(\varepsilon)}{\ln \varepsilon}$. -/
def HasInformationDimension (I : ℝ → ℝ) (dI : ℝ) : Prop :=
  Tendsto (fun ε : ℝ ↦ -I ε / Real.log ε) (𝓝[>] 0) (𝓝 dI)

/-- Unfolding lemma for `HasInformationDimension`. -/
lemma hasInformationDimension_def (I : ℝ → ℝ) (dI : ℝ) :
    HasInformationDimension I dI =
      Tendsto (fun ε : ℝ ↦ -I ε / Real.log ε) (𝓝[>] 0) (𝓝 dI) :=
  rfl

/-- **Equation (6) (`#idf`)**: log-linear information dimension model
$I_{\mathrm{model}}(\varepsilon) = -d_I \ln \varepsilon + \beta$. -/
noncomputable def informationDimensionAffineModel (dI β ε : ℝ) : ℝ :=
  -dI * Real.log ε + β

/-- Unfolding lemma for `informationDimensionAffineModel`. -/
lemma informationDimensionAffineModel_def (dI β ε : ℝ) :
    informationDimensionAffineModel dI β ε = -dI * Real.log ε + β :=
  rfl

end BoxCoveringAndDimension

/-! ### 3. Worked Verification on $R(10)$ (Figure 1 and Table 1) -/

section NetworkTenExample

/-- The vertex set of $R(10)$ has exact cardinality `8` (`{2, 3, 4, 5, 6, 8, 9, 10}`). -/
theorem card_node_ten : Fintype.card (Node 10) = 8 := by
  decide

/-- The diameter of $R(10)$ equals `5`. -/
theorem diam_primeFactorGraph_ten : (primeFactorGraph 10).diam = 5 :=
  diam_primeFactorGraph_eq_five (by decide) (by decide)

/-- Vertex constructor for $R(10)$. -/
def nodeTen (n : ℕ) (hn : n ∈ primeFactorNodes 10 := by decide) : Node 10 :=
  ⟨n, hn⟩

/-- Figure 1(a) box $B_1 = \{2, 3, 4, 6, 8\}$ at $\varepsilon = 4$. -/
def boxTenFour1 : Finset (Node 10) :=
  {nodeTen 2, nodeTen 3, nodeTen 4, nodeTen 6, nodeTen 8}

/-- Figure 1(a) box $B_2 = \{5\}$ at $\varepsilon = 4$. -/
def boxTenFour2 : Finset (Node 10) := {nodeTen 5}

/-- Figure 1(a) box $B_3 = \{9\}$ at $\varepsilon = 4$. -/
def boxTenFour3 : Finset (Node 10) := {nodeTen 9}

/-- Figure 1(a) box $B_4 = \{10\}$ at $\varepsilon = 4$. -/
def boxTenFour4 : Finset (Node 10) := {nodeTen 10}

/-- Figure 1(a) box covering of $R(10)$ at $\varepsilon = 4$ with $N_b(4) = 4$. -/
def boxesTenFour : List (Finset (Node 10)) :=
  [boxTenFour1, boxTenFour2, boxTenFour3, boxTenFour4]

private lemma adj_ten {a b : ℕ} (ha : a ∈ primeFactorNodes 10 := by decide)
    (hb : b ∈ primeFactorNodes 10 := by decide)
    (hadj : primeFactorAdj a b := by decide) :
    (primeFactorGraph 10).Adj (nodeTen a ha) (nodeTen b hb) :=
  hadj

private lemma edist_ten_le_one {u v : Node 10} (h : (primeFactorGraph 10).Adj u v) :
    (primeFactorGraph 10).edist u v ≤ 1 :=
  (SimpleGraph.edist_eq_one_iff_adj.mpr h).le

private lemma edist_ten_le_two {u w v : Node 10}
    (h1 : (primeFactorGraph 10).Adj u w) (h2 : (primeFactorGraph 10).Adj w v) :
    (primeFactorGraph 10).edist u v ≤ 2 := by
  calc (primeFactorGraph 10).edist u v
      ≤ (primeFactorGraph 10).edist u w + (primeFactorGraph 10).edist w v :=
        SimpleGraph.edist_triangle
    _ ≤ 1 + 1 := add_le_add (edist_ten_le_one h1) (edist_ten_le_one h2)
    _ = 2 := rfl

private lemma edist_ten_le_three {u w₁ w₂ v : Node 10}
    (h1 : (primeFactorGraph 10).Adj u w₁) (h2 : (primeFactorGraph 10).Adj w₁ w₂)
    (h3 : (primeFactorGraph 10).Adj w₂ v) :
    (primeFactorGraph 10).edist u v ≤ 3 := by
  calc (primeFactorGraph 10).edist u v
      ≤ (primeFactorGraph 10).edist u w₁ + (primeFactorGraph 10).edist w₁ v :=
        SimpleGraph.edist_triangle
    _ ≤ 1 + 2 := add_le_add (edist_ten_le_one h1) (edist_ten_le_two h2 h3)
    _ = 3 := rfl

private lemma edist_ten_le_four {u w₁ w₂ w₃ v : Node 10}
    (h1 : (primeFactorGraph 10).Adj u w₁) (h2 : (primeFactorGraph 10).Adj w₁ w₂)
    (h3 : (primeFactorGraph 10).Adj w₂ w₃) (h4 : (primeFactorGraph 10).Adj w₃ v) :
    (primeFactorGraph 10).edist u v ≤ 4 := by
  calc (primeFactorGraph 10).edist u v
      ≤ (primeFactorGraph 10).edist u w₁ + (primeFactorGraph 10).edist w₁ v :=
        SimpleGraph.edist_triangle
    _ ≤ 1 + 3 := add_le_add (edist_ten_le_one h1) (edist_ten_le_three h2 h3 h4)
    _ = 4 := rfl

private lemma nodeTen_cases (v : Node 10) :
    v = nodeTen 2 ∨ v = nodeTen 3 ∨ v = nodeTen 4 ∨ v = nodeTen 5 ∨
      v = nodeTen 6 ∨ v = nodeTen 8 ∨ v = nodeTen 9 ∨ v = nodeTen 10 := by
  have hmem := mem_primeFactorNodes_iff.mp v.2
  have h7 : v.1 ≠ 7 := fun h ↦ by
    have := hmem.2.2 (h ▸ by decide)
    omega
  have hcases : v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 4 ∨ v.1 = 5 ∨
      v.1 = 6 ∨ v.1 = 8 ∨ v.1 = 9 ∨ v.1 = 10 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h)))))))

/-- Verification that Figure 1(a)'s partition `[B₁, B₂, B₃, B₄]` is a valid box covering of
$R(10)$ at $\varepsilon = 4$ (every pair inside $B_1 = \{2, 3, 4, 6, 8\}$ has distance $\le 3 < 4$).
-/
theorem isBoxCovering_ten_four : IsBoxCovering (primeFactorGraph 10) 4 boxesTenFour := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    simp only [boxesTenFour, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact ⟨nodeTen 2, by simp [boxTenFour1]⟩
    · exact ⟨nodeTen 5, by simp [boxTenFour2]⟩
    · exact ⟨nodeTen 9, by simp [boxTenFour3]⟩
    · exact ⟨nodeTen 10, by simp [boxTenFour4]⟩
  · intro B hB u hu v hv
    simp only [boxesTenFour, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · have hle3 : (primeFactorGraph 10).edist u v ≤ 3 := by
        simp only [boxTenFour1, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl | rfl
        · simp
        · exact (edist_ten_le_two (adj_ten (a := 2) (b := 6))
            (adj_ten (a := 6) (b := 3))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 2) (b := 4))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 2) (b := 6))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 2) (b := 8))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 3) (b := 6))
            (adj_ten (a := 6) (b := 2))).trans (by decide)
        · simp
        · exact edist_ten_le_three (adj_ten (a := 3) (b := 6))
            (adj_ten (a := 6) (b := 2)) (adj_ten (a := 2) (b := 4))
        · exact (edist_ten_le_one (adj_ten (a := 3) (b := 6))).trans (by decide)
        · exact edist_ten_le_three (adj_ten (a := 3) (b := 6))
            (adj_ten (a := 6) (b := 2)) (adj_ten (a := 2) (b := 8))
        · exact (edist_ten_le_one (adj_ten (a := 4) (b := 2))).trans (by decide)
        · exact edist_ten_le_three (adj_ten (a := 4) (b := 2))
            (adj_ten (a := 2) (b := 6)) (adj_ten (a := 6) (b := 3))
        · simp
        · exact (edist_ten_le_two (adj_ten (a := 4) (b := 2))
            (adj_ten (a := 2) (b := 6))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 4) (b := 2))
            (adj_ten (a := 2) (b := 8))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 6) (b := 2))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 6) (b := 3))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 6) (b := 2))
            (adj_ten (a := 2) (b := 4))).trans (by decide)
        · simp
        · exact (edist_ten_le_two (adj_ten (a := 6) (b := 2))
            (adj_ten (a := 2) (b := 8))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 8) (b := 2))).trans (by decide)
        · exact edist_ten_le_three (adj_ten (a := 8) (b := 2))
            (adj_ten (a := 2) (b := 6)) (adj_ten (a := 6) (b := 3))
        · exact (edist_ten_le_two (adj_ten (a := 8) (b := 2))
            (adj_ten (a := 2) (b := 4))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 8) (b := 2))
            (adj_ten (a := 2) (b := 6))).trans (by decide)
        · simp
      exact lt_of_le_of_lt hle3 (by decide)
    · simp only [boxTenFour2, Finset.mem_singleton] at hu hv
      subst hu; subst hv; simp
    · simp only [boxTenFour3, Finset.mem_singleton] at hu hv
      subst hu; subst hv; simp
    · simp only [boxTenFour4, Finset.mem_singleton] at hu hv
      subst hu; subst hv; simp
  · simp only [boxesTenFour, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, Finset.disjoint_left,
      boxTenFour1, boxTenFour2, boxTenFour3, boxTenFour4, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff, nodeTen]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x hx1 hx2; rcases hx1 with h1 | h1 | h1 | h1 | h1 <;> omega
    · intro x hx1 hx2; rcases hx1 with h1 | h1 | h1 | h1 | h1 <;> omega
    · intro x hx1 hx2; rcases hx1 with h1 | h1 | h1 | h1 | h1 <;> omega
    · intro x hx1 hx2; omega
    · intro x hx1 hx2; omega
    · intro x hx1 hx2; omega
    · simp
  · intro v
    rcases nodeTen_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨boxTenFour1, by simp [boxesTenFour], by simp [boxTenFour1]⟩
    · exact ⟨boxTenFour1, by simp [boxesTenFour], by simp [boxTenFour1]⟩
    · exact ⟨boxTenFour1, by simp [boxesTenFour], by simp [boxTenFour1]⟩
    · exact ⟨boxTenFour2, by simp [boxesTenFour], by simp [boxTenFour2]⟩
    · exact ⟨boxTenFour1, by simp [boxesTenFour], by simp [boxTenFour1]⟩
    · exact ⟨boxTenFour1, by simp [boxesTenFour], by simp [boxTenFour1]⟩
    · exact ⟨boxTenFour3, by simp [boxesTenFour], by simp [boxTenFour3]⟩
    · exact ⟨boxTenFour4, by simp [boxesTenFour], by simp [boxTenFour4]⟩

/-- Exact Shannon entropy of $R(10)$ at $\varepsilon = 4$ (Figure 1a / Table 1, where
$p = (5/8, 1/8, 1/8, 1/8)$ and $I(4) = -\frac{5}{8}\ln\frac{5}{8} - \frac{3}{8}\ln\frac{1}{8}$):
matches the paper's `1.073` / `1.074` (`≈ 1.07354`). -/
theorem shannonEntropy_ten_four :
    InformationTheory.finiteShannonEntropy (boxProbability (V := Node 10) boxesTenFour) =
      -((5 / 8 : ℝ) * Real.log (5 / 8) + 3 * ((1 / 8 : ℝ) * Real.log (1 / 8))) := by
  rw [InformationTheory.finiteShannonEntropy_def]
  change -(∑ x : Fin 4,
      boxProbability (V := Node 10) boxesTenFour ⟨x.1, x.2⟩ *
        Real.log (boxProbability (V := Node 10) boxesTenFour ⟨x.1, x.2⟩)) = _
  rw [Fin.sum_univ_four]
  have hcard10 : ((primeFactorNodes 10).card : ℝ) = 8 := by
    have : (primeFactorNodes 10).card = 8 := by decide
    exact_mod_cast this
  have hp0 : boxProbability (V := Node 10) boxesTenFour ⟨(0 : Fin 4).1, (0 : Fin 4).2⟩ = 5 / 8 := by
    simp [boxProbability_def, boxesTenFour, boxTenFour1, Subtype.ext_iff, nodeTen, hcard10]
  have hp1 : boxProbability (V := Node 10) boxesTenFour ⟨(1 : Fin 4).1, (1 : Fin 4).2⟩ = 1 / 8 := by
    simp [boxProbability_def, boxesTenFour, boxTenFour2, hcard10]
  have hp2 : boxProbability (V := Node 10) boxesTenFour ⟨(2 : Fin 4).1, (2 : Fin 4).2⟩ = 1 / 8 := by
    simp [boxProbability_def, boxesTenFour, boxTenFour3, hcard10]
  have hp3 : boxProbability (V := Node 10) boxesTenFour ⟨(3 : Fin 4).1, (3 : Fin 4).2⟩ = 1 / 8 := by
    simp [boxProbability_def, boxesTenFour, boxTenFour4, hcard10]
  rw [hp0, hp1, hp2, hp3]
  ring

/-- Figure 1(b) box $B_1 = \{2, 3, 4, 5, 6, 8, 10\}$ at $\varepsilon = 5$. -/
def boxTenFive1 : Finset (Node 10) :=
  {nodeTen 2, nodeTen 3, nodeTen 4, nodeTen 5, nodeTen 6, nodeTen 8, nodeTen 10}

/-- Figure 1(b) box $B_2 = \{9\}$ at $\varepsilon = 5$. -/
def boxTenFive2 : Finset (Node 10) := {nodeTen 9}

/-- Figure 1(b) box covering of $R(10)$ at $\varepsilon = 5$ with $N_b(5) = 2$. -/
def boxesTenFive : List (Finset (Node 10)) :=
  [boxTenFive1, boxTenFive2]

/-- Verification that Figure 1(b)'s partition `[B₁, B₂]` is a valid box covering of $R(10)$ at
$\varepsilon = 5$ (every pair inside $B_1 = \{2, 3, 4, 5, 6, 8, 10\}$ has distance $\le 4 < 5$). -/
theorem isBoxCovering_ten_five : IsBoxCovering (primeFactorGraph 10) 5 boxesTenFive := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    simp only [boxesTenFive, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact ⟨nodeTen 2, by simp [boxTenFive1]⟩
    · exact ⟨nodeTen 9, by simp [boxTenFive2]⟩
  · intro B hB u hu v hv
    simp only [boxesTenFive, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · have hle4 : (primeFactorGraph 10).edist u v ≤ 4 := by
        simp only [boxTenFive1, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · exact (edist_ten_le_two (adj_ten (a := 2) (b := 6))
            (adj_ten (a := 6) (b := 3))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 2) (b := 4))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 2) (b := 10))
            (adj_ten (a := 10) (b := 5))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 2) (b := 6))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 2) (b := 8))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 2) (b := 10))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 3) (b := 6))
            (adj_ten (a := 6) (b := 2))).trans (by decide)
        · simp
        · exact (edist_ten_le_three (adj_ten (a := 3) (b := 6))
            (adj_ten (a := 6) (b := 2)) (adj_ten (a := 2) (b := 4))).trans (by decide)
        · exact edist_ten_le_four (adj_ten (a := 3) (b := 6))
            (adj_ten (a := 6) (b := 2)) (adj_ten (a := 2) (b := 10)) (adj_ten (a := 10) (b := 5))
        · exact (edist_ten_le_one (adj_ten (a := 3) (b := 6))).trans (by decide)
        · exact (edist_ten_le_three (adj_ten (a := 3) (b := 6))
            (adj_ten (a := 6) (b := 2)) (adj_ten (a := 2) (b := 8))).trans (by decide)
        · exact (edist_ten_le_three (adj_ten (a := 3) (b := 6))
            (adj_ten (a := 6) (b := 2)) (adj_ten (a := 2) (b := 10))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 4) (b := 2))).trans (by decide)
        · exact (edist_ten_le_three (adj_ten (a := 4) (b := 2))
            (adj_ten (a := 2) (b := 6)) (adj_ten (a := 6) (b := 3))).trans (by decide)
        · simp
        · exact (edist_ten_le_three (adj_ten (a := 4) (b := 2))
            (adj_ten (a := 2) (b := 10)) (adj_ten (a := 10) (b := 5))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 4) (b := 2))
            (adj_ten (a := 2) (b := 6))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 4) (b := 2))
            (adj_ten (a := 2) (b := 8))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 4) (b := 2))
            (adj_ten (a := 2) (b := 10))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 5) (b := 10))
            (adj_ten (a := 10) (b := 2))).trans (by decide)
        · exact edist_ten_le_four (adj_ten (a := 5) (b := 10))
            (adj_ten (a := 10) (b := 2)) (adj_ten (a := 2) (b := 6)) (adj_ten (a := 6) (b := 3))
        · exact (edist_ten_le_three (adj_ten (a := 5) (b := 10))
            (adj_ten (a := 10) (b := 2)) (adj_ten (a := 2) (b := 4))).trans (by decide)
        · simp
        · exact (edist_ten_le_three (adj_ten (a := 5) (b := 10))
            (adj_ten (a := 10) (b := 2)) (adj_ten (a := 2) (b := 6))).trans (by decide)
        · exact (edist_ten_le_three (adj_ten (a := 5) (b := 10))
            (adj_ten (a := 10) (b := 2)) (adj_ten (a := 2) (b := 8))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 5) (b := 10))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 6) (b := 2))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 6) (b := 3))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 6) (b := 2))
            (adj_ten (a := 2) (b := 4))).trans (by decide)
        · exact (edist_ten_le_three (adj_ten (a := 6) (b := 2))
            (adj_ten (a := 2) (b := 10)) (adj_ten (a := 10) (b := 5))).trans (by decide)
        · simp
        · exact (edist_ten_le_two (adj_ten (a := 6) (b := 2))
            (adj_ten (a := 2) (b := 8))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 6) (b := 2))
            (adj_ten (a := 2) (b := 10))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 8) (b := 2))).trans (by decide)
        · exact (edist_ten_le_three (adj_ten (a := 8) (b := 2))
            (adj_ten (a := 2) (b := 6)) (adj_ten (a := 6) (b := 3))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 8) (b := 2))
            (adj_ten (a := 2) (b := 4))).trans (by decide)
        · exact (edist_ten_le_three (adj_ten (a := 8) (b := 2))
            (adj_ten (a := 2) (b := 10)) (adj_ten (a := 10) (b := 5))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 8) (b := 2))
            (adj_ten (a := 2) (b := 6))).trans (by decide)
        · simp
        · exact (edist_ten_le_two (adj_ten (a := 8) (b := 2))
            (adj_ten (a := 2) (b := 10))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 10) (b := 2))).trans (by decide)
        · exact (edist_ten_le_three (adj_ten (a := 10) (b := 2))
            (adj_ten (a := 2) (b := 6)) (adj_ten (a := 6) (b := 3))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 10) (b := 2))
            (adj_ten (a := 2) (b := 4))).trans (by decide)
        · exact (edist_ten_le_one (adj_ten (a := 10) (b := 5))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 10) (b := 2))
            (adj_ten (a := 2) (b := 6))).trans (by decide)
        · exact (edist_ten_le_two (adj_ten (a := 10) (b := 2))
            (adj_ten (a := 2) (b := 8))).trans (by decide)
        · simp
      exact lt_of_le_of_lt hle4 (by decide)
    · simp only [boxTenFive2, Finset.mem_singleton] at hu hv
      subst hu; subst hv; simp
  · simp only [boxesTenFive, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true, Finset.disjoint_left, boxTenFive1, boxTenFive2,
      Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, nodeTen]
    refine ⟨?_, ?_⟩
    · intro x hx1 hx2
      rcases hx1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · simp
  · intro v
    rcases nodeTen_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨boxTenFive1, by simp [boxesTenFive], by simp [boxTenFive1]⟩
    · exact ⟨boxTenFive1, by simp [boxesTenFive], by simp [boxTenFive1]⟩
    · exact ⟨boxTenFive1, by simp [boxesTenFive], by simp [boxTenFive1]⟩
    · exact ⟨boxTenFive1, by simp [boxesTenFive], by simp [boxTenFive1]⟩
    · exact ⟨boxTenFive1, by simp [boxesTenFive], by simp [boxTenFive1]⟩
    · exact ⟨boxTenFive1, by simp [boxesTenFive], by simp [boxTenFive1]⟩
    · exact ⟨boxTenFive2, by simp [boxesTenFive], by simp [boxTenFive2]⟩
    · exact ⟨boxTenFive1, by simp [boxesTenFive], by simp [boxTenFive1]⟩

/-- Exact Shannon entropy of $R(10)$ at $\varepsilon = 5$ (Figure 1b / Table 1, where
$p = (7/8, 1/8)$ and $I(5) = -\frac{7}{8}\ln\frac{7}{8} - \frac{1}{8}\ln\frac{1}{8}$):
matches Table 1's `0.377` (`≈ 0.37677`). -/
theorem shannonEntropy_ten_five :
    InformationTheory.finiteShannonEntropy (boxProbability (V := Node 10) boxesTenFive) =
      -((7 / 8 : ℝ) * Real.log (7 / 8) + (1 / 8 : ℝ) * Real.log (1 / 8)) := by
  rw [InformationTheory.finiteShannonEntropy_def]
  change -(∑ x : Fin 2,
      boxProbability (V := Node 10) boxesTenFive ⟨x.1, x.2⟩ *
        Real.log (boxProbability (V := Node 10) boxesTenFive ⟨x.1, x.2⟩)) = _
  rw [Fin.sum_univ_two]
  have hcard10 : ((primeFactorNodes 10).card : ℝ) = 8 := by
    have : (primeFactorNodes 10).card = 8 := by decide
    exact_mod_cast this
  have hp0 : boxProbability (V := Node 10) boxesTenFive ⟨(0 : Fin 2).1, (0 : Fin 2).2⟩ = 7 / 8 := by
    simp [boxProbability_def, boxesTenFive, boxTenFive1, Subtype.ext_iff, nodeTen, hcard10]
  have hp1 : boxProbability (V := Node 10) boxesTenFive ⟨(1 : Fin 2).1, (1 : Fin 2).2⟩ = 1 / 8 := by
    simp [boxProbability_def, boxesTenFive, boxTenFive2, hcard10]
  rw [hp0, hp1]

/-- Table 1 box-count sequence $N_b(1), \dots, N_b(6) = (8, 8, 6, 4, 2, 1)$ for $R(10)$. -/
def tableOneBoxCount : ℕ → ℕ
  | 1 => 8
  | 2 => 8
  | 3 => 6
  | 4 => 4
  | 5 => 2
  | 6 => 1
  | _ => 0

/-- Exact rational values of the entropic indices $q_1, \dots, q_6$ in Table 1 for $R(10)$
($\Delta = 5$, $\sum_{\varepsilon=1}^6 N_b(\varepsilon) = 29$):
$(32/29, 32/29, 24/29, 16/29, 8/29, 4/29)$, matching the Table 1 rounded values
`1.103, 1.103, 0.828, 0.552, 0.276, 0.138`. -/
theorem tsallisEntropicIndex_ten_values :
    tsallisEntropicIndex 5 tableOneBoxCount 1 = 32 / 29 ∧
    tsallisEntropicIndex 5 tableOneBoxCount 2 = 32 / 29 ∧
    tsallisEntropicIndex 5 tableOneBoxCount 3 = 24 / 29 ∧
    tsallisEntropicIndex 5 tableOneBoxCount 4 = 16 / 29 ∧
    tsallisEntropicIndex 5 tableOneBoxCount 5 = 8 / 29 ∧
    tsallisEntropicIndex 5 tableOneBoxCount 6 = 4 / 29 := by
  have hsum : (∑ k ∈ Finset.Icc 1 6, (tableOneBoxCount k : ℝ)) = 29 := by
    have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, tableOneBoxCount]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [tsallisEntropicIndex_def, show 5 + 1 = 6 from rfl, hsum]
      simp only [tableOneBoxCount, Nat.cast_ofNat]
      norm_num

end NetworkTenExample

end Papers.arxiv_2610_33873
