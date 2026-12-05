module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.Basic

/-!
# Maximum-Caliber Deviations of Stationary Distributions, Perplexity Balance, and Random Walks

Formalization of Sections 6.1–6.2 of `arXiv:2605.12536v1`, analyzing the Maximum-Caliber (MaxCal)
deviation $\psi(\pi, \bm{P}) = \mathcal{D}(\pi \parallel \mu_{\bm{P}})$ of stationary
distributions $\pi$ in homogeneous Markov transition networks:

1. **Path-space perplexity balance**: incoming perplexity
   $\mathrm{InPP}(x) = \sum_{\hat{x}} \mathrm{PP}(\hat{x}) \bm{P}(\hat{x}, x)$, the perplexity
   balance theorem $\mu_{\bm{P}} \bm{P} = \mu_{\bm{P}} \iff \forall x,\; \mathrm{PP}(x) =
   \mathrm{InPP}(x)$, the logarithmic balance factor
   $S(x) = \log \mathrm{PP}(x) - \log \mathrm{InPP}(x)$, the discrete
   Markov data processing inequality $\mathcal{D}(p \bm{P} \parallel q \bm{P}) \le
   \mathcal{D}(p \parallel q)$, and non-positivity of stationary expected balance
   $\mathbb{E}_\pi[S] = \mathcal{D}(\pi \parallel \mu_{\bm{P}} \bm{P}) -
   \mathcal{D}(\pi \parallel \mu_{\bm{P}}) \le 0$.
2. **Entropy rate and mutual information**: transition and stationary mutual
   information $i(\pi) = \mathcal{H}(\pi) - h(\pi)$ and the
   coupled identities $\psi(\pi) = \log \kappa - \mathcal{H}(\pi) - h(\pi)$, $\psi(\pi) + i(\pi)
   = \log \kappa - 2 h(\pi)$, and
   $\psi(\pi) - i(\pi) = \log \kappa - 2 \mathcal{H}(\pi)$.
3. **Permutative, circulant, and i.i.d. transition matrices**: row-permutative
   matrices $\bm{P}_{\mathrm{perm}}$ with uniform MaxCal marginal $\mu = |X|^{-1}$, partition
   constant $\kappa = |X| e^{\mathcal{H}(\rho_0)}$, and $\psi(\pi) = \log |X| - \mathcal{H}(\pi)$;
   circulant matrices $\bm{P}_{\mathrm{circ}}$ with $\psi(\pi_{\mathrm{unif}}) = 0$ and
   $i(\pi_{\mathrm{unif}}) = \log N - \mathcal{H}(\rho_0)$; and i.i.d.-row matrices with
   $i(\rho_0) = 0$ and $\psi(\rho_0) = \log |X| - \mathcal{H}(\rho_0)$.
4. **Generic and Maximum-Entropy Random Walks**: Generic Random Walks (GRW) with
   $h(x) = \log d(x)$, $\mathrm{PP}(x) = d(x)$, $\mu = \pi_{\mathrm{GRW}}$, and
   $\psi(\pi_{\mathrm{GRW}}) = 0$; Maximum-Entropy Random Walks (MERW) with
   $\bm{P}_{\mathrm{MERW}}(x, y) = \frac{A(x, y)}{\lambda} \frac{v(y)}{v(x)}$ and
   $\pi_{\mathrm{MERW}}(x) = v(x)^2$, equiprobability of $L$-step walks, state conditional entropy
   $h(x)$, entropy rate $h(\pi_{\mathrm{MERW}}) = \log \lambda$, conditional perplexity
   $\mathrm{PP}(\pi_{\mathrm{MERW}}) = \lambda$, information formula
   $\psi(\pi_{\mathrm{MERW}}) = \log \kappa - \log \lambda + 2 \sum_x v(x)^2 \log v(x)$, and
   regular graph coincidence $\bm{P}_{\mathrm{MERW}} = \bm{P}_{\mathrm{GRW}}$.

## Main declarations

- `Papers.arxiv_2605_12536.inPerplexity`, `Papers.arxiv_2605_12536.balanceFactor`,
  `Papers.arxiv_2605_12536.isStationaryMeasure_maxCalInputDist_iff`,
  `Papers.arxiv_2605_12536.discreteKLDiv_outputMarginal_le`,
  `Papers.arxiv_2605_12536.sum_mul_balanceFactor_nonpos`.
- `Papers.arxiv_2605_12536.transitionMutualInfo`,
  `Papers.arxiv_2605_12536.stationaryMutualInfo`,
  `Papers.arxiv_2605_12536.stochasticInfo_add_stationaryMutualInfo`,
  `Papers.arxiv_2605_12536.stochasticInfo_sub_stationaryMutualInfo`.
- `Papers.arxiv_2605_12536.IsPermutativeMatrix`,
  `Papers.arxiv_2605_12536.IsCirculantMatrix`,
  `Papers.arxiv_2605_12536.exists_isCirculantMatrix_fin_three`.
- `Papers.arxiv_2605_12536.adjDegree`, `Papers.arxiv_2605_12536.grwMatrix`,
  `Papers.arxiv_2605_12536.grwStationary`, `Papers.arxiv_2605_12536.merwMatrix`,
  `Papers.arxiv_2605_12536.merwStationary`, `Papers.arxiv_2605_12536.finWalkProb`,
  `Papers.arxiv_2605_12536.stateCondPerplexity_merwMatrix`,
  `Papers.arxiv_2605_12536.regEigenvector`.

## Source correspondence

Corresponds to Sections 6.1–6.2 (`6-complexity/6_complexity.tex`) of `arXiv:2605.12536v1`:
`\label{6_complexity}`, `\label{6.2.4}`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

/-! ### 1. Path-Space Perplexity Balance and Stationary KL Contraction -/

section PathSpaceBalance

variable {X : Type*} [Fintype X]

/-- Incoming perplexity $\mathrm{InPP}(x) = \sum_{\hat{x} \in X} \mathrm{PP}(\hat{x})
\bm{P}(\hat{x}, x)$ of state $x$ under transition matrix $\bm{P}$. -/
def inPerplexity (P : Matrix X X ℝ) (x : X) : ℝ :=
  ∑ xHat : X, stateCondPerplexity P xHat * P xHat x

/-- Unfolding lemma for `inPerplexity`. -/
lemma inPerplexity_def (P : Matrix X X ℝ) (x : X) :
    inPerplexity P x = ∑ xHat : X, stateCondPerplexity P xHat * P xHat x := by rfl

/-- Incoming perplexity is nonnegative when $\bm{P}$ has nonnegative entries. -/
theorem inPerplexity_nonneg {P : Matrix X X ℝ} (hP : ∀ x y, 0 ≤ P x y) (x : X) :
    0 ≤ inPerplexity P x :=
  Finset.sum_nonneg fun xHat _ ↦ mul_nonneg (stateCondPerplexity_pos P xHat).le (hP xHat x)

/-- Incoming perplexity factors as
$\mathrm{InPP}(x) = \kappa(\bm{P}) \cdot (\mu_{\bm{P}} \bm{P})(x)$. -/
theorem inPerplexity_eq_maxCalPartition_mul_outputMarginal (P : Matrix X X ℝ) (x : X) :
    inPerplexity P x = maxCalPartition P * outputMarginal (maxCalInputDist P) P x := by
  have : Nonempty X := ⟨x⟩
  have hκ : maxCalPartition P ≠ 0 := (maxCalPartition_pos P).ne'
  rw [inPerplexity_def, outputMarginal_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xHat _ ↦ ?_
  rw [maxCalInputDist_eq_stateCondPerplexity_div]; field_simp [hκ]

/-- The MaxCal output marginal equals incoming perplexity divided by $\kappa(\bm{P})$:
$(\mu_{\bm{P}} \bm{P})(x) = \mathrm{InPP}(x) / \kappa(\bm{P})$. -/
theorem outputMarginal_maxCalInputDist_eq_inPerplexity_div (P : Matrix X X ℝ) (x : X) :
    outputMarginal (maxCalInputDist P) P x = inPerplexity P x / maxCalPartition P := by
  have : Nonempty X := ⟨x⟩
  rw [inPerplexity_eq_maxCalPartition_mul_outputMarginal,
    mul_div_cancel_left₀ _ (maxCalPartition_pos P).ne']

/-- Incoming perplexity at $x$ is positive if and only if $(\mu_{\bm{P}} \bm{P})(x) > 0$. -/
theorem inPerplexity_pos_iff (P : Matrix X X ℝ) (x : X) :
    0 < inPerplexity P x ↔ 0 < outputMarginal (maxCalInputDist P) P x := by
  have : Nonempty X := ⟨x⟩
  rw [inPerplexity_eq_maxCalPartition_mul_outputMarginal]
  exact mul_pos_iff_of_pos_left (maxCalPartition_pos P)

/-- Total incoming perplexity over all states equals the MaxCal partition constant $\kappa(\bm{P})$
when $\bm{P}$ is row-stochastic. -/
theorem sum_inPerplexity {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) :
    ∑ x : X, inPerplexity P x = maxCalPartition P := by
  simp_rw [inPerplexity_def]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP.row_sum, mul_one, ← maxCalPartition_eq_sum_stateCondPerplexity]

/-- **Perplexity balance theorem**: the MaxCal input marginal $\mu_{\bm{P}}$
is stationary for $\bm{P}$ ($\mu_{\bm{P}} \bm{P} = \mu_{\bm{P}}$) if and only if outgoing and
incoming perplexities balance at every state:
$\forall x \in X,\; \mathrm{PP}(x) = \mathrm{InPP}(x)$. -/
theorem isStationaryMeasure_maxCalInputDist_iff (P : Matrix X X ℝ) :
    IsStationaryMeasure P (maxCalInputDist P) ↔
      ∀ x : X, stateCondPerplexity P x = inPerplexity P x := by
  rw [isStationaryMeasure_iff, ← outputMarginal_eq_vecMul, funext_iff]
  refine forall_congr' fun x ↦ ?_
  have : Nonempty X := ⟨x⟩
  have hκ : maxCalPartition P ≠ 0 := (maxCalPartition_pos P).ne'
  rw [outputMarginal_maxCalInputDist_eq_inPerplexity_div,
    maxCalInputDist_eq_stateCondPerplexity_div, div_left_inj₀ hκ, eq_comm]

/-- If a stationary distribution $\pi$ of $\bm{P}$ coincides with the MaxCal input marginal
$\mu_{\bm{P}}$, then $\mathrm{PP}(x) = \mathrm{InPP}(x)$ for every state $x \in X$. -/
theorem stateCondPerplexity_eq_inPerplexity_of_eq_maxCalInputDist {π : X → ℝ} {P : Matrix X X ℝ}
    (hstat : IsStationaryMeasure P π) (hπμ : π = maxCalInputDist P) (x : X) :
    stateCondPerplexity P x = inPerplexity P x := by
  rw [hπμ] at hstat
  exact (isStationaryMeasure_maxCalInputDist_iff P).mp hstat x

/-- The logarithmic perplexity balance factor $S(x) = \log \mathrm{PP}(x) - \log \mathrm{InPP}(x)$
quantifying the effective branching difference between outgoing and incoming paths at state $x$. -/
def balanceFactor (P : Matrix X X ℝ) (x : X) : ℝ :=
  if 0 < inPerplexity P x then
    Real.log (stateCondPerplexity P x) - Real.log (inPerplexity P x)
  else 0

/-- Unfolding lemma for `balanceFactor`. -/
lemma balanceFactor_def (P : Matrix X X ℝ) (x : X) :
    balanceFactor P x =
      if 0 < inPerplexity P x then
        Real.log (stateCondPerplexity P x) - Real.log (inPerplexity P x)
      else 0 := by rfl

/-- Expression of `balanceFactor` in terms of row conditional entropy and log perplexity ratio when
$\mathrm{InPP}(x) > 0$: $S(x) = h(x) - \log \mathrm{InPP}(x) =
\log(\mathrm{PP}(x) / \mathrm{InPP}(x))$. -/
theorem balanceFactor_eq_rowCondEntropy_sub_log (P : Matrix X X ℝ) (x : X)
    (hIn : 0 < inPerplexity P x) :
    balanceFactor P x = rowCondEntropy P x - Real.log (inPerplexity P x) ∧
      balanceFactor P x = Real.log (stateCondPerplexity P x / inPerplexity P x) := by
  refine ⟨by rw [balanceFactor_def, ite_eq_left hIn, log_stateCondPerplexity], ?_⟩
  rw [balanceFactor_def, ite_eq_left hIn, Real.log_div (stateCondPerplexity_pos P x).ne' hIn.ne']

/-- When $\mathrm{InPP}(x) > 0$, the balance factor equals the log-ratio of MaxCal input and
output marginals: $S(x) = \log \mu_{\bm{P}}(x) - \log((\mu_{\bm{P}} \bm{P})(x))$. -/
theorem balanceFactor_eq_log_maxCalInputDist_sub (P : Matrix X X ℝ) (x : X)
    (hIn : 0 < inPerplexity P x) :
    balanceFactor P x =
      Real.log (maxCalInputDist P x) - Real.log (outputMarginal (maxCalInputDist P) P x) := by
  have : Nonempty X := ⟨x⟩
  have hout : 0 < outputMarginal (maxCalInputDist P) P x := (inPerplexity_pos_iff P x).mp hIn
  rw [(balanceFactor_eq_rowCondEntropy_sub_log P x hIn).1,
    inPerplexity_eq_maxCalPartition_mul_outputMarginal,
    Real.log_mul (maxCalPartition_pos P).ne' hout.ne', log_maxCalInputDist]
  ring

/-- When $\mathrm{InPP}(x) > 0$, $S(x) = 0$ if and only if $\mathrm{PP}(x) = \mathrm{InPP}(x)$. -/
theorem balanceFactor_eq_zero_iff (P : Matrix X X ℝ) (x : X) (hIn : 0 < inPerplexity P x) :
    balanceFactor P x = 0 ↔ stateCondPerplexity P x = inPerplexity P x := by
  rw [balanceFactor_def, ite_eq_left hIn, sub_eq_zero]
  exact Real.log_injOn_pos.eq_iff (stateCondPerplexity_pos P x) hIn

/-- When $\mathrm{InPP}(x) > 0$, state $x$ is a *shrinking state* ($S(x) < 0$) if and only if
$\mathrm{PP}(x) < \mathrm{InPP}(x)$. -/
theorem balanceFactor_neg_iff (P : Matrix X X ℝ) (x : X) (hIn : 0 < inPerplexity P x) :
    balanceFactor P x < 0 ↔ stateCondPerplexity P x < inPerplexity P x := by
  rw [balanceFactor_def, ite_eq_left hIn, sub_lt_zero,
    Real.log_lt_log_iff (stateCondPerplexity_pos P x) hIn]

/-- When $\mathrm{InPP}(x) > 0$, state $x$ is a *growing (dissipative) state* ($S(x) > 0$) if and
only if $\mathrm{InPP}(x) < \mathrm{PP}(x)$. -/
theorem balanceFactor_pos_iff (P : Matrix X X ℝ) (x : X) (hIn : 0 < inPerplexity P x) :
    0 < balanceFactor P x ↔ inPerplexity P x < stateCondPerplexity P x := by
  rw [balanceFactor_def, ite_eq_left hIn, sub_pos,
    Real.log_lt_log_iff hIn (stateCondPerplexity_pos P x)]

/-- **Expected balance identity**: for any nonnegative distribution $\pi$ on $X$ and transition
matrix $\bm{P}$ with $\forall x,\; \mathrm{InPP}(x) > 0$,
$\sum_{x \in X} \pi(x) S(x) = \mathcal{D}(\pi \parallel \mu_{\bm{P}} \bm{P}) -
\mathcal{D}(\pi \parallel \mu_{\bm{P}})$. -/
theorem sum_mul_balanceFactor_eq_discreteKLDiv_sub {π : X → ℝ} (P : Matrix X X ℝ)
    (hπ : ∀ x, 0 ≤ π x) (hIn : ∀ x : X, 0 < inPerplexity P x) :
    ∑ x : X, π x * balanceFactor P x =
      discreteKLDiv π (outputMarginal (maxCalInputDist P) P) -
        discreteKLDiv π (maxCalInputDist P) := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have : Nonempty X := ⟨x⟩
  by_cases hπx : π x = 0
  · simp [hπx]
  · have hπx_pos : 0 < π x := lt_of_le_of_ne (hπ x) (Ne.symm hπx)
    have hout : 0 < outputMarginal (maxCalInputDist P) P x := (inPerplexity_pos_iff P x).mp (hIn x)
    rw [balanceFactor_eq_log_maxCalInputDist_sub P x (hIn x),
      Real.log_div hπx_pos.ne' hout.ne', Real.log_div hπx_pos.ne' (maxCalInputDist_ne_zero P x)]
    ring

/-- **Discrete Markov data processing inequality for KL divergence**: for any nonnegative vector
$p$, strictly positive vector $q$ on $X$, and row-stochastic transition matrix $\bm{P}$ with
$q \bm{P} > 0$, $\mathcal{D}(p \bm{P} \parallel q \bm{P}) \le \mathcal{D}(p \parallel q)$. -/
theorem discreteKLDiv_outputMarginal_le {Y : Type*} [Fintype Y] {p q : X → ℝ} {P : Matrix X Y ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hP : IsStochasticMatrix P)
    (hqP : ∀ y, 0 < outputMarginal q P y) :
    discreteKLDiv (outputMarginal p P) (outputMarginal q P) ≤ discreteKLDiv p q := by
  classical
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  have hcol : ∀ y : Y,
      outputMarginal p P y * Real.log (outputMarginal p P y / outputMarginal q P y) ≤
        ∑ x : X, p x * P x y * Real.log (p x / q x) := fun y ↦ by
    let s : Finset X := Finset.univ.filter fun x ↦ 0 < P x y
    have hP_zero : ∀ x ∉ s, P x y = 0 := fun x hx ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact le_antisymm hx (hP.nonneg x y)
    have hsum_p : outputMarginal p P y = ∑ x ∈ s, p x * P x y := by
      rw [outputMarginal_apply, ← Finset.sum_subset (Finset.subset_univ s)]
      intro x _ hx; simp [hP_zero x hx]
    have hsum_q : outputMarginal q P y = ∑ x ∈ s, q x * P x y := by
      rw [outputMarginal_apply, ← Finset.sum_subset (Finset.subset_univ s)]
      intro x _ hx; simp [hP_zero x hx]
    have hs : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : outputMarginal q P y = 0 := by rw [hsum_q, hne, Finset.sum_empty]
      exact (hqP y).ne' h0
    have hlogsum := InformationTheory.sum_mul_log_div_le hs
      (a := fun x ↦ p x * P x y) (b := fun x ↦ q x * P x y)
      (fun x hx ↦ mul_nonneg (hp x) (Finset.mem_filter.mp hx).2.le)
      (fun x hx ↦ mul_pos (hq x) (Finset.mem_filter.mp hx).2)
    rw [← hsum_p, ← hsum_q] at hlogsum
    refine hlogsum.trans_eq ?_
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [mul_div_mul_right (p x) (q x) (Finset.mem_filter.mp hx).2.ne']
    · intro x _ hx; simp [hP_zero x hx]
  refine (Finset.sum_le_sum fun y _ ↦ hcol y).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hfactor : (∑ y : Y, p x * P x y * Real.log (p x / q x)) =
      p x * Real.log (p x / q x) * ∑ y : Y, P x y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hfactor, hP.row_sum x, mul_one]

/-- For a nonnegative stationary measure $\pi$ of $\bm{P}$, the expected balance factor satisfies
$\sum_{x \in X} \pi(x) S(x) = \mathcal{D}(\pi \bm{P} \parallel \mu_{\bm{P}} \bm{P}) -
\mathcal{D}(\pi \parallel \mu_{\bm{P}})$. -/
theorem sum_mul_balanceFactor_eq_of_isStationaryMeasure {π : X → ℝ} {P : Matrix X X ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hstat : IsStationaryMeasure P π)
    (hIn : ∀ x : X, 0 < inPerplexity P x) :
    ∑ x : X, π x * balanceFactor P x =
      discreteKLDiv (outputMarginal π P) (outputMarginal (maxCalInputDist P) P) -
        discreteKLDiv π (maxCalInputDist P) := by
  rw [outputMarginal_eq_self_of_isStationaryMeasure hstat]
  exact sum_mul_balanceFactor_eq_discreteKLDiv_sub P hπ hIn

/-- **Stationary balance non-positivity theorem** (`6_complexity.tex:112-114`): for any nonnegative
stationary distribution $\pi$ of a row-stochastic matrix $\bm{P}$ with
$\forall x,\; \mathrm{InPP}(x) > 0$, the expected balance factor is non-positive:
$\sum_{x \in X} \pi(x) S(x) \le 0$. -/
theorem sum_mul_balanceFactor_nonpos {π : X → ℝ} {P : Matrix X X ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hIn : ∀ x : X, 0 < inPerplexity P x) :
    ∑ x : X, π x * balanceFactor P x ≤ 0 := by
  by_cases hX : Nonempty X
  · rw [sum_mul_balanceFactor_eq_of_isStationaryMeasure hπ hstat hIn, sub_nonpos]
    exact discreteKLDiv_outputMarginal_le hπ (maxCalInputDist_pos P) hP
      fun y ↦ (inPerplexity_pos_iff P y).mp (hIn y)
  · have : IsEmpty X := not_nonempty_iff.mp hX; simp

end PathSpaceBalance

/-! ### 2. Entropy Rate, Mutual Information, and Information Identities -/

section EntropyRateAndMutualInfo

variable {X : Type*} [Fintype X]

/-- Single-step transition mutual information $\mathcal{I}^\rho(\bm{X}^t; \bm{X}^{t+1}) =
\mathcal{H}(\rho \bm{P}) - h(\rho)$ of a transition network $\bm{P}$ under input distribution
$\rho$. -/
def transitionMutualInfo (ρ : X → ℝ) (P : Matrix X X ℝ) : ℝ :=
  finiteShannonEntropy (outputMarginal ρ P) - condPathEntropy ρ P

/-- Unfolding lemma for `transitionMutualInfo`. -/
lemma transitionMutualInfo_def (ρ : X → ℝ) (P : Matrix X X ℝ) :
    transitionMutualInfo ρ P =
      finiteShannonEntropy (outputMarginal ρ P) - condPathEntropy ρ P := by rfl

/-- Standard joint-entropy identity $\mathcal{I}^\rho(\bm{X}^t; \bm{X}^{t+1}) =
\mathcal{H}(\rho) + \mathcal{H}(\rho \bm{P}) - \mathcal{H}^\rho(\mathcal{G})$ for a nonnegative
input distribution $\rho$ and row-stochastic matrix $\bm{P}$. -/
theorem transitionMutualInfo_eq_add_sub_pathEntropy {ρ : X → ℝ} {P : Matrix X X ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hP : IsStochasticMatrix P) :
    transitionMutualInfo ρ P =
      finiteShannonEntropy ρ + finiteShannonEntropy (outputMarginal ρ P) - pathEntropy ρ P := by
  rw [transitionMutualInfo_def, pathEntropy_eq_add hρ hP]; ring

/-- Conditional path entropy $h(\rho)$ never exceeds the output marginal entropy
$\mathcal{H}(\rho \bm{P})$ when $\rho$ is a probability distribution and $\bm{P}$ is
row-stochastic. -/
theorem condPathEntropy_le_finiteShannonEntropy_outputMarginal {ρ : X → ℝ} {P : Matrix X X ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    condPathEntropy ρ P ≤ finiteShannonEntropy (outputMarginal ρ P) := by
  rw [condPathEntropy_def, finiteShannonEntropy_eq_sum_negMulLog]
  simp_rw [rowCondEntropy_def, finiteShannonEntropy_eq_sum_negMulLog, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hle := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := ρ) (p := fun x ↦ P x y)
    (fun x _ ↦ hρ.nonneg x) hρ.sum_eq_one (fun x _ ↦ hP.nonneg x y)
  simpa [smul_eq_mul, outputMarginal_apply] using hle

/-- Single-step transition mutual information is nonnegative for every input probability
distribution $\rho$ and row-stochastic matrix $\bm{P}$. -/
theorem transitionMutualInfo_nonneg {ρ : X → ℝ} {P : Matrix X X ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    0 ≤ transitionMutualInfo ρ P :=
  sub_nonneg.mpr (condPathEntropy_le_finiteShannonEntropy_outputMarginal hρ hP)

/-- Stationary mutual information $i(\pi) = \mathcal{H}(\pi) - h(\pi)$ of a transition matrix
$\bm{P}$ under distribution $\pi$. -/
def stationaryMutualInfo (π : X → ℝ) (P : Matrix X X ℝ) : ℝ :=
  finiteShannonEntropy π - condPathEntropy π P

/-- Unfolding lemma for `stationaryMutualInfo`. -/
lemma stationaryMutualInfo_def (π : X → ℝ) (P : Matrix X X ℝ) :
    stationaryMutualInfo π P = finiteShannonEntropy π - condPathEntropy π P := by rfl

/-- When $\pi$ is a stationary measure of $\bm{P}$ ($\pi \bm{P} = \pi$), single-step transition
mutual information coincides with `stationaryMutualInfo π P`. -/
theorem transitionMutualInfo_eq_stationaryMutualInfo_of_isStationaryMeasure
    {π : X → ℝ} {P : Matrix X X ℝ} (hstat : IsStationaryMeasure P π) :
    transitionMutualInfo π P = stationaryMutualInfo π P := by
  rw [transitionMutualInfo_def, stationaryMutualInfo_def,
    outputMarginal_eq_self_of_isStationaryMeasure hstat]

/-- Stationary mutual information $i(\pi)$ is nonnegative for any stationary probability
distribution $\pi$ of a row-stochastic matrix $\bm{P}$. -/
theorem stationaryMutualInfo_nonneg {π : X → ℝ} {P : Matrix X X ℝ}
    (hπ : IsProbDist π) (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) :
    0 ≤ stationaryMutualInfo π P := by
  rw [← transitionMutualInfo_eq_stationaryMutualInfo_of_isStationaryMeasure hstat]
  exact transitionMutualInfo_nonneg hπ hP

/-- Stationary mutual information $i(\pi)$ is bounded above by the marginal entropy
$\mathcal{H}(\pi)$. -/
theorem stationaryMutualInfo_le_finiteShannonEntropy {π : X → ℝ} {P : Matrix X X ℝ}
    (hπ : IsProbDist π) (hP : IsStochasticMatrix P) :
    stationaryMutualInfo π P ≤ finiteShannonEntropy π := by
  rw [stationaryMutualInfo_def]; linarith [condPathEntropy_nonneg hπ hP]

/-- Stationary mutual information $i(\pi)$ is bounded above by $\log |X|$. -/
theorem stationaryMutualInfo_le_log_card {π : X → ℝ} {P : Matrix X X ℝ}
    (hπ : IsProbDist π) (hP : IsStochasticMatrix P) :
    stationaryMutualInfo π P ≤ Real.log (Fintype.card X) :=
  (stationaryMutualInfo_le_finiteShannonEntropy hπ hP).trans (finiteShannonEntropy_le_log_card hπ)

/-- **Coupled information-entropy rate sum identity** (`6_complexity.tex:156`, Eq 6.5): for a
nonnegative distribution $\pi$ and row-stochastic matrix $\bm{P}$,
$\psi(\pi) + i(\pi) = \log \kappa(\bm{P}) - 2 h(\pi)$. -/
theorem stochasticInfo_add_stationaryMutualInfo [Nonempty X] {π : X → ℝ} {P : Matrix X X ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hP : IsStochasticMatrix P) :
    stochasticInfo π P + stationaryMutualInfo π P =
      Real.log (maxCalPartition P) - 2 * condPathEntropy π P := by
  rw [stochasticInfo_eq_log_sub hπ hP, stationaryMutualInfo_def]; ring

/-- **Coupled information-marginal entropy difference identity** (`6_complexity.tex:164`, Eq 6.6):
for a nonnegative distribution $\pi$ and row-stochastic matrix $\bm{P}$,
$\psi(\pi) - i(\pi) = \log \kappa(\bm{P}) - 2 \mathcal{H}(\pi)$. -/
theorem stochasticInfo_sub_stationaryMutualInfo [Nonempty X] {π : X → ℝ} {P : Matrix X X ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hP : IsStochasticMatrix P) :
    stochasticInfo π P - stationaryMutualInfo π P =
      Real.log (maxCalPartition P) - 2 * finiteShannonEntropy π := by
  rw [stochasticInfo_eq_log_sub hπ hP, stationaryMutualInfo_def]; ring

end EntropyRateAndMutualInfo

/-! ### 3. Stochastic Permutative, Circulant, and I.I.D. Transition Matrices -/

section PermutativeAndCirculant

/-- A square matrix $\bm{P}$ is *permutative* with row profile $\rho_0 : X \to \mathbb{R}$ if every
row $\bm{P}(x, \cdot)$ is a permutation of $\rho_0$ (`6_complexity.tex:193-205`, Eq 6.7). -/
@[expose]
def IsPermutativeMatrix {X : Type*} (P : Matrix X X ℝ) (ρ₀ : X → ℝ) : Prop :=
  ∀ x : X, ∃ σ : Equiv.Perm X, P x = ρ₀ ∘ σ

/-- Unfolding lemma for `IsPermutativeMatrix`. -/
lemma isPermutativeMatrix_def {X : Type*} (P : Matrix X X ℝ) (ρ₀ : X → ℝ) :
    IsPermutativeMatrix P ρ₀ = (∀ x : X, ∃ σ : Equiv.Perm X, P x = ρ₀ ∘ σ) := by rfl

section Permutative

variable {X : Type*} [Fintype X] {P : Matrix X X ℝ} {ρ₀ : X → ℝ}

/-- A permutative matrix whose row profile $\rho_0$ is a probability distribution is
row-stochastic. -/
theorem IsPermutativeMatrix.isStochasticMatrix (hperm : IsPermutativeMatrix P ρ₀)
    (hρ₀ : IsProbDist ρ₀) :
    IsStochasticMatrix P := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := hperm x
    rw [congrFun hσ y]; exact hρ₀.nonneg (σ y)
  · obtain ⟨σ, hσ⟩ := hperm x
    rw [hσ, Function.comp_def, Equiv.sum_comp σ ρ₀]; exact hρ₀.sum_eq_one

/-- Every row of a permutative matrix with profile $\rho_0$ has conditional entropy
$h(x) = \mathcal{H}(\rho_0)$. -/
theorem IsPermutativeMatrix.rowCondEntropy_eq (hperm : IsPermutativeMatrix P ρ₀) (x : X) :
    rowCondEntropy P x = finiteShannonEntropy ρ₀ := by
  obtain ⟨σ, hσ⟩ := hperm x
  rw [rowCondEntropy_def, hσ, finiteShannonEntropy_comp_equiv]

/-- Every state of a permutative matrix with profile $\rho_0$ has conditional perplexity
$\mathrm{PP}(x) = \mathrm{Perp}(\rho_0)$. -/
theorem IsPermutativeMatrix.stateCondPerplexity_eq (hperm : IsPermutativeMatrix P ρ₀) (x : X) :
    stateCondPerplexity P x = perplexity ρ₀ := by
  rw [stateCondPerplexity_def, hperm.rowCondEntropy_eq x, perplexity_def]

/-- For a permutative matrix with profile $\rho_0$ and any probability distribution $\rho$, the
conditional path entropy is $h(\rho) = \mathcal{H}(\rho_0)$. -/
theorem IsPermutativeMatrix.condPathEntropy_eq (hperm : IsPermutativeMatrix P ρ₀)
    {ρ : X → ℝ} (hρ : IsProbDist ρ) :
    condPathEntropy ρ P = finiteShannonEntropy ρ₀ := by
  rw [condPathEntropy_def]
  simp_rw [hperm.rowCondEntropy_eq, ← Finset.sum_mul, hρ.sum_eq_one, one_mul]

/-- The MaxCal partition constant of a permutative matrix with profile $\rho_0$ is
$\kappa(\bm{P}) = |X| e^{\mathcal{H}(\rho_0)}$ (`6_complexity.tex:221`). -/
theorem IsPermutativeMatrix.maxCalPartition_eq (hperm : IsPermutativeMatrix P ρ₀) :
    maxCalPartition P = (Fintype.card X : ℝ) * Real.exp (finiteShannonEntropy ρ₀) := by
  rw [maxCalPartition_def]
  simp_rw [hperm.rowCondEntropy_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The MaxCal partition constant of a permutative matrix equals
$|X| \cdot \mathrm{Perp}(\rho_0)$. -/
theorem IsPermutativeMatrix.maxCalPartition_eq_card_mul_perplexity
    (hperm : IsPermutativeMatrix P ρ₀) :
    maxCalPartition P = (Fintype.card X : ℝ) * perplexity ρ₀ :=
  hperm.maxCalPartition_eq

/-- The MaxCal input marginal of a permutative matrix on a nonempty finite state space $X$ is the
uniform distribution $\mu_{\bm{P}}(x) = |X|^{-1}$ (`6_complexity.tex:220`). -/
theorem IsPermutativeMatrix.maxCalInputDist_eq_uniform [Nonempty X]
    (hperm : IsPermutativeMatrix P ρ₀) (x : X) :
    maxCalInputDist P x = (Fintype.card X : ℝ)⁻¹ := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hexp : Real.exp (finiteShannonEntropy ρ₀) ≠ 0 := (Real.exp_pos _).ne'
  rw [maxCalInputDist_apply, hperm.rowCondEntropy_eq x, hperm.maxCalPartition_eq]
  field_simp [hcard, hexp]

/-- The Shannon entropy of the MaxCal input marginal of a permutative matrix equals $\log |X|$. -/
theorem IsPermutativeMatrix.finiteShannonEntropy_maxCalInputDist [Nonempty X]
    (hperm : IsPermutativeMatrix P ρ₀) :
    finiteShannonEntropy (maxCalInputDist P) = Real.log (Fintype.card X) :=
  (finiteShannonEntropy_eq_log_card_iff (isProbDist_maxCalInputDist P)).mpr
    hperm.maxCalInputDist_eq_uniform

/-- For a permutative matrix with probability profile $\rho_0$ and any probability distribution
$\pi$, the MaxCal deviation is $\psi(\pi, \bm{P}) = \log |X| - \mathcal{H}(\pi)$
(`6_complexity.tex:221`). -/
theorem IsPermutativeMatrix.stochasticInfo_eq_log_card_sub [Nonempty X]
    (hperm : IsPermutativeMatrix P ρ₀) (hρ₀ : IsProbDist ρ₀) {π : X → ℝ} (hπ : IsProbDist π) :
    stochasticInfo π P = Real.log (Fintype.card X) - finiteShannonEntropy π := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [stochasticInfo_eq_log_sub hπ.nonneg (hperm.isStochasticMatrix hρ₀), hperm.maxCalPartition_eq,
    hperm.condPathEntropy_eq hπ, Real.log_mul hcard (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- For a permutative matrix with probability profile $\rho_0$ and any probability distribution
$\pi$, $\psi(\pi, \bm{P}) = \mathcal{H}(\mu_{\bm{P}}) - \mathcal{H}(\pi)$
(`6_complexity.tex:221`). -/
theorem IsPermutativeMatrix.stochasticInfo_eq_finiteShannonEntropy_sub [Nonempty X]
    (hperm : IsPermutativeMatrix P ρ₀) (hρ₀ : IsProbDist ρ₀) {π : X → ℝ} (hπ : IsProbDist π) :
    stochasticInfo π P =
      finiteShannonEntropy (maxCalInputDist P) - finiteShannonEntropy π := by
  rw [hperm.stochasticInfo_eq_log_card_sub hρ₀ hπ, hperm.finiteShannonEntropy_maxCalInputDist]

end Permutative

/-- A matrix $\bm{P} \in \mathbb{R}^{N \times N}$ is *circulant* with first-row profile
$\rho_0 : \mathrm{Fin}\;N \to \mathbb{R}$ if $\bm{P}_{i, j} = \rho_0(j - i)$ for all $i, j$
(`6_complexity.tex:194-217`, Eq 6.7). -/
def IsCirculantMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (ρ₀ : Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, P i j = ρ₀ (j - i)

/-- Unfolding lemma for `IsCirculantMatrix`. -/
lemma isCirculantMatrix_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (ρ₀ : Fin N → ℝ) :
    IsCirculantMatrix P ρ₀ = (∀ i j : Fin N, P i j = ρ₀ (j - i)) := by rfl

section Circulant

variable {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} {ρ₀ : Fin N → ℝ}

/-- Every circulant matrix is permutative with row profile $\rho_0$. -/
theorem IsCirculantMatrix.isPermutativeMatrix (hcirc : IsCirculantMatrix P ρ₀) :
    IsPermutativeMatrix P ρ₀ := fun i ↦ by
  have : NeZero N := ⟨i.pos.ne'⟩
  exact ⟨Equiv.subRight i, funext fun j ↦ hcirc i j⟩

/-- Every column sum of a circulant matrix equals $\sum_k \rho_0(k)$. -/
theorem IsCirculantMatrix.col_sum (hcirc : IsCirculantMatrix P ρ₀) (j : Fin N) :
    ∑ i : Fin N, P i j = ∑ k : Fin N, ρ₀ k := by
  have : NeZero N := ⟨j.pos.ne'⟩
  simp_rw [hcirc _ j]; exact Equiv.sum_comp (Equiv.subLeft j) ρ₀

/-- A circulant matrix with probability profile $\rho_0$ is doubly stochastic: both $\bm{P}$ and
$\bm{P}^\top$ are row-stochastic. -/
theorem IsCirculantMatrix.isStochasticMatrix_transpose (hcirc : IsCirculantMatrix P ρ₀)
    (hρ₀ : IsProbDist ρ₀) :
    IsStochasticMatrix P.transpose := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun j i ↦ (hcirc.isPermutativeMatrix.isStochasticMatrix hρ₀).nonneg i j, fun j ↦ ?_⟩
  simp only [Matrix.transpose_apply]; rw [hcirc.col_sum j, hρ₀.sum_eq_one]

/-- The uniform distribution $\pi_{\mathrm{unif}}(i) = N^{-1}$ on $\mathrm{Fin}\;N$ ($N > 0$) is a
probability distribution. -/
theorem isProbDist_uniform_fin [NeZero N] :
    IsProbDist (fun _ : Fin N ↦ (N : ℝ)⁻¹) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ (inv_pos.mpr hN).le, ?_⟩
  simp [Finset.sum_const, mul_inv_cancel₀ hN.ne']

/-- The uniform distribution $\pi_{\mathrm{unif}}(i) = N^{-1}$ is a stationary measure of any
circulant matrix with probability profile $\rho_0$ (`6_complexity.tex:225`). -/
theorem IsCirculantMatrix.isStationaryMeasure_uniform (hcirc : IsCirculantMatrix P ρ₀)
    (hρ₀ : IsProbDist ρ₀) :
    IsStationaryMeasure P (fun _ : Fin N ↦ (N : ℝ)⁻¹) := by
  rw [isStationaryMeasure_iff, ← outputMarginal_eq_vecMul]
  ext j; rw [outputMarginal_apply, ← Finset.mul_sum, hcirc.col_sum j, hρ₀.sum_eq_one, mul_one]

/-- For a circulant matrix on $\mathrm{Fin}\;N$ ($N > 0$), the uniform stationary distribution
$\pi_{\mathrm{unif}}$ coincides with the MaxCal input marginal $\mu_{\bm{P}}$. -/
theorem IsCirculantMatrix.maxCalInputDist_eq_uniform [NeZero N] (hcirc : IsCirculantMatrix P ρ₀) :
    maxCalInputDist P = fun _ : Fin N ↦ (N : ℝ)⁻¹ := by
  ext i; simpa [Fintype.card_fin] using hcirc.isPermutativeMatrix.maxCalInputDist_eq_uniform i

/-- A circulant matrix with probability profile $\rho_0$ produces zero MaxCal deviation at its
uniform stationary distribution: $\psi(\pi_{\mathrm{unif}}, \bm{P}_{\mathrm{circ}}) = 0$
(`6_complexity.tex:225`). -/
theorem IsCirculantMatrix.stochasticInfo_uniform [NeZero N] (hcirc : IsCirculantMatrix P ρ₀)
    (hρ₀ : IsProbDist ρ₀) :
    stochasticInfo (fun _ : Fin N ↦ (N : ℝ)⁻¹) P = 0 := by
  rw [(stochasticInfo_eq_zero_iff isProbDist_uniform_fin
    (hcirc.isPermutativeMatrix.isStochasticMatrix hρ₀)).mpr
    hcirc.maxCalInputDist_eq_uniform.symm]

/-- For a circulant matrix with probability profile $\rho_0$, the stationary mutual information at
$\pi_{\mathrm{unif}}$ is $i(\pi_{\mathrm{unif}}) = \log N - \mathcal{H}(\rho_0)$
(`6_complexity.tex:226`). -/
theorem IsCirculantMatrix.stationaryMutualInfo_uniform [NeZero N]
    (hcirc : IsCirculantMatrix P ρ₀) :
    stationaryMutualInfo (fun _ : Fin N ↦ (N : ℝ)⁻¹) P =
      Real.log N - finiteShannonEntropy ρ₀ := by
  have hH : finiteShannonEntropy (fun _ : Fin N ↦ (N : ℝ)⁻¹) = Real.log N := by
    simpa [Fintype.card_fin] using
      (finiteShannonEntropy_eq_log_card_iff (X := Fin N) isProbDist_uniform_fin).mpr
        fun _ ↦ by simp [Fintype.card_fin]
  rw [stationaryMutualInfo_def, hH,
    hcirc.isPermutativeMatrix.condPathEntropy_eq isProbDist_uniform_fin]

/-- The stationary mutual information $i(\pi_{\mathrm{unif}})$ of a circulant matrix vanishes if
and only if the row profile $\rho_0$ is uniform (`6_complexity.tex:227`). -/
theorem IsCirculantMatrix.stationaryMutualInfo_uniform_eq_zero_iff [NeZero N]
    (hcirc : IsCirculantMatrix P ρ₀) (hρ₀ : IsProbDist ρ₀) :
    stationaryMutualInfo (fun _ : Fin N ↦ (N : ℝ)⁻¹) P = 0 ↔
      ∀ i : Fin N, ρ₀ i = (N : ℝ)⁻¹ := by
  rw [hcirc.stationaryMutualInfo_uniform, sub_eq_zero, eq_comm]
  simpa [Fintype.card_fin] using finiteShannonEntropy_eq_log_card_iff hρ₀

/-- When the row profile $\rho_0$ of a circulant matrix has small entropy
$\mathcal{H}(\rho_0) = \epsilon$, its stationary mutual information is
$i(\pi_{\mathrm{unif}}) = \log N - \epsilon$ (`6_complexity.tex:229`). -/
theorem IsCirculantMatrix.stationaryMutualInfo_uniform_of_entropy_eq [NeZero N]
    (hcirc : IsCirculantMatrix P ρ₀) {ε : ℝ} (hε : finiteShannonEntropy ρ₀ = ε) :
    stationaryMutualInfo (fun _ : Fin N ↦ (N : ℝ)⁻¹) P = Real.log N - ε := by
  rw [hcirc.stationaryMutualInfo_uniform, hε]

/-- Unconditional non-degenerate `Fin 3` witness exhibiting a non-uniform circulant transition
matrix whose uniform stationary distribution has strictly positive stationary mutual
information (`6_complexity.tex:225-229`). -/
theorem exists_isCirculantMatrix_fin_three :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (ρ₀ : Fin 3 → ℝ),
      IsCirculantMatrix P ρ₀ ∧
        IsProbDist ρ₀ ∧
        IsStochasticMatrix P ∧
        IsStationaryMeasure P (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) ∧
        0 < stationaryMutualInfo (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) P := by
  let ρ₀ : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let P : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ ρ₀ (j - i)
  have hcirc : IsCirculantMatrix P ρ₀ := fun _ _ ↦ rfl
  have hρ₀ : IsProbDist ρ₀ := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [ρ₀]
    · norm_num [ρ₀, Fin.sum_univ_three]
  have hP : IsStochasticMatrix P := hcirc.isPermutativeMatrix.isStochasticMatrix hρ₀
  have hstat : IsStationaryMeasure P (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) := by
    simpa only [Nat.cast_ofNat] using hcirc.isStationaryMeasure_uniform hρ₀
  have hH_le : finiteShannonEntropy ρ₀ ≤ Real.log 3 := by
    have h := finiteShannonEntropy_le_log_card hρ₀
    rwa [Fintype.card_fin, Nat.cast_ofNat] at h
  have hH_ne : finiteShannonEntropy ρ₀ ≠ Real.log 3 := by
    intro heq
    have hcard : finiteShannonEntropy ρ₀ = Real.log (Fintype.card (Fin 3)) := by
      rw [Fintype.card_fin, Nat.cast_ofNat]
      exact heq
    have h0 := (finiteShannonEntropy_eq_log_card_iff hρ₀).mp hcard 0
    norm_num [ρ₀, Fintype.card_fin] at h0
  have hmi : 0 < stationaryMutualInfo (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) P := by
    have heq : stationaryMutualInfo (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) P =
        Real.log 3 - finiteShannonEntropy ρ₀ := by
      simpa only [Nat.cast_ofNat] using hcirc.stationaryMutualInfo_uniform
    rw [heq]
    exact sub_pos.mpr (lt_of_le_of_ne hH_le hH_ne)
  exact ⟨P, ρ₀, hcirc, hρ₀, hP, hstat, hmi⟩

end Circulant

section IIDRows

/-- The i.i.d.-row transition matrix `stationaryProj ρ₀` ($\bm{P}(x, y) = \rho_0(y)$) is
permutative with row profile $\rho_0$ (`6_complexity.tex:233`). -/
theorem isPermutativeMatrix_stationaryProj {X : Type*} (ρ₀ : X → ℝ) :
    IsPermutativeMatrix (stationaryProj ρ₀) ρ₀ := fun _ ↦ ⟨Equiv.refl X, rfl⟩

variable {X : Type*} [Fintype X]

/-- When $\rho_0$ is a probability distribution, `stationaryProj ρ₀` is row-stochastic. -/
theorem isStochasticMatrix_stationaryProj {ρ₀ : X → ℝ} (hρ₀ : IsProbDist ρ₀) :
    IsStochasticMatrix (stationaryProj ρ₀) :=
  (isPermutativeMatrix_stationaryProj ρ₀).isStochasticMatrix hρ₀

/-- For any probability distribution $\rho_0$, $\rho_0$ is stationary for the i.i.d.-row transition
matrix `stationaryProj ρ₀`. -/
theorem isStationaryMeasure_stationaryProj {ρ₀ : X → ℝ} (hρ₀ : IsProbDist ρ₀) :
    IsStationaryMeasure (stationaryProj ρ₀) ρ₀ := by
  rw [isStationaryMeasure_iff, ← outputMarginal_eq_vecMul]
  ext y; rw [outputMarginal_apply]
  simp_rw [stationaryProj_apply, ← Finset.sum_mul, hρ₀.sum_eq_one, one_mul]

/-- The i.i.d.-row transition matrix `stationaryProj ρ₀` has zero stationary mutual information
$i(\rho_0) = \mathcal{H}(\rho_0) - \mathcal{H}(\rho_0) = 0$ (`6_complexity.tex:234`). -/
theorem stationaryMutualInfo_stationaryProj {ρ₀ : X → ℝ} (hρ₀ : IsProbDist ρ₀) :
    stationaryMutualInfo ρ₀ (stationaryProj ρ₀) = 0 := by
  rw [stationaryMutualInfo_def,
    (isPermutativeMatrix_stationaryProj ρ₀).condPathEntropy_eq hρ₀, sub_self]

/-- The MaxCal deviation of the stationary distribution $\rho_0$ under the i.i.d.-row matrix
`stationaryProj ρ₀` equals $\psi(\rho_0) = \log |X| - \mathcal{H}(\rho_0)$
(`6_complexity.tex:235`). -/
theorem stochasticInfo_stationaryProj [Nonempty X] {ρ₀ : X → ℝ} (hρ₀ : IsProbDist ρ₀) :
    stochasticInfo ρ₀ (stationaryProj ρ₀) =
      Real.log (Fintype.card X) - finiteShannonEntropy ρ₀ :=
  (isPermutativeMatrix_stationaryProj ρ₀).stochasticInfo_eq_log_card_sub hρ₀ hρ₀

end IIDRows

end PermutativeAndCirculant

/-! ### 4. Generic Random Walks (GRW) and Maximum-Entropy Random Walks (MERW) -/

section RandomWalks

variable {X : Type*}

/-- A $\{0, 1\}$-valued matrix has nonnegative entries. -/
theorem adj_nonneg_of_zero_or_one {A : Matrix X X ℝ} (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1)
    (x y : X) : 0 ≤ A x y := by
  rcases hA01 x y with h0 | h1 <;> linarith

/-- Outgoing degree $d(x) = \sum_{y \in X} \bm{A}(x, y)$ of state $x$ in an adjacency matrix
$\bm{A}$ (`6_complexity.tex:252`). -/
def adjDegree [Fintype X] (A : Matrix X X ℝ) (x : X) : ℝ := ∑ y : X, A x y

/-- Unfolding lemma for `adjDegree`. -/
lemma adjDegree_def [Fintype X] (A : Matrix X X ℝ) (x : X) : adjDegree A x = ∑ y : X, A x y := by
  rfl

/-- The Generic Random Walk (GRW) transition probability matrix
$\bm{P}_{\mathrm{GRW}}(x, y) = \bm{A}(x, y) / d(x)$ (`6_complexity.tex:298-310`). -/
def grwMatrix [Fintype X] (A : Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ A x y / adjDegree A x

/-- Unfolding lemma for `grwMatrix`. -/
lemma grwMatrix_def [Fintype X] (A : Matrix X X ℝ) :
    grwMatrix A = Matrix.of fun x y ↦ A x y / adjDegree A x := by rfl

@[simp, grind =]
lemma grwMatrix_apply [Fintype X] (A : Matrix X X ℝ) (x y : X) :
    grwMatrix A x y = A x y / adjDegree A x := by rfl

/-- The Generic Random Walk stationary degree-weighted distribution
$\pi_{\mathrm{GRW}}(x) = d(x) / \sum_{z \in X} d(z)$ (`6_complexity.tex:313-328`). -/
def grwStationary [Fintype X] (A : Matrix X X ℝ) (x : X) : ℝ :=
  adjDegree A x / ∑ z : X, adjDegree A z

/-- Unfolding lemma for `grwStationary`. -/
lemma grwStationary_def [Fintype X] (A : Matrix X X ℝ) :
    grwStationary A = fun x ↦ adjDegree A x / ∑ z : X, adjDegree A z := by rfl

@[simp, grind =]
lemma grwStationary_apply [Fintype X] (A : Matrix X X ℝ) (x : X) :
    grwStationary A x = adjDegree A x / ∑ z : X, adjDegree A z := by rfl

/-- For any nonnegative adjacency matrix $\bm{A}$ with positive vertex degrees, `grwMatrix A` is
row-stochastic. -/
theorem isStochasticMatrix_grwMatrix [Fintype X] {A : Matrix X X ℝ} (hA_nn : ∀ x y, 0 ≤ A x y)
    (hdeg : ∀ x, 0 < adjDegree A x) :
    IsStochasticMatrix (grwMatrix A) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ div_nonneg (hA_nn x y) (hdeg x).le, fun x ↦ ?_⟩
  simp_rw [grwMatrix_apply, ← Finset.sum_div, ← adjDegree_def]
  exact div_self (hdeg x).ne'

/-- On a nonempty finite state space $X$, `grwStationary A` is a valid probability distribution
whenever $\forall x,\; d(x) > 0$. -/
theorem isProbDist_grwStationary [Fintype X] [Nonempty X] {A : Matrix X X ℝ}
    (hdeg : ∀ x, 0 < adjDegree A x) :
    IsProbDist (grwStationary A) := by
  have hsum : 0 < ∑ z : X, adjDegree A z := Finset.sum_pos (fun z _ ↦ hdeg z) Finset.univ_nonempty
  rw [isProbDist_iff]
  refine ⟨fun x ↦ div_nonneg (hdeg x).le hsum.le, ?_⟩
  simp_rw [grwStationary_apply, ← Finset.sum_div]; exact div_self hsum.ne'

/-- Detailed balance for the Generic Random Walk on a symmetric adjacency matrix $\bm{A}$ with
positive degrees:
$\pi_{\mathrm{GRW}}(x) \bm{P}_{\mathrm{GRW}}(x, y) =
\pi_{\mathrm{GRW}}(y) \bm{P}_{\mathrm{GRW}}(y, x)$. -/
theorem grwStationary_detailed_balance [Fintype X] {A : Matrix X X ℝ} (hA_symm : A.IsSymm)
    (hdeg : ∀ x, 0 < adjDegree A x) (x y : X) :
    grwStationary A x * grwMatrix A x y = grwStationary A y * grwMatrix A y x := by
  have hdx : adjDegree A x ≠ 0 := (hdeg x).ne'
  have hdy : adjDegree A y ≠ 0 := (hdeg y).ne'
  have hxy : A x y = A y x := by simpa using congrFun (congrFun hA_symm y) x
  rw [grwStationary_apply, grwMatrix_apply, grwStationary_apply, grwMatrix_apply, hxy]
  field_simp [hdx, hdy]

/-- For a symmetric adjacency matrix $\bm{A}$ with positive degrees, `grwStationary A` is a
stationary measure of `grwMatrix A`. -/
theorem isStationaryMeasure_grwMatrix [Fintype X] {A : Matrix X X ℝ} (hA_symm : A.IsSymm)
    (hdeg : ∀ x, 0 < adjDegree A x) :
    IsStationaryMeasure (grwMatrix A) (grwStationary A) := by
  rw [isStationaryMeasure_iff, ← outputMarginal_eq_vecMul]
  ext y; rw [outputMarginal_apply]
  have hrow : ∑ x : X, grwMatrix A y x = 1 := by
    simp_rw [grwMatrix_apply, ← Finset.sum_div, ← adjDegree_def]; exact div_self (hdeg y).ne'
  simp_rw [grwStationary_detailed_balance hA_symm hdeg _ y, ← Finset.mul_sum, hrow, mul_one]

/-- For a $\{0, 1\}$-valued adjacency matrix $\bm{A}$ with positive degrees, every row of
`grwMatrix A` has conditional Shannon entropy $h(x) = \log d(x)$ (`6_complexity.tex:325`). -/
theorem rowCondEntropy_grwMatrix [Fintype X] {A : Matrix X X ℝ}
    (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hdeg : ∀ x, 0 < adjDegree A x) (x : X) :
    rowCondEntropy (grwMatrix A) x = Real.log (adjDegree A x) := by
  rw [rowCondEntropy_def, finiteShannonEntropy_def]
  have hterm : ∀ y : X,
      grwMatrix A x y * Real.log (grwMatrix A x y) =
        -(A x y / adjDegree A x * Real.log (adjDegree A x)) := fun y ↦ by
    rw [grwMatrix_apply]
    rcases hA01 x y with h0 | h1
    · simp [h0]
    · rw [h1, one_div, Real.log_inv]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul, ← Finset.sum_div,
    ← adjDegree_def, div_self (hdeg x).ne', one_mul]

/-- For a $\{0, 1\}$-valued adjacency matrix $\bm{A}$ with positive degrees, the state conditional
perplexity of `grwMatrix A` equals vertex degree: $\mathrm{PP}(x) = d(x)$
(`6_complexity.tex:325`). -/
theorem stateCondPerplexity_grwMatrix [Fintype X] {A : Matrix X X ℝ}
    (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hdeg : ∀ x, 0 < adjDegree A x) (x : X) :
    stateCondPerplexity (grwMatrix A) x = adjDegree A x := by
  rw [stateCondPerplexity_def, rowCondEntropy_grwMatrix hA01 hdeg x, Real.exp_log (hdeg x)]

/-- The MaxCal partition constant of `grwMatrix A` for a $\{0, 1\}$-valued adjacency matrix with
positive degrees equals the total degree $\kappa(\bm{P}_{\mathrm{GRW}}) = \sum_{x \in X} d(x)$. -/
theorem maxCalPartition_grwMatrix [Fintype X] {A : Matrix X X ℝ}
    (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hdeg : ∀ x, 0 < adjDegree A x) :
    maxCalPartition (grwMatrix A) = ∑ x : X, adjDegree A x := by
  rw [maxCalPartition_eq_sum_stateCondPerplexity]
  exact Finset.sum_congr rfl fun x _ ↦ stateCondPerplexity_grwMatrix hA01 hdeg x

/-- For a $\{0, 1\}$-valued adjacency matrix $\bm{A}$ with positive degrees, the MaxCal input
marginal of `grwMatrix A` coincides with the GRW stationary distribution:
$\mu(\bm{P}_{\mathrm{GRW}}) = \pi_{\mathrm{GRW}}$ (`6_complexity.tex:328-329`). -/
theorem maxCalInputDist_grwMatrix [Fintype X] {A : Matrix X X ℝ}
    (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hdeg : ∀ x, 0 < adjDegree A x) :
    maxCalInputDist (grwMatrix A) = grwStationary A := by
  ext x
  rw [maxCalInputDist_eq_stateCondPerplexity_div, stateCondPerplexity_grwMatrix hA01 hdeg x,
    maxCalPartition_grwMatrix hA01 hdeg, grwStationary_apply]

/-- Generic Random Walks on $\{0, 1\}$-valued graphs with positive degrees produce zero local
MaxCal deviation: $\psi(\pi_{\mathrm{GRW}}, \bm{P}_{\mathrm{GRW}}) = 0$
(`6_complexity.tex:329`). -/
theorem stochasticInfo_grwStationary [Fintype X] [Nonempty X] {A : Matrix X X ℝ}
    (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hdeg : ∀ x, 0 < adjDegree A x) :
    stochasticInfo (grwStationary A) (grwMatrix A) = 0 := by
  rw [(stochasticInfo_eq_zero_iff (isProbDist_grwStationary hdeg)
    (isStochasticMatrix_grwMatrix (adj_nonneg_of_zero_or_one hA01) hdeg)).mpr
    (maxCalInputDist_grwMatrix hA01 hdeg).symm]

/-- For a symmetric $\{0, 1\}$-valued adjacency matrix $\bm{A}$ with positive degrees, incoming
perplexity of `grwMatrix A` equals vertex degree: $\mathrm{InPP}(x) = d(x)$. -/
theorem inPerplexity_grwMatrix [Fintype X] {A : Matrix X X ℝ} (hA_symm : A.IsSymm)
    (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hdeg : ∀ x, 0 < adjDegree A x) (x : X) :
    inPerplexity (grwMatrix A) x = adjDegree A x := by
  have hstat : IsStationaryMeasure (grwMatrix A) (maxCalInputDist (grwMatrix A)) := by
    rw [maxCalInputDist_grwMatrix hA01 hdeg]; exact isStationaryMeasure_grwMatrix hA_symm hdeg
  rw [← (isStationaryMeasure_maxCalInputDist_iff (grwMatrix A)).mp hstat x,
    stateCondPerplexity_grwMatrix hA01 hdeg x]

/-- Every vertex of a symmetric $\{0, 1\}$-valued graph with positive degrees has zero GRW
perplexity balance factor: $S_{\mathrm{GRW}}(x) = 0$. -/
theorem balanceFactor_grwMatrix [Fintype X] {A : Matrix X X ℝ} (hA_symm : A.IsSymm)
    (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hdeg : ∀ x, 0 < adjDegree A x) (x : X) :
    balanceFactor (grwMatrix A) x = 0 := by
  have hIn : 0 < inPerplexity (grwMatrix A) x := by
    rw [inPerplexity_grwMatrix hA_symm hA01 hdeg x]
    exact hdeg x
  rw [balanceFactor_def, ite_eq_left hIn, stateCondPerplexity_grwMatrix hA01 hdeg x,
    inPerplexity_grwMatrix hA_symm hA01 hdeg x, sub_self]

/-- The Maximum-Entropy Random Walk (MERW) transition probability matrix
$\bm{P}_{\mathrm{MERW}}(x, y) = \frac{\bm{A}(x, y)}{\lambda} \cdot \frac{v(y)}{v(x)}$ associated
with adjacency matrix $\bm{A}$, Perron–Frobenius eigenvalue $\lambda$, and positive eigenvector
$v$ (`6_complexity.tex:338-352`, Eq 6.8). -/
@[expose]
def merwMatrix (A : Matrix X X ℝ) (lam : ℝ) (v : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ (A x y / lam) * (v y / v x)

/-- Unfolding lemma for `merwMatrix`. -/
lemma merwMatrix_def (A : Matrix X X ℝ) (lam : ℝ) (v : X → ℝ) :
    merwMatrix A lam v = Matrix.of fun x y ↦ (A x y / lam) * (v y / v x) := by rfl

@[simp, grind =]
lemma merwMatrix_apply (A : Matrix X X ℝ) (lam : ℝ) (v : X → ℝ) (x y : X) :
    merwMatrix A lam v x y = (A x y / lam) * (v y / v x) := by rfl

/-- The Maximum-Entropy Random Walk stationary distribution $\pi_{\mathrm{MERW}}(x) = v(x)^2$
(`6_complexity.tex:354`). -/
def merwStationary (v : X → ℝ) (x : X) : ℝ := (v x) ^ 2

/-- Unfolding lemma for `merwStationary`. -/
lemma merwStationary_def (v : X → ℝ) : merwStationary v = fun x ↦ (v x) ^ 2 := by rfl

@[simp, grind =]
lemma merwStationary_apply (v : X → ℝ) (x : X) : merwStationary v x = (v x) ^ 2 := by rfl

/-- When $\bm{A}$ has nonnegative entries, $\lambda > 0$, $v > 0$, and $\bm{A} v = \lambda v$,
`merwMatrix A lam v` is row-stochastic. -/
theorem isStochasticMatrix_merwMatrix [Fintype X] {A : Matrix X X ℝ} {lam : ℝ} {v : X → ℝ}
    (hA_nn : ∀ x y, 0 ≤ A x y) (hlam : 0 < lam) (hv_pos : ∀ x, 0 < v x)
    (heig : ∀ x, ∑ y : X, A x y * v y = lam * v x) :
    IsStochasticMatrix (merwMatrix A lam v) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ mul_nonneg (div_nonneg (hA_nn x y) hlam.le)
    (div_nonneg (hv_pos y).le (hv_pos x).le), fun x ↦ ?_⟩
  have hterm : ∀ y : X, merwMatrix A lam v x y = (A x y * v y) / (lam * v x) := fun y ↦ by
    rw [merwMatrix_apply]; ring
  simp_rw [hterm, ← Finset.sum_div, heig x]
  exact div_self (mul_pos hlam (hv_pos x)).ne'

/-- When $v$ has unit $\ell^2$ norm ($\sum_x v(x)^2 = 1$), `merwStationary v` is a probability
distribution. -/
theorem isProbDist_merwStationary [Fintype X] {v : X → ℝ} (hv_norm : ∑ x : X, (v x) ^ 2 = 1) :
    IsProbDist (merwStationary v) :=
  isProbDist_iff.mpr ⟨fun x ↦ sq_nonneg (v x), hv_norm⟩

/-- Joint transition weight $\pi_{\mathrm{MERW}}(x) \bm{P}_{\mathrm{MERW}}(x, y) =
\frac{\bm{A}(x, y)}{\lambda} v(x) v(y)$. -/
theorem merwStationary_mul_merwMatrix (A : Matrix X X ℝ) (lam : ℝ) {v : X → ℝ}
    (hv_pos : ∀ x, 0 < v x) (x y : X) :
    merwStationary v x * merwMatrix A lam v x y = (A x y / lam) * v x * v y := by
  have hvx : v x ≠ 0 := (hv_pos x).ne'
  rw [merwStationary_apply, merwMatrix_apply]; field_simp [hvx]

/-- Detailed balance for the Maximum-Entropy Random Walk on a symmetric adjacency matrix $\bm{A}$:
$\pi_{\mathrm{MERW}}(x) \bm{P}_{\mathrm{MERW}}(x, y) =
\pi_{\mathrm{MERW}}(y) \bm{P}_{\mathrm{MERW}}(y, x)$. -/
theorem merwStationary_detailed_balance {A : Matrix X X ℝ} (hA_symm : A.IsSymm)
    (lam : ℝ) {v : X → ℝ} (hv_pos : ∀ x, 0 < v x) (x y : X) :
    merwStationary v x * merwMatrix A lam v x y =
      merwStationary v y * merwMatrix A lam v y x := by
  have hxy : A x y = A y x := by simpa using congrFun (congrFun hA_symm y) x
  rw [merwStationary_mul_merwMatrix A lam hv_pos x y,
    merwStationary_mul_merwMatrix A lam hv_pos y x, hxy]; ring

/-- For a symmetric adjacency matrix $\bm{A}$ with $\lambda > 0$, $v > 0$, and
$\bm{A} v = \lambda v$, `merwStationary v` is a stationary measure of `merwMatrix A lam v`. -/
theorem isStationaryMeasure_merwMatrix [Fintype X] {A : Matrix X X ℝ} {lam : ℝ} {v : X → ℝ}
    (hA_symm : A.IsSymm) (hlam : 0 < lam) (hv_pos : ∀ x, 0 < v x)
    (heig : ∀ x, ∑ y : X, A x y * v y = lam * v x) :
    IsStationaryMeasure (merwMatrix A lam v) (merwStationary v) := by
  rw [isStationaryMeasure_iff, ← outputMarginal_eq_vecMul]
  ext y; rw [outputMarginal_apply]
  have hrow : ∑ x : X, merwMatrix A lam v y x = 1 := by
    have hterm : ∀ x : X, merwMatrix A lam v y x = (A y x * v x) / (lam * v y) := fun x ↦ by
      rw [merwMatrix_apply]; ring
    simp_rw [hterm, ← Finset.sum_div, heig y]; exact div_self (mul_pos hlam (hv_pos y)).ne'
  simp_rw [merwStationary_detailed_balance hA_symm lam hv_pos _ y, ← Finset.mul_sum, hrow, mul_one]

/-- Conditional walk probability $\prod_{t=0}^{L-1} \bm{P}(w_t, w_{t+1})$ of an $L$-step walk
$w : \mathrm{Fin}\;(L + 1) \to X$ under transition matrix $\bm{P}$. -/
def finWalkProb (P : Matrix X X ℝ) {L : ℕ} (w : Fin (L + 1) → X) : ℝ :=
  ∏ t : Fin L, P (w t.castSucc) (w t.succ)

/-- Unfolding lemma for `finWalkProb`. -/
lemma finWalkProb_def (P : Matrix X X ℝ) {L : ℕ} (w : Fin (L + 1) → X) :
    finWalkProb P w = ∏ t : Fin L, P (w t.castSucc) (w t.succ) := by rfl

/-- **Telescoping $L$-step walk probability of MERW** (`6_complexity.tex:333-352`): for any $L$-step
walk $w : \mathrm{Fin}\;(L + 1) \to X$,
$\prod_{t=0}^{L-1} \bm{P}_{\mathrm{MERW}}(w_t, w_{t+1}) =
\left(\prod_{t=0}^{L-1} \bm{A}(w_t, w_{t+1})\right) \lambda^{-L} \frac{v(w_L)}{v(w_0)}$. -/
theorem finWalkProb_merwMatrix (A : Matrix X X ℝ) {lam : ℝ} {v : X → ℝ}
    (hlam : lam ≠ 0) (hv_pos : ∀ x, 0 < v x) :
    ∀ {L : ℕ} (w : Fin (L + 1) → X),
      finWalkProb (merwMatrix A lam v) w =
        (∏ t : Fin L, A (w t.castSucc) (w t.succ)) * (lam ^ L)⁻¹ *
          (v (w (Fin.last L)) / v (w 0))
  | 0, w => by
    have hv0 : v (w 0) ≠ 0 := (hv_pos (w 0)).ne'
    simp [finWalkProb_def, Fin.last, div_self hv0]
  | L + 1, w => by
    have ih := finWalkProb_merwMatrix A hlam hv_pos (fun i : Fin (L + 1) ↦ w i.castSucc)
    change (∏ t : Fin L, merwMatrix A lam v (w t.castSucc.castSucc) (w t.castSucc.succ)) =
      (∏ t : Fin L, A (w t.castSucc.castSucc) (w t.castSucc.succ)) * (lam ^ L)⁻¹ *
        (v (w (Fin.last L).castSucc) / v (w 0)) at ih
    rw [finWalkProb_def, Fin.prod_univ_castSucc, ih, Fin.prod_univ_castSucc]
    simp only [merwMatrix_apply, Fin.succ_last, pow_succ, mul_inv]
    have hvL : v (w (Fin.last L).castSucc) ≠ 0 := (hv_pos _).ne'
    have hv0 : v (w 0) ≠ 0 := (hv_pos _).ne'
    field_simp [hlam, hvL, hv0]

/-- **Equiprobability of valid $L$-step MERW paths** (`6_complexity.tex:333`): along any $L$-step
walk $w$ in which every traversed edge has $\bm{A}(w_t, w_{t+1}) = 1$, the MERW path probability
depends only on the length $L$ and the endpoints $(w_0, w_L)$:
$\prod_{t=0}^{L-1} \bm{P}_{\mathrm{MERW}}(w_t, w_{t+1}) = \lambda^{-L} \frac{v(w_L)}{v(w_0)}$. -/
theorem finWalkProb_merwMatrix_of_adj_eq_one (A : Matrix X X ℝ) {lam : ℝ} {v : X → ℝ}
    (hlam : lam ≠ 0) (hv_pos : ∀ x, 0 < v x) {L : ℕ} (w : Fin (L + 1) → X)
    (hw : ∀ t : Fin L, A (w t.castSucc) (w t.succ) = 1) :
    finWalkProb (merwMatrix A lam v) w =
      (lam ^ L)⁻¹ * (v (w (Fin.last L)) / v (w 0)) := by
  rw [finWalkProb_merwMatrix A hlam hv_pos w, Finset.prod_eq_one fun t _ ↦ hw t, one_mul]

/-- Any two valid $L$-step walks $w_1, w_2$ with the same start and end vertices have identical
MERW walk probability (`6_complexity.tex:333`). -/
theorem finWalkProb_merwMatrix_eq_of_same_endpoints (A : Matrix X X ℝ) {lam : ℝ} {v : X → ℝ}
    (hlam : lam ≠ 0) (hv_pos : ∀ x, 0 < v x) {L : ℕ} (w₁ w₂ : Fin (L + 1) → X)
    (hw₁ : ∀ t : Fin L, A (w₁ t.castSucc) (w₁ t.succ) = 1)
    (hw₂ : ∀ t : Fin L, A (w₂ t.castSucc) (w₂ t.succ) = 1)
    (hstart : w₁ 0 = w₂ 0) (hend : w₁ (Fin.last L) = w₂ (Fin.last L)) :
    finWalkProb (merwMatrix A lam v) w₁ = finWalkProb (merwMatrix A lam v) w₂ := by
  rw [finWalkProb_merwMatrix_of_adj_eq_one A hlam hv_pos w₁ hw₁,
    finWalkProb_merwMatrix_of_adj_eq_one A hlam hv_pos w₂ hw₂, hstart, hend]

/-- **MERW state conditional entropy formula** (`6_complexity.tex:424`, Eq 6.9): for a
$\{0, 1\}$-valued adjacency matrix $\bm{A}$ with $\lambda > 0$, $v > 0$, and
$\bm{A} v = \lambda v$,
$h(\bm{P}_{\mathrm{MERW}})(x) = \log \lambda + \log v(x) -
\frac{1}{\lambda v(x)} \sum_{y \in X} \bm{A}(x, y) v(y) \log v(y)$. -/
theorem rowCondEntropy_merwMatrix [Fintype X] {A : Matrix X X ℝ} {lam : ℝ} {v : X → ℝ}
    (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hlam : 0 < lam) (hv_pos : ∀ x, 0 < v x)
    (heig : ∀ x, ∑ y : X, A x y * v y = lam * v x) (x : X) :
    rowCondEntropy (merwMatrix A lam v) x =
      Real.log lam + Real.log (v x) -
        (1 / (lam * v x)) * ∑ y : X, A x y * v y * Real.log (v y) := by
  rw [rowCondEntropy_def, finiteShannonEntropy_def]
  have hterm : ∀ y : X,
      merwMatrix A lam v x y * Real.log (merwMatrix A lam v x y) =
        (1 / (lam * v x)) * (A x y * v y * Real.log (v y)) -
          ((Real.log lam + Real.log (v x)) / (lam * v x)) * (A x y * v y) := fun y ↦ by
    rw [merwMatrix_apply]
    rcases hA01 x y with h0 | h1
    · simp [h0]
    · have h1' : (1 / lam) * (v y / v x) = v y / (lam * v x) := by ring
      rw [h1, h1', Real.log_div (hv_pos y).ne' (mul_pos hlam (hv_pos x)).ne',
        Real.log_mul hlam.ne' (hv_pos x).ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, heig x]
  have hlv : lam * v x ≠ 0 := (mul_pos hlam (hv_pos x)).ne'
  have hcancel : ((Real.log lam + Real.log (v x)) / (lam * v x)) * (lam * v x) =
      Real.log lam + Real.log (v x) := div_mul_cancel₀ _ hlv
  linarith

/-- **MERW state conditional perplexity geometric-mean identity** (`6_complexity.tex:437`): for a
$\{0, 1\}$-valued adjacency matrix $\bm{A}$ with $\lambda > 0$, $v > 0$, and $\bm{A} v = \lambda v$,
$$\mathrm{PP}(\bm{P}_{\mathrm{MERW}})(x) =
\lambda v(x) \cdot \left(\prod_{y \in X} v(y)^{-\bm{A}(x, y) v(y)}\right)^{1 / (\lambda v(x))} =
\lambda v(x) \prod_{y \in X} v(y)^{-\bm{A}(x, y) v(y) / (\lambda v(x))}.$$ -/
theorem stateCondPerplexity_merwMatrix [Fintype X] {A : Matrix X X ℝ} {lam : ℝ} {v : X → ℝ}
    (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hlam : 0 < lam) (hv_pos : ∀ x, 0 < v x)
    (heig : ∀ x, ∑ y : X, A x y * v y = lam * v x) (x : X) :
    stateCondPerplexity (merwMatrix A lam v) x =
      (lam * v x) * (∏ y : X, (v y) ^ (-(A x y * v y))) ^ (1 / (lam * v x)) ∧
    stateCondPerplexity (merwMatrix A lam v) x =
      (lam * v x) * ∏ y : X, (v y) ^ (-(A x y * v y) / (lam * v x)) := by
  have hlv : 0 < lam * v x := mul_pos hlam (hv_pos x)
  have hprod :
      (∏ y : X, (v y) ^ (-(A x y * v y) / (lam * v x))) =
        Real.exp (-(1 / (lam * v x)) * ∑ y : X, A x y * v y * Real.log (v y)) := by
    have hpt : ∀ y : X,
        (v y) ^ (-(A x y * v y) / (lam * v x)) =
          Real.exp ((-(1 / (lam * v x))) * (A x y * v y * Real.log (v y))) := fun y ↦ by
      rw [Real.rpow_def_of_pos (hv_pos y)]
      congr 1
      ring
    simp_rw [hpt, ← Real.exp_sum, ← Finset.mul_sum]
  have hmain :
      stateCondPerplexity (merwMatrix A lam v) x =
        (lam * v x) * ∏ y : X, (v y) ^ (-(A x y * v y) / (lam * v x)) := by
    rw [stateCondPerplexity_def, rowCondEntropy_merwMatrix hA01 hlam hv_pos heig x,
      show Real.log lam + Real.log (v x) -
          (1 / (lam * v x)) * ∑ y : X, A x y * v y * Real.log (v y) =
        Real.log (lam * v x) +
          (-(1 / (lam * v x)) * ∑ y : X, A x y * v y * Real.log (v y)) by
        rw [Real.log_mul hlam.ne' (hv_pos x).ne']; ring,
      Real.exp_add, Real.exp_log hlv, hprod]
  have hpow :
      (∏ y : X, (v y) ^ (-(A x y * v y))) ^ (1 / (lam * v x)) =
        ∏ y : X, (v y) ^ (-(A x y * v y) / (lam * v x)) := by
    have hbase :
        (∏ y : X, (v y) ^ (-(A x y * v y))) =
          Real.exp (-∑ y : X, A x y * v y * Real.log (v y)) := by
      have hpt : ∀ y : X,
          (v y) ^ (-(A x y * v y)) = Real.exp (-(A x y * v y * Real.log (v y))) := fun y ↦ by
        rw [Real.rpow_def_of_pos (hv_pos y)]
        congr 1
        ring
      simp_rw [hpt, ← Real.exp_sum, Finset.sum_neg_distrib]
    rw [hbase, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, hprod]
    congr 1
    ring
  refine ⟨?_, hmain⟩
  rw [hmain, hpow]

/-- **MERW entropy rate** (`6_complexity.tex:419`): for a symmetric $\{0, 1\}$-valued adjacency
matrix $\bm{A}$ with $\lambda > 0$, $v > 0$, $\sum_x v(x)^2 = 1$, and $\bm{A} v = \lambda v$,
$h(\pi_{\mathrm{MERW}}, \bm{P}_{\mathrm{MERW}}) = \log \lambda$. -/
theorem condPathEntropy_merwMatrix [Fintype X] {A : Matrix X X ℝ} {lam : ℝ} {v : X → ℝ}
    (hA_symm : A.IsSymm) (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hlam : 0 < lam)
    (hv_pos : ∀ x, 0 < v x) (hv_norm : ∑ x : X, (v x) ^ 2 = 1)
    (heig : ∀ x, ∑ y : X, A x y * v y = lam * v x) :
    condPathEntropy (merwStationary v) (merwMatrix A lam v) = Real.log lam := by
  have hlam' : lam ≠ 0 := hlam.ne'
  rw [condPathEntropy_def]
  have hrow : ∀ x : X,
      merwStationary v x * rowCondEntropy (merwMatrix A lam v) x =
        (v x) ^ 2 * Real.log lam + (v x) ^ 2 * Real.log (v x) -
          (1 / lam) * ∑ y : X, A x y * v x * v y * Real.log (v y) := fun x ↦ by
    rw [merwStationary_apply, rowCondEntropy_merwMatrix hA01 hlam hv_pos heig x]
    have hvx : v x ≠ 0 := (hv_pos x).ne'
    have hscale :
        (v x) ^ 2 * ((1 / (lam * v x)) * ∑ y : X, A x y * v y * Real.log (v y)) =
          (1 / lam) * (v x * ∑ y : X, A x y * v y * Real.log (v y)) := by
      field_simp [hvx, hlam']
    rw [mul_sub, mul_add, hscale, Finset.mul_sum]; congr 2
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hv_norm,
    one_mul, ← Finset.mul_sum]
  have hdouble :
      (∑ x : X, ∑ y : X, A x y * v x * v y * Real.log (v y)) =
        lam * ∑ y : X, (v y) ^ 2 * Real.log (v y) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hinner :
        (∑ x : X, A x y * v x * v y * Real.log (v y)) =
          (∑ x : X, A y x * v x) * (v y * Real.log (v y)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hxy : A x y = A y x := by simpa using congrFun (congrFun hA_symm y) x
      rw [hxy]; ring
    rw [hinner, heig y]; ring
  rw [hdouble]; field_simp [hlam']; ring

/-- **MERW conditional perplexity** (`6_complexity.tex:420`): the conditional perplexity of the
stationary MERW equals the Perron–Frobenius eigenvalue $\lambda$:
$\mathrm{PP}(\pi_{\mathrm{MERW}}, \bm{P}_{\mathrm{MERW}}) = \lambda$. -/
theorem condPerplexity_merwMatrix [Fintype X] {A : Matrix X X ℝ} {lam : ℝ} {v : X → ℝ}
    (hA_symm : A.IsSymm) (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hlam : 0 < lam)
    (hv_pos : ∀ x, 0 < v x) (hv_norm : ∑ x : X, (v x) ^ 2 = 1)
    (heig : ∀ x, ∑ y : X, A x y * v y = lam * v x) :
    condPerplexity (merwStationary v) (merwMatrix A lam v) = lam := by
  rw [condPerplexity_def, condPathEntropy_merwMatrix hA_symm hA01 hlam hv_pos hv_norm heig,
    Real.exp_log hlam]

/-- **MERW marginal Shannon entropy** (`6_complexity.tex:421`): for $v > 0$,
$\mathcal{H}(\pi_{\mathrm{MERW}}) = -2 \sum_{x \in X} v(x)^2 \log v(x)$. -/
theorem finiteShannonEntropy_merwStationary [Fintype X] {v : X → ℝ} (hv_pos : ∀ x, 0 < v x) :
    finiteShannonEntropy (merwStationary v) = -2 * ∑ x : X, (v x) ^ 2 * Real.log (v x) := by
  rw [finiteShannonEntropy_def, neg_mul, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [merwStationary_apply, sq (v x), Real.log_mul (hv_pos x).ne' (hv_pos x).ne']; ring

/-- **MERW MaxCal deviation formula** (`6_complexity.tex:442`, Eq 6.10):
$\psi(\pi_{\mathrm{MERW}}, \bm{P}_{\mathrm{MERW}}) = \log \kappa(\bm{P}_{\mathrm{MERW}}) -
\log \lambda + 2 \sum_{x \in X} v(x)^2 \log v(x)$. -/
theorem stochasticInfo_merwStationary [Fintype X] [Nonempty X] {A : Matrix X X ℝ} {lam : ℝ}
    {v : X → ℝ} (hA_symm : A.IsSymm) (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hlam : 0 < lam)
    (hv_pos : ∀ x, 0 < v x) (hv_norm : ∑ x : X, (v x) ^ 2 = 1)
    (heig : ∀ x, ∑ y : X, A x y * v y = lam * v x) :
    stochasticInfo (merwStationary v) (merwMatrix A lam v) =
      Real.log (maxCalPartition (merwMatrix A lam v)) - Real.log lam +
        2 * ∑ x : X, (v x) ^ 2 * Real.log (v x) := by
  rw [stochasticInfo_eq_log_sub (ρ := merwStationary v) (fun x ↦ sq_nonneg (v x))
      (isStochasticMatrix_merwMatrix (adj_nonneg_of_zero_or_one hA01) hlam hv_pos heig),
    finiteShannonEntropy_merwStationary hv_pos,
    condPathEntropy_merwMatrix hA_symm hA01 hlam hv_pos hv_norm heig]; ring

/-- The normalized constant Perron–Frobenius eigenvector $v_{\mathrm{reg}}(x) = |X|^{-1/2}$ of a
regular graph on a finite vertex set $X$. -/
def regEigenvector (X : Type*) [Fintype X] : X → ℝ := fun _ ↦ (Real.sqrt (Fintype.card X))⁻¹

/-- Unfolding lemma for `regEigenvector`. -/
lemma regEigenvector_def (X : Type*) [Fintype X] :
    regEigenvector X = fun _ ↦ (Real.sqrt (Fintype.card X))⁻¹ := by rfl

@[simp, grind =]
lemma regEigenvector_apply [Fintype X] (x : X) :
    regEigenvector X x = (Real.sqrt (Fintype.card X))⁻¹ := by rfl

/-- On a nonempty finite type $X$, `regEigenvector X` is strictly positive. -/
theorem regEigenvector_pos [Fintype X] [Nonempty X] (x : X) : 0 < regEigenvector X x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- On a nonempty finite type $X$, `regEigenvector X` has unit $\ell^2$ norm. -/
theorem sum_sq_regEigenvector [Fintype X] [Nonempty X] :
    ∑ x : X, (regEigenvector X x) ^ 2 = 1 := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [regEigenvector_apply, inv_pow, Real.sq_sqrt hcard.le, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']

/-- If $\bm{A}$ is $d$-regular ($\forall x,\; d(x) = d$), then `regEigenvector X` is an eigenvector
of $\bm{A}$ with eigenvalue $d$. -/
theorem mul_regEigenvector_eq_of_regular [Fintype X] {A : Matrix X X ℝ} {d : ℝ}
    (hreg : ∀ x : X, adjDegree A x = d) (x : X) :
    ∑ y : X, A x y * regEigenvector X y = d * regEigenvector X x := by
  simp_rw [regEigenvector_apply, ← Finset.sum_mul, ← adjDegree_def, hreg x]

/-- **Regular graph MERW–GRW coincidence** (`6_complexity.tex:417, 452`): on a $d$-regular graph
($d > 0$) over a nonempty finite state space $X$, the MERW transition matrix coincides with the
GRW transition matrix: $\bm{P}_{\mathrm{MERW}} = \bm{P}_{\mathrm{GRW}}$. -/
theorem merwMatrix_eq_grwMatrix_of_regular [Fintype X] [Nonempty X] {A : Matrix X X ℝ} {d : ℝ}
    (hd : 0 < d) (hreg : ∀ x : X, adjDegree A x = d) :
    merwMatrix A d (regEigenvector X) = grwMatrix A := by
  ext x y
  have hne : (Real.sqrt (Fintype.card X))⁻¹ ≠ 0 := (regEigenvector_pos x).ne'
  rw [merwMatrix_apply, grwMatrix_apply, regEigenvector_apply, regEigenvector_apply, hreg x]
  field_simp [hd.ne', hne]

/-- On a $d$-regular graph ($d > 0$) over a nonempty finite state space $X$, the MERW stationary
distribution coincides with the GRW stationary distribution and is uniform:
$\pi_{\mathrm{MERW}} = \pi_{\mathrm{GRW}}$. -/
theorem merwStationary_eq_grwStationary_of_regular [Fintype X] [Nonempty X] {A : Matrix X X ℝ}
    {d : ℝ} (hd : 0 < d) (hreg : ∀ x : X, adjDegree A x = d) :
    merwStationary (regEigenvector X) = grwStationary A := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  ext x
  rw [merwStationary_apply, regEigenvector_apply, inv_pow, Real.sq_sqrt hcard.le,
    grwStationary_apply]
  simp_rw [hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hd.ne', hcard.ne']

/-- On a $d$-regular $\{0, 1\}$-valued graph ($d > 0$),
$\pi_{\mathrm{MERW}} = \mu(\bm{P}_{\mathrm{MERW}})$ and the MERW produces zero MaxCal deviation:
$\psi(\pi_{\mathrm{MERW}}, \bm{P}_{\mathrm{MERW}}) = 0$ (`6_complexity.tex:452`). -/
theorem stochasticInfo_merw_eq_zero_of_regular [Fintype X] [Nonempty X] {A : Matrix X X ℝ} {d : ℝ}
    (hA01 : ∀ x y, A x y = 0 ∨ A x y = 1) (hd : 0 < d) (hreg : ∀ x : X, adjDegree A x = d) :
    stochasticInfo (merwStationary (regEigenvector X)) (merwMatrix A d (regEigenvector X)) = 0 := by
  have hdeg : ∀ x : X, 0 < adjDegree A x := fun x ↦ by rw [hreg x]; exact hd
  rw [merwMatrix_eq_grwMatrix_of_regular hd hreg,
    merwStationary_eq_grwStationary_of_regular hd hreg]
  exact stochasticInfo_grwStationary hA01 hdeg

end RandomWalks

end Papers.arxiv_2605_12536

end
