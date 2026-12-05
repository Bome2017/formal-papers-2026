module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silvija Kokalj-Filipovic, Yagna Kaasaragadda,
"Discrete-Space Generative AI Pipeline for Semantic Transmission of Signals",
arXiv:2602.13556 (v1), https://arxiv.org/abs/2602.13556.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Decoder-Only Transformer Autoregressive Prior and Next-Token Cross-Entropy Objective

This module formalizes Section III-C (Equations (3), (4), and (5), and Figure 2) of
Silvija Kokalj-Filipovic and Yagna Kaasaragadda,
*"Discrete-Space Generative AI Pipeline for Semantic Transmission of Signals"*
(`arXiv:2602.13556v1`).

## Main declarations

- `Papers.arxiv_2602_13556.Discernment.seqPrefix`,
  `Papers.arxiv_2602_13556.Discernment.AutoregressiveKernel`,
  `Papers.arxiv_2602_13556.Discernment.IsAutoregressiveKernel`,
  `Papers.arxiv_2602_13556.Discernment.autoregressiveJointProb`: the autoregressive conditional
  probability factorization (Equation (4)):
  $$P(z_1, z_2, \ldots, z_{d_s}) = \prod_{i=1}^{d_s} P(z_i \mid z_1^T, \ldots, z_{i-1}^T).$$
- `Papers.arxiv_2602_13556.Discernment.sum_autoregressiveJointProb_eq_one`,
  `Papers.arxiv_2602_13556.Discernment.autoregressiveJointProb_le_one`,
  `Papers.arxiv_2602_13556.Discernment.autoregressiveJointPMF`: exact normalization
  $\sum_{z \in \alpha^{d_s}} P(z_1, \ldots, z_{d_s}) = 1$ and bundled `PMF (Fin d_s → α)` for any
  valid autoregressive kernel.
- `Papers.arxiv_2602_13556.Discernment.dotCrossEntropyLoss`,
  `Papers.arxiv_2602_13556.Discernment.stepCrossEntropyLoss`,
  `Papers.arxiv_2602_13556.Discernment.dotCrossEntropyLoss_eq_neg_log_prod`,
  `Papers.arxiv_2602_13556.Discernment.dotCrossEntropyLoss_nonneg`,
  `Papers.arxiv_2602_13556.Discernment.dotCrossEntropyLoss_eq_zero_iff`: Equation (3) next-token
  negative log-likelihood objective
  $L_{\mathrm{CE}} = -\sum_{i=1}^{d_s - 1} \log P(z_{i+1} \mid \mathrm{BOS}, C, z_1, \ldots, z_i)$,
  its log-product equivalence with Equation (4), non-negativity, and zero-loss characterization.
- `Papers.arxiv_2602_13556.Discernment.expectedNextTokenCE`,
  `Papers.arxiv_2602_13556.Discernment.expectedNextTokenCE_eq_entropy_add_kl`,
  `Papers.arxiv_2602_13556.Discernment.expectedNextTokenCE_ge_self`: Gibbs decomposition and
  optimality of expected next-token cross-entropy.
- `Papers.arxiv_2602_13556.Discernment.generateFromBOS`,
  `Papers.arxiv_2602_13556.Discernment.generateFromBOS_zero`,
  `Papers.arxiv_2602_13556.Discernment.generateFromBOS_castSucc`,
  `Papers.arxiv_2602_13556.Discernment.generateFromBOS_last`: recursive BOS-seeded autoregressive
  generation (Equation (5)) and prefix coherence across generation steps.

## Source correspondence

- Section III-C, Equation (3) (`semanticConf.tex`, lines 178–185): `stepCrossEntropyLoss`,
  `dotCrossEntropyLoss`, `dotCrossEntropyLoss_eq_stepCrossEntropyLoss`,
  `stepCrossEntropyLoss_eq_neg_log_prod`, `dotCrossEntropyLoss_eq_neg_log_prod`,
  `exp_neg_stepCrossEntropyLoss_eq_prod`, `stepCrossEntropyLoss_nonneg`,
  `stepCrossEntropyLoss_eq_zero_iff`, `dotCrossEntropyLoss_nonneg`,
  `dotCrossEntropyLoss_eq_zero_iff`, `expectedNextTokenCE`,
  `expectedNextTokenCE_eq_entropy_add_kl`, `expectedNextTokenCE_self`,
  `expectedNextTokenCE_ge_self`.
- Section III-C, Equation (4) (`semanticConf.tex`, lines 189–194): `seqPrefix`,
  `AutoregressiveKernel`, `IsAutoregressiveKernel`, `autoregressiveJointProb`,
  `autoregressiveJointProb_nonneg`, `sum_autoregressiveJointProb_eq_one`,
  `autoregressiveJointProb_le_one`, `autoregressiveJointPMF`,
  `toReal_autoregressiveJointPMF_apply`.
- Section III-C, Equation (5) (`semanticConf.tex`, lines 196–201): `generateFromBOS`,
  `generateFromBOS_zero`, `generateFromBOS_castSucc`, `generateFromBOS_last`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2602_13556.Discernment

/-! ### Section III-C, Equation (4): Autoregressive Probability Factorization -/

section AutoregressiveFactorization

variable {d_s : ℕ} {α : Type*}

/-- Prefix $(z_1, \ldots, z_{i-1})$ of a sequence $z : \mathrm{Fin}\,d_s \to \alpha$ strictly
preceding position $i : \mathrm{Fin}\,d_s$. -/
def seqPrefix (z : Fin d_s → α) (i : Fin d_s) : Fin i.val → α :=
  fun j ↦ z ⟨j.val, j.isLt.trans i.isLt⟩

/-- Definitional unfolding of `seqPrefix`. -/
lemma seqPrefix_def (z : Fin d_s → α) (i : Fin d_s) :
    seqPrefix z i = fun j ↦ z ⟨j.val, j.isLt.trans i.isLt⟩ := rfl

/-- Pointwise evaluation of `seqPrefix`. -/
@[simp, grind =]
lemma seqPrefix_apply (z : Fin d_s → α) (i : Fin d_s) (j : Fin i.val) :
    seqPrefix z i j = z ⟨j.val, j.isLt.trans i.isLt⟩ := rfl

/-- An autoregressive conditional probability family assigning to each step
$i \in \{0, \ldots, d_s-1\}$ and observed prefix $(z_1, \ldots, z_i) \in \alpha^i$ a next-token
probability distribution on $\alpha$ (`semanticConf.tex`, Section III-C, Equation (4), line 191). -/
abbrev AutoregressiveKernel (d_s : ℕ) (α : Type*) : Type _ :=
  (i : Fin d_s) → (Fin i.val → α) → α → ℝ

/-- Validity predicate for an autoregressive conditional probability model: every step distribution
$P(z_i \mid z_1, \ldots, z_{i-1})$ is non-negative and sums to $1$ over $z_i \in \alpha$. -/
def IsAutoregressiveKernel [Fintype α] (K : AutoregressiveKernel d_s α) : Prop :=
  (∀ i pref a, 0 ≤ K i pref a) ∧ ∀ i pref, ∑ a : α, K i pref a = 1

/-- Definitional unfolding of `IsAutoregressiveKernel`. -/
lemma isAutoregressiveKernel_def [Fintype α] (K : AutoregressiveKernel d_s α) :
    IsAutoregressiveKernel K =
      ((∀ i pref a, 0 ≤ K i pref a) ∧ ∀ i pref, ∑ a : α, K i pref a = 1) := rfl

/-- Characterization of `IsAutoregressiveKernel`. -/
@[simp, grind =]
lemma isAutoregressiveKernel_iff [Fintype α] (K : AutoregressiveKernel d_s α) :
    IsAutoregressiveKernel K ↔
      (∀ i pref a, 0 ≤ K i pref a) ∧ ∀ i pref, ∑ a : α, K i pref a = 1 := Iff.rfl

/-- Conditional probabilities of a valid `AutoregressiveKernel` are non-negative. -/
lemma IsAutoregressiveKernel.nonneg [Fintype α] {K : AutoregressiveKernel d_s α}
    (hK : IsAutoregressiveKernel K) (i : Fin d_s) (pref : Fin i.val → α) (a : α) :
    0 ≤ K i pref a :=
  hK.1 i pref a

/-- Each conditional distribution of a valid `AutoregressiveKernel` sums to `1`. -/
lemma IsAutoregressiveKernel.sum_eq_one [Fintype α] {K : AutoregressiveKernel d_s α}
    (hK : IsAutoregressiveKernel K) (i : Fin d_s) (pref : Fin i.val → α) :
    ∑ a : α, K i pref a = 1 :=
  hK.2 i pref

/-- **Equation (4)**: Autoregressive joint probability of a token sequence
$z = (z_1, \ldots, z_{d_s}) \in \alpha^{d_s}$ factored as the product of prefix-conditioned
probabilities:
$$P(z_1, z_2, \ldots, z_{d_s}) = \prod_{i=1}^{d_s} P(z_i \mid z_1^T, \ldots, z_{i-1}^T)$$
(`semanticConf.tex`, Section III-C, Equation (4), line 191). -/
def autoregressiveJointProb (K : AutoregressiveKernel d_s α) (z : Fin d_s → α) : ℝ :=
  ∏ i : Fin d_s, K i (seqPrefix z i) (z i)

/-- Definitional unfolding of `autoregressiveJointProb`. -/
lemma autoregressiveJointProb_def (K : AutoregressiveKernel d_s α) (z : Fin d_s → α) :
    autoregressiveJointProb K z = ∏ i : Fin d_s, K i (seqPrefix z i) (z i) := rfl

/-- The autoregressive joint probability of Equation (4) is non-negative when all step conditionals
are non-negative. -/
theorem autoregressiveJointProb_nonneg {K : AutoregressiveKernel d_s α}
    (hK : ∀ i pref a, 0 ≤ K i pref a) (z : Fin d_s → α) :
    0 ≤ autoregressiveJointProb K z :=
  Finset.prod_nonneg fun i _ ↦ hK i (seqPrefix z i) (z i)

private lemma seqPrefix_snoc_castSucc {n : ℕ} (z₀ : Fin n → α) (a : α) (i : Fin n) :
    seqPrefix (Fin.snoc z₀ a) i.castSucc = seqPrefix z₀ i := by
  ext j
  simp only [seqPrefix_apply]
  have hj : (⟨j.val, j.isLt.trans i.castSucc.isLt⟩ : Fin (n + 1)) =
      (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n).castSucc := rfl
  rw [hj, Fin.snoc_castSucc]

private lemma seqPrefix_snoc_last {n : ℕ} (z₀ : Fin n → α) (a : α) :
    seqPrefix (Fin.snoc z₀ a) (Fin.last n) = z₀ := by
  ext j
  simp only [seqPrefix_apply]
  have hj : (⟨j.val, j.isLt.trans (Fin.last n).isLt⟩ : Fin (n + 1)) = j.castSucc := rfl
  rw [hj, Fin.snoc_castSucc]

/-- Recursive last-token factorization of `autoregressiveJointProb` on `Fin.snoc z₀ a`. -/
theorem autoregressiveJointProb_snoc {n : ℕ} (K : AutoregressiveKernel (n + 1) α)
    (z₀ : Fin n → α) (a : α) :
    autoregressiveJointProb K (Fin.snoc z₀ a) =
      autoregressiveJointProb (fun i ↦ K i.castSucc) z₀ * K (Fin.last n) z₀ a := by
  rw [autoregressiveJointProb_def, Fin.prod_univ_castSucc, seqPrefix_snoc_last, Fin.snoc_last]
  congr 1
  rw [autoregressiveJointProb_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [seqPrefix_snoc_castSucc, Fin.snoc_castSucc]

/-- **Exact normalization theorem for Equation (4)**: for every sequence length $d_s$ and finite
token alphabet $\alpha$, if every prefix-conditioned distribution
$P(\cdot \mid z_1, \ldots, z_{i-1})$ sums to $1$, then the autoregressive joint probability sums to
$1$ over all sequences $z \in \alpha^{d_s}$:
$$\sum_{z \in \alpha^{d_s}} \prod_{i=1}^{d_s} P(z_i \mid z_1, \ldots, z_{i-1}) = 1.$$ -/
theorem sum_autoregressiveJointProb_eq_one [Fintype α] :
    ∀ {d_s : ℕ} {K : AutoregressiveKernel d_s α},
      IsAutoregressiveKernel K → ∑ z : Fin d_s → α, autoregressiveJointProb K z = 1
  | 0, K, _ => by
      simp [autoregressiveJointProb_def]
  | n + 1, K, hK => by
      have heq := (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp
        (autoregressiveJointProb K)
      rw [← heq, Fintype.sum_prod_type_right]
      simp_rw [Fin.snocEquiv, Equiv.coe_fn_mk, autoregressiveJointProb_snoc, ← Finset.mul_sum,
        hK.sum_eq_one (Fin.last n), mul_one]
      exact sum_autoregressiveJointProb_eq_one
        ⟨fun i pref a ↦ hK.nonneg i.castSucc pref a,
          fun i pref ↦ hK.sum_eq_one i.castSucc pref⟩

/-- Under a valid autoregressive kernel $K$, every sequence probability satisfies
$P(z_1, \ldots, z_{d_s}) \le 1$. -/
theorem autoregressiveJointProb_le_one [Fintype α] {K : AutoregressiveKernel d_s α}
    (hK : IsAutoregressiveKernel K) (z : Fin d_s → α) :
    autoregressiveJointProb K z ≤ 1 := by
  rw [← sum_autoregressiveJointProb_eq_one hK]
  exact Finset.single_le_sum (fun z' _ ↦ autoregressiveJointProb_nonneg hK.nonneg z')
    (Finset.mem_univ z)

/-- Bundled joint `PMF (Fin d_s → α)` induced by a valid autoregressive conditional probability
model via Equation (4). -/
def autoregressiveJointPMF [Fintype α] (K : AutoregressiveKernel d_s α)
    (hK : IsAutoregressiveKernel K) : PMF (Fin d_s → α) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (autoregressiveJointProb K z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ autoregressiveJointProb_nonneg hK.nonneg z),
      sum_autoregressiveJointProb_eq_one hK, ENNReal.ofReal_one])

/-- Pointwise `.toReal` evaluation of `autoregressiveJointPMF`. -/
@[simp, grind =]
theorem toReal_autoregressiveJointPMF_apply [Fintype α] (K : AutoregressiveKernel d_s α)
    (hK : IsAutoregressiveKernel K) (z : Fin d_s → α) :
    (autoregressiveJointPMF K hK z).toReal = autoregressiveJointProb K z := by
  change (ENNReal.ofReal (autoregressiveJointProb K z)).toReal = autoregressiveJointProb K z
  exact ENNReal.toReal_ofReal (autoregressiveJointProb_nonneg hK.nonneg z)

end AutoregressiveFactorization

/-! ### Section III-C, Equations (3) & (5): Next-Token Cross-Entropy and BOS Generation -/

section NextTokenCrossEntropy

variable {m : ℕ} {α γ : Type*}

/-- Per-sequence negative log-likelihood over $m$ next-token predictions:
$L_{\mathrm{CE}}(p) = -\sum_{i=1}^m \log p_i$. -/
def stepCrossEntropyLoss (p : Fin m → ℝ) : ℝ :=
  -∑ i : Fin m, Real.log (p i)

/-- Definitional unfolding of `stepCrossEntropyLoss`. -/
lemma stepCrossEntropyLoss_def (p : Fin m → ℝ) :
    stepCrossEntropyLoss p = -∑ i : Fin m, Real.log (p i) := rfl

/-- **Equation (3)**: Decoder-only Transformer (DoT) negative log-likelihood training loss over
next-token predictions conditioned on Beginning-of-Sequence ($\mathrm{BOS}$), optional class prompt
$C$, and previous tokens $z_1, \ldots, z_i$:
$$L_{\mathrm{CE}} =
  -\sum_{i=1}^{d_s - 1} \log P(z_{i+1} \mid \mathrm{BOS}, C, z_1, z_2, \ldots, z_i)$$
(`semanticConf.tex`, Section III-C, Equation (3), line 181). -/
def dotCrossEntropyLoss (P : (i : Fin m) → α → γ → (Fin (i.val + 1) → α) → α → ℝ)
    (bos : α) (C : γ) (z : Fin (m + 1) → α) : ℝ :=
  -∑ i : Fin m, Real.log (P i bos C (seqPrefix z i.succ) (z i.succ))

/-- Definitional unfolding of `dotCrossEntropyLoss`. -/
lemma dotCrossEntropyLoss_def (P : (i : Fin m) → α → γ → (Fin (i.val + 1) → α) → α → ℝ)
    (bos : α) (C : γ) (z : Fin (m + 1) → α) :
    dotCrossEntropyLoss P bos C z =
      -∑ i : Fin m, Real.log (P i bos C (seqPrefix z i.succ) (z i.succ)) := rfl

/-- Bridge expressing `dotCrossEntropyLoss` in terms of `stepCrossEntropyLoss`. -/
lemma dotCrossEntropyLoss_eq_stepCrossEntropyLoss
    (P : (i : Fin m) → α → γ → (Fin (i.val + 1) → α) → α → ℝ)
    (bos : α) (C : γ) (z : Fin (m + 1) → α) :
    dotCrossEntropyLoss P bos C z =
      stepCrossEntropyLoss (fun i ↦ P i bos C (seqPrefix z i.succ) (z i.succ)) := rfl

/-- **Log-product identity for `stepCrossEntropyLoss`**: when every step probability $p_i$ is
strictly positive, $-\sum_i \log p_i = -\log \prod_i p_i$. -/
theorem stepCrossEntropyLoss_eq_neg_log_prod {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    stepCrossEntropyLoss p = -Real.log (∏ i : Fin m, p i) := by
  rw [stepCrossEntropyLoss_def, Real.log_prod fun i _ ↦ (hp i).ne']

/-- **Equivalence between Equations (3) and (4)**: when every conditional next-token probability is
strictly positive, the DoT cross-entropy loss of Equation (3) equals the negative log-probability
of the autoregressive product in Equation (4). -/
theorem dotCrossEntropyLoss_eq_neg_log_prod
    {P : (i : Fin m) → α → γ → (Fin (i.val + 1) → α) → α → ℝ}
    {bos : α} {C : γ} {z : Fin (m + 1) → α}
    (hP : ∀ i : Fin m, 0 < P i bos C (seqPrefix z i.succ) (z i.succ)) :
    dotCrossEntropyLoss P bos C z =
      -Real.log (∏ i : Fin m, P i bos C (seqPrefix z i.succ) (z i.succ)) :=
  stepCrossEntropyLoss_eq_neg_log_prod hP

/-- Exponentiating $-L_{\mathrm{CE}}$ recovers the product of next-token conditional
probabilities. -/
theorem exp_neg_stepCrossEntropyLoss_eq_prod {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    Real.exp (-stepCrossEntropyLoss p) = ∏ i : Fin m, p i := by
  rw [stepCrossEntropyLoss_eq_neg_log_prod hp, neg_neg,
    Real.exp_log (Finset.prod_pos fun i _ ↦ hp i)]

/-- When every conditional next-token probability satisfies $0 < p_i \le 1$, the cross-entropy loss
is non-negative. -/
theorem stepCrossEntropyLoss_nonneg {p : Fin m → ℝ} (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i ≤ 1) :
    0 ≤ stepCrossEntropyLoss p := by
  rw [stepCrossEntropyLoss_def, neg_nonneg]
  exact Finset.sum_nonpos fun i _ ↦ Real.log_nonpos (hp₀ i).le (hp₁ i)

/-- Under $0 < p_i \le 1$, `stepCrossEntropyLoss p = 0` if and only if $p_i = 1$ for every position
$i$. -/
theorem stepCrossEntropyLoss_eq_zero_iff {p : Fin m → ℝ} (hp₀ : ∀ i, 0 < p i)
    (hp₁ : ∀ i, p i ≤ 1) :
    stepCrossEntropyLoss p = 0 ↔ ∀ i : Fin m, p i = 1 := by
  rw [stepCrossEntropyLoss_def, neg_eq_zero]
  have hsum : (∑ i : Fin m, Real.log (p i) = 0) ↔ ∀ i : Fin m, Real.log (p i) = 0 := by
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib,
      Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ neg_nonneg.2 (Real.log_nonpos (hp₀ i).le (hp₁ i)))]
    simp
  rw [hsum]
  exact forall_congr' fun i ↦
    ⟨fun h ↦ by
      rcases Real.log_eq_zero.1 h with h0 | h1 | hm1
      · linarith [hp₀ i]
      · exact h1
      · linarith [hp₀ i],
    fun h ↦ by simp [h]⟩

/-- Equation (3) DoT cross-entropy loss `dotCrossEntropyLoss` is non-negative when all next-token
conditional probabilities lie in $(0, 1]$. -/
theorem dotCrossEntropyLoss_nonneg
    {P : (i : Fin m) → α → γ → (Fin (i.val + 1) → α) → α → ℝ}
    {bos : α} {C : γ} {z : Fin (m + 1) → α}
    (hP₀ : ∀ i : Fin m, 0 < P i bos C (seqPrefix z i.succ) (z i.succ))
    (hP₁ : ∀ i : Fin m, P i bos C (seqPrefix z i.succ) (z i.succ) ≤ 1) :
    0 ≤ dotCrossEntropyLoss P bos C z :=
  stepCrossEntropyLoss_nonneg hP₀ hP₁

/-- Equation (3) DoT cross-entropy loss vanishes if and only if every next token $z_{i+1}$ is
predicted with conditional probability $1$. -/
theorem dotCrossEntropyLoss_eq_zero_iff
    {P : (i : Fin m) → α → γ → (Fin (i.val + 1) → α) → α → ℝ}
    {bos : α} {C : γ} {z : Fin (m + 1) → α}
    (hP₀ : ∀ i : Fin m, 0 < P i bos C (seqPrefix z i.succ) (z i.succ))
    (hP₁ : ∀ i : Fin m, P i bos C (seqPrefix z i.succ) (z i.succ) ≤ 1) :
    dotCrossEntropyLoss P bos C z = 0 ↔
      ∀ i : Fin m, P i bos C (seqPrefix z i.succ) (z i.succ) = 1 :=
  stepCrossEntropyLoss_eq_zero_iff hP₀ hP₁

/-- Expected next-token cross-entropy loss over $m$ sequence positions under ground-truth
conditional distributions `pTrue : Fin m → PMF α` and model predictions `pModel : Fin m → PMF α`:
$$\mathbb{E}_{z \sim p^*}[L_{\mathrm{CE}}(p_\theta)] =
  \sum_{i=1}^m \sum_{a \in \alpha} -p_i^*(a) \log p_{\theta, i}(a).$$ -/
def expectedNextTokenCE [Fintype α] (pTrue pModel : Fin m → PMF α) : ℝ :=
  ∑ i : Fin m, ∑ a : α, -(pTrue i a).toReal * Real.log (pModel i a).toReal

/-- Definitional unfolding of `expectedNextTokenCE`. -/
lemma expectedNextTokenCE_def [Fintype α] (pTrue pModel : Fin m → PMF α) :
    expectedNextTokenCE pTrue pModel =
      ∑ i : Fin m, ∑ a : α, -(pTrue i a).toReal * Real.log (pModel i a).toReal := rfl

/-- **Expected next-token cross-entropy KL decomposition (`semanticConf.tex`, line 185)**:
when $\mathrm{supp}(p_i^*) \subseteq \mathrm{supp}(p_{\theta, i})$ for each step $i$,
$$\mathbb{E}_{p^*}[L_{\mathrm{CE}}(p_\theta)] =
  \sum_{i=1}^m H(p_i^*) + \sum_{i=1}^m D_{\mathrm{KL}}(p_i^* \parallel p_{\theta, i}).$$ -/
theorem expectedNextTokenCE_eq_entropy_add_kl [Fintype α] (pTrue pModel : Fin m → PMF α)
    (hsupp : ∀ i a, (pModel i a).toReal = 0 → (pTrue i a).toReal = 0) :
    expectedNextTokenCE pTrue pModel =
      (∑ i : Fin m, InformationTheory.pmfShannonEntropyReal (pTrue i)) +
        ∑ i : Fin m, InformationTheory.discreteKLDiv
          (fun a ↦ (pTrue i a).toReal) (fun a ↦ (pModel i a).toReal) := by
  rw [expectedNextTokenCE_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [InformationTheory.pmfShannonEntropyReal_def, InformationTheory.discreteKLDiv_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.negMulLog]
  by_cases hp : (pTrue i a).toReal = 0
  · simp [hp]
  · have hq : (pModel i a).toReal ≠ 0 := mt (hsupp i a) hp
    rw [Real.log_div hp hq]
    ring

/-- At $p_\theta = p^*$, expected next-token cross-entropy equals the sum of conditional Shannon
entropies $\sum_{i=1}^m H(p_i^*)$. -/
@[simp, grind =]
theorem expectedNextTokenCE_self [Fintype α] (pTrue : Fin m → PMF α) :
    expectedNextTokenCE pTrue pTrue =
      ∑ i : Fin m, InformationTheory.pmfShannonEntropyReal (pTrue i) := by
  rw [expectedNextTokenCE_eq_entropy_add_kl pTrue pTrue (fun _ _ h ↦ h)]
  simp

/-- **Gibbs optimality of Equation (3) (`semanticConf.tex`, line 185)**: minimizing the expected
next-token cross-entropy loss is bounded below by the ground-truth conditional entropy, which is
attained when the model predicts the ground-truth next-token distribution at every position. -/
theorem expectedNextTokenCE_ge_self [Fintype α] (pTrue pModel : Fin m → PMF α)
    (hsupp : ∀ i a, (pModel i a).toReal = 0 → (pTrue i a).toReal = 0) :
    expectedNextTokenCE pTrue pTrue ≤ expectedNextTokenCE pTrue pModel := by
  rw [expectedNextTokenCE_self, expectedNextTokenCE_eq_entropy_add_kl pTrue pModel hsupp,
    le_add_iff_nonneg_right]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact InformationTheory.discreteKLDiv_nonneg
    (fun a ↦ ENNReal.toReal_nonneg)
    (fun a ↦ ENNReal.toReal_nonneg)
    (pTrue i).sum_toReal_eq_one
    (pModel i).sum_toReal_eq_one
    (hsupp i)

/-- **Equation (5)**: Recursive BOS-seeded autoregressive sequence generation
$$z_1 = \mathrm{BOS}, \quad z_2 \sim P(z_2 \mid z_1), \quad z_3 \sim P(z_3 \mid z_1, z_2), \ldots$$
producing a token sequence of length $n + 1$ by starting from `bos` and appending each new token
conditioned on the previously generated prefix (`semanticConf.tex`, Section III-C, Equation (5),
lines 196–201). -/
def generateFromBOS : (n : ℕ) → (bos : α) →
    (step : (k : ℕ) → (Fin (k + 1) → α) → α) → (Fin (n + 1) → α)
  | 0, bos, _ => fun _ ↦ bos
  | n + 1, bos, step =>
      let prev := generateFromBOS n bos step
      Fin.snoc prev (step n prev)

/-- Every prefix of `generateFromBOS (n + 1) bos step` agrees with `generateFromBOS n bos step`. -/
@[simp, grind =]
theorem generateFromBOS_castSucc (n : ℕ) (bos : α)
    (step : (k : ℕ) → (Fin (k + 1) → α) → α) (i : Fin (n + 1)) :
    generateFromBOS (n + 1) bos step i.castSucc = generateFromBOS n bos step i := by
  simp [generateFromBOS]

/-- The final token of `generateFromBOS (n + 1) bos step` is `step n` applied to the preceding
generated prefix `generateFromBOS n bos step`. -/
@[simp, grind =]
theorem generateFromBOS_last (n : ℕ) (bos : α)
    (step : (k : ℕ) → (Fin (k + 1) → α) → α) :
    generateFromBOS (n + 1) bos step (Fin.last (n + 1)) =
      step n (generateFromBOS n bos step) := by
  simp [generateFromBOS]

/-- **Equation (5) initial condition**: the first token $z_1$ (index `0`) of `generateFromBOS` is
always `bos` ($\mathrm{BOS}$). -/
@[simp, grind =]
theorem generateFromBOS_zero : ∀ (n : ℕ) (bos : α)
    (step : (k : ℕ) → (Fin (k + 1) → α) → α),
    generateFromBOS n bos step 0 = bos
  | 0, bos, _ => rfl
  | n + 1, bos, step => by
      change generateFromBOS (n + 1) bos step (0 : Fin (n + 1)).castSucc = bos
      rw [generateFromBOS_castSucc, generateFromBOS_zero n bos step]

end NextTokenCrossEntropy

end Papers.arxiv_2602_13556.Discernment

end
