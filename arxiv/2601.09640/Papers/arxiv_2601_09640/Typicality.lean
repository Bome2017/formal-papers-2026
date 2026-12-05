module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Miller and Rémi A. Chou,
"Secret Sharing with Additive Access Structures from Correlated Random Variables",
arXiv:2601.09640 (v1), https://arxiv.org/abs/2601.09640. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_09640.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# $\epsilon$-Typical Sets, Conditionally Typical Sets, and Atypicality Decay

Formalization of the $\epsilon$-typicality machinery used in Section IV (lines 208–212,
`\label{error 0 bound}`, `\label{error 1 bound}`, and `\label{Isolated Variance}`) of Miller and
Chou, "Secret Sharing with Additive Access Structures from Correlated Random Variables"
(arXiv:2601.09640v1):

- Empirical symbol counts `empiricalCount` and frequencies `empiricalFreq`.
- $\epsilon$-typical sets `typicalSet` ($\mathcal{T}_\epsilon^n(X)$) and conditionally
  $\epsilon$-typical sets `condTypicalSet` ($\mathcal{T}_\epsilon^n(X Y \mid x^n)$).
- Typical sequence probability bounds, conditional typical cardinality bound
  `card_condTypicalSet_le_exp`, and quadratic sum bound `sum_sq_toReal_pi_const_condTypicalSet_le`.
- Fourth-moment atypical probability bound `atypicalProb_le_div_sq`, Corollary 2.1 limit
  `tendsto_atypicalProb_zero`, and super-linear decay `tendsto_mul_atypicalProb_zero`.
- Single-letter coalition-dealer law `dmsCoalitionDealerPMF` and conditional entropy identity
  `pmfShannonEntropyReal_dmsCoalitionDealerPMF_sub_fst`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2601_09640
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

section Typicality
variable {α β : Type*}

/-- Empirical count $N(a \mid x^n) = |\{i \in \mathrm{Fin}\,n : x_i = a\}|$ of $a$ in $x^n$. -/
def empiricalCount [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = a).card

/-- Definitional unfolding of `empiricalCount`. -/
lemma empiricalCount_def [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    empiricalCount x a = (Finset.univ.filter fun i : Fin n ↦ x i = a).card := rfl

/-- The sum of `empiricalCount x a` over all $a \in \alpha$ equals the blocklength $n$. -/
theorem sum_empiricalCount [Fintype α] [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    ∑ a : α, empiricalCount x a = n := by
  simp only [empiricalCount_def]
  simpa using (Finset.card_eq_sum_card_fiberwise (f := x)
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset α))
    (fun i _ ↦ Finset.mem_univ (x i))).symm

/-- Summing joint empirical counts of $(x_i, y_i)$ over $b \in \beta$ gives `empiricalCount x a`. -/
theorem sum_empiricalCount_prod_snd [Fintype β] [DecidableEq α] [DecidableEq β] {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) (a : α) :
    ∑ b : β, empiricalCount (fun i ↦ (x i, y i)) (a, b) = empiricalCount x a := by
  simp only [empiricalCount_def]
  have hpart : (Finset.univ.filter fun i : Fin n ↦ x i = a) =
      Finset.biUnion Finset.univ (fun b : β ↦
        Finset.univ.filter fun i : Fin n ↦ (x i, y i) = (a, b)) := by
    ext i; simp [Prod.ext_iff]
  rw [hpart, Finset.card_biUnion]
  intro b₁ _ b₂ _ hne; rw [Function.onFun, Finset.disjoint_filter]; intro i _ h₁ h₂
  exact hne ((Prod.mk.injEq .. ▸ h₁).2.symm.trans (Prod.mk.injEq .. ▸ h₂).2)

/-- Empirical relative frequency $\frac{1}{n} N(a \mid x^n)$ of symbol $a \in \alpha$ in $x^n$. -/
def empiricalFreq [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : ℝ :=
  (empiricalCount x a : ℝ) / (n : ℝ)

/-- Definitional unfolding of `empiricalFreq`. -/
lemma empiricalFreq_def [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    empiricalFreq x a = (empiricalCount x a : ℝ) / (n : ℝ) := rfl

/-- Empirical frequency is always nonnegative. -/
theorem empiricalFreq_nonneg [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    0 ≤ empiricalFreq x a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Multiplying `empiricalFreq x a` by $(n : \mathbb{R})$ recovers `(empiricalCount x a : ℝ)`. -/
theorem mul_empiricalFreq_eq_empiricalCount [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    (n : ℝ) * empiricalFreq x a = (empiricalCount x a : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalFreq_def, empiricalCount_def]
  · rw [empiricalFreq_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- Summing joint empirical frequencies over $b \in \beta$ recovers `empiricalFreq x a`. -/
theorem sum_empiricalFreq_prod_snd [Fintype β] [DecidableEq α] [DecidableEq β] {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) (a : α) :
    ∑ b : β, empiricalFreq (fun i ↦ (x i, y i)) (a, b) = empiricalFreq x a := by
  simp only [empiricalFreq_def, ← Finset.sum_div, ← Nat.cast_sum, sum_empiricalCount_prod_snd]

/-- The $\epsilon$-typical set $\mathcal{T}_\epsilon^n(X)$ (Section IV, line 210 of Miller–Chou). -/
def typicalSet [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ) (ε : ℝ) :
    Finset (Fin n → α) :=
  Finset.univ.filter fun x : Fin n → α ↦
    ∀ a : α, |empiricalFreq x a - (p a).toReal| ≤ ε * (p a).toReal

/-- Definitional unfolding of `typicalSet`. -/
lemma typicalSet_def [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ) (ε : ℝ) :
    typicalSet p n ε = Finset.univ.filter fun x : Fin n → α ↦
      ∀ a : α, |empiricalFreq x a - (p a).toReal| ≤ ε * (p a).toReal := rfl

@[simp, grind =] lemma mem_typicalSet_iff [Fintype α] [DecidableEq α]
    {p : PMF α} {n : ℕ} {ε : ℝ} {x : Fin n → α} :
    x ∈ typicalSet p n ε ↔ ∀ a : α, |empiricalFreq x a - (p a).toReal| ≤ ε * (p a).toReal := by
  simp [typicalSet_def]

/-- Conditionally $\epsilon$-typical set $\mathcal{T}_\epsilon^n(X Y \mid x^n)$ (Section IV). -/
def condTypicalSet [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : PMF (α × β)) (n : ℕ) (ε : ℝ) (x : Fin n → α) : Finset (Fin n → β) :=
  Finset.univ.filter fun y : Fin n → β ↦ (fun i ↦ (x i, y i)) ∈ typicalSet p n ε

/-- Definitional unfolding of `condTypicalSet`. -/
lemma condTypicalSet_def [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : PMF (α × β)) (n : ℕ) (ε : ℝ) (x : Fin n → α) :
    condTypicalSet p n ε x =
      Finset.univ.filter fun y : Fin n → β ↦ (fun i ↦ (x i, y i)) ∈ typicalSet p n ε := rfl

@[simp, grind =] lemma mem_condTypicalSet_iff [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {p : PMF (α × β)} {n : ℕ} {ε : ℝ} {x : Fin n → α} {y : Fin n → β} :
    y ∈ condTypicalSet p n ε x ↔ (fun i ↦ (x i, y i)) ∈ typicalSet p n ε := by
  simp [condTypicalSet_def]

private lemma toReal_map_fst_apply [Finite α] [Fintype β] (p : PMF (α × β)) (a : α) :
    ((p.map Prod.fst) a).toReal = ∑ b : β, (p (a, b)).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hmap : (p.map Prod.fst) a = ∑ b : β, p (a, b) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; simp [Ne.symm hne]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rw [hmap, ENNReal.toReal_sum fun b _ ↦ p.apply_ne_top (a, b)]

/-- **Marginal typicality**: $y^n \in \mathcal{T}_\epsilon^n(X Y \mid x^n) \implies
x^n \in \mathcal{T}_\epsilon^n(X)$. -/
theorem mem_typicalSet_map_fst [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : PMF (α × β)) {n : ℕ} {ε : ℝ} {x : Fin n → α} {y : Fin n → β}
    (h : y ∈ condTypicalSet p n ε x) : x ∈ typicalSet (p.map Prod.fst) n ε := by
  rw [mem_condTypicalSet_iff, mem_typicalSet_iff] at h; rw [mem_typicalSet_iff]; intro a
  rw [← sum_empiricalFreq_prod_snd x y a, toReal_map_fst_apply, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ h (a, b))

/-- **Product probability formula**: $p^{\otimes n}(x^n) = \prod_{a \in \alpha} p(a)^{N(a|x^n)}$. -/
theorem toReal_pi_const_apply [Fintype α] [DecidableEq α] (p : PMF α) {n : ℕ} (x : Fin n → α) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal = ∏ a : α, (p a).toReal ^ empiricalCount x a := by
  rw [PMF.pi_apply, ENNReal.toReal_prod,
    ← Finset.prod_fiberwise_of_maps_to (g := x) (fun i _ ↦ Finset.mem_univ (x i))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
    Finset.prod_const, empiricalCount_def]

/-- For $x^n \in \mathcal{T}_\epsilon^n(p)$, any symbol $a$ with $p(a) = 0$ has count $0$. -/
theorem empiricalCount_eq_zero_of_apply_eq_zero [Fintype α] [DecidableEq α]
    {p : PMF α} {n : ℕ} {ε : ℝ} {x : Fin n → α} (hx : x ∈ typicalSet p n ε)
    {a : α} (ha : p a = 0) : empiricalCount x a = 0 := by
  have hfreq := (mem_typicalSet_iff.mp hx) a
  simp only [ha, ENNReal.toReal_zero, sub_zero, mul_zero, abs_nonpos_iff] at hfreq
  exact Nat.cast_eq_zero.mp (by rw [← mul_empiricalFreq_eq_empiricalCount, hfreq, mul_zero])

/-- Every coordinate of $x^n \in \mathcal{T}_\epsilon^n(p)$ lies in `p.support`. -/
theorem mem_support_of_mem_typicalSet [Fintype α] [DecidableEq α]
    {p : PMF α} {n : ℕ} {ε : ℝ} {x : Fin n → α}
    (hx : x ∈ typicalSet p n ε) (i : Fin n) : x i ∈ p.support := by
  rw [PMF.mem_support_iff]; intro h0
  have hcnt := empiricalCount_eq_zero_of_apply_eq_zero hx h0
  have hpos : 0 < empiricalCount x (x i) := Finset.card_pos.mpr ⟨i, by simp⟩
  omega

/-- Every $x^n \in \mathcal{T}_\epsilon^n(p)$ has strictly positive product probability. -/
theorem toReal_pi_const_pos_of_mem_typicalSet [Fintype α] [DecidableEq α]
    {p : PMF α} {n : ℕ} {ε : ℝ} {x : Fin n → α} (hx : x ∈ typicalSet p n ε) :
    0 < (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_pos fun i _ ↦ ENNReal.toReal_pos
    ((p.mem_support_iff _).mp (mem_support_of_mem_typicalSet hx i)) (p.apply_ne_top _)

private lemma log_toReal_pi_const_eq_sum [Fintype α] [DecidableEq α]
    {p : PMF α} {n : ℕ} {ε : ℝ} {x : Fin n → α} (hx : x ∈ typicalSet p n ε) :
    Real.log ((PMF.pi (fun _ : Fin n ↦ p) x).toReal) =
      (n : ℝ) * ∑ a : α, empiricalFreq x a * Real.log (p a).toReal := by
  have hpos : ∀ i : Fin n, (p (x i)).toReal ≠ 0 := fun i ↦
    (ENNReal.toReal_pos ((p.mem_support_iff _).mp (mem_support_of_mem_typicalSet hx i))
      (p.apply_ne_top _)).ne'
  rw [PMF.pi_apply, ENNReal.toReal_prod, Real.log_prod (fun i _ ↦ hpos i),
    ← Finset.sum_fiberwise_of_maps_to (g := x) (fun i _ ↦ Finset.mem_univ (x i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul, ← empiricalCount_def,
    ← mul_empiricalFreq_eq_empiricalCount, mul_assoc]

private lemma sum_toReal_mul_log_eq_neg_entropy [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal * Real.log (p a).toReal = -pmfShannonEntropyReal p := by
  rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by simp only [Real.negMulLog_def]; ring

private lemma log_toReal_nonpos (p : PMF α) (a : α) : Real.log (p a).toReal ≤ 0 := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p a)) with h0 | hpos
  · rw [← h0, Real.log_zero]
  · exact Real.log_nonpos hpos.le (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a))

/-- **Typical sequence log-probability lower bound**:
$\log p^{\otimes n}(x^n) \ge -n (1 + \epsilon) H_{\mathbb{R}}(p)$. -/
theorem log_toReal_pi_const_ge_of_mem_typicalSet [Fintype α] [DecidableEq α]
    {p : PMF α} {n : ℕ} {ε : ℝ} {x : Fin n → α} (hx : x ∈ typicalSet p n ε) :
    -(n : ℝ) * (1 + ε) * pmfShannonEntropyReal p ≤
      Real.log ((PMF.pi (fun _ : Fin n ↦ p) x).toReal) := by
  rw [log_toReal_pi_const_eq_sum hx]
  have hsum : ∑ a : α, (1 + ε) * (p a).toReal * Real.log (p a).toReal ≤
      ∑ a : α, empiricalFreq x a * Real.log (p a).toReal :=
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonpos_right (by linarith [(abs_le.mp (mem_typicalSet_iff.mp hx a)).2])
        (log_toReal_nonpos p a)
  have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
  have h1 : (∑ a : α, (1 + ε) * (p a).toReal * Real.log (p a).toReal) =
      (1 + ε) * ∑ a : α, (p a).toReal * Real.log (p a).toReal := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, sum_toReal_mul_log_eq_neg_entropy] at hmul; linarith

/-- **Typical sequence log-probability upper bound**:
$\log p^{\otimes n}(x^n) \le -n (1 - \epsilon) H_{\mathbb{R}}(p)$. -/
theorem log_toReal_pi_const_le_of_mem_typicalSet [Fintype α] [DecidableEq α]
    {p : PMF α} {n : ℕ} {ε : ℝ} {x : Fin n → α} (hx : x ∈ typicalSet p n ε) :
    Real.log ((PMF.pi (fun _ : Fin n ↦ p) x).toReal) ≤
      -(n : ℝ) * (1 - ε) * pmfShannonEntropyReal p := by
  rw [log_toReal_pi_const_eq_sum hx]
  have hsum : ∑ a : α, empiricalFreq x a * Real.log (p a).toReal ≤
      ∑ a : α, (1 - ε) * (p a).toReal * Real.log (p a).toReal :=
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonpos_right (by linarith [(abs_le.mp (mem_typicalSet_iff.mp hx a)).1])
        (log_toReal_nonpos p a)
  have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
  have h1 : (∑ a : α, (1 - ε) * (p a).toReal * Real.log (p a).toReal) =
      (1 - ε) * ∑ a : α, (p a).toReal * Real.log (p a).toReal := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, sum_toReal_mul_log_eq_neg_entropy] at hmul; linarith

/-- **Typical sequence probability lower bound**:
$\exp(-n (1 + \epsilon) H_{\mathbb{R}}(p)) \le p^{\otimes n}(x^n)$. -/
theorem exp_le_toReal_pi_const_of_mem_typicalSet [Fintype α] [DecidableEq α]
    {p : PMF α} {n : ℕ} {ε : ℝ} {x : Fin n → α} (hx : x ∈ typicalSet p n ε) :
    Real.exp (-(n : ℝ) * (1 + ε) * pmfShannonEntropyReal p) ≤
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
  rw [← Real.exp_log (toReal_pi_const_pos_of_mem_typicalSet hx)]
  exact Real.exp_le_exp.mpr (log_toReal_pi_const_ge_of_mem_typicalSet hx)

/-- **Typical sequence probability upper bound**:
$p^{\otimes n}(x^n) \le \exp(-n (1 - \epsilon) H_{\mathbb{R}}(p))$. -/
theorem toReal_pi_const_le_exp_of_mem_typicalSet [Fintype α] [DecidableEq α]
    {p : PMF α} {n : ℕ} {ε : ℝ} {x : Fin n → α} (hx : x ∈ typicalSet p n ε) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
      Real.exp (-(n : ℝ) * (1 - ε) * pmfShannonEntropyReal p) := by
  rw [← Real.exp_log (toReal_pi_const_pos_of_mem_typicalSet hx)]
  exact Real.exp_le_exp.mpr (log_toReal_pi_const_le_of_mem_typicalSet hx)

/-- Typicality entropy slack $\delta(\epsilon) = \epsilon (H(X, Y) + H(X))$ (Section IV). -/
def typicalityDelta [Fintype α] [Fintype β] (p : PMF (α × β)) (ε : ℝ) : ℝ :=
  ε * (pmfShannonEntropyReal p + pmfShannonEntropyReal (p.map Prod.fst))

/-- Definitional unfolding of `typicalityDelta`. -/
lemma typicalityDelta_def [Fintype α] [Fintype β] (p : PMF (α × β)) (ε : ℝ) :
    typicalityDelta p ε =
      ε * (pmfShannonEntropyReal p + pmfShannonEntropyReal (p.map Prod.fst)) := rfl

/-- For $\epsilon \ge 0$, `typicalityDelta p ε` is nonnegative. -/
theorem typicalityDelta_nonneg [Fintype α] [Fintype β] (p : PMF (α × β))
    {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ typicalityDelta p ε :=
  mul_nonneg hε (add_nonneg (pmfShannonEntropyReal_nonneg _) (pmfShannonEntropyReal_nonneg _))

/-- As $\epsilon \to 0$, $\lim_{\epsilon \to 0} \delta(\epsilon) = 0$ (Section IV, line 208). -/
theorem tendsto_typicalityDelta_zero [Fintype α] [Fintype β] (p : PMF (α × β)) :
    Filter.Tendsto (typicalityDelta p) (nhds 0) (nhds 0) := by
  have h : Continuous (typicalityDelta p) := by
    unfold typicalityDelta; exact continuous_id.mul continuous_const
  simpa [typicalityDelta_def] using h.tendsto 0

/-- Conditional entropy $H(Y \mid X)$ of `p : PMF (α × β)` equals $H(p) - H(\mathrm{fst}_\# p)$. -/
theorem condEntropyReal_swap_toMeasure [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) :
    condEntropyReal (p.toMeasure.map Prod.swap) =
      pmfShannonEntropyReal p - pmfShannonEntropyReal (p.map Prod.fst) := by
  have hchain := shannonEntropyReal_eq_fst_add_condEntropyReal_swap p.toMeasure
  have hfst : p.toMeasure.fst = (p.map Prod.fst).toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst]
  rw [shannonEntropyReal_toMeasure, hfst, shannonEntropyReal_toMeasure] at hchain; linarith

/-- **Conditionally typical sequence probability lower bound** (Bloch–Barros Theorem 2.2). -/
theorem toReal_pi_const_ge_of_mem_condTypicalSet [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p : PMF (α × β)) {n : ℕ} {ε : ℝ}
    {x : Fin n → α} {y : Fin n → β} (hy : y ∈ condTypicalSet p n ε x) :
    (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal *
        Real.exp (-(n : ℝ) * (pmfShannonEntropyReal p -
          pmfShannonEntropyReal (p.map Prod.fst) + typicalityDelta p ε)) ≤
      (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal := by
  have h1 := toReal_pi_const_le_exp_of_mem_typicalSet (mem_typicalSet_map_fst p hy)
  have h2 := exp_le_toReal_pi_const_of_mem_typicalSet (mem_condTypicalSet_iff.mp hy)
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans (le_trans ?_ h2)
  rw [← Real.exp_add, typicalityDelta_def]; exact le_of_eq (by congr 1; ring)

/-- **Conditionally typical sequence probability upper bound** (Bloch–Barros Theorem 2.2). -/
theorem toReal_pi_const_le_of_mem_condTypicalSet [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p : PMF (α × β)) {n : ℕ} {ε : ℝ}
    {x : Fin n → α} {y : Fin n → β} (hy : y ∈ condTypicalSet p n ε x) :
    (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal ≤
      (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal *
        Real.exp (-(n : ℝ) * (pmfShannonEntropyReal p -
          pmfShannonEntropyReal (p.map Prod.fst) - typicalityDelta p ε)) := by
  have h1 := exp_le_toReal_pi_const_of_mem_typicalSet (mem_typicalSet_map_fst p hy)
  have h2 := toReal_pi_const_le_exp_of_mem_typicalSet (mem_condTypicalSet_iff.mp hy)
  refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)))
  rw [← Real.exp_add, typicalityDelta_def]; exact le_of_eq (by congr 1; ring)

/-- Summing $p_{X Y}^{\otimes n}(x^n, y^n)$ over $y^n \in \beta^n$ yields $p_X^{\otimes n}(x^n)$. -/
theorem sum_toReal_pi_const_snd_eq [Finite α] [Fintype β]
    (p : PMF (α × β)) {n : ℕ} (x : Fin n → α) :
    ∑ y : Fin n → β, (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal =
      (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal := by
  classical
  simp only [PMF.pi_apply, ENNReal.toReal_prod]
  rw [← Fintype.prod_sum (f := fun (i : Fin n) (b : β) ↦ (p (x i, b)).toReal)]
  exact Finset.prod_congr rfl fun i _ ↦ (toReal_map_fst_apply p (x i)).symm

/-- **Cardinality upper bound on `condTypicalSet`** (Section IV-B, line 402). -/
theorem card_condTypicalSet_le_exp [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : PMF (α × β)) (n : ℕ) (ε : ℝ) (x : Fin n → α) :
    ((condTypicalSet p n ε x).card : ℝ) ≤
      Real.exp ((n : ℝ) * (pmfShannonEntropyReal p -
        pmfShannonEntropyReal (p.map Prod.fst) + typicalityDelta p ε)) := by
  rcases (condTypicalSet p n ε x).eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; exact Real.exp_nonneg _
  · have hpx_pos := toReal_pi_const_pos_of_mem_typicalSet (mem_typicalSet_map_fst p hy₀)
    set E := (n : ℝ) * (pmfShannonEntropyReal p - pmfShannonEntropyReal (p.map Prod.fst) +
      typicalityDelta p ε)
    have hsum : ((condTypicalSet p n ε x).card : ℝ) *
        ((PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal * Real.exp (-E)) ≤
        (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun y hy ↦ ?_).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
          (sum_toReal_pi_const_snd_eq p x))
      simpa [E, neg_mul] using toReal_pi_const_ge_of_mem_condTypicalSet p hy
    have h1 : ((condTypicalSet p n ε x).card : ℝ) * Real.exp (-E) ≤ 1 :=
      le_of_mul_le_mul_left (by linarith) hpx_pos
    calc ((condTypicalSet p n ε x).card : ℝ)
        = ((condTypicalSet p n ε x).card : ℝ) * Real.exp (-E) * Real.exp E := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp E := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg E)
      _ = Real.exp E := one_mul _

/-- **Quadratic conditionally typical probability sum bound** (`\label{Isolated Variance}`). -/
theorem sum_sq_toReal_pi_const_condTypicalSet_le [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p : PMF (α × β)) (n : ℕ) (ε : ℝ) (x : Fin n → α) :
    ∑ y ∈ condTypicalSet p n ε x,
        ((PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal) ^ 2 ≤
      ((PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal) ^ 2 *
        Real.exp (-(n : ℝ) * (pmfShannonEntropyReal p -
          pmfShannonEntropyReal (p.map Prod.fst) - 3 * typicalityDelta p ε)) := by
  set Hc := pmfShannonEntropyReal p - pmfShannonEntropyReal (p.map Prod.fst)
  set px := (PMF.pi (fun _ : Fin n ↦ p.map Prod.fst) x).toReal
  calc ∑ y ∈ condTypicalSet p n ε x,
        ((PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal) ^ 2
      ≤ ∑ _y ∈ condTypicalSet p n ε x,
          (px * Real.exp (-(n : ℝ) * (Hc - typicalityDelta p ε))) ^ 2 :=
        Finset.sum_le_sum fun y hy ↦ pow_le_pow_left₀ ENNReal.toReal_nonneg
          (toReal_pi_const_le_of_mem_condTypicalSet p hy) 2
    _ ≤ Real.exp ((n : ℝ) * (Hc + typicalityDelta p ε)) *
          (px * Real.exp (-(n : ℝ) * (Hc - typicalityDelta p ε))) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_condTypicalSet_le_exp p n ε x) (sq_nonneg _)
    _ = px ^ 2 * Real.exp (-(n : ℝ) * (Hc - 3 * typicalityDelta p ε)) := by
        have hexp : (px * Real.exp (-(n : ℝ) * (Hc - typicalityDelta p ε))) ^ 2 =
            px ^ 2 * (Real.exp (-(n : ℝ) * (Hc - typicalityDelta p ε)) *
              Real.exp (-(n : ℝ) * (Hc - typicalityDelta p ε))) := by ring
        rw [hexp, ← mul_assoc, mul_comm (Real.exp ((n : ℝ) * (Hc + typicalityDelta p ε))) (px ^ 2),
          mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- Atypical probability $\mathbb{P}[X^n \notin \mathcal{T}_\epsilon^n(p)]$. -/
def atypicalProb [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ) (ε : ℝ) : ℝ :=
  ∑ x ∈ (typicalSet p n ε)ᶜ, (PMF.pi (fun _ : Fin n ↦ p) x).toReal

/-- Definitional unfolding of `atypicalProb`. -/
lemma atypicalProb_def [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ) (ε : ℝ) :
    atypicalProb p n ε = ∑ x ∈ (typicalSet p n ε)ᶜ, (PMF.pi (fun _ : Fin n ↦ p) x).toReal := rfl

/-- `atypicalProb p n ε` is nonnegative. -/
theorem atypicalProb_nonneg [Fintype α] [DecidableEq α] (p : PMF α) (n : ℕ) (ε : ℝ) :
    0 ≤ atypicalProb p n ε :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `atypicalProb p n ε` equals the real measure of $\{x^n \notin \mathcal{T}_\epsilon^n(p)\}$. -/
theorem atypicalProb_eq_measureReal [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) (n : ℕ) (ε : ℝ) :
    atypicalProb p n ε =
      ((PMF.pi (fun _ : Fin n ↦ p)).toMeasure).real {x : Fin n → α | x ∉ typicalSet p n ε} := by
  let P := PMF.pi (fun _ : Fin n ↦ p)
  have hset : ({x : Fin n → α | x ∉ typicalSet p n ε} : Set (Fin n → α)) =
      (((typicalSet p n ε)ᶜ : Finset (Fin n → α)) : Set (Fin n → α)) := by ext x; simp
  rw [hset, Measure.real, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum fun x _ ↦ P.apply_ne_top x, atypicalProb_def]

private lemma sum_pi_const_cons_apply [Fintype α] (p : PMF α) (n : ℕ) (w : α → ℝ) (Φ : ℝ → ℝ) :
    ∑ x : Fin (n + 1) → α,
        (PMF.pi (fun _ : Fin (n + 1) ↦ p) x).toReal * Φ (∑ i : Fin (n + 1), w (x i)) =
      ∑ u : α, ∑ y : Fin n → α,
        (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal * Φ (w u + ∑ i : Fin n, w (y i)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hpi : (PMF.pi (fun _ : Fin (n + 1) ↦ p) (Fin.cons u y)).toReal =
      (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal := by
    rw [PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succ, ENNReal.toReal_mul]; rfl
  dsimp only [Fin.consEquiv_apply]; rw [hpi, Fin.sum_univ_succ]; rfl

private lemma sum_prod_factor [Fintype α] (p : PMF α) (n : ℕ) (g : α → ℝ) (h : (Fin n → α) → ℝ) :
    (∑ u : α, ∑ y : Fin n → α, (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal *
        (g u * h y)) =
      (∑ u : α, (p u).toReal * g u) *
        (∑ y : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p) y).toReal * h y) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_pi_const_first_moment_eq_zero [Fintype α] (p : PMF α) {w : α → ℝ}
    (hw0 : ∑ u : α, (p u).toReal * w u = 0) (n : ℕ) :
    ∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p) x).toReal * (∑ i : Fin n, w (x i)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_pi_const_cons_apply p n w (fun t ↦ t)]
    have hsplit : ∀ (u : α) (y : Fin n → α),
        (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal * (w u + ∑ i : Fin n, w (y i)) =
          (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal * (w u * (1 : ℝ)) +
            (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal *
              ((1 : ℝ) * ∑ i : Fin n, w (y i)) := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, sum_prod_factor]
    simp only [mul_one, hw0, ih, zero_mul, mul_zero, add_zero]

private lemma sq_le_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : t ^ 2 ≤ 1 := by
  nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]

private lemma sum_pi_const_second_moment_le [Fintype α] (p : PMF α) {w : α → ℝ}
    (hw0 : ∑ u : α, (p u).toReal * w u = 0) (hw1 : ∀ u : α, |w u| ≤ 1) (n : ℕ) :
    ∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p) x).toReal * (∑ i : Fin n, w (x i)) ^ 2 ≤
      (n : ℝ) := by
  have hw_sq_le : ∑ u : α, (p u).toReal * w u ^ 2 ≤ 1 := by
    rw [← p.sum_toReal_eq_one]
    exact Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
      (sq_le_one_of_abs_le_one (hw1 u))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_pi_const_cons_apply p n w (fun t ↦ t ^ 2)]
    have hsplit : ∀ (u : α) (y : Fin n → α),
        (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal *
            (w u + ∑ i : Fin n, w (y i)) ^ 2 =
          (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal * (w u ^ 2 * (1 : ℝ)) +
            ((p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal *
              (w u * (2 * ∑ i : Fin n, w (y i))) +
            (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal *
              ((1 : ℝ) * (∑ i : Fin n, w (y i)) ^ 2)) := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, sum_prod_factor]
    simp only [mul_one, one_mul, hw0, zero_mul, zero_add, p.sum_toReal_eq_one,
      (PMF.pi (fun _ : Fin n ↦ p)).sum_toReal_eq_one, Nat.cast_add, Nat.cast_one]
    linarith

private lemma sum_pi_const_fourth_moment_le [Fintype α] (p : PMF α) {w : α → ℝ}
    (hw0 : ∑ u : α, (p u).toReal * w u = 0) (hw1 : ∀ u : α, |w u| ≤ 1) (n : ℕ) :
    ∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p) x).toReal * (∑ i : Fin n, w (x i)) ^ 4 ≤
      3 * (n : ℝ) ^ 2 := by
  have hw_sq_le : ∑ u : α, (p u).toReal * w u ^ 2 ≤ 1 := by
    rw [← p.sum_toReal_eq_one]
    exact Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
      (sq_le_one_of_abs_le_one (hw1 u))
  have hw_pow4_le : ∑ u : α, (p u).toReal * w u ^ 4 ≤ 1 := by
    rw [← p.sum_toReal_eq_one]
    have h4 : ∀ u : α, w u ^ 4 ≤ 1 := fun u ↦ by
      nlinarith [sq_le_one_of_abs_le_one (hw1 u), sq_nonneg (w u)]
    exact Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (h4 u)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_pi_const_cons_apply p n w (fun t ↦ t ^ 4)]
    have hsplit : ∀ (u : α) (y : Fin n → α),
        (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal *
            (w u + ∑ i : Fin n, w (y i)) ^ 4 =
          (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal * (w u ^ 4 * (1 : ℝ)) +
            ((p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal *
              ((4 * w u ^ 3) * ∑ i : Fin n, w (y i)) +
            ((p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal *
              ((6 * w u ^ 2) * (∑ i : Fin n, w (y i)) ^ 2) +
            ((p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal *
              (w u * ((4 : ℝ) * (∑ i : Fin n, w (y i)) ^ 3)) +
            (p u).toReal * (PMF.pi (fun _ : Fin n ↦ p) y).toReal *
              ((1 : ℝ) * (∑ i : Fin n, w (y i)) ^ 4)))) := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, sum_prod_factor]
    have hm1 := sum_pi_const_first_moment_eq_zero p hw0 n
    have hm2 := sum_pi_const_second_moment_le p hw0 hw1 n
    have hm2_nn : 0 ≤ ∑ y : Fin n → α,
        (PMF.pi (fun _ : Fin n ↦ p) y).toReal * (∑ i : Fin n, w (y i)) ^ 2 :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hw6 : ∑ u : α, (p u).toReal * (6 * w u ^ 2) ≤ 6 := by
      have heq : (∑ u : α, (p u).toReal * (6 * w u ^ 2)) =
          6 * ∑ u : α, (p u).toReal * w u ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    simp only [mul_one, one_mul, hm1, mul_zero, zero_add, hw0, zero_mul, p.sum_toReal_eq_one,
      (PMF.pi (fun _ : Fin n ↦ p)).sum_toReal_eq_one, Nat.cast_add, Nat.cast_one]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith

/-- **Non-asymptotic fourth-moment upper bound on `atypicalProb`**:
$\mathbb{P}[X^n \notin \mathcal{T}_\epsilon^n(p)] \le
\frac{1}{n^2} \sum_{a : p(a) \ne 0} \frac{3}{(\epsilon p(a))^4}$. -/
theorem atypicalProb_le_div_sq [Fintype α] [DecidableEq α] (p : PMF α) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    atypicalProb p n ε ≤
      (∑ a ∈ Finset.univ.filter (fun a : α ↦ p a ≠ 0), 3 / (ε * (p a).toReal) ^ 4) /
        (n : ℝ) ^ 2 := by
  let P := PMF.pi (fun _ : Fin n ↦ p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let supp : Finset α := Finset.univ.filter (fun a : α ↦ p a ≠ 0)
  let bad (a : α) : Finset (Fin n → α) :=
    Finset.univ.filter fun x : Fin n → α ↦ ε * (p a).toReal < |empiricalFreq x a - (p a).toReal|
  have hunion : atypicalProb p n ε ≤ ∑ a ∈ supp, ∑ x ∈ bad a, (P x).toReal := by
    rw [atypicalProb_def, ← Finset.univ_inter (typicalSet p n ε)ᶜ, ← Finset.sum_ite_mem]
    calc ∑ x : Fin n → α, (if x ∈ (typicalSet p n ε)ᶜ then (P x).toReal else 0)
        ≤ ∑ x : Fin n → α, ∑ a ∈ supp, (if x ∈ bad a then (P x).toReal else 0) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          split_ifs with hx
          · by_cases hPx : (P x).toReal = 0
            · rw [hPx]; exact Finset.sum_nonneg fun a _ ↦ by split_ifs <;> linarith
            · rw [Finset.mem_compl, mem_typicalSet_iff, not_forall] at hx
              obtain ⟨a, ha⟩ := hx; rw [not_le] at ha
              have hpa : p a ≠ 0 := fun hpa0 ↦ by
                simp only [hpa0, ENNReal.toReal_zero, mul_zero, sub_zero,
                  abs_of_nonneg (empiricalFreq_nonneg x a)] at ha
                rw [empiricalFreq_def, div_pos_iff_of_pos_right hn_pos, Nat.cast_pos,
                  empiricalCount_def, Finset.card_pos] at ha
                obtain ⟨i, hi⟩ := ha
                have hPi0 : P x = 0 := Finset.prod_eq_zero_iff.mpr
                  ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2 ▸ hpa0⟩
                exact hPx (by simp [hPi0])
              have hxbad : x ∈ bad a := Finset.mem_filter.mpr ⟨Finset.mem_univ x, ha⟩
              calc (P x).toReal
                  = if x ∈ bad a then (P x).toReal else 0 := by simp [hxbad]
                _ ≤ ∑ b ∈ supp, if x ∈ bad b then (P x).toReal else 0 :=
                    Finset.single_le_sum (f := fun b ↦ if x ∈ bad b then (P x).toReal else 0)
                      (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpa⟩)
          · exact Finset.sum_nonneg fun a _ ↦ by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      _ = ∑ a ∈ supp, ∑ x ∈ bad a, (P x).toReal := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_div]; refine hunion.trans (Finset.sum_le_sum fun a ha ↦ ?_)
  have hqa_pos : 0 < (p a).toReal :=
    ENNReal.toReal_pos (Finset.mem_filter.mp ha).2 (p.apply_ne_top a)
  let w : α → ℝ := fun u ↦ (if u = a then 1 else 0) - (p a).toReal
  have hw0 : ∑ u : α, (p u).toReal * w u = 0 := by
    have hsum1 : ∑ u : α, (p u).toReal * (if u = a then (1 : ℝ) else 0) = (p a).toReal := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum2 : ∑ u : α, (p u).toReal * (p a).toReal = (p a).toReal := by
      rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    simp only [w, mul_sub, Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
  have hw1 : ∀ u : α, |w u| ≤ 1 := fun u ↦ by
    have h1 : (p a).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)
    dsimp only [w]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_w : ∀ x : Fin n → α,
      ∑ i : Fin n, w (x i) = (n : ℝ) * (empiricalFreq x a - (p a).toReal) := fun x ↦ by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, mul_empiricalFreq_eq_empiricalCount, empiricalCount_def,
      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hmarkov : ((n : ℝ) * (ε * (p a).toReal)) ^ 4 * ∑ x ∈ bad a, (P x).toReal ≤
      ∑ x : Fin n → α, (P x).toReal * (∑ i : Fin n, w (x i)) ^ 4 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg (by positivity))
    have hmul_lt : (n : ℝ) * (ε * (p a).toReal) ≤
        |(n : ℝ) * (empiricalFreq x a - (p a).toReal)| := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact (mul_lt_mul_of_pos_left (Finset.mem_filter.mp hx).2 hn_pos).le
    have hpow : ((n : ℝ) * (ε * (p a).toReal)) ^ 4 ≤ (∑ i : Fin n, w (x i)) ^ 4 := by
      have h4 : |(n : ℝ) * (empiricalFreq x a - (p a).toReal)| ^ 4 =
          ((n : ℝ) * (empiricalFreq x a - (p a).toReal)) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [hsum_w x, ← h4]; exact pow_le_pow_left₀ (by positivity) hmul_lt 4
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
  have hle4 := (le_div_iff₀' (by positivity : 0 < ((n : ℝ) * (ε * (p a).toReal)) ^ 4)).mpr
    (hmarkov.trans (sum_pi_const_fourth_moment_le p hw0 hw1 n))
  refine hle4.trans_eq ?_
  have := hn_pos.ne'; have := (mul_pos hε hqa_pos).ne'; field_simp

/-- **Corollary 2.1 of Bloch–Barros**:
$\lim_{n \to \infty} \mathbb{P}[X^n \notin \mathcal{T}_\epsilon^n(p)] = 0$. -/
theorem tendsto_atypicalProb_zero [Fintype α] [DecidableEq α] (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ atypicalProb p n ε) Filter.atTop (nhds 0) := by
  let C : ℝ := ∑ a ∈ Finset.univ.filter (fun a : α ↦ p a ≠ 0), 3 / (ε * (p a).toReal) ^ 4
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_const_nhds (x := C)).mul (hinv.mul hinv)
    simp only [mul_zero] at h0; exact h0.congr fun n ↦ by rw [div_eq_mul_inv, sq, mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n ↦ atypicalProb_nonneg p n ε) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact atypicalProb_le_div_sq p hn hε

/-- **Super-linear atypical probability decay**:
$\lim_{n \to \infty} n \, \mathbb{P}[X^n \notin \mathcal{T}_\epsilon^n(p)] = 0$. -/
theorem tendsto_mul_atypicalProb_zero [Fintype α] [DecidableEq α] (p : PMF α)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * atypicalProb p n ε) Filter.atTop (nhds 0) := by
  let C : ℝ := ∑ a ∈ Finset.univ.filter (fun a : α ↦ p a ≠ 0), 3 / (ε * (p a).toReal) ^ 4
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto (fun n : ℕ ↦ C / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n : ℕ ↦ mul_nonneg (Nat.cast_nonneg n)
      (atypicalProb_nonneg p n ε)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (mul_le_mul_of_nonneg_left (atypicalProb_le_div_sq p hn hε) hn_pos.le).trans_eq ?_
  have := hn_pos.ne'; dsimp only [C]; field_simp

end Typicality

section CoalitionDealerPMF
variable {L Y : Type*} {X : L → Type*}

/-- Single-letter joint distribution $p_{X_{\mathcal{A}} Y}$ of $(X_{\mathcal{A}}, Y)$. -/
def dmsCoalitionDealerPMF (p : PMF (Y × (∀ l : L, X l))) (A : Finset L) :
    PMF ((∀ l : A, X l.1) × Y) :=
  p.map fun ω ↦ (dmsCoalitionRV A ω, dmsDealerRV ω)

/-- Definitional unfolding of `dmsCoalitionDealerPMF`. -/
lemma dmsCoalitionDealerPMF_def (p : PMF (Y × (∀ l : L, X l))) (A : Finset L) :
    dmsCoalitionDealerPMF p A = p.map fun ω ↦ (dmsCoalitionRV A ω, dmsDealerRV ω) := rfl

private lemma pmfShannonEntropyReal_dmsCoalitionDealerPMF_sub_fst_aux
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (A : Finset L) :
    by classical exact
      pmfShannonEntropyReal (dmsCoalitionDealerPMF p A) -
        pmfShannonEntropyReal ((dmsCoalitionDealerPMF p A).map Prod.fst) =
      dmsCondEntropy p A := by
  classical
  rw [← condEntropyReal_swap_toMeasure (dmsCoalitionDealerPMF p A), dmsCoalitionDealerPMF_def,
    PMF.toMeasure_map _ _ measurable_swap, PMF.map_comp,
    show (Prod.swap ∘ fun ω : Y × (∀ l : L, X l) ↦ (dmsCoalitionRV A ω, dmsDealerRV ω)) =
      fun ω ↦ (dmsDealerRV ω, dmsCoalitionRV A ω) from rfl,
    ← PMF.toMeasure_map _ _ (measurable_dmsDealerRV.prodMk (measurable_dmsCoalitionRV A)),
    dmsCondEntropy_def, condEntropyRVReal_def]

/-- Identity $H(p_{X_{\mathcal{A}} Y}) - H(p_{X_{\mathcal{A}}}) = H(Y \mid X_{\mathcal{A}})$. -/
theorem pmfShannonEntropyReal_dmsCoalitionDealerPMF_sub_fst [DecidableEq L] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [∀ l, Fintype (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (A : Finset L) :
    pmfShannonEntropyReal (dmsCoalitionDealerPMF p A) -
      pmfShannonEntropyReal ((dmsCoalitionDealerPMF p A).map Prod.fst) =
      dmsCondEntropy p A := by
  have h1 (i₁ i₂ : Fintype ((∀ l : A, X l.1) × Y)) :
      @pmfShannonEntropyReal _ i₁ (dmsCoalitionDealerPMF p A) =
        @pmfShannonEntropyReal _ i₂ (dmsCoalitionDealerPMF p A) := by
    rw [Subsingleton.elim i₁ i₂]
  have h2 (i₁ i₂ : Fintype (∀ l : A, X l.1)) :
      @pmfShannonEntropyReal _ i₁ ((dmsCoalitionDealerPMF p A).map Prod.fst) =
        @pmfShannonEntropyReal _ i₂ ((dmsCoalitionDealerPMF p A).map Prod.fst) := by
    rw [Subsingleton.elim i₁ i₂]
  rw [← pmfShannonEntropyReal_dmsCoalitionDealerPMF_sub_fst_aux p A]
  exact congrArg₂ (· - ·) (h1 _ _) (h2 _ _)

end CoalitionDealerPMF
end Papers.arxiv_2601_09640
end
