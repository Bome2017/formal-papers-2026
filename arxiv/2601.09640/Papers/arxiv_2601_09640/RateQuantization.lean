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

/-!
# Extremal Conditional Entropies and Section IV-D Quantized Piece-Count Rates

Formalization of the Section III target rate expression (Theorem 1) and
Section IV-D quantized binning piece-count choices (Eq. (26), Eq. (27), and Eq. (28)) of Miller
and Chou, "Secret Sharing with Additive Access Structures from Correlated Random Variables"
(arXiv:2601.09640v1):

- Maximum authorized single-letter conditional entropy `maxAuthCondEntropy` and minimum unauthorized
  single-letter conditional entropy `minUnauthCondEntropy`, with time monotonicity and locality.
- Target achievable rate tuple `achievableAASRate`.
- Quantized message and secret piece counts `quantizedMsgPieces` ($k_t$) and
  `quantizedSecretPieces` ($\sigma_t$), incremental public message rates `quantizedMsgStepRate`
  ($R'_t = (k_t - k_{t-1})\epsilon$), telescoping sum identity `sum_quantizedMsgStepRate_eq`, and
  $\epsilon \to 0^+$ rate limits (`tendsto_quantizedMsgRate`, `tendsto_sum_quantizedMsgStepRate`,
  `tendsto_quantizedSecretRate`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_09640

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

section RateFunctionsAndQuantization
variable {L : Type*} {T : ℕ} {Y : Type*} {X : L → Type*}

/-- Single-letter conditional entropy `dmsCondEntropy p S` is nonnegative. -/
theorem dmsCondEntropy_nonneg [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (S : Finset L) : 0 ≤ dmsCondEntropy p S := by
  classical
  rw [dmsCondEntropy_def]
  exact condEntropyRVReal_nonneg dmsDealerRV (dmsCoalitionRV S) p.toMeasure

/-- Maximum authorized single-letter conditional entropy
$\max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}})$ at time step $t$
(Section III, Theorem 1, line 172 of Miller–Chou, arXiv:2601.09640v1). -/
def maxAuthCondEntropy [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T) (t : Fin T) : ℝ :=
  (aas.auth t).sup' (aas.auth_nonempty t) (dmsCondEntropy p)

/-- Definitional unfolding of `maxAuthCondEntropy`. -/
lemma maxAuthCondEntropy_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T) (t : Fin T) :
    maxAuthCondEntropy p aas t =
      (aas.auth t).sup' (aas.auth_nonempty t) (dmsCondEntropy p) := by rfl

/-- Minimum unauthorized single-letter conditional entropy
$\min_{\mathcal{U} \in \mathbb{U}_t} H(Y \mid X_{\mathcal{U}})$ at time step $t$
(Section III, Theorem 1, line 171 of Miller–Chou, arXiv:2601.09640v1). -/
def minUnauthCondEntropy [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) (t : Fin T) : ℝ :=
  (aas.unauth t).inf' (hU t) (dmsCondEntropy p)

/-- Definitional unfolding of `minUnauthCondEntropy`. -/
lemma minUnauthCondEntropy_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) (t : Fin T) :
    minUnauthCondEntropy p aas hU t = (aas.unauth t).inf' (hU t) (dmsCondEntropy p) := by rfl

/-- **Theorem 1 target secret rate tuple**
$R_t = \min_{\mathcal{U} \in \mathbb{U}_t} H(Y \mid X_{\mathcal{U}}) -
\max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}})$
(Section III, Theorem 1, lines 168–175 of Miller–Chou, arXiv:2601.09640v1). -/
def achievableAASRate [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) (t : Fin T) : ℝ :=
  minUnauthCondEntropy p aas hU t - maxAuthCondEntropy p aas t

/-- Definitional unfolding of `achievableAASRate`. -/
lemma achievableAASRate_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) (t : Fin T) :
    achievableAASRate p aas hU t =
      minUnauthCondEntropy p aas hU t - maxAuthCondEntropy p aas t := by rfl

/-- For every $A \in \mathbb{A}_t$,
$H(Y \mid X_A) \le \mathrm{maxAuthCondEntropy}(p, \mathrm{aas}, t)$. -/
theorem le_maxAuthCondEntropy [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (t : Fin T) {A : Finset L} (hA : A ∈ aas.auth t) :
    dmsCondEntropy p A ≤ maxAuthCondEntropy p aas t := by
  rw [maxAuthCondEntropy_def p aas t]
  exact Finset.le_sup' (dmsCondEntropy p) hA

/-- For every $U \in \mathbb{U}_t$,
$\mathrm{minUnauthCondEntropy}(p, \mathrm{aas}, h_U, t) \le H(Y \mid X_U)$. -/
theorem minUnauthCondEntropy_le [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) (t : Fin T)
    {U : Finset L} (hUt : U ∈ aas.unauth t) :
    minUnauthCondEntropy p aas hU t ≤ dmsCondEntropy p U := by
  rw [minUnauthCondEntropy_def p aas hU t]
  exact Finset.inf'_le (dmsCondEntropy p) hUt

/-- `maxAuthCondEntropy p aas t` is nonnegative. -/
theorem maxAuthCondEntropy_nonneg [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T) (t : Fin T) :
    0 ≤ maxAuthCondEntropy p aas t := by
  obtain ⟨A, hA⟩ := aas.auth_nonempty t
  exact (dmsCondEntropy_nonneg p A).trans (le_maxAuthCondEntropy p aas t hA)

/-- `minUnauthCondEntropy p aas hU t` is nonnegative. -/
theorem minUnauthCondEntropy_nonneg [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) (t : Fin T) :
    0 ≤ minUnauthCondEntropy p aas hU t := by
  rw [minUnauthCondEntropy_def p aas hU t]
  exact Finset.le_inf' _ _ fun U _ ↦ dmsCondEntropy_nonneg p U

/-- Because $\mathbb{A}_s \subseteq \mathbb{A}_t$ for $s \le t$, `maxAuthCondEntropy p aas` is
monotone in $t$. -/
theorem monotone_maxAuthCondEntropy [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T) :
    Monotone (maxAuthCondEntropy p aas) :=
  fun s _ hst ↦ Finset.sup'_mono (dmsCondEntropy p) (aas.auth_strictMono.monotone hst)
    (aas.auth_nonempty s)

/-- Because $\mathbb{U}_t \subseteq \mathbb{U}_s$ for $s \le t$, `minUnauthCondEntropy p aas hU`
is monotone in $t$. -/
theorem monotone_minUnauthCondEntropy [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) : Monotone (minUnauthCondEntropy p aas hU) :=
  fun _ t hst ↦ Finset.inf'_mono (dmsCondEntropy p) (aas.unauth_antitone hst) (hU t)

/-- **Time-locality of `achievableAASRate`** (Section III, lines 180–181 of Miller–Chou,
arXiv:2601.09640v1): $R_t$ depends only on $(\mathbb{A}_t, \mathbb{U}_t)$ at time $t$. -/
theorem achievableAASRate_congr_at_time [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas₁ aas₂ : AdditiveAccessStructure L T)
    (hU₁ : ∀ t : Fin T, (aas₁.unauth t).Nonempty) (hU₂ : ∀ t : Fin T, (aas₂.unauth t).Nonempty)
    (t : Fin T) (hAuth : aas₁.auth t = aas₂.auth t) (hUnauth : aas₁.unauth t = aas₂.unauth t) :
    achievableAASRate p aas₁ hU₁ t = achievableAASRate p aas₂ hU₂ t := by
  simp only [achievableAASRate_def, maxAuthCondEntropy_def, minUnauthCondEntropy_def,
    hAuth, hUnauth]

/-- Single-step minimum unauthorized conditional entropy
$\min_{\mathcal{U} \in \mathbb{U}_t} H(Y \mid X_{\mathcal{U}})$ requiring `(aas.unauth t).Nonempty`
only at step $t$. -/
def minUnauthCondEntropyAt [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (hUt : (aas.unauth t).Nonempty) : ℝ :=
  (aas.unauth t).inf' hUt (dmsCondEntropy p)

/-- Definitional unfolding of `minUnauthCondEntropyAt`. -/
lemma minUnauthCondEntropyAt_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (hUt : (aas.unauth t).Nonempty) :
    minUnauthCondEntropyAt p aas t hUt = (aas.unauth t).inf' hUt (dmsCondEntropy p) := by rfl

/-- Single-step target secret rate
$R_t = \min_{\mathcal{U} \in \mathbb{U}_t} H(Y \mid X_{\mathcal{U}}) -
\max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}})$ requiring `(aas.unauth t).Nonempty`
only at step $t$. -/
def achievableAASRateAt [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (hUt : (aas.unauth t).Nonempty) : ℝ :=
  minUnauthCondEntropyAt p aas t hUt - maxAuthCondEntropy p aas t

/-- Definitional unfolding of `achievableAASRateAt`. -/
lemma achievableAASRateAt_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (hUt : (aas.unauth t).Nonempty) :
    achievableAASRateAt p aas t hUt =
      minUnauthCondEntropyAt p aas t hUt - maxAuthCondEntropy p aas t := by rfl

/-- For every $U \in \mathbb{U}_t$ and proof `hUt : (aas.unauth t).Nonempty`,
$\mathrm{minUnauthCondEntropyAt}(p, \mathrm{aas}, t, h_{U_t}) \le H(Y \mid X_U)$. -/
theorem minUnauthCondEntropyAt_le [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (hUt : (aas.unauth t).Nonempty) {U : Finset L} (hU : U ∈ aas.unauth t) :
    minUnauthCondEntropyAt p aas t hUt ≤ dmsCondEntropy p U := by
  rw [minUnauthCondEntropyAt_def p aas t hUt]
  exact Finset.inf'_le (dmsCondEntropy p) hU

/-- Nonnegative target secret rate tuple without a global nonemptiness assumption on
$\mathbb{U}_s$: equals $\max(0, R_t)$ when $\mathbb{U}_t \ne \emptyset$ and $0$ when
$\mathbb{U}_t = \emptyset$. -/
def posAchievableAASRate [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T) (t : Fin T) : ℝ :=
  by classical exact
    if hUt : (aas.unauth t).Nonempty then max 0 (achievableAASRateAt p aas t hUt) else 0

/-- Definitional unfolding of `posAchievableAASRate`. -/
lemma posAchievableAASRate_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T) (t : Fin T) :
    posAchievableAASRate p aas t =
      (by
        classical
        exact if hUt : (aas.unauth t).Nonempty then
          max 0 (achievableAASRateAt p aas t hUt)
        else 0) := by rfl

/-- Evaluation of `posAchievableAASRate` at a step $t$ with `(aas.unauth t).Nonempty`. -/
theorem posAchievableAASRate_eq_max_zero_of_nonempty [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (hUt : (aas.unauth t).Nonempty) :
    posAchievableAASRate p aas t = max 0 (achievableAASRateAt p aas t hUt) := by
  classical
  rw [posAchievableAASRate_def p aas t]
  exact dite_eq_left hUt

/-- Evaluation of `posAchievableAASRate` at a step $t$ with `¬ (aas.unauth t).Nonempty`. -/
theorem posAchievableAASRate_eq_zero_of_not_nonempty [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (t : Fin T) (hUt : ¬ (aas.unauth t).Nonempty) :
    posAchievableAASRate p aas t = 0 := by
  classical
  rw [posAchievableAASRate_def p aas t]
  exact dite_eq_right hUt

/-- When `(aas.unauth t).Nonempty` holds for all $t$, `posAchievableAASRate p aas t` equals
`max 0 (achievableAASRate p aas hU t)`. -/
theorem posAchievableAASRate_eq_max_zero [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) (t : Fin T) :
    posAchievableAASRate p aas t = max 0 (achievableAASRate p aas hU t) :=
  posAchievableAASRate_eq_max_zero_of_nonempty p aas t (hU t)

/-- **Section IV-D quantized message piece count** $k_t$ (Eq. (26), lines 977–980). -/
def quantizedMsgPieces [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (δ : ℝ → ℝ) (ε : ℝ) (t : Fin T) : ℤ := ⌈(maxAuthCondEntropy p aas t + δ ε) / ε⌉

/-- Definitional unfolding of `quantizedMsgPieces`. -/
lemma quantizedMsgPieces_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (δ : ℝ → ℝ) (ε : ℝ) (t : Fin T) :
    quantizedMsgPieces p aas δ ε t = ⌈(maxAuthCondEntropy p aas t + δ ε) / ε⌉ := by rfl

/-- **Section IV-D quantized secret piece count** $\sigma_t$ (Eq. (27), lines 981–984). -/
def quantizedSecretPieces [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) (δ : ℝ → ℝ) (ε : ℝ) (t : Fin T) : ℤ :=
  ⌊(minUnauthCondEntropy p aas hU t - ε * (quantizedMsgPieces p aas δ ε t : ℝ) - δ ε) / ε⌋

/-- Definitional unfolding of `quantizedSecretPieces`. -/
lemma quantizedSecretPieces_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) (δ : ℝ → ℝ) (ε : ℝ) (t : Fin T) :
    quantizedSecretPieces p aas hU δ ε t =
      ⌊(minUnauthCondEntropy p aas hU t -
        ε * (quantizedMsgPieces p aas δ ε t : ℝ) - δ ε) / ε⌋ := by rfl

/-- For $\epsilon \ge 0$, the quantized message piece count $k_t$ is monotone in $t$
($k_{t-1} \le k_t$, matching Section IV-A line 234 of Miller–Chou, arXiv:2601.09640v1). -/
theorem monotone_quantizedMsgPieces [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (δ : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Monotone (quantizedMsgPieces p aas δ ε) := by
  intro s t hst
  rw [quantizedMsgPieces_def, quantizedMsgPieces_def]
  exact Int.ceil_mono (div_le_div_of_nonneg_right
    (add_le_add (monotone_maxAuthCondEntropy p aas hst) le_rfl) hε)

/-- **Section IV-D incremental public message rate**
$R'_t \triangleq (k_t - k_{t-1})\epsilon$ with $k_{-1} \triangleq 0$
(Section IV-A line 230 and Section IV-D line 987 of Miller–Chou, arXiv:2601.09640v1). -/
def quantizedMsgStepRate [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (δ : ℝ → ℝ) (ε : ℝ) (t : Fin T) : ℝ :=
  if _ : t.val = 0 then (quantizedMsgPieces p aas δ ε t : ℝ) * ε
  else ((quantizedMsgPieces p aas δ ε t : ℝ) -
    (quantizedMsgPieces p aas δ ε ⟨t.val - 1, by omega⟩ : ℝ)) * ε

/-- Definitional unfolding of `quantizedMsgStepRate`. -/
lemma quantizedMsgStepRate_def [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (δ : ℝ → ℝ) (ε : ℝ) (t : Fin T) :
    quantizedMsgStepRate p aas δ ε t =
      if _ : t.val = 0 then (quantizedMsgPieces p aas δ ε t : ℝ) * ε
      else ((quantizedMsgPieces p aas δ ε t : ℝ) -
        (quantizedMsgPieces p aas δ ε ⟨t.val - 1, by omega⟩ : ℝ)) * ε := by rfl

/-- When $\epsilon \ge 0$ and $\delta(\epsilon) \ge 0$, the incremental message rate
$R'_t = (k_t - k_{t-1})\epsilon$ is nonnegative at every step $t \in \mathrm{Fin}\,T$. -/
theorem quantizedMsgStepRate_nonneg [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    {δ : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ ε) (t : Fin T) :
    0 ≤ quantizedMsgStepRate p aas δ ε t := by
  rw [quantizedMsgStepRate_def]
  split_ifs with h0
  · refine mul_nonneg ?_ hε
    have hnum : 0 ≤ (maxAuthCondEntropy p aas t + δ ε) / ε :=
      div_nonneg (add_nonneg (maxAuthCondEntropy_nonneg p aas t) hδ) hε
    exact_mod_cast Int.ceil_nonneg hnum
  · refine mul_nonneg (sub_nonneg.mpr ?_) hε
    exact Int.cast_le.mpr (monotone_quantizedMsgPieces p aas δ hε
      (Fin.mk_le_mk.mpr (Nat.sub_le t.val 1)))

/-- **Telescoping cumulative message rate identity** (Eq. (28), line 993):
$\sum_{i \le t} R'_i = k_t \epsilon$. -/
theorem sum_quantizedMsgStepRate_eq [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (δ : ℝ → ℝ) (ε : ℝ) (t : Fin T) :
    (∑ i : {i : Fin T // i ≤ t}, quantizedMsgStepRate p aas δ ε i.1) =
      (quantizedMsgPieces p aas δ ε t : ℝ) * ε := by
  let f : Fin T → ℝ := fun i ↦ (quantizedMsgPieces p aas δ ε i : ℝ) * ε
  have hterm : ∀ i : Fin T, quantizedMsgStepRate p aas δ ε i =
      if _ : i.val = 0 then f i else f i - f ⟨i.val - 1, by omega⟩ := fun i ↦ by
    rw [quantizedMsgStepRate_def]
    split_ifs with h0
    · rfl
    · dsimp only [f]; ring
  simp_rw [hterm]
  have hsub : (∑ i : {i : Fin T // i ≤ t},
      (if _ : i.1.val = 0 then f i.1 else f i.1 - f ⟨i.1.val - 1, by omega⟩)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.val ≤ t.val),
        (if _ : i.val = 0 then f i else f i - f ⟨i.val - 1, by omega⟩) :=
    (Finset.sum_subtype (Finset.univ.filter (fun i : Fin T ↦ i.val ≤ t.val))
      (fun _ ↦ by simp)
      (fun i ↦ if _ : i.val = 0 then f i else f i - f ⟨i.val - 1, by omega⟩)).symm
  rw [hsub]
  have hrec : ∀ (k : ℕ) (hk : k < T),
      (∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.val ≤ k),
        (if _ : i.val = 0 then f i else f i - f ⟨i.val - 1, by omega⟩)) = f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hset : Finset.univ.filter (fun i : Fin T ↦ i.val ≤ 0) = {⟨0, hk⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hset, Finset.sum_singleton, dite_eq_left rfl]
    | succ k ih =>
      intro hk1
      have hk : k < T := Nat.lt_of_succ_lt hk1
      have hset : Finset.univ.filter (fun i : Fin T ↦ i.val ≤ k + 1) =
          insert (⟨k + 1, hk1⟩ : Fin T)
            (Finset.univ.filter (fun i : Fin T ↦ i.val ≤ k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k + 1, hk1⟩ : Fin T) ∉
          Finset.univ.filter (fun i : Fin T ↦ i.val ≤ k) := by simp
      rw [hset, Finset.sum_insert hnot, ih hk, dite_eq_right (Nat.succ_ne_zero k)]
      simp
  exact hrec t.val t.isLt

/-- **Section IV-D cumulative message rate limit** (Eq. (28), lines 989–998 of
Miller–Chou, arXiv:2601.09640v1): if $\lim_{\epsilon \to 0^+} \delta(\epsilon) = 0$, then
$$\lim_{\epsilon \to 0^+} k_t \epsilon =
  \max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}}).$$ -/
theorem tendsto_quantizedMsgRate [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    {δ : ℝ → ℝ} (hδ : Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) (t : Fin T) :
    Filter.Tendsto (fun ε : ℝ ↦ (quantizedMsgPieces p aas δ ε t : ℝ) * ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (maxAuthCondEntropy p aas t)) := by
  set H := maxAuthCondEntropy p aas t
  have hε_lim : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  have hlow : Filter.Tendsto (fun ε : ℝ ↦ H + δ ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds H) := by simpa using tendsto_const_nhds.add hδ
  have hhigh : Filter.Tendsto (fun ε : ℝ ↦ H + δ ε + ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds H) := by simpa using hlow.add hε_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h2 := mul_le_mul_of_nonneg_right (Int.le_ceil ((H + δ ε) / ε)) hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at h2
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h2 := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one ((H + δ ε) / ε)).le hε.le
    rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at h2
    exact h2

/-- **Section IV-D cumulative incremental message rate limit** (Eq. (28),
lines 989–998 of Miller–Chou, arXiv:2601.09640v1):
$$\lim_{\epsilon \to 0^+} \sum_{i \le t} R'_i =
  \max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}}).$$ -/
theorem tendsto_sum_quantizedMsgStepRate [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    {δ : ℝ → ℝ} (hδ : Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) (t : Fin T) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∑ i : {i : Fin T // i ≤ t}, quantizedMsgStepRate p aas δ ε i.1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (maxAuthCondEntropy p aas t)) := by
  simpa [sum_quantizedMsgStepRate_eq] using tendsto_quantizedMsgRate p aas hδ t

/-- **Section IV-D quantized secret rate limit** (lines 1001–1006 of Miller–Chou,
arXiv:2601.09640v1): if $\lim_{\epsilon \to 0^+} \delta(\epsilon) = 0$, then
$$\lim_{\epsilon \to 0^+} \sigma_t \epsilon =
  \min_{\mathcal{U} \in \mathbb{U}_t} H(Y \mid X_{\mathcal{U}}) -
  \max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}}).$$ -/
theorem tendsto_quantizedSecretRate [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty)
    {δ : ℝ → ℝ} (hδ : Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) (t : Fin T) :
    Filter.Tendsto (fun ε : ℝ ↦ (quantizedSecretPieces p aas hU δ ε t : ℝ) * ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (achievableAASRate p aas hU t)) := by
  set HU := minUnauthCondEntropy p aas hU t
  set HA := maxAuthCondEntropy p aas t
  have hε_lim : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  have hk_lim : Filter.Tendsto (fun ε : ℝ ↦ ε * (quantizedMsgPieces p aas δ ε t : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds HA) := by
    simpa [mul_comm] using tendsto_quantizedMsgRate p aas hδ t
  have hhigh : Filter.Tendsto
      (fun ε : ℝ ↦ HU - ε * (quantizedMsgPieces p aas δ ε t : ℝ) - δ ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (achievableAASRate p aas hU t)) := by
    rw [achievableAASRate_def]
    simpa using (tendsto_const_nhds.sub hk_lim).sub hδ
  have hlow : Filter.Tendsto
      (fun ε : ℝ ↦ HU - ε * (quantizedMsgPieces p aas δ ε t : ℝ) - δ ε - ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (achievableAASRate p aas hU t)) := by
    simpa using hhigh.sub hε_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h1 := (Int.sub_one_lt_floor
      ((HU - ε * (quantizedMsgPieces p aas δ ε t : ℝ) - δ ε) / ε)).le
    have h2 := mul_le_mul_of_nonneg_right h1 hε.le
    rw [sub_mul, div_mul_cancel₀ _ hε.ne', one_mul] at h2
    exact h2
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h1 := Int.floor_le
      ((HU - ε * (quantizedMsgPieces p aas δ ε t : ℝ) - δ ε) / ε)
    have h2 := mul_le_mul_of_nonneg_right h1 hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at h2

end RateFunctionsAndQuantization
end Papers.arxiv_2601_09640
end
