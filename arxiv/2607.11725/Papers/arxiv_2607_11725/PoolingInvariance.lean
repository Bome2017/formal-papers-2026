module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Dhivya Dharshini Kannan, Wei
   Zhang, "SLAB: Time-Lag-Aware Deep Reinforcement Learning for Flexible Job-Shop Scheduling in
   PPVC Module Factories", arXiv:2607.11725 (v1), https://arxiv.org/abs/2607.11725. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import Papers.arxiv_2607_11725.LowerBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Anticipatory Lag Features, Pooling-Set Invariance, and Reactive Stability

This module formalizes the feature-observability, liveness-gated pooling invariance, and reactive
rescheduling stability components of `arXiv:2607.11725v1` under standard Lean axioms:

1. **Anticipatory lag features and per-channel `z`-normalization (`Section IV-C`, eqs. (5)–(6))**:
   the static post-operation lag channel `\eta^{\mathrm{lag}}_{i,j} = \ell_{i,j}` and remaining
   in-flight lag channel `\eta^{\mathrm{rem}}_{i,j}(t)` clipped to `[0, \ell_{i,j}]`, together with
   per-channel `z`-normalization (`channelZNorm`, built on `NeuralNetwork.layerNorm`) and deleted
   row zeroing, proving that appending the two lag channels leaves the normalized values of all
   original channels identically unchanged (`channelZNorm_append_left`).
2. **Type embeddings with liveness gating (`Section IV-D`, `\label{prop:live}`)**:
   the node-liveness indicator `\lambda_u = \mathbf{1}[\mathrm{row}_u \neq \mathbf{0}]`, the
   nonzero-averaging pooling operator (`nonzeroPoolSet`, `nonzeroPool`), liveness-gated embedding
   concatenation (`concatGatedEmbedding`) versus unmasked concatenation (`concatUnmaskedEmbedding`),
   pre-attention pooling-set invariance (`nonzeroPoolSet_concatGatedEmbedding`) across all states
   (including live rows mapped to `0` by `z`-normalization), post-attention zero-row preservation
   for isolated deleted rows across arbitrary stacks of linear `NeuralNetwork.MultiHeadAttention`
   blocks (`LocalAttentionLayer.evalStack_eq_zero_of_isolated`), exact post-attention pooling-set
   invariance (`pooling_set_invariance_post_attention`), and a concrete failure witness when the
   liveness gate is omitted (`unmasked_embedding_breaks_pooling_invariance`).
3. **Reactive rescheduling nervousness and stability-aware objective (`Section VI-F`, `Table
VIII`)**:
   the downstream churn predicate `IsOperationChanged`, the `scheduleNervousness` count over
   remaining operations, the stability-aware objective `C_{\max} + w \cdot \mathrm{nervousness}`,
   and exact zero-reassignment guarantees for `rightShiftRepair`.

## Main declarations

- `Papers.«arxiv-2607.11725».clipLag`, `Papers.«arxiv-2607.11725».staticLagChannel`,
  `Papers.«arxiv-2607.11725».remLagChannel`: anticipatory static and remaining in-flight lag
  feature channels (`main.tex` equations (5)–(6)) and interval/boundary laws.
- `Papers.«arxiv-2607.11725».channelZNorm`,
  `Papers.«arxiv-2607.11725».channelZNorm_append_left`: per-channel `z`-normalization with
  deleted-row zeroing and exact channel-append invariance on the original `d` channels.
- `Papers.«arxiv-2607.11725».livenessIndicator`, `Papers.«arxiv-2607.11725».nonzeroPoolSet`,
  `Papers.«arxiv-2607.11725».nonzeroPool`, `Papers.«arxiv-2607.11725».concatGatedEmbedding`,
  `Papers.«arxiv-2607.11725».concatUnmaskedEmbedding`: node-liveness gate `\lambda`, nonzero-row
  averaging pool, and gated vs. unmasked type-embedding concatenation.
- `Papers.«arxiv-2607.11725».nonzeroPoolSet_concatGatedEmbedding`,
  `Papers.«arxiv-2607.11725».LocalAttentionLayer`,
  `Papers.«arxiv-2607.11725».LocalAttentionLayer.evalStack_eq_zero_of_isolated`,
  `Papers.«arxiv-2607.11725».pooling_set_invariance_post_attention`,
  `Papers.«arxiv-2607.11725».unmasked_embedding_breaks_pooling_invariance`: `Proposition 2`
  (pre-attention and post-attention pooling-set invariance under liveness gating, plus sharpness
  when gating is omitted).
- `Papers.«arxiv-2607.11725».IsOperationChanged`, `Papers.«arxiv-2607.11725».scheduleNervousness`,
  `Papers.«arxiv-2607.11725».machineReassignmentCount`,
  `Papers.«arxiv-2607.11725».stabilityObjective`,
  `Papers.«arxiv-2607.11725».machineReassignmentCount_rightShiftRepair_eq_zero`: reactive
  rescheduling churn metrics and stability-aware objective (`Section VI-F`, `Table VIII`).

## Source correspondence

- `main.tex` (`arXiv:2607.11725v1`), Section IV-C: equations (5)–(6)
  (`staticLagChannel`, `remLagChannel`) and channel-normalization independence
  (`channelZNorm_append_left`).
- `main.tex`, Section IV-D and `\label{prop:live}` (`Proposition 2`):
  `livenessIndicator`, `nonzeroPoolSet`, `nonzeroPool`, `concatGatedEmbedding`,
  `nonzeroPoolSet_concatGatedEmbedding`, `LocalAttentionLayer.evalStack_eq_zero_of_isolated`,
  `pooling_set_invariance_post_attention`, and `unmasked_embedding_breaks_pooling_invariance`.
- `main.tex`, Section VI-F (`\label{sec:reactive}`) and
  `\label{tab:reactive}` (`Table VIII` notes `\dag`, `\S`): `IsOperationChanged`,
  `scheduleNervousness`, `machineReassignmentCount`, `stabilityObjective`, and
  `machineReassignmentCount_rightShiftRepair_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2607_11725

/-! ### Adaptation 2: Anticipatory Lag Features and Per-Channel Normalization (`Section IV-C`) -/

/-- Clip a real quantity `x` to `[0, hi]` via `max 0 (min hi x)`. -/
def clipLag (x hi : ℝ) : ℝ :=
  max 0 (min hi x)

lemma clipLag_def (x hi : ℝ) : clipLag x hi = max 0 (min hi x) := rfl

/-- When `0 ≤ hi`, `clipLag x hi` lies in `[0, hi]`. -/
theorem clipLag_mem_Icc (x : ℝ) {hi : ℝ} (hhi : 0 ≤ hi) :
    0 ≤ clipLag x hi ∧ clipLag x hi ≤ hi := by
  rw [clipLag_def]
  exact ⟨le_max_left 0 _, max_le hhi (min_le_left hi x)⟩

/-- Static post-operation lag feature `\eta^{\mathrm{lag}}_{i,j} = \ell_{i,j}` (`main.tex` eq. (5)).
-/
def staticLagChannel {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes) (i : Fin n) (j : Fin (inst.opCount i)) : ℝ :=
  inst.lag i j

/-- Remaining in-flight lag feature (`main.tex` eq. (6)):
`\eta^{\mathrm{rem}}_{i,j}(t) = \mathbf{1}[O_{i,j}\text{ scheduled}] \cdot
  \mathrm{clip}(c_{i,j} + \ell_{i,j} - t, 0, \ell_{i,j})`. -/
def remLagChannel {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (ps : PartialSchedule inst) (i : Fin n) (j : Fin (inst.opCount i)) : ℝ :=
  if ps.isScheduled i j then
    clipLag (ps.realizedComp i j + inst.lag i j - ps.decisionTime) (inst.lag i j)
  else 0

lemma remLagChannel_def {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (ps : PartialSchedule inst) (i : Fin n) (j : Fin (inst.opCount i)) :
    remLagChannel ps i j =
      if ps.isScheduled i j then
        clipLag (ps.realizedComp i j + inst.lag i j - ps.decisionTime) (inst.lag i j)
      else 0 := rfl

/-- `remLagChannel` always lies in `[0, \ell_{i,j}]`. -/
theorem remLagChannel_bounds {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (ps : PartialSchedule inst) (i : Fin n) (j : Fin (inst.opCount i)) :
    0 ≤ remLagChannel ps i j ∧ remLagChannel ps i j ≤ inst.lag i j := by
  rw [remLagChannel_def]
  split_ifs with h
  · exact clipLag_mem_Icc _ (inst.lag_nonneg i j)
  · exact ⟨le_rfl, inst.lag_nonneg i j⟩

/-- On any unscheduled operation, `remLagChannel` is `0`. -/
@[simp, grind =]
theorem remLagChannel_of_unscheduled {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (ps : PartialSchedule inst) {i : Fin n} {j : Fin (inst.opCount i)}
    (h : ps.isScheduled i j = false) :
    remLagChannel ps i j = 0 := by
  simp [remLagChannel_def, h]

/-- Once the post-operation lag has elapsed (`c_{i,j} + \ell_{i,j} ≤ t`), `remLagChannel = 0`. -/
theorem remLagChannel_eq_zero_of_elapsed {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (ps : PartialSchedule inst) {i : Fin n} {j : Fin (inst.opCount i)}
    (helapsed : ps.realizedComp i j + inst.lag i j ≤ ps.decisionTime) :
    remLagChannel ps i j = 0 := by
  rw [remLagChannel_def]
  split_ifs with h
  · rw [clipLag_def]
    have hsub : ps.realizedComp i j + inst.lag i j - ps.decisionTime ≤ 0 := by linarith
    have hmin : min (inst.lag i j) (ps.realizedComp i j + inst.lag i j - ps.decisionTime) ≤ 0 :=
      le_trans (min_le_right _ _) hsub
    exact max_eq_left hmin
  · rfl

/-- At the moment an operation finishes physical execution (`t = c_{i,j}`), its remaining lag
equals its full lag `\ell_{i,j}`. -/
theorem remLagChannel_at_completion {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (ps : PartialSchedule inst) {i : Fin n} {j : Fin (inst.opCount i)}
    (hsch : ps.isScheduled i j = true) (ht : ps.decisionTime = ps.realizedComp i j) :
    remLagChannel ps i j = inst.lag i j := by
  rw [remLagChannel_def]
  simp only [hsch, ↓reduceIte, ht, clipLag_def]
  have hsub : ps.realizedComp i j + inst.lag i j - ps.realizedComp i j = inst.lag i j := by ring
  rw [hsub, min_self, max_eq_right (inst.lag_nonneg i j)]

/-- When `\ell ≡ 0`, both anticipatory lag channels vanish identically (`main.tex`, Section IV-A).
-/
theorem lagChannels_eq_zero_of_lag_zero {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (hlag : ∀ (i : Fin n) (j : Fin (inst.opCount i)), inst.lag i j = 0)
    (ps : PartialSchedule inst) (i : Fin n) (j : Fin (inst.opCount i)) :
    staticLagChannel inst i j = 0 ∧ remLagChannel ps i j = 0 := by
  refine ⟨hlag i j, ?_⟩
  obtain ⟨h0, hle⟩ := remLagChannel_bounds ps i j
  rw [hlag i j] at hle
  linarith

/-- Concatenate two feature matrices `X : Fin N → Fin d₁ → ℝ` and `Y : Fin N → Fin d₂ → ℝ` along
the channel axis via `Fin.addCases`. -/
def appendChannels {N d₁ d₂ : ℕ} (X : Fin N → Fin d₁ → ℝ) (Y : Fin N → Fin d₂ → ℝ) :
    Fin N → Fin (d₁ + d₂) → ℝ :=
  fun u ↦ Fin.addCases (X u) (Y u)

@[simp, grind =]
lemma appendChannels_castAdd {N d₁ d₂ : ℕ} (X : Fin N → Fin d₁ → ℝ) (Y : Fin N → Fin d₂ → ℝ)
    (u : Fin N) (c : Fin d₁) :
    appendChannels X Y u (Fin.castAdd d₂ c) = X u c := by
  simp [appendChannels]

@[simp, grind =]
lemma appendChannels_natAdd {N d₁ d₂ : ℕ} (X : Fin N → Fin d₁ → ℝ) (Y : Fin N → Fin d₂ → ℝ)
    (u : Fin N) (c : Fin d₂) :
    appendChannels X Y u (Fin.natAdd d₁ c) = Y u c := by
  simp [appendChannels]

/-- Per-channel `z`-normalization across all `N` nodes followed by zeroing finished (`deleted`)
rows (`Algorithm 1`, line 31, and `main.tex`, Section IV-B/C), expressed directly via
`NeuralNetwork.layerNorm eps 1 0` on each channel column `u ↦ X u c`. -/
noncomputable def channelZNorm {N d : ℕ} (eps : ℝ) (deleted : Finset (Fin N))
    (X : Fin N → Fin d → ℝ) : Fin N → Fin d → ℝ :=
  fun u c ↦
    if u ∈ deleted then 0
    else NeuralNetwork.layerNorm eps 1 0 (fun v : Fin N ↦ X v c) u

lemma channelZNorm_def {N d : ℕ} (eps : ℝ) (deleted : Finset (Fin N))
    (X : Fin N → Fin d → ℝ) (u : Fin N) (c : Fin d) :
    channelZNorm eps deleted X u c =
      if u ∈ deleted then 0
      else NeuralNetwork.layerNorm eps 1 0 (fun v : Fin N ↦ X v c) u := rfl

/-- Every deleted node `u ∈ deleted` has an identically zero feature row after `channelZNorm`. -/
@[simp, grind =]
theorem channelZNorm_of_mem_deleted {N d : ℕ} (eps : ℝ) (deleted : Finset (Fin N))
    (X : Fin N → Fin d → ℝ) {u : Fin N} (hu : u ∈ deleted) :
    channelZNorm eps deleted X u = 0 := by
  ext c
  simp [channelZNorm_def, hu]

/-- Exact channel-append invariance (`Section IV-C`, `main.tex:505–509`): because per-channel
`z`-normalization normalizes each channel column independently across nodes and zeroes deleted rows
entrywise, appending extra feature channels `Y` (such as `\eta^{\mathrm{lag}}` and
`\eta^{\mathrm{rem}}` widening `10` channels to `12`) leaves the normalized values of all original
`d₁` channels identically unchanged on every node. -/
theorem channelZNorm_append_left {N d₁ d₂ : ℕ} (eps : ℝ) (deleted : Finset (Fin N))
    (X : Fin N → Fin d₁ → ℝ) (Y : Fin N → Fin d₂ → ℝ) (u : Fin N) (c : Fin d₁) :
    channelZNorm eps deleted (appendChannels X Y) u (Fin.castAdd d₂ c) =
      channelZNorm eps deleted X u c := by
  simp [channelZNorm_def]

/-! ### Adaptation 3 & Proposition 2: Type Embeddings With Liveness Masking (`\label{prop:live}`) -/

/-- Node-liveness indicator `\lambda_u = \mathbf{1}[\mathrm{row}_u \neq \mathbf{0}]` (`main.tex`,
Section IV-D), returning `0` when the entire feature row is `0` and `1` otherwise. -/
noncomputable def livenessIndicator {d : ℕ} (row : Fin d → ℝ) : ℝ := by
  classical
  exact if row = 0 then 0 else 1

@[simp, grind =]
theorem livenessIndicator_zero (d : ℕ) : livenessIndicator (0 : Fin d → ℝ) = 0 := by
  simp [livenessIndicator]

theorem livenessIndicator_of_ne_zero {d : ℕ} {row : Fin d → ℝ} (h : row ≠ 0) :
    livenessIndicator row = 1 := by
  simp [livenessIndicator, h]

/-- Set of nodes selected by DANIEL's nonzero-averaging pool (`main.tex`, Section IV-B/D):
precisely those nodes whose feature/activation row is not identically zero. -/
noncomputable def nonzeroPoolSet {N d : ℕ} (X : Fin N → Fin d → ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun u ↦ X u ≠ 0)

@[simp, grind =]
theorem mem_nonzeroPoolSet_iff {N d : ℕ} {X : Fin N → Fin d → ℝ} {u : Fin N} :
    u ∈ nonzeroPoolSet X ↔ X u ≠ 0 := by
  classical
  simp [nonzeroPoolSet]

/-- Nonzero-averaging global pooling operator (`main.tex`, Section IV-B/D): averages node rows over
`nonzeroPoolSet X` (`0` if all rows vanish). -/
noncomputable def nonzeroPool {N d : ℕ} (X : Fin N → Fin d → ℝ) : Fin d → ℝ :=
  let S := nonzeroPoolSet X
  if S.card = 0 then 0 else fun c ↦ (∑ u ∈ S, X u c) / (S.card : ℝ)

/-- Liveness-gated type-embedding concatenation (`Algorithm 1`, lines 32–35, and `main.tex`,
Section IV-D): appends `\lambda_u \cdot \mathbf{e}_u` to each normalized backbone row `X u`. -/
noncomputable def concatGatedEmbedding {N d dEmb : ℕ}
    (X : Fin N → Fin d → ℝ) (E : Fin N → Fin dEmb → ℝ) :
    Fin N → Fin (d + dEmb) → ℝ :=
  appendChannels X (fun u ↦ livenessIndicator (X u) • E u)

/-- Naive unmasked type-embedding concatenation (`main.tex`, Section IV-D): appends `\mathbf{e}_u`
directly without liveness gating. -/
def concatUnmaskedEmbedding {N d dEmb : ℕ}
    (X : Fin N → Fin d → ℝ) (E : Fin N → Fin dEmb → ℝ) :
    Fin N → Fin (d + dEmb) → ℝ :=
  appendChannels X E

/-- Row-zero equivalence under liveness gating (`Proposition 2` proof, `main.tex:546–550`):
for *every* type-embedding table `E` and *every* node `u` (including live nodes whose normalized
feature row happens to be `0`), the liveness-gated row `concatGatedEmbedding X E u` is identically
zero if and only if the unmodified backbone row `X u` is identically zero. -/
theorem concatGatedEmbedding_eq_zero_iff {N d dEmb : ℕ}
    (X : Fin N → Fin d → ℝ) (E : Fin N → Fin dEmb → ℝ) (u : Fin N) :
    concatGatedEmbedding X E u = 0 ↔ X u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext c
    have hc := congr_fun h (Fin.castAdd dEmb c)
    simpa [concatGatedEmbedding] using hc
  · ext r
    refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) r
    · simp [concatGatedEmbedding, h]
    · simp [concatGatedEmbedding, h]

/-- Pre-attention pooling-set invariance (`Proposition 2`, pre-attention form): liveness-gated
type-embedding concatenation selects the exact same nonzero-row set as the unmodified backbone `X`,
in every state and for every embedding matrix `E`. -/
theorem nonzeroPoolSet_concatGatedEmbedding {N d dEmb : ℕ}
    (X : Fin N → Fin d → ℝ) (E : Fin N → Fin dEmb → ℝ) :
    nonzeroPoolSet (concatGatedEmbedding X E) = nonzeroPoolSet X := by
  ext u
  simp [mem_nonzeroPoolSet_iff, concatGatedEmbedding_eq_zero_iff]

/-! ### Post-Attention Zero-Row Preservation on Canonical `NeuralNetwork.MultiHeadAttention` -/

/-- An affine layer `L : NeuralNetwork.AffineLayer m n` is linear (zero-bias) if `L.bias = 0`. -/
def IsZeroBiasAffine {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : Prop :=
  L.bias = 0

lemma isZeroBiasAffine_eval_zero {m n : ℕ} {L : NeuralNetwork.AffineLayer m n}
    (hL : IsZeroBiasAffine L) : L.eval 0 = 0 := by
  have hb : L.bias = 0 := hL
  rw [NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec_zero, hb, add_zero]

/-- A multi-head attention module `M : NeuralNetwork.MultiHeadAttention h dModel dK dV` has
linear (zero-bias) value and output projections when `(M.heads k).wv.bias = 0` for every head `k`
and `M.wo.bias = 0`. (Note that query and key projections `wq`, `wk` may have arbitrary weights and
arbitrary biases!) -/
def IsLinearValueOutputMHA {h dModel dK dV : ℕ}
    (M : NeuralNetwork.MultiHeadAttention h dModel dK dV) : Prop :=
  (∀ k : Fin h, IsZeroBiasAffine (M.heads k).wv) ∧ IsZeroBiasAffine M.wo

/-- Mask-isolation condition from the proof of `Proposition 2` (`main.tex:541–544`): every deleted
node `u ∈ deleted` has its neighbor links masked so that in local attention it can attend at most
to its own row (`allowed u ⊆ {u}`). -/
def IsolatesDeleted {N : ℕ} (deleted : Finset (Fin N))
    (allowed : Fin N → Finset (Fin N)) : Prop :=
  ∀ u ∈ deleted, allowed u ⊆ {u}

/-- Core single-head zero-preservation lemma: if row `X u = 0` and `allowed u ⊆ {u}`, then for any
`H : NeuralNetwork.AttentionHead dModel dK dV` with zero value bias (`H.wv.bias = 0`) — regardless
of `H.wq` and `H.wk` (even with nonzero query/key biases) — the self-attention output
`H.eval allowed X X u` is identically `0`. -/
theorem attentionHead_eval_eq_zero_of_isolated {dModel dK dV N : ℕ}
    (H : NeuralNetwork.AttentionHead dModel dK dV) (hwv : IsZeroBiasAffine H.wv)
    {allowed : Fin N → Finset (Fin N)} {X : Fin N → Fin dModel → ℝ} {u : Fin N}
    (hu_iso : allowed u ⊆ {u}) (hu_zero : X u = 0) :
    H.eval allowed X X u = 0 := by
  ext a
  rw [NeuralNetwork.AttentionHead.eval_apply, NeuralNetwork.scaledDotProductAttention_apply]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  have hvu : v = u := Finset.mem_singleton.mp (hu_iso hv)
  subst hvu
  rw [hu_zero, isZeroBiasAffine_eval_zero hwv, Pi.zero_apply, mul_zero]

/-- Multi-head zero-preservation lemma: for any `M : NeuralNetwork.MultiHeadAttention` satisfying
`IsLinearValueOutputMHA M`, any isolated zero row `u` (`allowed u ⊆ {u}`, `X u = 0`) has
`M.eval allowed X X u = 0`. -/
theorem multiHeadAttention_eval_eq_zero_of_isolated {h dModel dK dV N : ℕ}
    (M : NeuralNetwork.MultiHeadAttention h dModel dK dV)
    (hM : IsLinearValueOutputMHA M)
    {allowed : Fin N → Finset (Fin N)} {X : Fin N → Fin dModel → ℝ} {u : Fin N}
    (hu_iso : allowed u ⊆ {u}) (hu_zero : X u = 0) :
    M.eval allowed X X u = 0 := by
  have hcat : M.concatHeads allowed X X u = 0 := by
    ext r
    rw [NeuralNetwork.MultiHeadAttention.concatHeads_apply,
      attentionHead_eval_eq_zero_of_isolated (M.heads (finProdFinEquiv.symm r).1)
        (hM.1 _) hu_iso hu_zero]
    rfl
  rw [NeuralNetwork.MultiHeadAttention.eval_def]
  dsimp only
  rw [hcat, isZeroBiasAffine_eval_zero hM.2]

/-- One local attention block on `N` nodes of feature width `dModel`, combining a masked
`NeuralNetwork.MultiHeadAttention` sublayer, residual connection, and zero-preserving coordinatewise
activation + linear feed-forward projection. -/
structure LocalAttentionLayer (h dModel dK dV dFF : ℕ) where
  /-- Multi-head self-attention module. -/
  attn : NeuralNetwork.MultiHeadAttention h dModel dK dV
  /-- First feed-forward linear projection `ℝ^{dModel} → ℝ^{dFF}`. -/
  ff1 : NeuralNetwork.AffineLayer dModel dFF
  /-- Second feed-forward linear projection `ℝ^{dFF} → ℝ^{dModel}`. -/
  ff2 : NeuralNetwork.AffineLayer dFF dModel
  /-- Scalar activation function (e.g. `ELU`, `LeakyReLU`, `ReLU`, `tanh`, or `id`). -/
  act : ℝ → ℝ

namespace LocalAttentionLayer

/-- Zero-bias / zero-preserving well-formedness of a `LocalAttentionLayer`: linear value/output
projections in `attn`, linear `ff1`/`ff2` projections, and `act 0 = 0`. -/
def PreservesZero {h dModel dK dV dFF : ℕ}
    (L : LocalAttentionLayer h dModel dK dV dFF) : Prop :=
  IsLinearValueOutputMHA L.attn ∧
    IsZeroBiasAffine L.ff1 ∧
    IsZeroBiasAffine L.ff2 ∧
    L.act 0 = 0

/-- Evaluate one `LocalAttentionLayer` under attention mask `allowed`:
`Y_u = X_u + \mathrm{MHA}(X)_u`, followed by `Y_u + W_2 \sigma(W_1 Y_u)`. -/
noncomputable def eval {h dModel dK dV dFF N : ℕ}
    (L : LocalAttentionLayer h dModel dK dV dFF)
    (allowed : Fin N → Finset (Fin N))
    (X : Fin N → Fin dModel → ℝ) : Fin N → Fin dModel → ℝ :=
  let Y : Fin N → Fin dModel → ℝ := fun u ↦ X u + L.attn.eval allowed X X u
  fun u ↦ Y u + L.ff2.eval (NeuralNetwork.multidimAct L.act (L.ff1.eval (Y u)))

/-- Evaluate a multi-layer stack of `LocalAttentionLayer` blocks sequentially. -/
noncomputable def evalStack {h dModel dK dV dFF N : ℕ}
    (layers : List (LocalAttentionLayer h dModel dK dV dFF))
    (allowed : Fin N → Finset (Fin N))
    (X : Fin N → Fin dModel → ℝ) : Fin N → Fin dModel → ℝ :=
  layers.foldl (fun H L ↦ L.eval allowed H) X

/-- Single-layer zero preservation: if `L.PreservesZero`, `allowed u ⊆ {u}`, and `X u = 0`, then
`L.eval allowed X u = 0`. -/
theorem eval_eq_zero_of_isolated {h dModel dK dV dFF N : ℕ}
    {L : LocalAttentionLayer h dModel dK dV dFF} (hL : L.PreservesZero)
    {allowed : Fin N → Finset (Fin N)} {X : Fin N → Fin dModel → ℝ} {u : Fin N}
    (hu_iso : allowed u ⊆ {u}) (hu_zero : X u = 0) :
    L.eval allowed X u = 0 := by
  have hattn : L.attn.eval allowed X X u = 0 :=
    multiHeadAttention_eval_eq_zero_of_isolated L.attn hL.1 hu_iso hu_zero
  have hY : X u + L.attn.eval allowed X X u = 0 := by rw [hu_zero, hattn, add_zero]
  dsimp [eval]
  rw [hY, isZeroBiasAffine_eval_zero hL.2.1]
  have hact : NeuralNetwork.multidimAct L.act (0 : Fin dFF → ℝ) = 0 := by
    ext j
    simp [hL.2.2.2]
  rw [hact, isZeroBiasAffine_eval_zero hL.2.2.1, add_zero]

/-- Multi-layer zero preservation (`Proposition 2` proof, `main.tex:541–545`): across any stack of
zero-preserving `LocalAttentionLayer` blocks under a mask `allowed` that isolates `deleted` nodes,
every deleted zero row stays *identically zero* at every layer. -/
theorem evalStack_eq_zero_of_isolated {h dModel dK dV dFF N : ℕ}
    (layers : List (LocalAttentionLayer h dModel dK dV dFF))
    (hlayers : ∀ L ∈ layers, L.PreservesZero)
    {deleted : Finset (Fin N)} {allowed : Fin N → Finset (Fin N)}
    (hiso : IsolatesDeleted deleted allowed)
    {X : Fin N → Fin dModel → ℝ} (hdel_zero : ∀ u ∈ deleted, X u = 0) :
    ∀ u ∈ deleted, evalStack layers allowed X u = 0 := by
  induction layers generalizing X with
  | nil =>
    intro u hu
    exact hdel_zero u hu
  | cons L rest ih =>
    intro u hu
    have hL : L.PreservesZero := hlayers L List.mem_cons_self
    have hrest : ∀ L' ∈ rest, L'.PreservesZero :=
      fun L' hmem ↦ hlayers L' (List.mem_cons_of_mem L hmem)
    have hstep : ∀ v ∈ deleted, L.eval allowed X v = 0 :=
      fun v hv ↦ eval_eq_zero_of_isolated hL (hiso v hv) (hdel_zero v hv)
    exact ih hrest hstep u hu

end LocalAttentionLayer

/-- Post-attention `Proposition 2` (`\label{prop:live}`, `main.tex:535–556`):
Let `X : Fin N → Fin d → ℝ` be any normalized backbone feature matrix whose deleted nodes
`u ∈ deleted` have zero rows (`∀ u ∈ deleted, X u = 0`), and let `allowed` isolate deleted nodes
(`IsolatesDeleted deleted allowed`). Then for *every* type-embedding table `E`, any unmodified
attention stack `layersBase`, and any augmented attention stack `layersAug` of zero-preserving
`LocalAttentionLayer` blocks:
1. Pre-attention liveness invariance holds identically (`nonzeroPoolSet (concatGatedEmbedding X E)
   = nonzeroPoolSet X`).
2. Post-attention activations on every deleted node `u ∈ deleted` are identically `0` in both the
   unmodified network and the liveness-gated type-embedded network, so no deleted node ever enters
   either post-attention `nonzeroPoolSet`.
3. Consequently, whenever all non-deleted (live) nodes have nonzero post-attention representations
   in both networks, both post-attention nonzero-averaging pools select the exact same live node
   set `Finset.univ \ deleted` (`mask-determined, independent of post-attention values`). -/
theorem pooling_set_invariance_post_attention {h d dEmb dK dV dFF N : ℕ}
    (deleted : Finset (Fin N)) (allowed : Fin N → Finset (Fin N))
    (hiso : IsolatesDeleted deleted allowed)
    (X : Fin N → Fin d → ℝ) (hdel_zero : ∀ u ∈ deleted, X u = 0)
    (E : Fin N → Fin dEmb → ℝ)
    (layersBase : List (LocalAttentionLayer h d dK dV dFF))
    (hBase : ∀ L ∈ layersBase, L.PreservesZero)
    (layersAug : List (LocalAttentionLayer h (d + dEmb) dK dV dFF))
    (hAug : ∀ L ∈ layersAug, L.PreservesZero) :
    let outBase := LocalAttentionLayer.evalStack layersBase allowed X
    let outAug := LocalAttentionLayer.evalStack layersAug allowed (concatGatedEmbedding X E)
    nonzeroPoolSet (concatGatedEmbedding X E) = nonzeroPoolSet X ∧
      (∀ u ∈ deleted, outBase u = 0 ∧ outAug u = 0) ∧
      Disjoint (nonzeroPoolSet outBase) deleted ∧
      Disjoint (nonzeroPoolSet outAug) deleted ∧
      ((∀ u ∉ deleted, outBase u ≠ 0 ∧ outAug u ≠ 0) →
        nonzeroPoolSet outAug = Finset.univ \ deleted ∧
          nonzeroPoolSet outBase = Finset.univ \ deleted ∧
          nonzeroPoolSet outAug = nonzeroPoolSet outBase) := by
  intro outBase outAug
  have hdel_aug : ∀ u ∈ deleted, concatGatedEmbedding X E u = 0 := fun u hu ↦
    (concatGatedEmbedding_eq_zero_iff X E u).mpr (hdel_zero u hu)
  have hzero_base : ∀ u ∈ deleted, outBase u = 0 :=
    LocalAttentionLayer.evalStack_eq_zero_of_isolated layersBase hBase hiso hdel_zero
  have hzero_aug : ∀ u ∈ deleted, outAug u = 0 :=
    LocalAttentionLayer.evalStack_eq_zero_of_isolated layersAug hAug hiso hdel_aug
  have hdisj_base : Disjoint (nonzeroPoolSet outBase) deleted := by
    rw [Finset.disjoint_left]
    intro u hu hmem
    exact (mem_nonzeroPoolSet_iff.mp hu) (hzero_base u hmem)
  have hdisj_aug : Disjoint (nonzeroPoolSet outAug) deleted := by
    rw [Finset.disjoint_left]
    intro u hu hmem
    exact (mem_nonzeroPoolSet_iff.mp hu) (hzero_aug u hmem)
  refine ⟨nonzeroPoolSet_concatGatedEmbedding X E,
    fun u hu ↦ ⟨hzero_base u hu, hzero_aug u hu⟩,
    hdisj_base, hdisj_aug, fun hlive ↦ ?_⟩
  have heq_aug : nonzeroPoolSet outAug = Finset.univ \ deleted := by
    ext u
    rw [mem_nonzeroPoolSet_iff, Finset.mem_sdiff]
    refine ⟨fun hne ↦ ⟨Finset.mem_univ u, fun hmem ↦ hne (hzero_aug u hmem)⟩,
      fun ⟨_, hnot⟩ ↦ (hlive u hnot).2⟩
  have heq_base : nonzeroPoolSet outBase = Finset.univ \ deleted := by
    ext u
    rw [mem_nonzeroPoolSet_iff, Finset.mem_sdiff]
    refine ⟨fun hne ↦ ⟨Finset.mem_univ u, fun hmem ↦ hne (hzero_base u hmem)⟩,
      fun ⟨_, hnot⟩ ↦ (hlive u hnot).1⟩
  exact ⟨heq_aug, heq_base, heq_aug.trans heq_base.symm⟩

/-- Sharpness / necessity of liveness gating (`main.tex:527–530`): if a deleted node `u ∈ deleted`
has zero backbone row `X u = 0` and a nonzero type embedding `E u ≠ 0`, naive unmasked
concatenation makes row `u` nonzero and re-admits the deleted node `u` into `nonzeroPoolSet`,
strictly violating pooling-set invariance (`u ∈ nonzeroPoolSet (concatUnmaskedEmbedding X E)` while
`u ∉ nonzeroPoolSet X`). -/
theorem unmasked_embedding_breaks_pooling_invariance {N d dEmb : ℕ}
    {X : Fin N → Fin d → ℝ} {E : Fin N → Fin dEmb → ℝ} {u : Fin N}
    (hu_zero : X u = 0) (hE_ne : E u ≠ 0) :
    u ∉ nonzeroPoolSet X ∧
      u ∈ nonzeroPoolSet (concatUnmaskedEmbedding X E) ∧
      nonzeroPoolSet (concatUnmaskedEmbedding X E) ≠ nonzeroPoolSet X := by
  have hnot : u ∉ nonzeroPoolSet X := by
    rw [mem_nonzeroPoolSet_iff]
    exact not_not.mpr hu_zero
  have hmem : u ∈ nonzeroPoolSet (concatUnmaskedEmbedding X E) := by
    rw [mem_nonzeroPoolSet_iff]
    intro hall
    apply hE_ne
    ext c
    have hc := congr_fun hall (Fin.natAdd d c)
    simpa [concatUnmaskedEmbedding] using hc
  refine ⟨hnot, hmem, fun heq ↦ hnot (heq ▸ hmem)⟩

/-- Concrete non-vacuity witness for `pooling_set_invariance_post_attention` on `N = 2` nodes
(node `0` deleted with zero row, node `1` live with nonzero row, `d = 2, dEmb = 1, h = 1,
dK = 1, dV = 1, dFF = 1`) through a genuinely nontrivial `1`-layer `LocalAttentionLayer` stack
with nonzero weights and `ReLU` activation `fun x ↦ max 0 x`. -/
theorem exists_nontrivial_post_attention_pooling_witness :
    ∃ (deleted : Finset (Fin 2)) (allowed : Fin 2 → Finset (Fin 2))
      (X : Fin 2 → Fin 2 → ℝ) (E : Fin 2 → Fin 1 → ℝ)
      (LBase : LocalAttentionLayer 1 2 1 1 1)
      (LAug : LocalAttentionLayer 1 3 1 1 1),
      deleted = {0} ∧
      IsolatesDeleted deleted allowed ∧
      LBase.PreservesZero ∧
      LAug.PreservesZero ∧
      nonzeroPoolSet (LocalAttentionLayer.evalStack [LAug] allowed (concatGatedEmbedding X E)) =
        {1} ∧
      nonzeroPoolSet (LocalAttentionLayer.evalStack [LBase] allowed X) = {1} ∧
      nonzeroPoolSet (concatUnmaskedEmbedding X E) = {0, 1} := by
  let deleted : Finset (Fin 2) := {0}
  let allowed : Fin 2 → Finset (Fin 2) := fun u ↦ {u}
  let X : Fin 2 → Fin 2 → ℝ := fun u _ ↦ if u = 0 then 0 else 1
  let E : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 2
  let zeroHead2 : NeuralNetwork.AttentionHead 2 1 1 :=
    { wq := ⟨0, 0⟩, wk := ⟨0, 0⟩, wv := ⟨0, 0⟩ }
  let zeroHead3 : NeuralNetwork.AttentionHead 3 1 1 :=
    { wq := ⟨0, 0⟩, wk := ⟨0, 0⟩, wv := ⟨0, 0⟩ }
  let LBase : LocalAttentionLayer 1 2 1 1 1 :=
    { attn := { heads := fun _ ↦ zeroHead2, wo := ⟨0, 0⟩ }
      ff1 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
      ff2 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
      act := fun x ↦ max 0 x }
  let LAug : LocalAttentionLayer 1 3 1 1 1 :=
    { attn := { heads := fun _ ↦ zeroHead3, wo := ⟨0, 0⟩ }
      ff1 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
      ff2 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
      act := fun x ↦ max 0 x }
  have hiso : IsolatesDeleted deleted allowed := fun _ _ ↦ Finset.Subset.refl _
  have hBase0 : LBase.PreservesZero := ⟨⟨fun _ ↦ rfl, rfl⟩, rfl, rfl, max_self 0⟩
  have hAug0 : LAug.PreservesZero := ⟨⟨fun _ ↦ rfl, rfl⟩, rfl, rfl, max_self 0⟩
  have hdel_zero : ∀ u ∈ deleted, X u = 0 := fun u hu ↦ by
    have hu0 : u = 0 := Finset.mem_singleton.mp hu
    subst hu0; ext; simp [X]
  have hinv := pooling_set_invariance_post_attention deleted allowed hiso X hdel_zero E
    [LBase] (fun L hL ↦ (List.mem_singleton.mp hL) ▸ hBase0)
    [LAug] (fun L hL ↦ (List.mem_singleton.mp hL) ▸ hAug0)
  have hlive : ∀ u ∉ deleted,
      LocalAttentionLayer.evalStack [LBase] allowed X u ≠ 0 ∧
      LocalAttentionLayer.evalStack [LAug] allowed (concatGatedEmbedding X E) u ≠ 0 := by
    intro u hu
    have hu1 : u = 1 := by
      fin_cases u
      · exact (hu (Finset.mem_singleton_self 0)).elim
      · rfl
    subst hu1
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hattn_vec : LBase.attn.eval allowed X X 1 = 0 := by
        ext r
        simp [LBase, NeuralNetwork.MultiHeadAttention.eval_apply,
          NeuralNetwork.AffineLayer.eval_apply, Matrix.zero_mulVec]
      have hvec : LocalAttentionLayer.evalStack [LBase] allowed X 1 =
          X 1 + LBase.ff2.eval (NeuralNetwork.multidimAct LBase.act (LBase.ff1.eval (X 1))) := by
        change (X 1 + LBase.attn.eval allowed X X 1) +
            LBase.ff2.eval (NeuralNetwork.multidimAct LBase.act
              (LBase.ff1.eval (X 1 + LBase.attn.eval allowed X X 1))) = _
        rw [hattn_vec, add_zero]
      rw [hvec] at h0
      have hc := congr_fun h0 0
      change X 1 0 + LBase.ff2.eval
          (NeuralNetwork.multidimAct LBase.act (LBase.ff1.eval (X 1))) 0 = 0 at hc
      have hx10 : X 1 0 = 1 := by simp [X]
      have hx11 : X 1 1 = 1 := by simp [X]
      have hff1 : LBase.ff1.eval (X 1) 0 = 2 := by
        simp [LBase, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hx10, hx11]
        norm_num
      have hff2 : LBase.ff2.eval
          (NeuralNetwork.multidimAct LBase.act (LBase.ff1.eval (X 1))) 0 = 2 := by
        change (∑ j : Fin 1, LBase.ff2.weight 0 j *
            max 0 (LBase.ff1.eval (X 1) j)) + LBase.ff2.bias 0 = 2
        rw [Fin.sum_univ_one, hff1]
        dsimp [LBase]
        norm_num
      linarith
    · have hlive1 : livenessIndicator (X 1) = 1 := by
        apply livenessIndicator_of_ne_zero
        intro hz
        have hx0 := congr_fun hz 0
        simp [X] at hx0
      let G := concatGatedEmbedding X E
      have hattn_vec : LAug.attn.eval allowed G G 1 = 0 := by
        ext r
        simp [LAug, NeuralNetwork.MultiHeadAttention.eval_apply,
          NeuralNetwork.AffineLayer.eval_apply, Matrix.zero_mulVec]
      have hvec : LocalAttentionLayer.evalStack [LAug] allowed G 1 =
          G 1 + LAug.ff2.eval (NeuralNetwork.multidimAct LAug.act (LAug.ff1.eval (G 1))) := by
        change (G 1 + LAug.attn.eval allowed G G 1) +
            LAug.ff2.eval (NeuralNetwork.multidimAct LAug.act
              (LAug.ff1.eval (G 1 + LAug.attn.eval allowed G G 1))) = _
        rw [hattn_vec, add_zero]
      change LocalAttentionLayer.evalStack [LAug] allowed G 1 = 0 at h0
      rw [hvec] at h0
      have hc := congr_fun h0 0
      change G 1 0 + LAug.ff2.eval
          (NeuralNetwork.multidimAct LAug.act (LAug.ff1.eval (G 1))) 0 = 0 at hc
      have hg0 : G 1 0 = 1 := by
        have h := appendChannels_castAdd X (fun u ↦ livenessIndicator (X u) • E u) 1
          (0 : Fin 2)
        simpa [G, concatGatedEmbedding, X] using h
      have hg1 : G 1 1 = 1 := by
        have h := appendChannels_castAdd X (fun u ↦ livenessIndicator (X u) • E u) 1
          (1 : Fin 2)
        simpa [G, concatGatedEmbedding, X] using h
      have hg2 : G 1 2 = 2 := by
        have h := appendChannels_natAdd X (fun u ↦ livenessIndicator (X u) • E u) 1
          (0 : Fin 1)
        change G 1 (Fin.natAdd 2 (0 : Fin 1)) = 2
        rw [show G = appendChannels X (fun u ↦ livenessIndicator (X u) • E u) from rfl, h]
        simp [hlive1, E]
      have hff1 : LAug.ff1.eval (G 1) 0 = 4 := by
        simp [LAug, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, hg0, hg1, hg2]
        norm_num
      have hff2 : LAug.ff2.eval
          (NeuralNetwork.multidimAct LAug.act (LAug.ff1.eval (G 1))) 0 = 4 := by
        change (∑ j : Fin 1, LAug.ff2.weight 0 j *
            max 0 (LAug.ff1.eval (G 1) j)) + LAug.ff2.bias 0 = 4
        rw [Fin.sum_univ_one, hff1]
        dsimp [LAug]
        norm_num
      linarith
  have hsdiff : (Finset.univ \ deleted : Finset (Fin 2)) = {1} := by decide
  obtain ⟨heq_aug, heq_base, _⟩ := hinv.2.2.2.2 hlive
  refine ⟨deleted, allowed, X, E, LBase, LAug, rfl, hiso, hBase0, hAug0,
    heq_aug.trans hsdiff, heq_base.trans hsdiff, ?_⟩
  ext u
  fin_cases u
  · have hbrk := unmasked_embedding_breaks_pooling_invariance (X := X) (E := E) (u := 0)
      (by ext; simp [X])
      (fun hE ↦ by have hc := congr_fun hE 0; simp [E] at hc)
    simpa using hbrk.2.1
  · have hmem1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    refine ⟨fun _ ↦ hmem1, fun _ ↦ mem_nonzeroPoolSet_iff.mpr fun h0 ↦ ?_⟩
    have hc := congr_fun h0 (Fin.castAdd 1 (0 : Fin 2))
    rw [concatUnmaskedEmbedding, appendChannels_castAdd] at hc
    simp [X] at hc

/-! ### Reactive Rescheduling Nervousness and Stability-Aware Objective (`Section VI-F`) -/

/-- Predicate characterizing whether an uncommitted remaining operation `op` is forced to change
between the original schedule `orig` and reactive schedule `next` under start-time shift tolerance
`thresh` (`Table VIII`, note `\dag`, where `thresh = 1` hour): either its assigned station
changes or
its start time shifts by strictly more than `thresh`. -/
def IsOperationChanged {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (orig next : Schedule inst) (thresh : ℝ) (op : Operation inst) : Prop :=
  next.station op.1 op.2 ≠ orig.station op.1 op.2 ∨
    thresh < |next.startTime op.1 op.2 - orig.startTime op.1 op.2|

/-- Schedule nervousness (`Table VIII`, note `\dag`): number of remaining (uncommitted) operations
whose station assignment changes or whose start time shifts by strictly more than `thresh`. -/
noncomputable def scheduleNervousness {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig next : Schedule inst) (thresh : ℝ) : ℕ := by
  classical
  exact (remaining.filter (IsOperationChanged orig next thresh)).card

/-- Number of remaining operations reassigned to a different station between `orig` and `next`. -/
def machineReassignmentCount {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig next : Schedule inst) : ℕ :=
  (remaining.filter (fun op ↦ next.station op.1 op.2 ≠ orig.station op.1 op.2)).card

/-- Stability-aware reactive rescheduling objective (`Section VI-F` and `Table VIII`, note `\S`,
where
`w = 0.5` and `thresh = 1`): `C_{\max} + w \cdot \mathrm{nervousness}`. -/
noncomputable def stabilityObjective {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig next : Schedule inst)
    (thresh w : ℝ) : ℝ :=
  next.makespan + w * (scheduleNervousness remaining orig next thresh : ℝ)

/-- Every machine reassignment contributes to `scheduleNervousness`:
`machineReassignmentCount ≤ scheduleNervousness`. -/
theorem machineReassignmentCount_le_scheduleNervousness {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig next : Schedule inst) (thresh : ℝ) :
    machineReassignmentCount remaining orig next ≤
      scheduleNervousness remaining orig next thresh := by
  classical
  unfold machineReassignmentCount scheduleNervousness
  refine Finset.card_le_card fun op hop ↦ ?_
  rw [Finset.mem_filter] at hop ⊢
  exact ⟨hop.1, Or.inl hop.2⟩

/-- When `0 ≤ thresh`, keeping the original schedule unchanged (`next = orig`) incurs zero
schedule nervousness (`scheduleNervousness = 0`). -/
@[simp, grind =]
theorem scheduleNervousness_self {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig : Schedule inst) {thresh : ℝ}
    (hthresh : 0 ≤ thresh) :
    scheduleNervousness remaining orig orig thresh = 0 := by
  classical
  unfold scheduleNervousness
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro op _
  rintro (hne | hshift)
  · exact hne rfl
  · simp only [sub_self, abs_zero] at hshift
    linarith

/-- At `w = 0`, `stabilityObjective` reduces identically to the makespan-only objective
`next.makespan` (`Table VIII`, note `\ddag` vs. `\S`). -/
@[simp, grind =]
theorem stabilityObjective_zero_weight {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig next : Schedule inst) (thresh : ℝ) :
    stabilityObjective remaining orig next thresh 0 = next.makespan := by
  simp [stabilityObjective]

/-- Frozen-assignment right-shift repair (`Section VI-F`) incurs zero machine reassignments on
every subset `remaining` of operations whenever `order` schedules all operations of `inst`. -/
theorem machineReassignmentCount_rightShiftRepair_eq_zero {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig : Schedule inst)
    (helig : ∀ (i : Fin n) (j : Fin (inst.opCount i)), orig.station i j ∈ inst.eligible i j)
    (order : List (Fin n))
    (hcomp : (rightShiftRepair inst orig.station order).IsComplete) :
    machineReassignmentCount remaining orig
        (rightShiftRepair inst orig.station order).sched = 0 := by
  have hst := (isFeasible_rightShiftRepair inst orig.station helig order hcomp).2
  unfold machineReassignmentCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro op _ hne
  rw [hst] at hne
  exact hne rfl

end Papers.arxiv_2607_11725
