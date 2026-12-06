module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Dhivya Dharshini Kannan, Wei
   Zhang, "SLAB: Time-Lag-Aware Deep Reinforcement Learning for Flexible Job-Shop Scheduling in
   PPVC Module Factories", arXiv:2607.11725 (v2), https://arxiv.org/abs/2607.11725. Original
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
rescheduling stability components of `arXiv:2607.11725v2` under standard Lean axioms:

1. **Anticipatory lag features and per-channel `z`-normalization (`Algorithm 1`, lines 14–16;
   `Section IV-E`)**:
   the static post-operation lag channel `\eta^{\mathrm{lag}}_{i,j} = \ell_{i,j}` and remaining
   in-flight lag channel `\eta^{\mathrm{rem}}_{i,j}(t)` clipped to `[0, \ell_{i,j}]`, together with
   per-channel `z`-normalization (`channelZNorm`, built on `NeuralNetwork.layerNorm`) and deleted
   row zeroing, proving that appending the two lag channels leaves the normalized values of all
   original channels identically unchanged (`channelZNorm_append_left`).
2. **Type embeddings with liveness gating (`Algorithm 1`, lines 16–22; `Section IV-E`; `Fig. 3`)**:
   the node-liveness indicator `\lambda_u = \mathbf{1}[\mathrm{row}_u \neq \mathbf{0}]`, the
   nonzero-averaging pooling operator (`nonzeroPoolSet`, `nonzeroPool`), liveness-gated embedding
   concatenation (`concatGatedEmbedding`) versus unmasked concatenation (`concatUnmaskedEmbedding`),
   pre-attention pooling-set invariance (`nonzeroPoolSet_concatGatedEmbedding`) across all states
   (including live rows mapped to `0` by `z`-normalization), post-attention zero-row preservation
   for isolated deleted rows across arbitrary stacks of linear `NeuralNetwork.MultiHeadAttention`
   blocks (`LocalAttentionLayer.evalStack_eq_zero_of_isolated`), exact post-attention pooling-set
   invariance (`pooling_set_invariance_post_attention`), and a concrete failure witness when the
   liveness gate is omitted (`unmasked_embedding_breaks_pooling_invariance`).
3. **Reactive rescheduling change counts and stability-aware objective (`Section VI-D`,
   `Table IX`, note `b`)**:
   the downstream change predicate `IsOperationChanged`, the additive `scheduleNervousness` count
   (station reassignments plus start-time shifts exceeding `thresh`, counting an operation with both
   twice), the stability-aware objective `C_{\max} + w \cdot \mathrm{changes}`, and exact
   zero-reassignment guarantees for `rightShiftRepair`.

## Main declarations

- `Papers.arxiv_2607_11725.clipLag`, `Papers.arxiv_2607_11725.staticLagChannel`,
  `Papers.arxiv_2607_11725.remLagChannel`: anticipatory static and remaining in-flight lag
  feature channels (`Algorithm 1`, lines 14–15; `Table I`; `Section IV-E`) and interval/boundary
  laws.
- `Papers.arxiv_2607_11725.channelZNorm`,
  `Papers.arxiv_2607_11725.channelZNorm_append_left`: per-channel `z`-normalization with
  deleted-row zeroing and exact channel-append invariance on the original `d` channels.
- `Papers.arxiv_2607_11725.livenessIndicator`, `Papers.arxiv_2607_11725.nonzeroPoolSet`,
  `Papers.arxiv_2607_11725.nonzeroPool`, `Papers.arxiv_2607_11725.concatGatedEmbedding`,
  `Papers.arxiv_2607_11725.concatUnmaskedEmbedding`: node-liveness gate `\lambda`, nonzero-row
  averaging pool, and gated vs. unmasked type-embedding concatenation.
- `Papers.arxiv_2607_11725.nonzeroPoolSet_concatGatedEmbedding`,
  `Papers.arxiv_2607_11725.LocalAttentionLayer`,
  `Papers.arxiv_2607_11725.LocalAttentionLayer.evalStack_eq_zero_of_isolated`,
  `Papers.arxiv_2607_11725.pooling_set_invariance_post_attention`,
  `Papers.arxiv_2607_11725.unmasked_embedding_breaks_pooling_invariance`: pre-attention and
  post-attention pooling-set invariance under liveness gating (`Algorithm 1`, lines 16–22), plus
  sharpness when gating is omitted.
- `Papers.arxiv_2607_11725.IsOperationChanged`, `Papers.arxiv_2607_11725.machineReassignmentCount`,
  `Papers.arxiv_2607_11725.startTimeShiftCount`, `Papers.arxiv_2607_11725.scheduleNervousness`,
  `Papers.arxiv_2607_11725.stabilityObjective`,
  `Papers.arxiv_2607_11725.machineReassignmentCount_rightShiftRepair_eq_zero`: reactive
  rescheduling change metrics and stability-aware objective (`Section VI-D`, `Table IX`).

## Source correspondence

- `alg_rollout.tex` (`Algorithm 1`, lines 14–16), `notation_table.tex` (`Table I`, lines 23–24),
  and `main.tex` (`arXiv:2607.11725v2`), `Section IV-E` (`main.tex:571–576`):
  `staticLagChannel`, `remLagChannel`, and `channelZNorm_append_left`.
- `alg_rollout.tex` (`Algorithm 1`, lines 16–22), `fig_architecture.tex` (`Figure 3`), and
  `main.tex`, `Section IV-E` (`main.tex:577–582`; stated as Proposition 2 in the initial preprint
  version): `livenessIndicator`, `nonzeroPoolSet`, `nonzeroPool`, `concatGatedEmbedding`,
  `nonzeroPoolSet_concatGatedEmbedding`, `LocalAttentionLayer.evalStack_eq_zero_of_isolated`,
  `pooling_set_invariance_post_attention`, and `unmasked_embedding_breaks_pooling_invariance`.
- `main.tex`, `Section VI-D` (`main.tex:1080–1092`) and `Table IX`, note `b`
  (`main.tex:1158–1159`): `IsOperationChanged`, `machineReassignmentCount`, `startTimeShiftCount`,
  `scheduleNervousness`, `stabilityObjective`, and
  `machineReassignmentCount_rightShiftRepair_eq_zero`.
-/

public section

namespace Papers.arxiv_2607_11725

/-! ### Anticipatory Lag Features and Per-Channel Normalization (`Algorithm 1`, lines 14–16) -/

/-- Clip a real quantity `x` to `[0, hi]` via `max 0 (min hi x)`. -/
@[expose]
def clipLag (x hi : ℝ) : ℝ :=
  max 0 (min hi x)

lemma clipLag_def (x hi : ℝ) : clipLag x hi = max 0 (min hi x) := rfl

/-- When `0 ≤ hi`, `clipLag x hi` lies in `[0, hi]`. -/
theorem clipLag_mem_Icc (x : ℝ) {hi : ℝ} (hhi : 0 ≤ hi) :
    0 ≤ clipLag x hi ∧ clipLag x hi ≤ hi := by
  rw [clipLag_def]
  exact ⟨le_max_left 0 _, max_le hhi (min_le_left hi x)⟩

/-- Static post-operation lag feature `\eta^{\mathrm{lag}}_{i,j} = \ell_{i,j}` (`Algorithm 1`,
line 14; `Table I`, line 23; `Section IV-E`). -/
@[expose]
def staticLagChannel {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes) (i : Fin n) (j : Fin (inst.opCount i)) : ℝ :=
  inst.lag i j

/-- Remaining in-flight lag feature (`Algorithm 1`, line 15; `Table I`, line 24; `Section IV-E`):
`\eta^{\mathrm{rem}}_{i,j}(t) = \mathbf{1}[O_{i,j}\text{ scheduled}] \cdot
  \mathrm{clip}(c_{i,j} + \ell_{i,j} - t, 0, \ell_{i,j})`. -/
@[expose]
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
  simp [remLagChannel_def ps, h]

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

/-- When `\ell ≡ 0`, both anticipatory lag channels vanish identically (`Section IV-E`). -/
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
@[expose]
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
rows (`Algorithm 1`, line 16), expressed directly via `NeuralNetwork.layerNorm eps 1 0` on each
channel column `u ↦ X u c`. -/
@[expose]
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

/-- Exact channel-append invariance (`Algorithm 1`, lines 14–16; `Section IV-E`): because
per-channel `z`-normalization normalizes each channel column independently across nodes and zeroes
deleted rows entrywise, appending extra feature channels `Y` (such as `\eta^{\mathrm{lag}}` and
`\eta^{\mathrm{rem}}` widening `10` channels to `12`) leaves the normalized values of all original
`d₁` channels identically unchanged on every node. -/
theorem channelZNorm_append_left {N d₁ d₂ : ℕ} (eps : ℝ) (deleted : Finset (Fin N))
    (X : Fin N → Fin d₁ → ℝ) (Y : Fin N → Fin d₂ → ℝ) (u : Fin N) (c : Fin d₁) :
    channelZNorm eps deleted (appendChannels X Y) u (Fin.castAdd d₂ c) =
      channelZNorm eps deleted X u c := by
  simp [channelZNorm_def]

/-! ### Type Embeddings With Liveness Masking (`Algorithm 1`, lines 17–22; `Section IV-E`) -/

/-- Node-liveness indicator `\lambda_u = \mathbf{1}[\mathrm{row}_u \neq \mathbf{0}]` (`Algorithm 1`,
lines 19–20), returning `0` when the entire feature row is `0` and `1` otherwise. -/
@[expose]
noncomputable def livenessIndicator {d : ℕ} (row : Fin d → ℝ) : ℝ := by
  classical
  exact if row = 0 then 0 else 1

@[simp, grind =]
theorem livenessIndicator_zero (d : ℕ) : livenessIndicator (0 : Fin d → ℝ) = 0 := by
  simp [livenessIndicator]

theorem livenessIndicator_of_ne_zero {d : ℕ} {row : Fin d → ℝ} (h : row ≠ 0) :
    livenessIndicator row = 1 := by
  simp [livenessIndicator, h]

/-- Set of nodes selected by DANIEL's nonzero-averaging pool (`Fig. 3`, `Section IV-D`):
precisely those nodes whose feature/activation row is not identically zero. -/
@[expose]
noncomputable def nonzeroPoolSet {N d : ℕ} (X : Fin N → Fin d → ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun u ↦ X u ≠ 0)

@[simp, grind =]
theorem mem_nonzeroPoolSet_iff {N d : ℕ} {X : Fin N → Fin d → ℝ} {u : Fin N} :
    u ∈ nonzeroPoolSet X ↔ X u ≠ 0 := by
  classical
  simp [nonzeroPoolSet]

/-- Nonzero-averaging global pooling operator (`Fig. 3`, `Section IV-D`): averages node rows over
`nonzeroPoolSet X` (`0` if all rows vanish). -/
@[expose]
noncomputable def nonzeroPool {N d : ℕ} (X : Fin N → Fin d → ℝ) : Fin d → ℝ :=
  let S := nonzeroPoolSet X
  if S.card = 0 then 0 else fun c ↦ (∑ u ∈ S, X u c) / (S.card : ℝ)

/-- Liveness-gated type-embedding concatenation (`Algorithm 1`, lines 17–20; `Section IV-E`):
appends `\lambda_u \cdot \mathbf{e}_u` to each normalized backbone row `X u`. -/
@[expose]
noncomputable def concatGatedEmbedding {N d dEmb : ℕ}
    (X : Fin N → Fin d → ℝ) (E : Fin N → Fin dEmb → ℝ) :
    Fin N → Fin (d + dEmb) → ℝ :=
  appendChannels X (fun u ↦ livenessIndicator (X u) • E u)

/-- Naive unmasked type-embedding concatenation: appends `\mathbf{e}_u` directly without liveness
gating. -/
@[expose]
def concatUnmaskedEmbedding {N d dEmb : ℕ}
    (X : Fin N → Fin d → ℝ) (E : Fin N → Fin dEmb → ℝ) :
    Fin N → Fin (d + dEmb) → ℝ :=
  appendChannels X E

/-- Row-zero equivalence under liveness gating (`Algorithm 1`, line 19): for *every*
type-embedding table `E` and *every* node `u` (including live nodes whose normalized feature row
happens to be `0`), the liveness-gated row `concatGatedEmbedding X E u` is identically zero if and
only if the unmodified backbone row `X u` is identically zero. -/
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

/-- Pre-attention pooling-set invariance (`Algorithm 1`, line 19; `Fig. 3`): liveness-gated
type-embedding concatenation selects the exact same nonzero-row set as the unmodified backbone `X`,
in every state and for every embedding matrix `E`. -/
theorem nonzeroPoolSet_concatGatedEmbedding {N d dEmb : ℕ}
    (X : Fin N → Fin d → ℝ) (E : Fin N → Fin dEmb → ℝ) :
    nonzeroPoolSet (concatGatedEmbedding X E) = nonzeroPoolSet X := by
  ext u
  simp [mem_nonzeroPoolSet_iff, concatGatedEmbedding_eq_zero_iff]

/-! ### Post-Attention Zero-Row Preservation on Canonical `NeuralNetwork.MultiHeadAttention` -/

/-- An affine layer `L : NeuralNetwork.AffineLayer m n` is linear (zero-bias) if `L.bias = 0`. -/
@[expose]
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
@[expose]
def IsLinearValueOutputMHA {h dModel dK dV : ℕ}
    (M : NeuralNetwork.MultiHeadAttention h dModel dK dV) : Prop :=
  (∀ k : Fin h, IsZeroBiasAffine (M.heads k).wv) ∧ IsZeroBiasAffine M.wo

/-- Mask-isolation condition for deleted (finished) nodes (`Algorithm 1`, lines 16–22): every
deleted node `u ∈ deleted` has its neighbor links masked so that in local attention it can attend
at most to its own row (`allowed u ⊆ {u}`). -/
@[expose]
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
@[expose]
def PreservesZero {h dModel dK dV dFF : ℕ}
    (L : LocalAttentionLayer h dModel dK dV dFF) : Prop :=
  IsLinearValueOutputMHA L.attn ∧
    IsZeroBiasAffine L.ff1 ∧
    IsZeroBiasAffine L.ff2 ∧
    L.act 0 = 0

/-- Evaluate one `LocalAttentionLayer` under attention mask `allowed`:
`Y_u = X_u + \mathrm{MHA}(X)_u`, followed by `Y_u + W_2 \sigma(W_1 Y_u)`. -/
@[expose]
noncomputable def eval {h dModel dK dV dFF N : ℕ}
    (L : LocalAttentionLayer h dModel dK dV dFF)
    (allowed : Fin N → Finset (Fin N))
    (X : Fin N → Fin dModel → ℝ) : Fin N → Fin dModel → ℝ :=
  let Y : Fin N → Fin dModel → ℝ := fun u ↦ X u + L.attn.eval allowed X X u
  fun u ↦ Y u + L.ff2.eval (NeuralNetwork.multidimAct L.act (L.ff1.eval (Y u)))

/-- Evaluate a multi-layer stack of `LocalAttentionLayer` blocks sequentially. -/
@[expose]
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

/-- Multi-layer zero preservation (`Algorithm 1`, lines 16–22): across any stack of zero-preserving
`LocalAttentionLayer` blocks under a mask `allowed` that isolates `deleted` nodes, every deleted
zero row stays *identically zero* at every layer. -/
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

/-- Post-attention liveness-gated pooling-set invariance (`Algorithm 1`, lines 16–22; `Fig. 3`;
`Section IV-E`; stated as Proposition 2 in the initial preprint version):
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
   set `Finset.univ \ deleted` (mask-determined, independent of post-attention values). -/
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

/-- Sharpness / necessity of liveness gating (`Algorithm 1`, line 19): if a deleted node
`u ∈ deleted` has zero backbone row `X u = 0` and a nonzero type embedding `E u ≠ 0`, naive
unmasked concatenation makes row `u` nonzero and re-admits the deleted node `u` into
`nonzeroPoolSet`, strictly violating pooling-set invariance
(`u ∈ nonzeroPoolSet (concatUnmaskedEmbedding X E)` while `u ∉ nonzeroPoolSet X`). -/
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
with nonzero attention projections (`wq`, `wk`, `wv`, `wo` all nonzero, plus nonzero query/key
biases), nonzero ReLU MLP weights, asymmetric mask (`allowed 0 = {0}`, `allowed 1 = {0, 1}`),
and `ReLU` activation `fun x ↦ max 0 x`. -/
theorem exists_nontrivial_post_attention_pooling_witness :
    ∃ (deleted : Finset (Fin 2)) (allowed : Fin 2 → Finset (Fin 2))
      (X : Fin 2 → Fin 2 → ℝ) (E : Fin 2 → Fin 1 → ℝ)
      (LBase : LocalAttentionLayer 1 2 1 1 1)
      (LAug : LocalAttentionLayer 1 3 1 1 1),
      deleted = {0} ∧
      allowed 0 = {0} ∧
      allowed 1 = {0, 1} ∧
      IsolatesDeleted deleted allowed ∧
      X 0 = 0 ∧
      X 1 ≠ 0 ∧
      E 0 ≠ 0 ∧
      E 1 ≠ 0 ∧
      (LBase.attn.heads 0).wq.weight ≠ 0 ∧
      (LBase.attn.heads 0).wq.bias ≠ 0 ∧
      (LBase.attn.heads 0).wk.weight ≠ 0 ∧
      (LBase.attn.heads 0).wk.bias ≠ 0 ∧
      (LBase.attn.heads 0).wv.weight ≠ 0 ∧
      LBase.attn.wo.weight ≠ 0 ∧
      LBase.ff1.weight ≠ 0 ∧
      LBase.ff2.weight ≠ 0 ∧
      LBase.act = (fun x ↦ max 0 x) ∧
      (LAug.attn.heads 0).wq.weight ≠ 0 ∧
      (LAug.attn.heads 0).wq.bias ≠ 0 ∧
      (LAug.attn.heads 0).wk.weight ≠ 0 ∧
      (LAug.attn.heads 0).wk.bias ≠ 0 ∧
      (LAug.attn.heads 0).wv.weight ≠ 0 ∧
      LAug.attn.wo.weight ≠ 0 ∧
      LAug.ff1.weight ≠ 0 ∧
      LAug.ff2.weight ≠ 0 ∧
      LAug.act = (fun x ↦ max 0 x) ∧
      LBase.PreservesZero ∧
      LAug.PreservesZero ∧
      nonzeroPoolSet (LocalAttentionLayer.evalStack [LAug] allowed (concatGatedEmbedding X E)) =
        {1} ∧
      nonzeroPoolSet (LocalAttentionLayer.evalStack [LBase] allowed X) = {1} ∧
      nonzeroPoolSet (concatUnmaskedEmbedding X E) = {0, 1} := by
  let deleted : Finset (Fin 2) := {0}
  let allowed : Fin 2 → Finset (Fin 2) := fun u ↦ if u = 0 then {0} else {0, 1}
  let X : Fin 2 → Fin 2 → ℝ := fun u _ ↦ if u = 0 then 0 else 1
  let E : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 2
  let head2 : NeuralNetwork.AttentionHead 2 1 1 :=
    { wq := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩
      wk := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩
      wv := ⟨Matrix.of fun _ _ ↦ 1, 0⟩ }
  let head3 : NeuralNetwork.AttentionHead 3 1 1 :=
    { wq := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩
      wk := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩
      wv := ⟨Matrix.of fun _ _ ↦ 1, 0⟩ }
  let LBase : LocalAttentionLayer 1 2 1 1 1 :=
    { attn := { heads := fun _ ↦ head2, wo := ⟨Matrix.of fun _ _ ↦ 1, 0⟩ }
      ff1 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
      ff2 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
      act := fun x ↦ max 0 x }
  let LAug : LocalAttentionLayer 1 3 1 1 1 :=
    { attn := { heads := fun _ ↦ head3, wo := ⟨Matrix.of fun _ _ ↦ 1, 0⟩ }
      ff1 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
      ff2 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
      act := fun x ↦ max 0 x }
  have hiso : IsolatesDeleted deleted allowed := fun u hu ↦ by
    have hu0 : u = 0 := Finset.mem_singleton.mp hu
    subst hu0
    simp [allowed]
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
    have hX_nonneg : ∀ j : Fin 2, ∀ c : Fin 2, 0 ≤ X j c := fun j _ ↦ by
      fin_cases j <;> simp [X]
    let G := concatGatedEmbedding X E
    have hlive1 : livenessIndicator (X 1) = 1 := by
      apply livenessIndicator_of_ne_zero
      intro hz
      have hx0 := congr_fun hz 0
      simp [X] at hx0
    have hG_nonneg : ∀ j : Fin 2, ∀ c : Fin (2 + 1), 0 ≤ G j c := fun j c ↦ by
      refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) c
      · simp [G, concatGatedEmbedding, hX_nonneg j c₁]
      · fin_cases j
        · have hx0 : X 0 = 0 := by ext; simp [X]
          simp [G, concatGatedEmbedding, hx0]
        · simp [G, concatGatedEmbedding, hlive1, E]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hhead_nonneg : 0 ≤ head2.eval allowed X X 1 0 := by
        rw [NeuralNetwork.AttentionHead.eval_apply,
          NeuralNetwork.scaledDotProductAttention_apply]
        refine Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (NeuralNetwork.attentionWeights_nonneg _ _ _ _ _) ?_
        simp only [head2, NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply, add_zero,
          Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
        exact Finset.sum_nonneg fun c _ ↦ hX_nonneg j c
      have hattn_nonneg : ∀ r : Fin 2, 0 ≤ LBase.attn.eval allowed X X 1 r := fun r ↦ by
        rw [NeuralNetwork.MultiHeadAttention.eval_apply, NeuralNetwork.AffineLayer.eval_apply]
        have hbias : LBase.attn.wo.bias r = 0 := rfl
        rw [hbias, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        exact mul_nonneg (by simp [LBase]) hhead_nonneg
      let Y1 := X 1 + LBase.attn.eval allowed X X 1
      have hff2_nonneg :
          0 ≤ LBase.ff2.eval (NeuralNetwork.multidimAct LBase.act (LBase.ff1.eval Y1)) 0 := by
        change 0 ≤ (∑ j : Fin 1, LBase.ff2.weight 0 j * max 0 (LBase.ff1.eval Y1 j)) +
          LBase.ff2.bias 0
        rw [Fin.sum_univ_one]
        have hbias : LBase.ff2.bias 0 = 0 := rfl
        rw [hbias, add_zero]
        exact mul_nonneg (by simp [LBase]) (le_max_left 0 _)
      have hge1 : 1 ≤ LocalAttentionLayer.evalStack [LBase] allowed X 1 0 := by
        change 1 ≤ (X 1 0 + LBase.attn.eval allowed X X 1 0) + LBase.ff2.eval
          (NeuralNetwork.multidimAct LBase.act (LBase.ff1.eval Y1)) 0
        have hx10 : X 1 0 = 1 := by simp [X]
        linarith [hattn_nonneg 0, hff2_nonneg]
      have hc := congr_fun h0 0
      simp only [Pi.zero_apply] at hc
      linarith
    · have hhead_nonneg : 0 ≤ head3.eval allowed G G 1 0 := by
        rw [NeuralNetwork.AttentionHead.eval_apply,
          NeuralNetwork.scaledDotProductAttention_apply]
        refine Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (NeuralNetwork.attentionWeights_nonneg _ _ _ _ _) ?_
        simp only [head3, NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply, add_zero,
          Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
        exact Finset.sum_nonneg fun c _ ↦ hG_nonneg j c
      have hattn_nonneg : ∀ r : Fin 3, 0 ≤ LAug.attn.eval allowed G G 1 r := fun r ↦ by
        rw [NeuralNetwork.MultiHeadAttention.eval_apply, NeuralNetwork.AffineLayer.eval_apply]
        have hbias : LAug.attn.wo.bias r = 0 := rfl
        rw [hbias, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        exact mul_nonneg (by simp [LAug]) hhead_nonneg
      let Y1 := G 1 + LAug.attn.eval allowed G G 1
      have hff2_nonneg :
          0 ≤ LAug.ff2.eval (NeuralNetwork.multidimAct LAug.act (LAug.ff1.eval Y1)) 0 := by
        change 0 ≤ (∑ j : Fin 1, LAug.ff2.weight 0 j * max 0 (LAug.ff1.eval Y1 j)) +
          LAug.ff2.bias 0
        rw [Fin.sum_univ_one]
        have hbias : LAug.ff2.bias 0 = 0 := rfl
        rw [hbias, add_zero]
        exact mul_nonneg (by simp [LAug]) (le_max_left 0 _)
      have hg0 : G 1 0 = 1 := by
        have h := appendChannels_castAdd X (fun u ↦ livenessIndicator (X u) • E u) 1
          (0 : Fin 2)
        simpa [G, concatGatedEmbedding, X] using h
      have hge1 : 1 ≤ LocalAttentionLayer.evalStack [LAug] allowed G 1 0 := by
        change 1 ≤ (G 1 0 + LAug.attn.eval allowed G G 1 0) + LAug.ff2.eval
          (NeuralNetwork.multidimAct LAug.act (LAug.ff1.eval Y1)) 0
        linarith [hattn_nonneg 0, hff2_nonneg]
      have hc := congr_fun h0 0
      simp only [Pi.zero_apply] at hc
      linarith
  have hsdiff : (Finset.univ \ deleted : Finset (Fin 2)) = {1} := by decide
  obtain ⟨heq_aug, heq_base, _⟩ := hinv.2.2.2.2 hlive
  refine ⟨deleted, allowed, X, E, LBase, LAug, rfl, by simp [allowed], by simp [allowed],
    hiso, by ext; simp [X], fun h ↦ by have := congr_fun h 0; simp [X] at this,
    fun h ↦ by have := congr_fun h 0; simp [E] at this,
    fun h ↦ by have := congr_fun h 0; simp [E] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LBase, head2] at this,
    fun h ↦ by have := congr_fun h 0; simp [LBase, head2] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LBase, head2] at this,
    fun h ↦ by have := congr_fun h 0; simp [LBase, head2] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LBase, head2] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LBase] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LBase] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LBase] at this,
    rfl,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LAug, head3] at this,
    fun h ↦ by have := congr_fun h 0; simp [LAug, head3] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LAug, head3] at this,
    fun h ↦ by have := congr_fun h 0; simp [LAug, head3] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LAug, head3] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LAug] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LAug] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [LAug] at this,
    rfl,
    hBase0, hAug0, heq_aug.trans hsdiff, heq_base.trans hsdiff, ?_⟩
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

/-! ### Reactive Rescheduling Change Count and Stability-Aware Objective (`Section VI-D`) -/

/-- Predicate characterizing whether an uncommitted remaining operation `op` changes between the
original schedule `orig` and reactive schedule `next` under start-time shift tolerance `thresh`:
either its assigned station changes or its start time shifts by strictly more than `thresh`. -/
@[expose]
def IsOperationChanged {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (orig next : Schedule inst) (thresh : ℝ) (op : Operation inst) : Prop :=
  next.station op.1 op.2 ≠ orig.station op.1 op.2 ∨
    thresh < |next.startTime op.1 op.2 - orig.startTime op.1 op.2|

/-- Number of remaining operations reassigned to a different station between `orig` and `next`. -/
@[expose]
def machineReassignmentCount {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig next : Schedule inst) : ℕ :=
  (remaining.filter (fun op ↦ next.station op.1 op.2 ≠ orig.station op.1 op.2)).card

/-- Number of remaining operations whose start time moves by strictly more than `thresh` between
`orig` and `next` (`Table IX`, note `b`, where `thresh = 1` h). -/
@[expose]
noncomputable def startTimeShiftCount {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig next : Schedule inst) (thresh : ℝ) : ℕ := by
  classical
  exact (remaining.filter
    (fun op ↦ thresh < |next.startTime op.1 op.2 - orig.startTime op.1 op.2|)).card

/-- Reactive rescheduling change count (`Table IX`, note `b`, `main.tex:1158–1159`): sum of
station reassignments plus start-time shifts exceeding `thresh` over `remaining` operations (so an
operation experiencing both counts twice). -/
@[expose]
noncomputable def scheduleNervousness {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig next : Schedule inst) (thresh : ℝ) : ℕ :=
  machineReassignmentCount remaining orig next + startTimeShiftCount remaining orig next thresh

/-- Stability-aware reactive rescheduling objective (`Section VI-D`, `main.tex:1083–1092`, where
`w = 0.5` and `thresh = 1`): `C_{\max} + w \cdot \mathrm{changes}`. -/
@[expose]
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
      scheduleNervousness remaining orig next thresh :=
  Nat.le_add_right _ _

/-- Every start-time shift exceeding `thresh` contributes to `scheduleNervousness`:
`startTimeShiftCount ≤ scheduleNervousness`. -/
theorem startTimeShiftCount_le_scheduleNervousness {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig next : Schedule inst) (thresh : ℝ) :
    startTimeShiftCount remaining orig next thresh ≤
      scheduleNervousness remaining orig next thresh :=
  Nat.le_add_left _ _

/-- When `0 ≤ thresh`, keeping the original schedule unchanged (`next = orig`) incurs zero
changes (`scheduleNervousness = 0`). -/
@[simp, grind =]
theorem scheduleNervousness_self {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig : Schedule inst) {thresh : ℝ}
    (hthresh : 0 ≤ thresh) :
    scheduleNervousness remaining orig orig thresh = 0 := by
  classical
  unfold scheduleNervousness machineReassignmentCount startTimeShiftCount
  have hm : (remaining.filter (fun op ↦ orig.station op.1 op.2 ≠ orig.station op.1 op.2)).card =
      0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro op _ hne
    exact hne rfl
  have hs : (remaining.filter
      (fun op ↦ thresh < |orig.startTime op.1 op.2 - orig.startTime op.1 op.2|)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro op _ hshift
    simp only [sub_self, abs_zero] at hshift
    linarith
  rw [hm, hs]

/-- At `w = 0`, `stabilityObjective` reduces identically to the makespan-only objective
`next.makespan` (`Section VI-D`). -/
@[simp, grind =]
theorem stabilityObjective_zero_weight {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (remaining : Finset (Operation inst)) (orig next : Schedule inst) (thresh : ℝ) :
    stabilityObjective remaining orig next thresh 0 = next.makespan := by
  simp [stabilityObjective]

/-- Frozen-assignment right-shift repair (`Section V-D`, `main.tex:775–776`; `Section VI-D`,
`main.tex:1072`) incurs zero machine reassignments on every subset `remaining` of operations
whenever `order` schedules all operations of `inst`. -/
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
