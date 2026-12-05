module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Domunco, Andis Draguns, Philip Torr,
   Isaac Robinson, Christian Schroeder de Witt, "Exploring the Cryptographic Limits of
   Transformer Networks", arXiv:2606.29389, https://arxiv.org/abs/2606.29389. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29389.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mapping Threshold Circuits to Transformer Encoder Architectures

This module formalizes Section 5 (`sec:mapping`) and Appendix E (`app:tokens`) of Domunco,
Draguns, Torr, Robinson, and Schroeder de Witt, *Exploring the Cryptographic Limits of
Transformer Networks* (`arXiv:2606.29389`).

## Main definitions

* `Papers.arxiv_2606_29389.NoAttentionBlock`, `NoAttentionTransformer`, `noAttentionOfCircuit`:
  the single-token (`T = 1`) no-attention mapping reducing a transformer encoder stack to its
  position-wise threshold FFN layers (Section 5.1, Eqs. 19–20).
* `Papers.arxiv_2606_29389.CountLayeredCircuit`, `tokenEmbed`, `QMat`, `KMat`, `VMat`,
  `tokensAttnOut`, `tokensSkipConnect`, `tokensFFN`, `tokensEncoderBlock`:
  the Tokens-as-Gates single-head unnormalised hard-attention mapping in `ℝ^{T+2}`
  (Section 5.2, Eqs. 21–24; Appendix E).
* `Papers.arxiv_2606_29389.CountNotLayeredCircuit`, `tokenNotEmbed`, `tokensNotEncoderBlock`:
  the `ℝ^{T+3}` NOT-gate extension (Appendix E, lines 992–996), together with the depth-`2D`
  compiler `compileUnitSigned` from any `{-1, 0, 1}`-weight `LayeredThresholdCircuit`.

## Main results

* `Papers.arxiv_2606_29389.noAttentionOfCircuit_correct`, `noAttentionOfCircuit_length`:
  exact simulation of any `LayeredThresholdCircuit` by a single-token no-attention transformer
  of depth `c.depth` and embedding dimension `d ≥ max n c.width`.
* `Papers.arxiv_2606_29389.layerByLayer_depth_lower_bound`,
  `xor_two_not_single_threshold_gate`:
  layer-by-layer depth lower bound `depth_T ≥ depth_circuit` (Eq. 20) and Minsky–Papert
  inseparability witness for 2-bit XOR.
* `Papers.arxiv_2606_29389.queryVec_tokenEmbed`, `keyVec_tokenEmbed_apply`,
  `attnScore_tokenEmbed`, `unnormHardAttn_tokenEmbed`, `valueVec_tokenEmbed_apply`,
  `tokensAttnOut_tokenEmbed_apply`:
  complete algebraic derivation of the `Q, K, V` attention flow (Appendix E, lines 954–985).
* `Papers.arxiv_2606_29389.tokensAsGates_correct`:
  inductive layer-by-layer correctness of Tokens-as-Gates in `C.depth` encoder blocks with
  constant FFN width.
* `Papers.arxiv_2606_29389.tokensAsGates_unmaskedResidual_correct_of_monotone`,
  `tokensAsGates_unmaskedResidual_counterexample`:
  unmasked additive residuals remain exact for monotone circuits (`thresh ≥ 1`), whereas the
  masked skip connection of Section 5.2 is required in general when NOT gates are present.
* `Papers.arxiv_2606_29389.tokensAsGatesNot_correct`, `compileUnitSigned_correct`:
  exact Tokens-as-Gates simulation of every `{-1, 0, 1}`-weight `LayeredThresholdCircuit` in
  `2 * c.depth` encoder blocks.
-/

public section

namespace Papers.arxiv_2606_29389

open Cslib Finset LayeredThresholdCircuit

/-! ### 1. No-Attention Mapping (Section 5.1, Eqs. 19–20) -/

/-- A single position-wise threshold FFN block acting on a single token vector in `ℝ^d`
(Section 5.1). -/
@[ext]
structure NoAttentionBlock (d : ℕ) where
  /-- Integer weight matrix `W ∈ ℤ^{d × d}` applied to the token vector. -/
  weights : Fin d → Fin d → ℤ
  /-- Integer threshold vector `θ ∈ ℤ^d`. -/
  thresholds : Fin d → ℤ
  deriving DecidableEq

/-- Evaluate one `NoAttentionBlock d` on a real token vector `v : Fin d → ℝ`. -/
@[expose]
noncomputable def NoAttentionBlock.eval {d : ℕ} (B : NoAttentionBlock d)
    (v : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ if (B.thresholds j : ℝ) ≤ ∑ i : Fin d, (B.weights j i : ℝ) * v i then 1 else 0

/-- A single-token (`T = 1`) no-attention transformer encoder stack of depth `blocks.length`
and embedding dimension `d` (Section 5.1). -/
abbrev NoAttentionTransformer (d : ℕ) : Type := List (NoAttentionBlock d)

/-- Evaluate a `NoAttentionTransformer d` by sequentially applying each FFN sublayer. -/
@[expose]
noncomputable def NoAttentionTransformer.eval {d : ℕ} :
    NoAttentionTransformer d → (Fin d → ℝ) → (Fin d → ℝ)
  | [], v => v
  | B :: rest, v => NoAttentionTransformer.eval rest (B.eval v)

/-- Embed an `n`-bit vector into the first `n` coordinates of `ℝ^d` (zero-padded). -/
@[expose]
def embedBits {n d : ℕ} (x : BitString n) : Fin d → ℝ :=
  fun i ↦ if h : i.val < n then ((x ⟨i.val, h⟩).toNat : ℝ) else 0

/-- Extract an `m`-bit vector from the first `m` coordinates of `ℝ^d` by thresholding at `1`. -/
@[expose]
noncomputable def extractBits {m d : ℕ} (hm : m ≤ d) (v : Fin d → ℝ) : BitString m :=
  fun i ↦ decide ((1 : ℝ) ≤ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)

/-- Extracting from `embedBits x` recovers `x` identically whenever `n ≤ d`. -/
@[simp]
theorem extractBits_embedBits {n d : ℕ} (hn : n ≤ d) (x : BitString n) :
    extractBits hn (embedBits (d := d) x) = x := by
  funext i
  unfold extractBits embedBits
  simp only [i.isLt, ↓reduceDIte]
  cases hx : x i <;> simp

/-- Compile a single `ThresholdLayer inW outW` into a `NoAttentionBlock d` whenever
`inW ≤ d` and `outW ≤ d`. -/
@[expose]
def noAttentionBlockOfLayer {inW outW d : ℕ} (L : ThresholdLayer inW outW) :
    NoAttentionBlock d where
  weights := fun j i ↦
    if hj : j.val < outW then
      if hi : i.val < inW then (L.gates ⟨j.val, hj⟩).weights ⟨i.val, hi⟩ else 0
    else 0
  thresholds := fun j ↦
    if hj : j.val < outW then (L.gates ⟨j.val, hj⟩).threshold else 1

/-- `noAttentionBlockOfLayer L` maps `embedBits x` to `embedBits (L.eval x)`. -/
theorem eval_noAttentionBlockOfLayer {inW outW d : ℕ} (L : ThresholdLayer inW outW)
    (hin : inW ≤ d) (x : BitString inW) :
    (noAttentionBlockOfLayer (d := d) L).eval (embedBits x) = embedBits (L.eval x) := by
  funext j
  unfold NoAttentionBlock.eval noAttentionBlockOfLayer embedBits
  by_cases hj : j.val < outW
  · simp only [hj, ↓reduceDIte]
    have hsum :
        ∑ i : Fin d,
          ((if hi : i.val < inW then (L.gates ⟨j.val, hj⟩).weights ⟨i.val, hi⟩ else 0 : ℤ) : ℝ) *
            (if hi : i.val < inW then ((x ⟨i.val, hi⟩).toNat : ℝ) else 0) =
          ((∑ i : Fin inW, (L.gates ⟨j.val, hj⟩).weights i * ((x i).toNat : ℤ) : ℤ) : ℝ) := by
      have hsub :
          ∑ i : Fin d,
            ((if hi : i.val < inW then (L.gates ⟨j.val, hj⟩).weights ⟨i.val, hi⟩ else 0 : ℤ) : ℝ) *
              (if hi : i.val < inW then ((x ⟨i.val, hi⟩).toNat : ℝ) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < inW),
            ((if hi : i.val < inW then (L.gates ⟨j.val, hj⟩).weights ⟨i.val, hi⟩ else 0 : ℤ) : ℝ) *
              (if hi : i.val < inW then ((x ⟨i.val, hi⟩).toNat : ℝ) else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hnot : ¬ i.val < inW := by simpa using hi
        simp [hnot]
      rw [hsub]
      have hbij :
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < inW),
            ((if hi : i.val < inW then (L.gates ⟨j.val, hj⟩).weights ⟨i.val, hi⟩ else 0 : ℤ) : ℝ) *
              (if hi : i.val < inW then ((x ⟨i.val, hi⟩).toNat : ℝ) else 0) =
            ∑ i : Fin inW, ((L.gates ⟨j.val, hj⟩).weights i : ℝ) * ((x i).toNat : ℝ) := by
        refine (Finset.sum_nbij (fun i : Fin inW ↦ Fin.castLE hin i) ?_ ?_ ?_ ?_).symm
        · intro a _; simp [a.isLt]
        · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b hb
          have hlt : b.val < inW := (Finset.mem_filter.1 hb).2
          exact ⟨⟨b.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro a _
          simp only [Fin.val_castLE, a.isLt, ↓reduceDIte, Fin.eta]
      rw [hbij]
      push_cast
      rfl
    rw [hsum, ThresholdLayer.eval_gate, IntThresholdGate.eval_eq_decide]
    by_cases hle :
        (L.gates ⟨j.val, hj⟩).threshold ≤
          ∑ i : Fin inW, (L.gates ⟨j.val, hj⟩).weights i * ((x i).toNat : ℤ)
    · have hle' : ((L.gates ⟨j.val, hj⟩).threshold : ℝ) ≤
          ((∑ i : Fin inW, (L.gates ⟨j.val, hj⟩).weights i * ((x i).toNat : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.2 hle
      simp only [hle', ↓reduceIte]
      simp [hle]
    · have hnot : ¬ ((L.gates ⟨j.val, hj⟩).threshold : ℝ) ≤
          ((∑ i : Fin inW, (L.gates ⟨j.val, hj⟩).weights i * ((x i).toNat : ℤ) : ℤ) : ℝ) :=
        fun h ↦ hle (Int.cast_le.1 h)
      simp only [hnot, ↓reduceIte]
      simp [hle]
  · simp only [hj, ↓reduceDIte, Int.cast_zero, zero_mul, Finset.sum_const_zero, Int.cast_one]
    norm_num

/-- Compile any `LayeredThresholdCircuit n m` into a single-token (`T = 1`) no-attention
transformer stack of depth `c.depth` and embedding dimension `d` (Section 5.1, Eq. 19). -/
@[expose]
def noAttentionOfCircuit (d : ℕ) : {n m : ℕ} → LayeredThresholdCircuit n m →
    NoAttentionTransformer d
  | _, _, .nil _ => []
  | _, _, .cons L rest => noAttentionBlockOfLayer (d := d) L :: noAttentionOfCircuit d rest

/-- **Section 5.1**: The no-attention transformer has exact depth `c.depth`. -/
@[simp]
theorem length_noAttentionOfCircuit (d : ℕ) {n m : ℕ} (c : LayeredThresholdCircuit n m) :
    (noAttentionOfCircuit d c).length = c.depth := by
  induction c with
  | nil _ => rfl
  | cons _ rest ih => simp [noAttentionOfCircuit, ih, Nat.add_comm]

/-- **Section 5.1 (Correctness)**: When `d ≥ max n c.width`, the single-token no-attention
transformer simulates `c.eval` identically (Eq. 19). -/
theorem eval_noAttentionOfCircuit {n m d : ℕ} (c : LayeredThresholdCircuit n m)
    (hn : n ≤ d) (hw : c.width ≤ d) (x : BitString n) :
    NoAttentionTransformer.eval (noAttentionOfCircuit d c) (embedBits x) =
      embedBits (c.eval x) := by
  induction c with
  | nil _ => rfl
  | cons L rest ih =>
    have hmid : _ ≤ d := le_trans (le_max_left _ _) hw
    have hrest : rest.width ≤ d := le_trans (le_max_right _ _) hw
    simp only [noAttentionOfCircuit, NoAttentionTransformer.eval, eval_cons]
    rw [eval_noAttentionBlockOfLayer L hn x, ih hmid hrest (L.eval x)]

/-- **Section 5.1, Eq. (19)**: When `n ≤ c.width`, the embedding dimension condition
`d ≥ c.width` subsumes `d ≥ n` and yields exact bitstring extraction (with `m ≤ d` whenever
`c` is nonempty or `n ≤ d`). -/
theorem extractBits_noAttentionOfCircuit {n m d : ℕ} (c : LayeredThresholdCircuit n m)
    (hin : n ≤ c.width) (hw : c.width ≤ d) (hm : m ≤ d) (x : BitString n) :
    extractBits hm
      (NoAttentionTransformer.eval (noAttentionOfCircuit d c) (embedBits x)) = c.eval x := by
  rw [eval_noAttentionOfCircuit c (le_trans hin hw) hw x, extractBits_embedBits]

/-- **Section 5.1, Eq. (20)**: In any layer-by-layer simulation where each transformer sublayer
advances the evaluated circuit depth by at most `1` (starting from input layer `0`), reaching
circuit depth `D` requires transformer depth `depthT ≥ D`. -/
theorem layerByLayer_depth_lower_bound {D depthT : ℕ} (progress : ℕ → ℕ)
    (h0 : progress 0 = 0)
    (hstep : ∀ t, progress (t + 1) ≤ progress t + 1)
    (hreach : D ≤ progress depthT) :
    D ≤ depthT := by
  have hle : ∀ t, progress t ≤ t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih => have := hstep t; omega
  exact le_trans hreach (hle depthT)

/-- Semantic depth lower bound witness (Minsky–Papert): no single integer-weighted threshold gate
on 2 bits computes 2-bit XOR `fun x ↦ x 0 ^^ x 1`. -/
theorem xor_two_not_single_threshold_gate :
    ¬ ∃ g : IntThresholdGate 2, ∀ x : BitString 2, g.eval x = (x 0 ^^ x 1) := by
  rintro ⟨g, hg⟩
  have h00 := hg (fun _ ↦ false)
  have h10 := hg (fun i ↦ decide (i.val = 0))
  have h01 := hg (fun i ↦ decide (i.val = 1))
  have h11 := hg (fun _ ↦ true)
  rw [IntThresholdGate.eval_eq_decide] at h00 h10 h01 h11
  simp only [Fin.sum_univ_two] at h00 h10 h01 h11
  have h00' : ¬ g.threshold ≤ 0 := by simpa using h00
  have h10' : g.threshold ≤ g.weights 0 := by simpa using h10
  have h01' : g.threshold ≤ g.weights 1 := by simpa using h01
  have h11' : ¬ g.threshold ≤ g.weights 0 + g.weights 1 := by simpa using h11
  omega

/-! ### 2. Tokens-as-Gates Mapping (Section 5.2, Eqs. 21–24; Appendix E) -/

/-- A strictly layered count-based threshold circuit with `T` total gates (`T = T_in + T_scratch`)
and depth `depth`, where every gate at layer `ℓ + 1` reads only predecessors at layer `ℓ`
(Section 5.2, lines 495–523). -/
@[ext]
structure CountLayeredCircuit (T : ℕ) where
  /-- Number of gate layers (`depth_circuit`). -/
  depth : ℕ
  /-- Layer assignment `0 .. depth` for every gate token `i : Fin T`. -/
  layer : Fin T → ℕ
  /-- Every gate lies in layer `≤ depth`. -/
  layer_le_depth : ∀ i : Fin T, layer i ≤ depth
  /-- Predecessor gate set `pred(i)` of gate `i`. -/
  pred : Fin T → Finset (Fin T)
  /-- Strict layering: every predecessor of gate `i` lies in the immediately preceding layer. -/
  strictly_layered : ∀ i j : Fin T, j ∈ pred i → layer j + 1 = layer i
  /-- Integer threshold `θ_i` of gate `i` (constant-1 gates at layer `≥ 1` use `pred = ∅`,
  `thresh = 0`; constant-0 gates use `pred = ∅`, `thresh = 1`). -/
  thresh : Fin T → ℤ

/-- Layer-0 gates in a strictly layered circuit have no predecessors. -/
theorem CountLayeredCircuit.pred_eq_empty_of_layer_zero {T : ℕ} (C : CountLayeredCircuit T)
    {i : Fin T} (h0 : C.layer i = 0) : C.pred i = ∅ := by
  ext j
  simp only [Finset.notMem_empty, iff_false]
  intro hj
  have := C.strictly_layered i j hj
  omega

/-- Exact Boolean evaluation of gate `i` in `C : CountLayeredCircuit T` given layer-0 initial
values `init0 : Fin T → Bool`. -/
def CountLayeredCircuit.evalGate {T : ℕ} (C : CountLayeredCircuit T) (init0 : Fin T → Bool)
    (i : Fin T) : Bool :=
  if C.layer i = 0 then init0 i
  else
    decide (C.thresh i ≤ ∑ j ∈ (C.pred i).attach, ((C.evalGate init0 j.1).toNat : ℤ))
termination_by C.layer i
decreasing_by
  have := C.strictly_layered i j.1 j.2
  omega

/-- Evaluation of a layer-0 gate returns its initial value `init0 i`. -/
theorem CountLayeredCircuit.evalGate_layer_zero {T : ℕ} (C : CountLayeredCircuit T)
    (init0 : Fin T → Bool) {i : Fin T} (h0 : C.layer i = 0) :
    C.evalGate init0 i = init0 i := by
  rw [CountLayeredCircuit.evalGate]
  simp [h0]

/-- Evaluation of a gate at layer `> 0` compares the sum of its predecessor gate values against
its threshold `C.thresh i`. -/
theorem CountLayeredCircuit.evalGate_layer_pos {T : ℕ} (C : CountLayeredCircuit T)
    (init0 : Fin T → Bool) {i : Fin T} (hpos : 0 < C.layer i) :
    C.evalGate init0 i =
      decide (C.thresh i ≤ ∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ)) := by
  rw [CountLayeredCircuit.evalGate]
  have hne : C.layer i ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  congr 2
  exact Finset.sum_attach (C.pred i) (fun j ↦ ((C.evalGate init0 j).toNat : ℤ))

/-- Token embedding `x_i ∈ ℝ^{T+2}` representing gate `g_i` (Section 5.2, lines 503–509):
- entries `0 .. T - 1`: one-hot encoding `e_i` of gate `g_i`,
- entry `T` (paper `T + 1`): current gate value `vals i`,
- entry `T + 1` (paper `T + 2`): threshold `thr i`. -/
@[expose]
def tokenEmbed (T : ℕ) (vals thr : Fin T → ℝ) (i : Fin T) : Fin (T + 2) → ℝ :=
  fun m ↦
    if m.val < T then
      if m.val = i.val then 1 else 0
    else if m.val = T then vals i
    else thr i

/-- Initial token sequence for `C : CountLayeredCircuit T` on layer-0 inputs `init0`:
layer-0 tokens carry `(init0 i).toNat` and all higher-layer scratch tokens start at `0`
(Section 5.2, lines 505–509). -/
@[expose]
def initTokens {T : ℕ} (C : CountLayeredCircuit T) (init0 : Fin T → Bool) :
    Fin T → Fin (T + 2) → ℝ :=
  tokenEmbed T (fun i ↦ if C.layer i = 0 then ((init0 i).toNat : ℝ) else 0)
    (fun i ↦ (C.thresh i : ℝ))

/-- Query projection matrix `Q ∈ ℝ^{T × (T + 2)}` (Section 5.2, Eq. `eq: Q`, line 530):
`Q_{i, j} = 1` iff `i = j` (and `i < T`), else `0`. -/
@[expose]
def QMat (T : ℕ) : Matrix (Fin T) (Fin (T + 2)) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Key projection matrix `K ∈ ℝ^{T × (T + 2)}` (Section 5.2, Eq. `eq: K`, line 534):
`K_{i, j} = 1` iff `j < T` and `j ∈ pred(i)`, else `0`. -/
@[expose]
def KMat {T : ℕ} (pred : Fin T → Finset (Fin T)) : Matrix (Fin T) (Fin (T + 2)) ℝ :=
  Matrix.of fun i j ↦
    if hj : j.val < T then
      if (⟨j.val, hj⟩ : Fin T) ∈ pred i then 1 else 0
    else 0

/-- Value projection matrix `V ∈ ℝ^{(T + 2) × (T + 2)}` (Section 5.2, Eq. `eq: V`, line 538):
`V_{i, j} = 1` iff `i = j = T` (1-indexed `T + 1`), else `0`. -/
@[expose]
def VMat (T : ℕ) : Matrix (Fin (T + 2)) (Fin (T + 2)) ℝ :=
  Matrix.of fun i j ↦ if i.val = T ∧ j.val = T then 1 else 0

/-- Query vector `q_i = Q x_i ∈ ℝ^T` (Appendix E, line 955). -/
@[expose]
def queryVec (T : ℕ) (x : Fin (T + 2) → ℝ) : Fin T → ℝ :=
  (QMat T).mulVec x

/-- Key vector `k_j = K x_j ∈ ℝ^T` (Appendix E, line 956). -/
@[expose]
def keyVec {T : ℕ} (pred : Fin T → Finset (Fin T)) (x : Fin (T + 2) → ℝ) : Fin T → ℝ :=
  (KMat pred).mulVec x

/-- Value vector `v_j = V x_j ∈ ℝ^{T + 2}` (Appendix E, line 957). -/
@[expose]
def valueVec (T : ℕ) (x : Fin (T + 2) → ℝ) : Fin (T + 2) → ℝ :=
  (VMat T).mulVec x

/-- Pre-attention dot-product score `s_{i, j} = q_iᵀ k_j` (Appendix E, line 958). -/
@[expose]
def attnScore {T : ℕ} (pred : Fin T → Finset (Fin T))
    (x_i x_j : Fin (T + 2) → ℝ) : ℝ :=
  dotProduct (queryVec T x_i) (keyVec pred x_j)

/-- Idealised unnormalised hard attention weight `a_{i, j} = 1` if `s_{i, j} = 1` else `0`
(Section 5.2, line 509; Appendix E, line 959). -/
@[expose]
noncomputable def unnormHardAttn (s : ℝ) : ℝ :=
  if s = 1 then 1 else 0

/-- Single-head unnormalised hard-attention output `out_i = ∑_j a_{i, j} v_j`
(Appendix E, line 960). -/
@[expose]
noncomputable def tokensAttnOut {T : ℕ} (pred : Fin T → Finset (Fin T))
    (X : Fin T → Fin (T + 2) → ℝ) (i : Fin T) : Fin (T + 2) → ℝ :=
  fun m ↦ ∑ j : Fin T, unnormHardAttn (attnScore pred (X i) (X j)) * valueVec T (X j) m

/-- **Appendix E (line 970)**: `q_i = Q x_i` is the exact one-hot encoding of gate `g_i`. -/
theorem queryVec_tokenEmbed {T : ℕ} (vals thr : Fin T → ℝ) (i l : Fin T) :
    queryVec T (tokenEmbed T vals thr i) l = if l = i then 1 else 0 := by
  unfold queryVec QMat Matrix.mulVec dotProduct tokenEmbed
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨l.val, by omega⟩ : Fin (T + 2))]
  · simp only [l.isLt, ↓reduceIte, one_mul, Fin.ext_iff]
  · intro m _ hm
    have hne : l.val ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Appendix E (lines 972–974)**: `k_{j, l} = (K x_j)_l = K_{l, j}` because `K` vanishes on
columns `T` and `T + 1` and `x_j` is one-hot on columns `0 .. T - 1`. -/
theorem keyVec_tokenEmbed_apply {T : ℕ} (pred : Fin T → Finset (Fin T))
    (vals thr : Fin T → ℝ) (j l : Fin T) :
    keyVec pred (tokenEmbed T vals thr j) l = KMat pred l ⟨j.val, by omega⟩ := by
  unfold keyVec KMat Matrix.mulVec dotProduct tokenEmbed
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (T + 2))]
  · simp [j.isLt]
  · intro m _ hm
    by_cases hlt : m.val < T
    · have hne : m.val ≠ j.val := fun h ↦ hm (Fin.ext h)
      simp [hlt, hne]
    · simp [hlt]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Appendix E (lines 975–979)**: `s_{i, j} = q_iᵀ k_j = 1` if `j ∈ pred(i)` and `0`
otherwise. -/
theorem attnScore_tokenEmbed {T : ℕ} (pred : Fin T → Finset (Fin T))
    (vals thr : Fin T → ℝ) (i j : Fin T) :
    attnScore pred (tokenEmbed T vals thr i) (tokenEmbed T vals thr j) =
      if j ∈ pred i then 1 else 0 := by
  unfold attnScore dotProduct
  simp_rw [queryVec_tokenEmbed, keyVec_tokenEmbed_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, one_mul, KMat, Matrix.of_apply, j.isLt, ↓reduceDIte, Fin.eta]
  · intro l _ hl; simp [hl]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Appendix E (line 959)**: Unnormalised hard attention weight equals the predecessor
indicator `1[j ∈ pred(i)]`. -/
theorem unnormHardAttn_tokenEmbed {T : ℕ} (pred : Fin T → Finset (Fin T))
    (vals thr : Fin T → ℝ) (i j : Fin T) :
    unnormHardAttn (attnScore pred (tokenEmbed T vals thr i) (tokenEmbed T vals thr j)) =
      if j ∈ pred i then 1 else 0 := by
  rw [attnScore_tokenEmbed]
  unfold unnormHardAttn
  split_ifs <;> simp_all

/-- **Appendix E (lines 980–984)**: `v_j = V x_j` holds `vals j` in coordinate `T` (paper `T + 1`)
and `0` in every other coordinate. -/
theorem valueVec_tokenEmbed_apply {T : ℕ} (vals thr : Fin T → ℝ) (j : Fin T) (m : Fin (T + 2)) :
    valueVec T (tokenEmbed T vals thr j) m = if m.val = T then vals j else 0 := by
  unfold valueVec VMat Matrix.mulVec dotProduct tokenEmbed
  simp only [Matrix.of_apply]
  by_cases hm : m.val = T
  · rw [Finset.sum_eq_single (⟨T, by omega⟩ : Fin (T + 2))]
    · simp [hm]
    · intro k _ hk
      have hne : k.val ≠ T := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp [hm]

/-- **Appendix E (line 990)**: `out_i` vanishes outside entry `T` (paper `T + 1`), where it equals
the exact sum `∑_{j ∈ pred(i)} vals j` of predecessor gate values. -/
theorem tokensAttnOut_tokenEmbed_apply {T : ℕ} (pred : Fin T → Finset (Fin T))
    (vals thr : Fin T → ℝ) (i : Fin T) (m : Fin (T + 2)) :
    tokensAttnOut pred (tokenEmbed T vals thr) i m =
      if m.val = T then ∑ j ∈ pred i, vals j else 0 := by
  unfold tokensAttnOut
  simp_rw [unnormHardAttn_tokenEmbed, valueVec_tokenEmbed_apply]
  by_cases hm : m.val = T
  · simp only [hm, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  · simp [hm]

/-- Skip connection retrieving the one-hot gate encoding (`0 .. T - 1`) and threshold (`T + 1`)
while placing the predecessor sum from attention in coordinate `T` (Section 5.2, lines 515–518;
Appendix E, line 990). -/
@[expose]
def tokensSkipConnect {T : ℕ} (x out : Fin (T + 2) → ℝ) : Fin (T + 2) → ℝ :=
  fun m ↦ if m.val = T then out m else x m

/-- Constant-width position-wise FFN comparing coordinate `T` (predecessor sum) against
coordinate `T + 1` (gate threshold) while preserving all other coordinates (Section 5.2,
lines 511–513; Section 6, lines 560 and 573). -/
@[expose]
noncomputable def tokensFFN {T : ℕ} (y : Fin (T + 2) → ℝ) : Fin (T + 2) → ℝ :=
  fun m ↦
    if m.val = T then
      if y ⟨T + 1, by omega⟩ ≤ y ⟨T, by omega⟩ then 1 else 0
    else y m

/-- One Tokens-as-Gates encoder block: attention → skip connection → constant-width FFN. -/
@[expose]
noncomputable def tokensEncoderBlock {T : ℕ} (pred : Fin T → Finset (Fin T))
    (X : Fin T → Fin (T + 2) → ℝ) : Fin T → Fin (T + 2) → ℝ :=
  fun i ↦ tokensFFN (tokensSkipConnect (X i) (tokensAttnOut pred X i))

/-- One encoder block preserves the `tokenEmbed` invariant (one-hot IDs and thresholds) and
updates every gate's value coordinate to `1[∑_{j ∈ pred(i)} vals j ≥ thr i]`. -/
theorem tokensEncoderBlock_tokenEmbed {T : ℕ} (pred : Fin T → Finset (Fin T))
    (vals thr : Fin T → ℝ) :
    tokensEncoderBlock pred (tokenEmbed T vals thr) =
      tokenEmbed T (fun i ↦ if thr i ≤ ∑ j ∈ pred i, vals j then 1 else 0) thr := by
  funext i m
  unfold tokensEncoderBlock tokensFFN tokensSkipConnect
  by_cases hmT : m.val = T
  · have hT1 : (⟨T + 1, by omega⟩ : Fin (T + 2)).val ≠ T := by dsimp; omega
    simp only [hmT, ↓reduceIte, hT1]
    rw [tokensAttnOut_tokenEmbed_apply]
    simp only [↓reduceIte]
    unfold tokenEmbed
    have hnotlt : ¬ T < T := Nat.lt_irrefl T
    have hnotlt1 : ¬ T + 1 < T := by omega
    have hne1 : T + 1 ≠ T := by omega
    simp only [hmT, hnotlt, hnotlt1, hne1, ↓reduceIte]
  · simp only [hmT, ↓reduceIte]
    unfold tokenEmbed
    split_ifs <;> rfl

/-- Coordinate `T` (paper entry `T + 1`) of `tokenEmbed` holds `vals i`. -/
theorem tokenEmbed_value (T : ℕ) (vals thr : Fin T → ℝ) (i : Fin T) :
    tokenEmbed T vals thr i ⟨T, by omega⟩ = vals i := by
  simp [tokenEmbed]

private theorem pred_sum_eq_cast {T : ℕ} (C : CountLayeredCircuit T) (vals : Fin T → ℝ)
    (evalFn : Fin T → Bool) {t : ℕ} (i : Fin T) (hi : C.layer i = t + 1)
    (hcorr : ∀ j : Fin T, C.layer j = t → vals j = ((evalFn j).toNat : ℝ)) :
    ∑ j ∈ C.pred i, vals j = ((∑ j ∈ C.pred i, ((evalFn j).toNat : ℤ) : ℤ) : ℝ) := by
  push_cast
  refine Finset.sum_congr rfl fun j hj ↦ hcorr j ?_
  have := C.strictly_layered i j hj
  omega

/-- **Main Tokens-as-Gates Correctness Theorem (Section 5.2 & Appendix E, Eq. 24)**:
After `t` identical encoder blocks, every gate `i` at circuit layer `t` holds its exact circuit
output `(C.evalGate init0 i).toNat` in coordinate `T` (paper entry `T + 1`), regardless of
stale values at other layers. -/
theorem tokensAsGates_correct {T : ℕ} (C : CountLayeredCircuit T) (init0 : Fin T → Bool) :
    ∀ (t : ℕ), ∃ vals : Fin T → ℝ,
      (tokensEncoderBlock C.pred)^[t] (initTokens C init0) =
        tokenEmbed T vals (fun i ↦ (C.thresh i : ℝ)) ∧
      ∀ i : Fin T, C.layer i = t → vals i = ((C.evalGate init0 i).toNat : ℝ) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun i ↦ if C.layer i = 0 then ((init0 i).toNat : ℝ) else 0, rfl, ?_⟩
    intro i hi
    simp [hi, C.evalGate_layer_zero init0 hi]
  | succ t ih =>
    obtain ⟨vals, hiter, hcorr⟩ := ih
    refine ⟨fun i ↦ if (C.thresh i : ℝ) ≤ ∑ j ∈ C.pred i, vals j then 1 else 0, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hiter, tokensEncoderBlock_tokenEmbed]
    · intro i hi
      dsimp only
      have hpos : 0 < C.layer i := by omega
      rw [C.evalGate_layer_pos init0 hpos, pred_sum_eq_cast C vals (C.evalGate init0) i hi hcorr]
      by_cases hle : C.thresh i ≤ ∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ)
      · have hle' : (C.thresh i : ℝ) ≤
            ((∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ) : ℤ) : ℝ) := Int.cast_le.2 hle
        simp only [hle', ↓reduceIte]
        simp [hle]
      · have hnot : ¬ (C.thresh i : ℝ) ≤
            ((∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ) : ℤ) : ℝ) :=
          fun h ↦ hle (Int.cast_le.1 h)
        simp only [hnot, ↓reduceIte]
        simp [hle]

/-- Direct coordinate-level readout of `tokensAsGates_correct`: at `t = C.layer i`, token `i`'s
entry `T` equals `(C.evalGate init0 i).toNat`, so all output gates at layer `C.depth` are
computed in `C.depth` encoder blocks (Eq. 24). -/
theorem tokensAsGates_value_eq {T : ℕ} (C : CountLayeredCircuit T) (init0 : Fin T → Bool)
    (i : Fin T) :
    ((tokensEncoderBlock C.pred)^[C.layer i] (initTokens C init0) i) ⟨T, by omega⟩ =
      ((C.evalGate init0 i).toNat : ℝ) := by
  obtain ⟨vals, hiter, hcorr⟩ := tokensAsGates_correct C init0 (C.layer i)
  rw [hiter]
  simp [tokenEmbed, hcorr i rfl]

/-- Unmasked additive-residual encoder block `x_i ↦ tokensFFN (x_i + out_i)` (comparing
standard additive residual against the masked skip connection of lines 515–518). -/
@[expose]
noncomputable def tokensUnmaskedBlock {T : ℕ} (pred : Fin T → Finset (Fin T))
    (X : Fin T → Fin (T + 2) → ℝ) : Fin T → Fin (T + 2) → ℝ :=
  fun i ↦ tokensFFN (fun m ↦ X i m + tokensAttnOut pred X i m)

theorem tokensUnmaskedBlock_tokenEmbed {T : ℕ} (pred : Fin T → Finset (Fin T))
    (vals thr : Fin T → ℝ) :
    tokensUnmaskedBlock pred (tokenEmbed T vals thr) =
      tokenEmbed T (fun i ↦ if thr i ≤ vals i + ∑ j ∈ pred i, vals j then 1 else 0) thr := by
  funext i m
  unfold tokensUnmaskedBlock tokensFFN
  dsimp only
  simp_rw [tokensAttnOut_tokenEmbed_apply]
  by_cases hmT : m.val = T
  · have hT1 : (⟨T + 1, by omega⟩ : Fin (T + 2)).val ≠ T := by dsimp; omega
    simp only [hmT, ↓reduceIte, hT1, add_zero]
    unfold tokenEmbed
    have hnotlt : ¬ T < T := Nat.lt_irrefl T
    have hnotlt1 : ¬ T + 1 < T := by omega
    have hne1 : T + 1 ≠ T := by omega
    simp only [hmT, hnotlt, hnotlt1, hne1, ↓reduceIte]
  · simp only [hmT, ↓reduceIte, add_zero]
    unfold tokenEmbed
    split_ifs <;> rfl

/-- For monotone count-based circuits where every positive-layer gate has threshold `≥ 1`,
all gates at layers `> t` remain `0` after `t` steps, so EVEN the unmasked additive residual
`x_i + out_i` computes every gate identically at `t = C.layer i`. -/
theorem tokensAsGates_unmaskedResidual_correct_of_monotone {T : ℕ} (C : CountLayeredCircuit T)
    (hmono : ∀ i : Fin T, 0 < C.layer i → 1 ≤ C.thresh i) (init0 : Fin T → Bool) :
    ∀ (t : ℕ), ∃ vals : Fin T → ℝ,
      (tokensUnmaskedBlock C.pred)^[t] (initTokens C init0) =
        tokenEmbed T vals (fun i ↦ (C.thresh i : ℝ)) ∧
      (∀ i : Fin T, t < C.layer i → vals i = 0) ∧
      (∀ i : Fin T, C.layer i = t → vals i = ((C.evalGate init0 i).toNat : ℝ)) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun i ↦ if C.layer i = 0 then ((init0 i).toNat : ℝ) else 0, rfl, ?_, ?_⟩
    · intro i hi
      dsimp only
      have hne : C.layer i ≠ 0 := by omega
      simp [hne]
    · intro i hi
      dsimp only
      simp [hi, C.evalGate_layer_zero init0 hi]
  | succ t ih =>
    obtain ⟨vals, hiter, hzero, hcorr⟩ := ih
    refine ⟨fun i ↦ if (C.thresh i : ℝ) ≤ vals i + ∑ j ∈ C.pred i, vals j then 1 else 0,
      ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hiter, tokensUnmaskedBlock_tokenEmbed]
    · intro i hi
      dsimp only
      have hvi : vals i = 0 := hzero i (by omega)
      have hpred : ∑ j ∈ C.pred i, vals j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlj := C.strictly_layered i j hj
        exact hzero j (by omega)
      have hthr : (1 : ℝ) ≤ (C.thresh i : ℝ) := by
        exact_mod_cast hmono i (by omega)
      rw [hvi, hpred, add_zero]
      have hnot : ¬ (C.thresh i : ℝ) ≤ 0 := by linarith
      simp [hnot]
    · intro i hi
      dsimp only
      have hpos : 0 < C.layer i := by omega
      have hvi : vals i = 0 := hzero i (by omega)
      rw [hvi, zero_add, C.evalGate_layer_pos init0 hpos,
        pred_sum_eq_cast C vals (C.evalGate init0) i hi hcorr]
      by_cases hle : C.thresh i ≤ ∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ)
      · have hle' : (C.thresh i : ℝ) ≤
            ((∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ) : ℤ) : ℝ) := Int.cast_le.2 hle
        simp only [hle', ↓reduceIte]
        simp [hle]
      · have hnot : ¬ (C.thresh i : ℝ) ≤
            ((∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ) : ℤ) : ℝ) :=
          fun h ↦ hle (Int.cast_le.1 h)
        simp only [hnot, ↓reduceIte]
        simp [hle]

/-! ### 3. NOT-Gate Extension in `ℝ^{T + 3}` and Compilation of `{-1, 0, 1}`-Weight Circuits
(Appendix E, lines 992–996) -/

/-- A strictly layered count-based threshold circuit augmented with a per-gate NOT flag
`isNot : Fin T → Bool` (Appendix E, lines 995–996): when `isNot i = true`, the FFN inverts
the gate's threshold output. -/
@[ext]
structure CountNotLayeredCircuit (T : ℕ) extends CountLayeredCircuit T where
  /-- Flag signalling the FFN to invert the threshold outcome of gate `i`. -/
  isNot : Fin T → Bool

/-- Exact Boolean evaluation of a `CountNotLayeredCircuit T`. -/
def CountNotLayeredCircuit.evalGate {T : ℕ} (C : CountNotLayeredCircuit T) (init0 : Fin T → Bool)
    (i : Fin T) : Bool :=
  if C.layer i = 0 then init0 i
  else
    let raw := decide (C.thresh i ≤ ∑ j ∈ (C.pred i).attach, ((C.evalGate init0 j.1).toNat : ℤ))
    if C.isNot i then !raw else raw
termination_by C.layer i
decreasing_by
  have := C.strictly_layered i j.1 j.2
  omega

theorem CountNotLayeredCircuit.evalGate_layer_zero {T : ℕ} (C : CountNotLayeredCircuit T)
    (init0 : Fin T → Bool) {i : Fin T} (h0 : C.layer i = 0) :
    C.evalGate init0 i = init0 i := by
  rw [CountNotLayeredCircuit.evalGate]
  simp [h0]

theorem CountNotLayeredCircuit.evalGate_layer_pos {T : ℕ} (C : CountNotLayeredCircuit T)
    (init0 : Fin T → Bool) {i : Fin T} (hpos : 0 < C.layer i) :
    C.evalGate init0 i =
      let raw := decide (C.thresh i ≤ ∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ))
      if C.isNot i then !raw else raw := by
  rw [CountNotLayeredCircuit.evalGate]
  have hne : C.layer i ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hsum := Finset.sum_attach (C.pred i) (fun j ↦ ((C.evalGate init0 j).toNat : ℤ))
  rw [hsum]

/-- `(T + 3)`-dimensional token embedding carrying the extra NOT-signal bit in coordinate
`T + 2` (Appendix E, lines 995–996). -/
@[expose]
def tokenNotEmbed (T : ℕ) (vals thr notFlag : Fin T → ℝ) (i : Fin T) : Fin (T + 3) → ℝ :=
  fun m ↦
    if m.val < T then
      if m.val = i.val then 1 else 0
    else if m.val = T then vals i
    else if m.val = T + 1 then thr i
    else notFlag i

/-- Initial `(T + 3)`-dimensional token sequence for `C : CountNotLayeredCircuit T`. -/
@[expose]
def initNotTokens {T : ℕ} (C : CountNotLayeredCircuit T) (init0 : Fin T → Bool) :
    Fin T → Fin (T + 3) → ℝ :=
  tokenNotEmbed T
    (fun i ↦ if C.layer i = 0 then ((init0 i).toNat : ℝ) else 0)
    (fun i ↦ (C.thresh i : ℝ))
    (fun i ↦ ((C.isNot i).toNat : ℝ))

/-- Query matrix `Q ∈ ℝ^{T × (T + 3)}` for the NOT-gate extension. -/
@[expose]
def QNotMat (T : ℕ) : Matrix (Fin T) (Fin (T + 3)) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Key matrix `K ∈ ℝ^{T × (T + 3)}` for the NOT-gate extension. -/
@[expose]
def KNotMat {T : ℕ} (pred : Fin T → Finset (Fin T)) : Matrix (Fin T) (Fin (T + 3)) ℝ :=
  Matrix.of fun i j ↦
    if hj : j.val < T then
      if (⟨j.val, hj⟩ : Fin T) ∈ pred i then 1 else 0
    else 0

/-- Value matrix `V ∈ ℝ^{(T + 3) × (T + 3)}` for the NOT-gate extension. -/
@[expose]
def VNotMat (T : ℕ) : Matrix (Fin (T + 3)) (Fin (T + 3)) ℝ :=
  Matrix.of fun i j ↦ if i.val = T ∧ j.val = T then 1 else 0

/-- Unnormalised hard-attention output in `ℝ^{T + 3}`. -/
@[expose]
noncomputable def tokensNotAttnOut {T : ℕ} (pred : Fin T → Finset (Fin T))
    (X : Fin T → Fin (T + 3) → ℝ) (i : Fin T) : Fin (T + 3) → ℝ :=
  fun m ↦
    ∑ j : Fin T,
      unnormHardAttn (dotProduct ((QNotMat T).mulVec (X i)) ((KNotMat pred).mulVec (X j))) *
        ((VNotMat T).mulVec (X j) m)

/-- Constant-width FFN in `ℝ^{T + 3}` reading entry `T` (predecessor sum), entry `T + 1`
(threshold), and entry `T + 2` (NOT signal). -/
@[expose]
noncomputable def tokensNotFFN {T : ℕ} (y : Fin (T + 3) → ℝ) : Fin (T + 3) → ℝ :=
  fun m ↦
    if m.val = T then
      let raw : ℝ := if y ⟨T + 1, by omega⟩ ≤ y ⟨T, by omega⟩ then 1 else 0
      if y ⟨T + 2, by omega⟩ = 1 then 1 - raw else raw
    else y m

/-- One NOT-extended Tokens-as-Gates encoder block with masked skip connection on entry `T`. -/
@[expose]
noncomputable def tokensNotEncoderBlock {T : ℕ} (pred : Fin T → Finset (Fin T))
    (X : Fin T → Fin (T + 3) → ℝ) : Fin T → Fin (T + 3) → ℝ :=
  fun i ↦ tokensNotFFN (fun m ↦ if m.val = T then tokensNotAttnOut pred X i m else X i m)

/-- Unmasked additive-residual variant of `tokensNotEncoderBlock`. -/
@[expose]
noncomputable def tokensNotUnmaskedBlock {T : ℕ} (pred : Fin T → Finset (Fin T))
    (X : Fin T → Fin (T + 3) → ℝ) : Fin T → Fin (T + 3) → ℝ :=
  fun i ↦ tokensNotFFN (fun m ↦ X i m + tokensNotAttnOut pred X i m)

theorem tokensNotAttnOut_tokenNotEmbed {T : ℕ} (pred : Fin T → Finset (Fin T))
    (vals thr notFlag : Fin T → ℝ) (i : Fin T) (m : Fin (T + 3)) :
    tokensNotAttnOut pred (tokenNotEmbed T vals thr notFlag) i m =
      if m.val = T then ∑ j ∈ pred i, vals j else 0 := by
  have hQ : ∀ a l : Fin T,
      (QNotMat T).mulVec (tokenNotEmbed T vals thr notFlag a) l = if l = a then 1 else 0 := by
    intro a l
    unfold QNotMat Matrix.mulVec dotProduct tokenNotEmbed
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨l.val, by omega⟩ : Fin (T + 3))]
    · simp only [l.isLt, ↓reduceIte, one_mul, Fin.ext_iff]
    · intro k _ hk
      have hne : l.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hK : ∀ b l : Fin T,
      (KNotMat pred).mulVec (tokenNotEmbed T vals thr notFlag b) l =
        if b ∈ pred l then 1 else 0 := by
    intro b l
    unfold KNotMat Matrix.mulVec dotProduct tokenNotEmbed
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨b.val, by omega⟩ : Fin (T + 3))]
    · simp [b.isLt]
    · intro k _ hk
      by_cases hlt : k.val < T
      · have hne : k.val ≠ b.val := fun h ↦ hk (Fin.ext h)
        simp [hlt, hne]
      · simp [hlt]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hV : ∀ b : Fin T,
      (VNotMat T).mulVec (tokenNotEmbed T vals thr notFlag b) m =
        if m.val = T then vals b else 0 := by
    intro b
    unfold VNotMat Matrix.mulVec dotProduct tokenNotEmbed
    simp only [Matrix.of_apply]
    by_cases hm : m.val = T
    · rw [Finset.sum_eq_single (⟨T, by omega⟩ : Fin (T + 3))]
      · simp [hm]
      · intro k _ hk
        have hne : k.val ≠ T := fun h ↦ hk (Fin.ext h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [hm]
  unfold tokensNotAttnOut
  have hscore : ∀ j : Fin T,
      unnormHardAttn
          (dotProduct ((QNotMat T).mulVec (tokenNotEmbed T vals thr notFlag i))
            ((KNotMat pred).mulVec (tokenNotEmbed T vals thr notFlag j))) =
        if j ∈ pred i then 1 else 0 := by
    intro j
    have hd : dotProduct ((QNotMat T).mulVec (tokenNotEmbed T vals thr notFlag i))
        ((KNotMat pred).mulVec (tokenNotEmbed T vals thr notFlag j)) =
        if j ∈ pred i then 1 else 0 := by
      unfold dotProduct
      simp_rw [hQ, hK]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [hl]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hd]
    unfold unnormHardAttn
    split_ifs <;> simp_all
  simp_rw [hscore, hV]
  by_cases hm : m.val = T
  · simp only [hm, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  · simp [hm]

theorem tokensNotEncoderBlock_tokenNotEmbed {T : ℕ} (pred : Fin T → Finset (Fin T))
    (vals thr notFlag : Fin T → ℝ) :
    tokensNotEncoderBlock pred (tokenNotEmbed T vals thr notFlag) =
      tokenNotEmbed T
        (fun i ↦
          let raw : ℝ := if thr i ≤ ∑ j ∈ pred i, vals j then 1 else 0
          if notFlag i = 1 then 1 - raw else raw)
        thr notFlag := by
  funext i m
  unfold tokensNotEncoderBlock tokensNotFFN
  dsimp only
  simp_rw [tokensNotAttnOut_tokenNotEmbed]
  by_cases hmT : m.val = T
  · have hT1 : (⟨T + 1, by omega⟩ : Fin (T + 3)).val ≠ T := by dsimp; omega
    have hT2 : (⟨T + 2, by omega⟩ : Fin (T + 3)).val ≠ T := by dsimp; omega
    simp only [hmT, ↓reduceIte, hT1, hT2]
    unfold tokenNotEmbed
    have h1 : ¬ T < T := Nat.lt_irrefl T
    have h2 : ¬ T + 1 < T := by omega
    have h3 : ¬ T + 2 < T := by omega
    have h4 : T + 1 ≠ T := by omega
    have h5 : T + 2 ≠ T := by omega
    have h6 : T + 2 ≠ T + 1 := by omega
    simp only [hmT, h1, h2, h3, h4, h5, h6, ↓reduceIte]
  · simp only [hmT, ↓reduceIte]
    unfold tokenNotEmbed
    split_ifs <;> rfl

/-- **Appendix E (NOT-Gate Extension Correctness)**: After `t` encoder blocks in `ℝ^{T + 3}`,
every gate `i` at circuit layer `t` holds its exact `CountNotLayeredCircuit` evaluation value. -/
theorem tokensAsGatesNot_correct {T : ℕ} (C : CountNotLayeredCircuit T) (init0 : Fin T → Bool) :
    ∀ (t : ℕ), ∃ vals : Fin T → ℝ,
      (tokensNotEncoderBlock C.pred)^[t] (initNotTokens C init0) =
        tokenNotEmbed T vals (fun i ↦ (C.thresh i : ℝ)) (fun i ↦ ((C.isNot i).toNat : ℝ)) ∧
      ∀ i : Fin T, C.layer i = t → vals i = ((C.evalGate init0 i).toNat : ℝ) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun i ↦ if C.layer i = 0 then ((init0 i).toNat : ℝ) else 0, rfl, ?_⟩
    intro i hi
    simp [hi, C.evalGate_layer_zero init0 hi]
  | succ t ih =>
    obtain ⟨vals, hiter, hcorr⟩ := ih
    refine ⟨fun i ↦
      let raw : ℝ := if (C.thresh i : ℝ) ≤ ∑ j ∈ C.pred i, vals j then 1 else 0
      if ((C.isNot i).toNat : ℝ) = 1 then 1 - raw else raw, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hiter, tokensNotEncoderBlock_tokenNotEmbed]
    · intro i hi
      dsimp only
      have hpos : 0 < C.layer i := by omega
      rw [C.evalGate_layer_pos init0 hpos,
        pred_sum_eq_cast C.toCountLayeredCircuit vals (C.evalGate init0) i hi hcorr]
      by_cases hle : C.thresh i ≤ ∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ)
      · have hle' : (C.thresh i : ℝ) ≤
            ((∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ) : ℤ) : ℝ) := Int.cast_le.2 hle
        simp only [hle', ↓reduceIte]
        cases hnot : C.isNot i <;> simp [hle]
      · have hnotle : ¬ (C.thresh i : ℝ) ≤
            ((∑ j ∈ C.pred i, ((C.evalGate init0 j).toNat : ℤ) : ℤ) : ℝ) :=
          fun h ↦ hle (Int.cast_le.1 h)
        simp only [hnotle, ↓reduceIte]
        cases hnot : C.isNot i <;> simp [hle]

/-- Direct coordinate readout for `tokensAsGatesNot_correct`. -/
theorem tokensAsGatesNot_value_eq {T : ℕ} (C : CountNotLayeredCircuit T) (init0 : Fin T → Bool)
    (i : Fin T) :
    ((tokensNotEncoderBlock C.pred)^[C.layer i] (initNotTokens C init0) i) ⟨T, by omega⟩ =
      ((C.evalGate init0 i).toNat : ℝ) := by
  obtain ⟨vals, hiter, hcorr⟩ := tokensAsGatesNot_correct C init0 (C.layer i)
  rw [hiter]
  simp [tokenNotEmbed, hcorr i rfl]

/-- **Formalization Note witness (Section 5.2, lines 515–518)**: on a 3-layer circuit with a NOT
gate (5 gates: `g0` input `1` at layer 0; `g1` copy of `g0` at layer 1; `g2` constant `1` and
`g3 = ¬g1` at layer 2; `g4 = g2 ∧ g3` at layer 3), the true value of `g4` is `0`, the masked
skip connection produces `0`, while an unmasked additive residual `x + out` carries a stale `1`
from step 2 and erroneously outputs `1`. -/
theorem tokensAsGates_unmaskedResidual_counterexample :
    ∃ (C : CountNotLayeredCircuit 5) (init0 : Fin 5 → Bool),
      C.layer 4 = 3 ∧
      C.evalGate init0 4 = false ∧
      ((tokensNotEncoderBlock C.pred)^[3] (initNotTokens C init0) 4) ⟨5, by decide⟩ = 0 ∧
      ((tokensNotUnmaskedBlock C.pred)^[3] (initNotTokens C init0) 4) ⟨5, by decide⟩ = 1 := by
  let C : CountNotLayeredCircuit 5 :=
    { depth := 3
      layer := ![0, 1, 2, 2, 3]
      layer_le_depth := by intro i; fin_cases i <;> decide
      pred := ![∅, {0}, ∅, {1}, {2, 3}]
      strictly_layered := by
        intro i j hj
        fin_cases i <;> fin_cases j <;> simp_all
      thresh := ![1, 1, 0, 1, 2]
      isNot := ![false, false, false, true, false] }
  let init0 : Fin 5 → Bool := fun _ ↦ true
  have heval0 : C.evalGate init0 0 = true := C.evalGate_layer_zero init0 rfl
  have heval1 : C.evalGate init0 1 = true := by
    rw [C.evalGate_layer_pos init0 (by decide)]
    simp [C, heval0]
  have heval2 : C.evalGate init0 2 = true := by
    rw [C.evalGate_layer_pos init0 (by decide)]
    simp [C]
  have heval3 : C.evalGate init0 3 = false := by
    rw [C.evalGate_layer_pos init0 (by decide)]
    simp [C, heval1]
  have heval4 : C.evalGate init0 4 = false := by
    rw [C.evalGate_layer_pos init0 (by decide)]
    have hsum : ∑ j ∈ ({2, 3} : Finset (Fin 5)), ((C.evalGate init0 j).toNat : ℤ) = 1 := by
      rw [Finset.sum_pair (by decide), heval2, heval3]
      rfl
    change (if false then _ else decide (2 ≤ ∑ j ∈ ({2, 3} : Finset (Fin 5)),
      ((C.evalGate init0 j).toNat : ℤ))) = false
    rw [hsum]
    decide
  have hmasked :
      ((tokensNotEncoderBlock C.pred)^[3] (initNotTokens C init0) 4) ⟨5, by decide⟩ = 0 := by
    have h := tokensAsGatesNot_value_eq C init0 4
    change ((tokensNotEncoderBlock C.pred)^[3] (initNotTokens C init0) 4) ⟨5, by decide⟩ =
      ((C.evalGate init0 4).toNat : ℝ) at h
    rw [h, heval4]
    simp
  have hunmasked_step : ∀ vals : Fin 5 → ℝ,
      tokensNotUnmaskedBlock C.pred
          (tokenNotEmbed 5 vals (fun i ↦ (C.thresh i : ℝ)) (fun i ↦ ((C.isNot i).toNat : ℝ))) =
        tokenNotEmbed 5
          (fun i ↦
            let raw : ℝ :=
              if (C.thresh i : ℝ) ≤ vals i + ∑ j ∈ C.pred i, vals j then 1 else 0
            if ((C.isNot i).toNat : ℝ) = 1 then 1 - raw else raw)
          (fun i ↦ (C.thresh i : ℝ)) (fun i ↦ ((C.isNot i).toNat : ℝ)) := by
    intro vals
    funext i m
    unfold tokensNotUnmaskedBlock tokensNotFFN
    dsimp only
    simp_rw [tokensNotAttnOut_tokenNotEmbed]
    by_cases hmT : m.val = 5
    · have hT1 : (⟨6, by decide⟩ : Fin 8).val ≠ 5 := by decide
      have hT2 : (⟨7, by decide⟩ : Fin 8).val ≠ 5 := by decide
      simp only [hmT, ↓reduceIte, hT1, hT2, add_zero]
      unfold tokenNotEmbed
      simp only [hmT, Nat.lt_irrefl, ↓reduceIte, show ¬ (6 < 5) by decide,
        show ¬ (7 < 5) by decide, show (6 : ℕ) ≠ 5 by decide,
        show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide]
    · simp only [hmT, ↓reduceIte, add_zero]
      unfold tokenNotEmbed
      split_ifs <;> rfl
  let v0 : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
  let v1 : Fin 5 → ℝ := ![1, 1, 1, 1, 0]
  let v2 : Fin 5 → ℝ := ![1, 1, 1, 0, 1]
  let v3 : Fin 5 → ℝ := ![1, 1, 1, 0, 1]
  have hinit : initNotTokens C init0 =
      tokenNotEmbed 5 v0 (fun i ↦ (C.thresh i : ℝ)) (fun i ↦ ((C.isNot i).toNat : ℝ)) := by
    unfold initNotTokens
    congr 1
    funext i
    fin_cases i <;> simp [C, init0, v0]
  have hs1 : tokensNotUnmaskedBlock C.pred (initNotTokens C init0) =
      tokenNotEmbed 5 v1 (fun i ↦ (C.thresh i : ℝ)) (fun i ↦ ((C.isNot i).toNat : ℝ)) := by
    rw [hinit, hunmasked_step]
    congr 1
    funext i
    fin_cases i <;> simp [C, v0, v1, Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3)]
  have hs2 : (tokensNotUnmaskedBlock C.pred)^[2] (initNotTokens C init0) =
      tokenNotEmbed 5 v2 (fun i ↦ (C.thresh i : ℝ)) (fun i ↦ ((C.isNot i).toNat : ℝ)) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hs1, hunmasked_step]
    congr 1
    funext i
    fin_cases i <;> simp [C, v1, v2, Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3)]; norm_num
  have hs3 : (tokensNotUnmaskedBlock C.pred)^[3] (initNotTokens C init0) =
      tokenNotEmbed 5 v3 (fun i ↦ (C.thresh i : ℝ)) (fun i ↦ ((C.isNot i).toNat : ℝ)) := by
    rw [Function.iterate_succ_apply', hs2, hunmasked_step]
    congr 1
    funext i
    fin_cases i <;> simp [C, v2, v3, Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3)]; norm_num
  refine ⟨C, init0, rfl, heval4, hmasked, ?_⟩
  rw [hs3]
  simp [tokenNotEmbed, v3]

/-! ### 4. Compiling Any `{-1, 0, 1}`-Weight `LayeredThresholdCircuit` to Tokens-as-Gates -/

/-- A gate is unit-signed if every weight lies in `{-1, 0, 1}` (satisfied by every gate in the
Keccak, Merkle–Damgård, and Merkle Tree circuits). -/
@[expose]
def IntThresholdGate.IsUnitSigned {m : ℕ} (g : IntThresholdGate m) : Prop :=
  ∀ i : Fin m, g.weights i = -1 ∨ g.weights i = 0 ∨ g.weights i = 1

/-- A threshold layer is unit-signed if every gate in the layer is unit-signed. -/
@[expose]
def ThresholdLayer.IsUnitSigned {inW outW : ℕ} (L : ThresholdLayer inW outW) : Prop :=
  ∀ j : Fin outW, (L.gates j).IsUnitSigned

/-- A `LayeredThresholdCircuit` is unit-signed if every layer is unit-signed. -/
@[expose]
def LayeredThresholdCircuit.IsUnitSigned : {n m : ℕ} → LayeredThresholdCircuit n m → Prop
  | _, _, .nil _ => True
  | _, _, .cons L rest => L.IsUnitSigned ∧ rest.IsUnitSigned

/-- `IsUnitSigned` is closed under sequential composition `append`. -/
theorem LayeredThresholdCircuit.IsUnitSigned.append {n mid m : ℕ}
    {c₁ : LayeredThresholdCircuit n mid} {c₂ : LayeredThresholdCircuit mid m}
    (h₁ : c₁.IsUnitSigned) (h₂ : c₂.IsUnitSigned) : (c₁.append c₂).IsUnitSigned := by
  induction c₁ with
  | nil _ => exact h₂
  | cons _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

/-- `IsUnitSigned` is preserved by `carry`. -/
theorem LayeredThresholdCircuit.IsUnitSigned.carry {n m : ℕ} (k : ℕ)
    {c : LayeredThresholdCircuit n m} (hc : c.IsUnitSigned) : (c.carry k).IsUnitSigned := by
  induction c with
  | nil _ => trivial
  | @cons n₀ mid₀ m₀ L rest ih =>
    refine ⟨?_, ih hc.2⟩
    intro j
    refine Fin.addCases (fun a i ↦ ?_) (fun b i ↦ ?_) j
    · rw [ThresholdLayer.gates_carry_left, IntThresholdGate.weights_rewire]
      by_cases hi : i.val < n₀
      · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
        · exact hc.1 a ⟨i.val, hi⟩
        · intro x hx hne
          have hfx : Fin.castAdd k x ≠ i :=
            fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))
          exact absurd (Finset.mem_filter.1 hx).2 hfx
        · intro hmem
          have hmem' : (⟨i.val, hi⟩ : Fin n₀) ∈
              Finset.univ.filter (fun x : Fin n₀ ↦ Fin.castAdd k x = i) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext rfl⟩
          exact absurd hmem' hmem
      · rw [Finset.sum_eq_zero]
        · exact Or.inr (Or.inl rfl)
        · intro x hx
          have heq := (Finset.mem_filter.1 hx).2
          have : x.val = i.val := congrArg Fin.val heq
          omega
    · rw [ThresholdLayer.gates_carry_right, IntThresholdGate.weights_copy]
      split_ifs
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)

/-- Every `IsUnitSigned` `LayeredThresholdCircuit n m` compiles to a `CountNotLayeredCircuit`
of depth `2 * c.depth` whose output tokens at layer `2 * c.depth` compute `c.eval x` identically
under the `Tokens-as-Gates` encoder stack (establishing Eq. 24 end-to-end:
`depth_encoder = 2 * depth_circuit = O(depth_circuit)`). -/
theorem exists_tokensAsGatesNot_of_unitSigned {n m : ℕ} (c : LayeredThresholdCircuit n m)
    (hu : c.IsUnitSigned) :
    ∃ (T : ℕ) (C : CountNotLayeredCircuit T) (inIdx : Fin n → Fin T) (outIdx : Fin m → Fin T),
      C.depth = 2 * c.depth ∧
      Function.Injective inIdx ∧
      (∀ i, C.layer (inIdx i) = 0) ∧
      (∀ a, C.layer a = 0 → ∃ i, inIdx i = a) ∧
      (∀ j, C.layer (outIdx j) = 2 * c.depth) ∧
      ∀ (x : BitString n),
        let init0 : Fin T → Bool := fun t ↦
          if h : ∃ i, inIdx i = t then x h.choose else false
        ∀ j : Fin m,
          ((tokensNotEncoderBlock C.pred)^[2 * c.depth] (initNotTokens C init0) (outIdx j))
            ⟨T, by omega⟩ = ((c.eval x j).toNat : ℝ) := by
  classical
  induction c with
  | nil n =>
    let C : CountNotLayeredCircuit n :=
      { depth := 0
        layer := fun _ ↦ 0
        layer_le_depth := fun _ ↦ le_rfl
        pred := fun _ ↦ ∅
        strictly_layered := fun _ _ h ↦ by simp at h
        thresh := fun _ ↦ 1
        isNot := fun _ ↦ false }
    refine ⟨n, C, id, id, rfl, Function.injective_id, fun _ ↦ rfl,
      fun a _ ↦ ⟨a, rfl⟩, fun _ ↦ rfl, ?_⟩
    intro x init0 j
    simp only [depth_nil, Nat.mul_zero, id_eq]
    have hval := tokensAsGatesNot_value_eq C init0 j
    change ((tokensNotEncoderBlock C.pred)^[0] (initNotTokens C init0) j) ⟨n, by omega⟩ =
      ((C.evalGate init0 j).toNat : ℝ) at hval
    rw [hval, C.evalGate_layer_zero init0 rfl]
    simp only [init0, id_eq, exists_eq, ↓reduceDIte, eval_nil]
    have hch : (Exists.choose (⟨j, rfl⟩ : ∃ i : Fin n, i = j)) = j :=
      Exists.choose_spec (⟨j, rfl⟩ : ∃ i : Fin n, i = j)
    rw [hch]
  | @cons n mid m L rest ih =>
    obtain ⟨T', C', inIdx', outIdx', hdepth', hinj', hlin', hsurj', hlout', heval'⟩ := ih hu.2
    let T := 3 * n + T'
    let mkIn : Fin n → Fin T := fun i ↦ ⟨i.val, by omega⟩
    let mkPos : Fin n → Fin T := fun i ↦ ⟨n + i.val, by omega⟩
    let mkNeg : Fin n → Fin T := fun i ↦ ⟨2 * n + i.val, by omega⟩
    let mkRest : Fin T' → Fin T := fun a ↦ ⟨3 * n + a.val, by omega⟩
    let layerFn : Fin T → ℕ := fun t ↦
      if h0 : t.val < n then 0
      else if h1 : t.val < 3 * n then 1
      else C'.layer ⟨t.val - 3 * n, by omega⟩ + 2
    let gatePred : Fin mid → Finset (Fin T) := fun a ↦
      (Finset.univ.filter fun i : Fin n ↦ (L.gates a).weights i = 1).image mkPos ∪
      (Finset.univ.filter fun i : Fin n ↦ (L.gates a).weights i = -1).image mkNeg
    let gateThresh : Fin mid → ℤ := fun a ↦
      (L.gates a).threshold +
        ((Finset.univ.filter fun i : Fin n ↦ (L.gates a).weights i = -1).card : ℤ)
    let predFn : Fin T → Finset (Fin T) := fun t ↦
      if h0 : t.val < n then ∅
      else if h1 : t.val < 2 * n then {mkIn ⟨t.val - n, by omega⟩}
      else if h2 : t.val < 3 * n then {mkIn ⟨t.val - 2 * n, by omega⟩}
      else if hIn : ∃ b : Fin mid, inIdx' b = ⟨t.val - 3 * n, by omega⟩ then gatePred hIn.choose
      else (C'.pred ⟨t.val - 3 * n, by omega⟩).image mkRest
    let threshFn : Fin T → ℤ := fun t ↦
      if h2 : t.val < 3 * n then 1
      else if hIn : ∃ b : Fin mid, inIdx' b = ⟨t.val - 3 * n, by omega⟩ then gateThresh hIn.choose
      else C'.thresh ⟨t.val - 3 * n, by omega⟩
    let isNotFn : Fin T → Bool := fun t ↦
      if t.val < 2 * n then false
      else if h2 : t.val < 3 * n then true
      else if ∃ b : Fin mid, inIdx' b = ⟨t.val - 3 * n, by omega⟩ then false
      else C'.isNot ⟨t.val - 3 * n, by omega⟩
    let C : CountNotLayeredCircuit T :=
      { depth := 2 * (1 + rest.depth)
        layer := layerFn
        layer_le_depth := by
          intro t
          unfold layerFn
          split_ifs with h0 h1
          · omega
          · omega
          · have hle := C'.layer_le_depth ⟨t.val - 3 * n, by omega⟩
            omega
        pred := predFn
        strictly_layered := by
          intro t u hu
          unfold predFn at hu
          split_ifs at hu with h0 h1 h2 hIn
          · simp at hu
          · simp only [Finset.mem_singleton] at hu
            subst hu
            unfold layerFn mkIn
            have hlt : t.val - n < n := by omega
            simp [h0, hlt, show t.val < 3 * n by omega]
          · simp only [Finset.mem_singleton] at hu
            subst hu
            unfold layerFn mkIn
            have hlt : t.val - 2 * n < n := by omega
            simp [h0, h2, hlt]
          · obtain ⟨b, hb⟩ := hIn
            have hlb : C'.layer ⟨t.val - 3 * n, by omega⟩ = 0 := by
              rw [← hb]; exact hlin' b
            have hu_layer : layerFn u = 1 := by
              unfold gatePred at hu
              rcases Finset.mem_union.1 hu with hp | hn
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
                unfold layerFn mkPos; simp [show ¬ n + i.val < n by omega,
                  show n + i.val < 3 * n by omega]
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hn
                unfold layerFn mkNeg; simp [show ¬ 2 * n + i.val < n by omega,
                  show 2 * n + i.val < 3 * n by omega]
            rw [hu_layer]
            unfold layerFn
            simp only [h0, h2, ↓reduceDIte, hlb]
          · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hu
            have hst := C'.strictly_layered ⟨t.val - 3 * n, by omega⟩ u' hu'
            unfold layerFn mkRest
            simp only [show ¬ 3 * n + u'.val < n by omega,
              show ¬ 3 * n + u'.val < 3 * n by omega, h0, h2, ↓reduceDIte]
            have hsub : (⟨3 * n + u'.val - 3 * n, by omega⟩ : Fin T') = u' :=
              Fin.ext (by dsimp; omega)
            rw [hsub]
            omega
        thresh := threshFn
        isNot := isNotFn }
    refine ⟨T, C, mkIn, fun j ↦ mkRest (outIdx' j), rfl,
      fun i₁ i₂ h ↦ Fin.ext (by simpa [mkIn] using congrArg Fin.val h),
      fun i ↦ by simp [C, layerFn, mkIn, i.isLt],
      fun t ht ↦ by
        simp only [C, layerFn] at ht
        split_ifs at ht with h0 h1
        exact ⟨⟨t.val, h0⟩, Fin.ext rfl⟩,
      fun j ↦ by
        simp only [C, layerFn, mkRest, depth_cons, show ¬ 3 * n + (outIdx' j).val < n by omega,
          show ¬ 3 * n + (outIdx' j).val < 3 * n by omega, ↓reduceDIte]
        have hsub : (⟨3 * n + (outIdx' j).val - 3 * n, by omega⟩ : Fin T') = outIdx' j :=
          Fin.ext (by dsimp; omega)
        rw [hsub, hlout' j]
        omega,
      ?_⟩
    intro x init0 j
    have hinit_in : ∀ i : Fin n, init0 (mkIn i) = x i := by
      intro i
      have hex : ∃ i' : Fin n, mkIn i' = mkIn i := ⟨i, rfl⟩
      simp only [init0, hex, ↓reduceDIte]
      have hch : hex.choose = i := Fin.ext (by simpa [mkIn] using congrArg Fin.val hex.choose_spec)
      rw [hch]
    have hev_in : ∀ i : Fin n, C.evalGate init0 (mkIn i) = x i := by
      intro i
      rw [C.evalGate_layer_zero init0 (by simp [C, layerFn, mkIn, i.isLt]), hinit_in i]
    have hev_pos : ∀ i : Fin n, C.evalGate init0 (mkPos i) = x i := by
      intro i
      rw [C.evalGate_layer_pos init0 (by
        simp [C, layerFn, mkPos, show ¬ n + i.val < n by omega,
          show n + i.val < 3 * n by omega])]
      have hpred : C.pred (mkPos i) = {mkIn i} := by
        simp only [C, predFn, mkPos, show ¬ n + i.val < n by omega,
          show n + i.val < 2 * n by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp [mkIn]; omega
      have hthr : C.thresh (mkPos i) = 1 := by
        simp [C, threshFn, mkPos, show n + i.val < 3 * n by omega]
      have hnot : C.isNot (mkPos i) = false := by
        simp [C, isNotFn, mkPos, show n + i.val < 2 * n by omega]
      rw [hpred, hthr, hnot, Finset.sum_singleton, hev_in i]
      cases x i <;> decide
    have hev_neg : ∀ i : Fin n, C.evalGate init0 (mkNeg i) = !x i := by
      intro i
      rw [C.evalGate_layer_pos init0 (by
        simp [C, layerFn, mkNeg, show ¬ 2 * n + i.val < n by omega,
          show 2 * n + i.val < 3 * n by omega])]
      have hpred : C.pred (mkNeg i) = {mkIn i} := by
        simp only [C, predFn, mkNeg, show ¬ 2 * n + i.val < n by omega,
          show ¬ 2 * n + i.val < 2 * n by omega, show 2 * n + i.val < 3 * n by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp [mkIn]; omega
      have hthr : C.thresh (mkNeg i) = 1 := by
        simp [C, threshFn, mkNeg, show 2 * n + i.val < 3 * n by omega]
      have hnot : C.isNot (mkNeg i) = true := by
        simp [C, isNotFn, mkNeg, show ¬ 2 * n + i.val < 2 * n by omega,
          show 2 * n + i.val < 3 * n by omega]
      rw [hpred, hthr, hnot, Finset.sum_singleton, hev_in i]
      cases x i <;> decide
    let init0' : Fin T' → Bool := fun a ↦
      if h : ∃ b : Fin mid, inIdx' b = a then L.eval x h.choose else false
    have hev_rest : ∀ (d : ℕ) (a : Fin T'), C'.layer a = d →
        C.evalGate init0 (mkRest a) = C'.evalGate init0' a := by
      intro d
      induction d with
      | zero =>
        intro a ha
        rw [C'.evalGate_layer_zero init0' ha]
        rw [C.evalGate_layer_pos init0 (by
          simp [C, layerFn, mkRest, show ¬ 3 * n + a.val < n by omega,
            show ¬ 3 * n + a.val < 3 * n by omega])]
        have hsub : (⟨3 * n + a.val - 3 * n, by omega⟩ : Fin T') = a :=
          Fin.ext (by dsimp; omega)
        by_cases hIn : ∃ b : Fin mid, inIdx' b = a
        · have hpred : C.pred (mkRest a) = gatePred hIn.choose := by
            simp only [C, predFn, mkRest, show ¬ 3 * n + a.val < n by omega,
              show ¬ 3 * n + a.val < 2 * n by omega, show ¬ 3 * n + a.val < 3 * n by omega,
              ↓reduceDIte, hsub, hIn]
          have hthr : C.thresh (mkRest a) = gateThresh hIn.choose := by
            simp only [C, threshFn, mkRest, show ¬ 3 * n + a.val < 3 * n by omega,
              hsub, hIn, ↓reduceDIte]
          have hnot : C.isNot (mkRest a) = false := by
            simp only [C, isNotFn, mkRest, show ¬ 3 * n + a.val < 2 * n by omega,
              show ¬ 3 * n + a.val < 3 * n by omega, ↓reduceIte, ↓reduceDIte, hsub, hIn]
          rw [hpred, hthr, hnot]
          simp only [Bool.false_eq_true, ↓reduceIte, init0', hIn, ↓reduceDIte]
          set b := hIn.choose
          have hdisj : Disjoint
              ((Finset.univ.filter fun i : Fin n ↦ (L.gates b).weights i = 1).image mkPos)
              ((Finset.univ.filter fun i : Fin n ↦ (L.gates b).weights i = -1).image mkNeg) := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.1 ht1
            obtain ⟨i₂, _, heq⟩ := Finset.mem_image.1 ht2
            have hv := congrArg Fin.val heq
            dsimp [mkPos, mkNeg] at hv
            omega
          have hsum_eq :
              ∑ t ∈ gatePred b, ((C.evalGate init0 t).toNat : ℤ) =
                (∑ i : Fin n, (L.gates b).weights i * ((x i).toNat : ℤ)) +
                  ((Finset.univ.filter fun i : Fin n ↦ (L.gates b).weights i = -1).card : ℤ) := by
            unfold gatePred
            rw [Finset.sum_union hdisj,
              Finset.sum_image (fun i₁ _ i₂ _ h ↦ Fin.ext (by
                have hv := congrArg Fin.val h; dsimp [mkPos] at hv; omega)),
              Finset.sum_image (fun i₁ _ i₂ _ h ↦ Fin.ext (by
                have hv := congrArg Fin.val h; dsimp [mkNeg] at hv; omega))]
            simp_rw [hev_pos, hev_neg]
            have hneg_card :
                ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (L.gates b).weights i = -1),
                    (((!x i).toNat : ℤ)) =
                  ((Finset.univ.filter fun i : Fin n ↦ (L.gates b).weights i = -1).card : ℤ) -
                    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (L.gates b).weights i = -1),
                      ((x i).toNat : ℤ) := by
              have hterm : ∀ i : Fin n, (((!x i).toNat : ℤ)) = 1 - ((x i).toNat : ℤ) := by
                intro i; cases x i <;> decide
              simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hneg_card]
            have hpart :
                ∑ i : Fin n, (L.gates b).weights i * ((x i).toNat : ℤ) =
                  (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (L.gates b).weights i = 1),
                      ((x i).toNat : ℤ)) -
                  (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (L.gates b).weights i = -1),
                      ((x i).toNat : ℤ)) := by
              rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rcases hu.1 b i with hm1 | h0 | hp1
              · simp [hm1]
              · simp [h0]
              · simp [hp1]
            rw [hpart]
            ring
          rw [hsum_eq, ThresholdLayer.eval_gate, IntThresholdGate.eval_eq_decide]
          unfold gateThresh
          rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
          omega
        · exact absurd (hsurj' a ha) hIn
      | succ d ihd =>
        intro a ha
        have hpos' : 0 < C'.layer a := by omega
        have hnotIn : ¬ ∃ b : Fin mid, inIdx' b = a := by
          rintro ⟨b, rfl⟩
          have := hlin' b
          omega
        have hsub : (⟨3 * n + a.val - 3 * n, by omega⟩ : Fin T') = a :=
          Fin.ext (by dsimp; omega)
        rw [C'.evalGate_layer_pos init0' hpos']
        rw [C.evalGate_layer_pos init0 (by
          simp [C, layerFn, mkRest, show ¬ 3 * n + a.val < n by omega,
            show ¬ 3 * n + a.val < 3 * n by omega])]
        have hpred : C.pred (mkRest a) = (C'.pred a).image mkRest := by
          simp only [C, predFn, mkRest, show ¬ 3 * n + a.val < n by omega,
            show ¬ 3 * n + a.val < 2 * n by omega, show ¬ 3 * n + a.val < 3 * n by omega,
            ↓reduceDIte, hsub, hnotIn]
        have hthr : C.thresh (mkRest a) = C'.thresh a := by
          simp only [C, threshFn, mkRest, show ¬ 3 * n + a.val < 3 * n by omega,
            ↓reduceDIte, hsub, hnotIn]
        have hnot : C.isNot (mkRest a) = C'.isNot a := by
          simp only [C, isNotFn, mkRest, show ¬ 3 * n + a.val < 2 * n by omega,
            show ¬ 3 * n + a.val < 3 * n by omega, ↓reduceIte, ↓reduceDIte, hsub, hnotIn]
        rw [hpred, hthr, hnot,
          Finset.sum_image (fun u₁ _ u₂ _ h ↦ Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [mkRest] at hv; omega))]
        have hsum_eq :
            ∑ u ∈ C'.pred a, ((C.evalGate init0 (mkRest u)).toNat : ℤ) =
              ∑ u ∈ C'.pred a, ((C'.evalGate init0' u).toNat : ℤ) := by
          refine Finset.sum_congr rfl fun u hu' ↦ ?_
          have hlu : C'.layer u = d := by
            have := C'.strictly_layered a u hu'
            omega
          rw [ihd u hlu]
        rw [hsum_eq]
    have hval := tokensAsGatesNot_value_eq C init0 (mkRest (outIdx' j))
    have hlayer_out : C.layer (mkRest (outIdx' j)) = 2 * (1 + rest.depth) := by
      simp only [C, layerFn, mkRest, show ¬ 3 * n + (outIdx' j).val < n by omega,
        show ¬ 3 * n + (outIdx' j).val < 3 * n by omega, ↓reduceDIte]
      have hsub : (⟨3 * n + (outIdx' j).val - 3 * n, by omega⟩ : Fin T') = outIdx' j :=
        Fin.ext (by dsimp; omega)
      rw [hsub, hlout' j]
      omega
    rw [hlayer_out] at hval
    simp only [depth_cons, eval_cons]
    rw [hval, hev_rest (2 * rest.depth) (outIdx' j) (hlout' j)]
    have hrest_val := heval' (L.eval x) j
    have hrest_eq := tokensAsGatesNot_value_eq C' init0' (outIdx' j)
    rw [hlout' j] at hrest_eq
    have hcast_eq : ((C'.evalGate init0' (outIdx' j)).toNat : ℝ) =
        ((rest.eval (L.eval x) j).toNat : ℝ) := by
      rw [← hrest_eq]
      exact hrest_val
    exact hcast_eq

end Papers.arxiv_2606_29389
