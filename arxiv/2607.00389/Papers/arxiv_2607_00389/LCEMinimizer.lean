module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiharu Minematsu, Shunsuke Inenaga,
   "Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees",
   arXiv:2607.00389, https://arxiv.org/abs/2607.00389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.Refinement
public import Papers.arxiv_2607_00389.Defs
public import Papers.arxiv_2607_00389.GenericDeque
public import Papers.arxiv_2607_00389.LCE

/-!
# Direct LCE-Based Lexicographic Minimizers

Formalization of Section 4.3 (`sec:lce-min`, Corollary 1 `cor:lce-min`) from Minematsu and
Inenaga, *Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees*
(`arXiv:2607.00389`).

Using the sliding-window LCE structure of Theorem 1 (`lceRefinement`) together with an `O(d)`
sliding-window character buffer (`windowBufSpec`) supplies the constant-time key comparison oracle
required by the generic monotone deque layer of Lemma 4 (`genericDequeRefinement`). Composing the
refinements directly via `Refinement.comp` and `Refinement.Amortized.comp` yields Corollary 1.

## Main definitions

* `WindowBufOp`, `windowBufSpec`: abstract specification of an `O(d)` circular sliding-window
  character buffer with stream length counter.
* `lceKeyedState`, `lceKeyOracleMethods`, `lceKeyOracleRefinement`: Section 4.3 key oracle
  comparing active `k`-mers via one LCE query and up to two lookups (`main.tex:373-376`).
* `lceMinimizerLower`, `lceMinimizerRefinement`: full composition of Theorem 1 (`lceRefinement`),
  the Section 4.3 key oracle (`lceKeyOracleRefinement`), and Lemma 4 (`genericDequeRefinement`).

## Main results

* `lceKeyOracleRefinement_amortized`: `O(1)` worst-case key comparison (`4 * cQuery + 3 * cBuf`)
  and `cShift + cBuf` shift cost over `slidingLCESpec` and `windowBufSpec`.
* `cor_lce_min_amortized`: Corollary 1 (`cor:lce-min`, `main.tex:381-384`), modular amortized cost
  refinement from `slidingMinimizerSpec` to `slidingSuffixTreeLCASpec × windowBufSpec × dequeSpec`.
* `cor_lce_min_realized`: Corollary 1 lifted to any native `StateTransitionImpl` realizing the
  underlying sliding suffix tree + dynamic LCA, window buffer, and deque.
-/

public section

namespace Papers.arxiv_2607_00389

open Cslib.DataStructure

universe v

/-! ## Sliding-window character buffer (`O(d)` space, `O(1)` shift and character access) -/

/-- Operations of an `O(d)` sliding-window circular character buffer with stream-length counter. -/
inductive WindowBufOp (α : Type) : Type where
  /-- Append character `c` to the stream (evicting the oldest character when length reaches `d`). -/
  | shift (c : α)
  /-- Query the total stream length `|T|` (yielding `winStart d T = |T| - d`). -/
  | streamLen
  /-- Query the `i`-th character of the current window `currentWindow d T`. -/
  | charAt (i : ℕ)
  deriving DecidableEq

/-- Result types of `WindowBufOp`. -/
abbrev WindowBufOp.Result {α : Type} : WindowBufOp α → Type
  | .shift _ => Unit
  | .streamLen => ℕ
  | .charAt _ => Option α

/-- Specification of an `O(d)` sliding-window character buffer. Although the mathematical state is
the full stream `T : List α`, every query depends only on `T.length` and `currentWindow d T`, so
concrete realizations require only `O(d)` storage. -/
abbrev windowBufSpec (α : Type) (d : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := List α) (Op := WindowBufOp α) (Result := WindowBufOp.Result)
    fun T o => match o with
      | .shift c => (T ++ [c], ())
      | .streamLen => (T, T.length)
      | .charAt i => (T, (currentWindow d T)[i]?)

/-- Uniform per-operation cost `cBuf` (`O(1)`) on `windowBufSpec`. -/
@[expose] def windowBufCharge {α : Type} (d cBuf : ℕ)
    (_ : (windowBufSpec α d).State) (_ : (windowBufSpec α d).Op) : ℕ :=
  cBuf

/-! ## Section 4.3 key oracle: exact `k`-mer comparison via LCE (`main.tex:373-379`) -/

/-- Lower interface for the LCE-based key oracle: `slidingLCESpec d` paired with
`windowBufSpec α d`. -/
abbrev lceKeyOracleLower (α : Type) [DecidableEq α] (d : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  product (slidingLCESpec (α := α) d) (windowBufSpec α d)

/-- Abstract `KeyedWindowState` backed by stream `T`, where each active `k`-mer is keyed by its
absolute starting position `p : ℕ` and compared via `kmer T k`. -/
@[expose] def lceKeyedState {α : Type} [LinearOrder α] (k : ℕ) (T : List α) :
    KeyedWindowState α ℕ where
  stream := T
  keyOf := id
  cmpKey p q := compareOfLessAndEq (kmer T k p) (kmer T k q)

/-- `lceKeyedState k T` is always valid for any `d, k`. -/
theorem lceKeyedState_valid {α : Type} [LinearOrder α] (d k : ℕ) (T : List α) :
    (lceKeyedState k T).Valid d k :=
  fun _ _ _ _ => rfl

/-- Methods implementing `keyedWindowSpec α ℕ d k` via Theorem 1's LCE structure and
`windowBufSpec` (`main.tex:373-379`). -/
def lceKeyOracleMethods {α : Type} [LinearOrder α] (d k : ℕ) :
    Methods (keyedWindowSpec α ℕ d k) (lceKeyOracleLower α d)
  | .shift c =>
    .liftBind (.inl (.shift c)) fun _ =>
    .liftBind (.inr (.shift c)) fun _ =>
    .pure ()
  | .windowStart =>
    .liftBind (.inr .streamLen) fun len =>
    let n : ℕ := len
    .pure (n - d)
  | .newestValidKey =>
    .liftBind (.inr .streamLen) fun len =>
    let n : ℕ := len
    if 0 < k ∧ n - d ≤ n - k ∧ (n - k) + k ≤ n then
      .pure (some (n - k, n - k))
    else
      .pure none
  | .cmpKeys p q =>
    .liftBind (.inr .streamLen) fun len =>
    let n : ℕ := len
    let w₀ : ℕ := n - d
    .liftBind (.inl (.lce (p - w₀) (q - w₀))) fun δ =>
    let m : ℕ := δ
    if k ≤ m then
      .pure .eq
    else
      .liftBind (.inr (.charAt (p - w₀ + m))) fun ca =>
      let ca' : Option α := ca
      .liftBind (.inr (.charAt (q - w₀ + m))) fun cb =>
      let cb' : Option α := cb
      .pure (match ca', cb' with
        | some a, some b => compareOfLessAndEq a b
        | _, _ => .eq)

/-- Charge profile on `keyedWindowSpec α ℕ d k` achieved by the LCE key oracle. -/
@[expose] def lceKeyOracleUpperCharge {α : Type} [LinearOrder α]
    (d k cShift cQuery cBuf : ℕ)
    (_ : (keyedWindowSpec α ℕ d k).State) : (keyedWindowSpec α ℕ d k).Op → ℕ
  | .shift _ => cShift + cBuf
  | .windowStart => cBuf
  | .newestValidKey => cBuf
  | .cmpKeys _ _ => 4 * cQuery + 3 * cBuf

/-- **Refinement for Section 4.3 key oracle (`main.tex:373-379`)**: `slidingLCESpec d` paired with
`windowBufSpec α d` faithfully implements `keyedWindowSpec α ℕ d k` under invariant
`S = currentWindow d T`. -/
def lceKeyOracleRefinement {α : Type} [LinearOrder α] (d k : ℕ) :
    Refinement (keyedWindowSpec α ℕ d k) (lceKeyOracleLower α d) where
  methods := lceKeyOracleMethods d k
  inv e := e.1 = currentWindow d e.2
  abs e := lceKeyedState k e.2
  valid {e} o hinv hv := by
    rcases e with ⟨S, T⟩
    dsimp only at hinv hv
    cases o with
    | shift c =>
      simp only [lceKeyOracleMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      have hlen : S.length ≤ d := by
        rw [hinv, length_currentWindow]
        exact Nat.min_le_right _ _
      refine ⟨⟨hlen, trivial⟩, fun e₁ _ h1 => ?_⟩
      rcases e₁ with ⟨S₁, T₁⟩
      dsimp only at h1
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      exact ⟨trivial, fun _ _ _ => .pure _ _⟩
    | windowStart =>
      simp only [lceKeyOracleMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      exact ⟨trivial, fun _ _ _ => .pure _ _⟩
    | newestValidKey =>
      simp only [lceKeyOracleMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨trivial, fun e₁ len h1 => ?_⟩
      rcases e₁ with ⟨S₁, T₁⟩
      dsimp only [windowBufSpec, StateTransitionSpec.ofFn] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      split_ifs <;> exact .pure _ _
    | cmpKeys p q =>
      rcases hv with ⟨_, ⟨p', hp', hp_eq⟩, ⟨q', hq', hq_eq⟩⟩
      dsimp only [lceKeyedState, id] at hp_eq hq_eq
      subst hp_eq; subst hq_eq
      simp only [lceKeyOracleMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨trivial, fun e₁ len h1 => ?_⟩
      rcases e₁ with ⟨S₁, T₁⟩
      dsimp only [windowBufSpec, StateTransitionSpec.ofFn] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have hlen : S₁.length ≤ d := by
        rw [hinv, length_currentWindow]
        exact Nat.min_le_right _ _
      obtain ⟨_, hpv⟩ := (isActiveKmerPos_iff_valid d k T).mp hp'
      obtain ⟨_, hqv⟩ := (isActiveKmerPos_iff_valid d k T).mp hq'
      have hpi : p' - (T.length - d) < S₁.length := by
        rw [winStart_eq_sub] at hpv
        rw [hinv]; have := hpv.1; have := hpv.2; omega
      have hqi : q' - (T.length - d) < S₁.length := by
        rw [winStart_eq_sub] at hqv
        rw [hinv]; have := hqv.1; have := hqv.2; omega
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨⟨hlen, hpi, hqi⟩, fun e₂ δ h2 => ?_⟩
      rcases e₂ with ⟨S₂, T₂⟩
      dsimp only at h2
      rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      split_ifs
      · exact .pure _ _
      · rw [StateTransitionSpec.demonicValid_liftBind_iff]
        refine ⟨trivial, fun _ _ _ => ?_⟩
        rw [StateTransitionSpec.demonicValid_liftBind_iff]
        exact ⟨trivial, fun _ _ _ => .pure _ _⟩
  correct {e} o {ans e' tr} hinv hv hrun := by
    rcases e with ⟨S, T⟩
    dsimp only at hinv hv
    cases o with
    | shift c =>
      dsimp only [lceKeyOracleMethods] at hrun
      obtain ⟨_, _, e₁, tr₁, h1, hrun1, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      rcases e₁ with ⟨S₁, T₁⟩
      dsimp only at h1
      rcases h1 with ⟨⟨rfl, _⟩, rfl⟩
      obtain ⟨_, _, e₂, tr₂, h2, hrun2, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
      rcases e₂ with ⟨S₂, T₂⟩
      dsimp only [windowBufSpec, StateTransitionSpec.ofFn] at h2
      rcases h2 with ⟨rfl, rfl, _⟩
      obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
      refine ⟨⟨rfl, lceKeyedState_valid d k _, fun _ _ _ => rfl, rfl⟩, ?_⟩
      dsimp only
      rw [hinv, currentWindow_append_singleton]
    | windowStart =>
      dsimp only [lceKeyOracleMethods] at hrun
      obtain ⟨_, len, e₁, tr₁, h1, hrun1, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      rcases e₁ with ⟨S₁, T₁⟩
      dsimp only [windowBufSpec, StateTransitionSpec.ofFn] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
      exact ⟨⟨rfl, rfl⟩, hinv⟩
    | newestValidKey =>
      dsimp only [lceKeyOracleMethods] at hrun
      obtain ⟨_, len, e₁, tr₁, h1, hrun1, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      rcases e₁ with ⟨S₁, T₁⟩
      dsimp only [windowBufSpec, StateTransitionSpec.ofFn] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      dsimp only at hrun1
      split_ifs at hrun1 with hcond
      · obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
        refine ⟨⟨rfl, ?_⟩, hinv⟩
        have hact : IsActiveKmerPos d k T (T.length - k) := hcond
        simp only [lceKeyedState, id, hact, ↓reduceIte]
      · obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
        refine ⟨⟨rfl, ?_⟩, hinv⟩
        have hact : ¬ IsActiveKmerPos d k T (T.length - k) := hcond
        simp only [lceKeyedState, hact, ↓reduceIte]
    | cmpKeys p q =>
      rcases hv with ⟨_, ⟨p', hp', hp_eq⟩, ⟨q', hq', hq_eq⟩⟩
      dsimp only [lceKeyedState, id] at hp_eq hq_eq
      subst hp_eq; subst hq_eq
      dsimp only [lceKeyOracleMethods] at hrun
      obtain ⟨_, len, e₁, tr₁, h1, hrun1, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      rcases e₁ with ⟨S₁, T₁⟩
      dsimp only [windowBufSpec, StateTransitionSpec.ofFn] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      obtain ⟨_, δ, e₂, tr₂, h2, hrun2, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
      rcases e₂ with ⟨S₂, T₂⟩
      dsimp only at h2
      rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨hwp, hpv⟩ := (isActiveKmerPos_iff_valid d k T₂).mp hp'
      obtain ⟨hwq, hqv⟩ := (isActiveKmerPos_iff_valid d k T₂).mp hq'
      have hcmp := cmpKmerByLce_eq_compare (S := currentWindow d T₂) hpv hqv
      rw [kmer_currentWindow d k T₂ hwp, kmer_currentWindow d k T₂ hwq] at hcmp
      dsimp only at hrun2
      split_ifs at hrun2 with hge
      · obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
        refine ⟨⟨rfl, ?_⟩, hinv⟩
        dsimp only [lceKeyedState]
        rw [← hcmp, winStart_eq_sub]
        have hge' : k ≤ lce (currentWindow d T₂) (p' - (T₂.length - d)) (q' - (T₂.length - d)) := by
          rwa [← hinv]
        rw [cmpKmerByLce_of_le hge']
      · obtain ⟨_, ca, e₃, tr₃, h3, hrun3, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun2
        rcases e₃ with ⟨S₃, T₃⟩
        dsimp only [windowBufSpec, StateTransitionSpec.ofFn] at h3
        rcases h3 with ⟨rfl, rfl, rfl⟩
        obtain ⟨_, cb, e₄, tr₄, h4, hrun4, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun3
        rcases e₄ with ⟨S₄, T₄⟩
        dsimp only [windowBufSpec, StateTransitionSpec.ofFn] at h4
        rcases h4 with ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun4
        refine ⟨⟨rfl, ?_⟩, hinv⟩
        dsimp only [lceKeyedState]
        rw [← hcmp, winStart_eq_sub]
        have hlt' :
            ¬ k ≤ lce (currentWindow d T₂) (p' - (T₂.length - d)) (q' - (T₂.length - d)) := by
          rwa [← hinv]
        rw [cmpKmerByLce_of_not_le hlt', ← hinv]
        rfl

/-- Characterization of the invariant of `lceKeyOracleRefinement`. -/
theorem lceKeyOracleRefinement_inv {α : Type} [LinearOrder α] (d k : ℕ)
    (e : List α × List α) :
    (lceKeyOracleRefinement (α := α) d k).inv e ↔ e.1 = currentWindow d e.2 := by
  rfl

/-- Amortized cost refinement for the Section 4.3 key oracle: zero extra potential, `cShift + cBuf`
per shift, `cBuf` per metadata query, and `4 * cQuery + 3 * cBuf` worst-case per `k`-mer
comparison (`main.tex:373-379`). -/
theorem lceKeyOracleRefinement_amortized {α : Type} [LinearOrder α]
    (d k cShift cQuery cBuf : ℕ) :
    (lceKeyOracleRefinement (α := α) d k).Amortized
      (productCharge (slidingLCECharge d cShift cQuery) (windowBufCharge d cBuf))
      (lceKeyOracleUpperCharge d k cShift cQuery cBuf)
      (fun _ => 0) := by
  refine ⟨fun {e} o {ans e' tr} _ _ hrun => ?_⟩
  rcases e with ⟨S, T⟩
  cases o with
  | shift c =>
    dsimp only [lceKeyOracleRefinement, lceKeyOracleMethods] at hrun
    obtain ⟨_, _, e₁, tr₁, h1, hrun1, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    obtain ⟨_, _, e₂, tr₂, h2, hrun2, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
    obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
    simp only [StateTransitionSpec.totalCostTranscript_cons,
      StateTransitionSpec.totalCostTranscript_nil, productCharge, slidingLCECharge_shift,
      windowBufCharge, lceKeyOracleUpperCharge]
    omega
  | windowStart =>
    dsimp only [lceKeyOracleRefinement, lceKeyOracleMethods] at hrun
    obtain ⟨_, _, e₁, tr₁, h1, hrun1, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
    simp only [StateTransitionSpec.totalCostTranscript_cons,
      StateTransitionSpec.totalCostTranscript_nil, productCharge, windowBufCharge,
      lceKeyOracleUpperCharge]
    omega
  | newestValidKey =>
    dsimp only [lceKeyOracleRefinement, lceKeyOracleMethods] at hrun
    obtain ⟨_, len, e₁, tr₁, h1, hrun1, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    rcases e₁ with ⟨S₁, T₁⟩
    dsimp only [windowBufSpec, StateTransitionSpec.ofFn] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    dsimp only at hrun1
    split_ifs at hrun1
    · obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
      simp only [StateTransitionSpec.totalCostTranscript_cons,
        StateTransitionSpec.totalCostTranscript_nil, productCharge, windowBufCharge,
        lceKeyOracleUpperCharge]
      omega
    · obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
      simp only [StateTransitionSpec.totalCostTranscript_cons,
        StateTransitionSpec.totalCostTranscript_nil, productCharge, windowBufCharge,
        lceKeyOracleUpperCharge]
      omega
  | cmpKeys p q =>
    dsimp only [lceKeyOracleRefinement, lceKeyOracleMethods] at hrun
    obtain ⟨_, len, e₁, tr₁, h1, hrun1, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    rcases e₁ with ⟨S₁, T₁⟩
    dsimp only [windowBufSpec, StateTransitionSpec.ofFn] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    obtain ⟨_, δ, e₂, tr₂, h2, hrun2, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
    rcases e₂ with ⟨S₂, T₂⟩
    dsimp only at h2
    rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
    dsimp only at hrun2
    split_ifs at hrun2
    · obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
      simp only [StateTransitionSpec.totalCostTranscript_cons,
        StateTransitionSpec.totalCostTranscript_nil, productCharge, slidingLCECharge_lce,
        windowBufCharge, lceKeyOracleUpperCharge]
      omega
    · obtain ⟨_, _, e₃, tr₃, h3, hrun3, rfl⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun2
      obtain ⟨_, _, e₄, tr₄, h4, hrun4, rfl⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun3
      obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun4
      simp only [StateTransitionSpec.totalCostTranscript_cons,
        StateTransitionSpec.totalCostTranscript_nil, productCharge, slidingLCECharge_lce,
        windowBufCharge, lceKeyOracleUpperCharge]
      omega

/-! ## Corollary 1 (`cor:lce-min`): End-to-end LCE-based lexicographic minimizer -/

/-- Full lower specification for Corollary 1: Theorem 1's sliding suffix tree + dynamic LCA,
an `O(d)` sliding-window character buffer, and a doubly-ended queue. -/
abbrev lceMinimizerLower (α : Type) [DecidableEq α] (d : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  product (product (slidingSuffixTreeLCASpec (α := α) d) (windowBufSpec α d)) (dequeSpec (ℕ × ℕ))

/-- Lower charge profile for Corollary 1: `cShift` for suffix-tree shifts, `cQuery` for suffix-tree
and LCA queries, `cBuf` for circular-buffer ops, and `cDeq` for deque ops. -/
@[expose] def lceMinimizerLowerCharge {α : Type} [DecidableEq α]
    (d cShift cQuery cBuf cDeq : ℕ) :
    (lceMinimizerLower α d).State → (lceMinimizerLower α d).Op → ℕ :=
  productCharge
    (productCharge (sstLCACharge d cShift cQuery) (windowBufCharge d cBuf))
    (fun _ _ => cDeq)

/-- Upper amortized charge profile for Corollary 1 (`cor:lce-min`, `main.tex:381-384`):
`cShift + 8 * cQuery + 9 * cBuf + 7 * cDeq` per shift (amortized `O(1)` over constant alphabets,
or `O(log σ)` over general alphabets of size `σ`) and `cDeq` (`O(1)`) per `queryMin`. -/
@[expose] def lceMinimizerUpperCharge {α : Type} [LinearOrder α]
    (d k cShift cQuery cBuf cDeq : ℕ) :
    (slidingMinimizerSpec (α := α) d k).State → (slidingMinimizerSpec (α := α) d k).Op → ℕ :=
  genericDequeUpperCharge d k (cShift + cBuf) cBuf (4 * cQuery + 3 * cBuf) cDeq

/-- Potential function for Corollary 1: solely the generic deque potential
`(2 * cDeq + 4 * cQuery + 3 * cBuf) * D.length`. -/
@[expose] def lceMinimizerPotential {α : Type} (cQuery cBuf cDeq : ℕ)
    (e : (List α × List α) × List (ℕ × ℕ)) : ℕ :=
  (2 * cDeq + (4 * cQuery + 3 * cBuf)) * e.2.length

/-- **Corollary 1 — Full refinement (`cor:lce-min`, `main.tex:381-384`)**:
direct composition of Lemma 4 (`genericDequeRefinement`), the Section 4.3 LCE key oracle
(`lceKeyOracleRefinement`), and Theorem 1 (`lceRefinement`). -/
def lceMinimizerRefinement {α : Type} [LinearOrder α] (d k : ℕ) :
    Refinement (slidingMinimizerSpec (α := α) d k) (lceMinimizerLower α d) :=
  (genericDequeRefinement (α := α) (Key := ℕ) d k).comp
    (refinementProdLeft
      ((lceKeyOracleRefinement (α := α) d k).comp
        (refinementProdLeft (lceRefinement (α := α) d))))

/-- **Corollary 1 — `O(d)` linear space bound (`cor:lce-min`, `main.tex:381-384`)**:
every invariant state of `lceMinimizerRefinement` satisfies `S.length ≤ d`,
`(currentWindow d T).length ≤ d`, and `D.length ≤ d`. -/
theorem cor_lce_min_space {α : Type} [LinearOrder α] {d k : ℕ}
    {e : (lceMinimizerLower α d).State}
    (hinv : (lceMinimizerRefinement (α := α) d k).inv e) :
    e.1.1.length ≤ d ∧ (currentWindow d e.1.2).length ≤ d ∧ e.2.length ≤ d := by
  rcases e with ⟨⟨S, T⟩, D⟩
  dsimp only [lceMinimizerRefinement, Refinement.comp] at hinv
  rw [refinementProdLeft_inv, refinementProdLeft_abs, genericDequeRefinement_inv] at hinv
  rcases hinv with ⟨⟨hS, _⟩, _, hD⟩
  rw [refinementProdLeft_inv, lceRefinement_inv] at hS
  exact ⟨hS, by rw [length_currentWindow]; exact Nat.min_le_right _ _, hD.length_le⟩

/-- The empty state `(([], []), [])` satisfies `(lceMinimizerRefinement d k).inv`. -/
theorem lceMinimizerRefinement_inv_init {α : Type} [LinearOrder α] (d k : ℕ) :
    (lceMinimizerRefinement (α := α) d k).inv (([], []), []) := by
  dsimp only [lceMinimizerRefinement, Refinement.comp]
  rw [refinementProdLeft_inv, refinementProdLeft_abs, genericDequeRefinement_inv]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [refinementProdLeft_inv, lceRefinement_inv]; exact Nat.zero_le d
  · rw [refinementProdLeft_abs, lceKeyOracleRefinement_inv]; simp [currentWindow_nil]
  · simp only [refinementProdLeft_abs, lceRefinement_abs, lceKeyOracleRefinement]
    exact lceKeyedState_valid d k ([] : List α)
  · simp only [refinementProdLeft_abs, lceRefinement_abs, lceKeyOracleRefinement]
    exact dequeInv_empty d k _

/-- **Corollary 1 — Amortized cost refinement (`cor:lce-min`, `main.tex:381-384`)**:
maintains lexicographic minimizers in linear space `O(d)` (`S.length ≤ d`, `D.length ≤ d`),
amortized `O(1)` time per shift (over constant-size alphabets, i.e., `cShift + O(1)`), and
worst-case `O(1)` query time (`cDeq`). -/
theorem cor_lce_min_amortized {α : Type} [LinearOrder α] (d k cShift cQuery cBuf cDeq : ℕ) :
    (lceMinimizerRefinement (α := α) d k).Amortized
      (lceMinimizerLowerCharge d cShift cQuery cBuf cDeq)
      (lceMinimizerUpperCharge d k cShift cQuery cBuf cDeq)
      (lceMinimizerPotential cQuery cBuf cDeq) := by
  have h1 := refinementProdLeft_amortized (F := windowBufSpec α d)
    (chargeF := windowBufCharge d cBuf) (lceRefinement_amortized (α := α) d cShift cQuery)
  have h2 := (lceKeyOracleRefinement_amortized (α := α) d k cShift cQuery cBuf).comp h1
  have h3 := refinementProdLeft_amortized (F := dequeSpec (ℕ × ℕ))
    (chargeF := fun _ _ => cDeq) h2
  have h4 := (genericDequeRefinement_amortized (α := α) (Key := ℕ)
    d k (cShift + cBuf) cBuf (4 * cQuery + 3 * cBuf) cDeq).mono
      (lower' := productCharge (lceKeyOracleUpperCharge d k cShift cQuery cBuf) (fun _ _ => cDeq))
      (fun _ o => by
        cases o with
        | inl o =>
          cases o with
          | shift _ =>
            rw [keyedDequeLowerCharge_inl_shift]; simp [productCharge, lceKeyOracleUpperCharge]
          | windowStart =>
            rw [keyedDequeLowerCharge_inl_windowStart]
            simp [productCharge, lceKeyOracleUpperCharge]
          | newestValidKey =>
            rw [keyedDequeLowerCharge_inl_newestValidKey]
            simp [productCharge, lceKeyOracleUpperCharge]
          | cmpKeys _ _ =>
            rw [keyedDequeLowerCharge_inl_cmpKeys]; simp [productCharge, lceKeyOracleUpperCharge]
        | inr o => rw [keyedDequeLowerCharge_inr]; simp [productCharge])
      (fun _ _ _ => le_rfl)
  have hcomp := h4.comp h3
  refine ⟨fun {e} o {ans e' tr} hinv hv hrun => ?_⟩
  have hstep := hcomp.step o hinv hv hrun
  simpa only [lceMinimizerRefinement, lceMinimizerLowerCharge, lceMinimizerUpperCharge,
    lceMinimizerPotential, genericDequePotential_eq, refinementProdLeft_abs, Refinement.comp,
    Nat.add_zero] using hstep

/-- **Corollary 1 — Realized client certificate (`cor:lce-min`, `main.tex:381-384`)**:
for any native realization `R` of `lceMinimizerLower α d` with amortized shift cost `cShift` and
constant query/buffer/deque costs, the realized LCE-based minimizer maintains the exact leftmost
lexicographic minimizer in amortized `cShift + O(1)` per shift and worst-case `O(1)` per query. -/
theorem cor_lce_min_realized {α : Type} [LinearOrder α]
    {d k cShift cQuery cBuf cDeq : ℕ}
    {C τ : Type v} {exec : Execution (lceMinimizerLower α d) C τ}
    (R : StateTransitionImpl (lceMinimizerLower α d) exec)
    {weight : τ → ℕ} {ψ : (lceMinimizerLower α d).State → C → ℕ}
    (hB : Amortized R weight ψ (lceMinimizerLowerCharge d cShift cQuery cBuf cDeq))
    (absR : C → (lceMinimizerLower α d).State) (hR : ∀ {e c}, R.rep e c → e = absR c) :
    Amortized ((lceMinimizerRefinement (α := α) d k).toModule.realize R)
      (total weight)
      (fun _ c => lceMinimizerPotential cQuery cBuf cDeq (absR c) + ψ (absR c) c)
      (lceMinimizerUpperCharge d k cShift cQuery cBuf cDeq) :=
  (cor_lce_min_amortized d k cShift cQuery cBuf cDeq).realize hB absR hR

end Papers.arxiv_2607_00389
