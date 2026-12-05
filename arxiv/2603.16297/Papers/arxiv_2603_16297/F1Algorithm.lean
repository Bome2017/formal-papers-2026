module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Md Rabiul Islam Khan, Veli
   Mäkinen, "Quantum Pattern Matching in Generalised Degenerate Strings", arXiv:2603.16297,
   https://arxiv.org/abs/2603.16297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16297.Defs
public import Papers.arxiv_2603_16297.Complexity
public import Papers.arxiv_2603_16297.ThreadInvariant
public import Papers.arxiv_2603_16297.QuantumSearch
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested Grover Subroutines `G₃`, `G₂`, and the `f₁` For-Loop (Lemma 2)

Constructs the Word-QRAM input encoding and the three inner levels of the nested Grover algorithm
of `arXiv:2603.16297` directly over `Cslib.Quantum.runValue Cslib.Quantum.addStep`:

* `G₃` (`stringEqProg`): exact-oracle amplified Grover string comparison.
* `G₂` (`segSearchProg`): segment search over `T[i]` instantiated for `extPred`, `smPred`, and
  `pmPred`.
* `f₁` for-loop (`f1LoopProg`): reversible thread-state scan across all `n` segments proving
  **Lemma 2**: `lemma_f1_computation_general` and
  `lemma_f1_computation`.

## Main definitions

* `InputAddr`, `CharVal`, `encodeChar`, `inputMem`: Word-QRAM encoding of `(P, T)`.
* `ampDepth`: amplification depth achieving `(3 / 4) ^ (2 ^ d) ≤ M⁻¹` with `2 ^ d = O(log M)`.
* `stringEqProg` (`G₃`), `segSearchProg` (`G₂`), `extProg`, `smProg`, `pmProg`.
* `StepAnc`, `Rest4`, `LoopWork`, `f1LoopPrefixProg`, `f1LoopProg`.

## Main results

* `stringEqProg_computesAmp`, `segSearchProg_computesAmp`, `extProg_computesAmp`,
  `smProg_computesAmp`, `pmProg_computesAmp`: amplitude-error guarantees for `G₃` and `G₂`.
* `f1LoopProg_computesAmp`, `queries_f1LoopProg_le`, `sum_segStepErr_le`: error and query bounds
  for the reversible `f₁` for-loop.
* `lemma_f1_computation_general`, `lemma_f1_computation`: Lemma 2.
-/

public section

namespace Papers.arxiv_2603_16297

open Finset Real Cslib.Quantum

/-! ### Word-QRAM Input Encoding and Amplification Depth Bounds -/

section InputEncoding

/-- Word-QRAM address space for a pattern of length `m` and a GD string of structural shape `sh`:
`pat r` addresses `P[r]`, and `seg i s c` addresses `T[i][s][c]`. -/
inductive InputAddr (sh : GDShape) (m : ℕ) : Type
  | pat (r : Fin m)
  | seg (i : Fin sh.numSegments) (s : Fin (sh.seg i).card) (c : Fin (sh.seg i).width)

/-- Equivalence between `InputAddr sh m` and its sum-of-sigma presentation. -/
@[expose] def InputAddr.equiv (sh : GDShape) (m : ℕ) :
    InputAddr sh m ≃
      Fin m ⊕ (Σ i : Fin sh.numSegments, Fin (sh.seg i).card × Fin (sh.seg i).width) where
  toFun
    | .pat r => Sum.inl r
    | .seg i s c => Sum.inr ⟨i, s, c⟩
  invFun
    | Sum.inl r => .pat r
    | Sum.inr ⟨i, s, c⟩ => .seg i s c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with r | ⟨i, s, c⟩ <;> rfl

instance instFintypeInputAddr (sh : GDShape) (m : ℕ) : Fintype (InputAddr sh m) :=
  Fintype.ofEquiv _ (InputAddr.equiv sh m).symm

instance instDecidableEqInputAddr (sh : GDShape) (m : ℕ) : DecidableEq (InputAddr sh m)
  | .pat r₁, .pat r₂ =>
      if h : r₁ = r₂ then isTrue (by rw [h]) else isFalse (by intro heq; cases heq; exact h rfl)
  | .pat _, .seg _ _ _ => isFalse (by intro heq; cases heq)
  | .seg _ _ _, .pat _ => isFalse (by intro heq; cases heq)
  | .seg i₁ s₁ c₁, .seg i₂ s₂ c₂ =>
      if hi : i₁ = i₂ then by
        subst hi
        exact if hs : s₁ = s₂ then
          if hc : c₁ = c₂ then isTrue (by subst hs hc; rfl)
          else isFalse (by intro heq; cases heq; exact hc rfl)
        else isFalse (by intro heq; cases heq; exact hs rfl)
      else isFalse (by intro heq; cases heq; exact hi rfl)

/-- Additive cyclic value group `ZMod (|α| + 1)` hosting alphabet characters for `addStep`. -/
abbrev CharVal (α : Type*) [Fintype α] : Type :=
  ZMod (Fintype.card α + 1)

/-- Injective encoding of any finite alphabet `α` into `CharVal α`. -/
noncomputable def encodeChar {α : Type*} [Fintype α] (a : α) : CharVal α :=
  ((Fintype.equivFin α a).val : ℕ)

theorem encodeChar_injective {α : Type*} [Fintype α] :
    Function.Injective (encodeChar (α := α)) := by
  intro a b hab
  have ha : (Fintype.equivFin α a).val < Fintype.card α + 1 :=
    Nat.lt_succ_of_lt (Fintype.equivFin α a).isLt
  have hb : (Fintype.equivFin α b).val < Fintype.card α + 1 :=
    Nat.lt_succ_of_lt (Fintype.equivFin α b).isLt
  have hval : (encodeChar a).val = (encodeChar b).val := congrArg ZMod.val hab
  unfold encodeChar at hval
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact (Fintype.equivFin α).injective (Fin.ext hval)

/-- Word-QRAM memory array storing pattern `P : Fin m → α` and GD string instance `inst` of shape
`sh`. -/
noncomputable def inputMem (sh : GDShape) {m : ℕ} {α : Type*} [Fintype α]
    (P : Fin m → α) (inst : GDInstance sh α) : InputAddr sh m → CharVal α
  | .pat r => encodeChar (P r)
  | .seg i s c => encodeChar (inst i s c)

theorem inputMem_pat (sh : GDShape) {m : ℕ} {α : Type*} [Fintype α]
    (P : Fin m → α) (inst : GDInstance sh α) (r : Fin m) :
    inputMem sh P inst (InputAddr.pat r) = encodeChar (P r) := by rfl

theorem inputMem_seg (sh : GDShape) {m : ℕ} {α : Type*} [Fintype α]
    (P : Fin m → α) (inst : GDInstance sh α)
    (i : Fin sh.numSegments) (s : Fin (sh.seg i).card) (c : Fin (sh.seg i).width) :
    inputMem sh P inst (InputAddr.seg i s c) = encodeChar (inst i s c) := by rfl

/-- Amplification doubling depth `d` ensuring `(3 / 4) ^ (2 ^ d) ≤ M⁻¹` while `2 ^ d = O(log M)`. -/
def ampDepth (M : ℕ) : ℕ :=
  Nat.log 2 (3 * (Nat.log 2 M + 1)) + 1

theorem three_fourths_pow_two_pow_ampDepth_le {M : ℕ} (hM : 0 < M) :
    ((3 : ℝ) / 4) ^ (2 ^ ampDepth M) ≤ (M : ℝ)⁻¹ := by
  have hle : 3 * (Nat.log 2 M + 1) ≤ 2 ^ ampDepth M :=
    (Nat.lt_pow_succ_log_self (by norm_num) (3 * (Nat.log 2 M + 1))).le
  exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hle).trans
    (three_fourths_pow_log_le hM)

theorem two_pow_ampDepth_le (M : ℕ) : 2 ^ ampDepth M ≤ 6 * (Nat.log 2 M + 1) := by
  have hpos : 3 * (Nat.log 2 M + 1) ≠ 0 := by omega
  have h1 : 2 ^ Nat.log 2 (3 * (Nat.log 2 M + 1)) ≤ 3 * (Nat.log 2 M + 1) :=
    Nat.pow_log_le_self 2 hpos
  unfold ampDepth
  rw [pow_succ]
  omega

theorem orRange_le_eight_sqrt {K : ℕ} (hK : 0 < K) : (orRange K : ℝ) ≤ 8 * Real.sqrt K := by
  have h := nat_sqrt_add_one_le_two_sqrt hK
  unfold orRange
  push_cast at h ⊢
  linarith

theorem orRange_le_eight_mul {K : ℕ} (hK : 0 < K) : orRange K ≤ 8 * K := by
  have h1 : Nat.sqrt K ≤ K := Nat.sqrt_le_self K
  unfold orRange
  omega

theorem seg_card_le_size (sh : GDShape) (i : Fin sh.numSegments) : (sh.seg i).card ≤ sh.size := by
  have hterm : (sh.seg i).card ≤ (sh.seg i).card * (sh.seg i).width :=
    Nat.le_mul_of_pos_right _ (sh.seg i).width_pos
  exact hterm.trans (Finset.single_le_sum (f := fun j => (sh.seg j).card * (sh.seg j).width)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem nat_log_le_mul_of_le_pow {M B k : ℕ} (hMB : M ≤ 2 ^ k * B) :
    Nat.log 2 M + 1 ≤ (k + 2) * (Nat.log 2 B + 1) := by
  have h1 : Nat.log 2 M ≤ Nat.log 2 (2 ^ k * B) := Nat.log_mono_right hMB
  have h2 : Nat.log 2 (2 ^ k * B) ≤ Nat.log 2 (2 ^ k) + Nat.log 2 B + 1 := nat_log_mul_le _ _
  have h3 : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
  have h4 : k + Nat.log 2 B + 2 ≤ (k + 2) * (Nat.log 2 B + 1) := by nlinarith
  omega

theorem nat_log_le_mul_of_le_pow_mul {M B L k : ℕ} (hL : Nat.log 2 B + 1 ≤ L)
    (hMB : M ≤ 2 ^ k * B * L) :
    Nat.log 2 M + 1 ≤ (k + 4) * L := by
  have hLpos : 1 ≤ L := by omega
  have h1 : Nat.log 2 M ≤ Nat.log 2 (2 ^ k * B * L) := Nat.log_mono_right hMB
  have h2 : Nat.log 2 (2 ^ k * B * L) ≤ Nat.log 2 (2 ^ k * B) + Nat.log 2 L + 1 :=
    nat_log_mul_le _ _
  have h3 : Nat.log 2 (2 ^ k * B) ≤ Nat.log 2 (2 ^ k) + Nat.log 2 B + 1 := nat_log_mul_le _ _
  have h4 : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
  have h5 : Nat.log 2 L ≤ L := nat_log_le_self L
  have h6 : k + Nat.log 2 B + L + 3 ≤ (k + 4) * L := by nlinarith
  omega

end InputEncoding

/-! ### Level `G₃`: Quantum String-Equality Subroutine (`stringEqProg`) -/

section StringEquality

/-- Workspace of `G₃` (`stringEqProg`) comparing `k` character pairs with amplification `d₃`. -/
abbrev StrEqWork (V : Type*) (d₃ k : ℕ) : Type _ :=
  SearchWork (V × V) k (IterTwiceWork d₃ k)

/-- Initial clean workspace state for `stringEqProg`. -/
@[expose] def strEqInit {V : Type*} [Zero V] {k : ℕ} (hk : 0 < k) (d₃ : ℕ) :
    StrEqWork V d₃ k :=
  groverOrInit hk d₃ (0, 0)

/-- Acceptance predicate for `stringEqProg`: true iff NO character mismatch (or forced mismatch)
was detected by `G₃`. -/
def strEqAcc {V : Type*} (d₃ k : ℕ) : StrEqWork V d₃ k → Bool :=
  fun w => !groverOrAcc d₃ k w

/-- **`G₃` Quantum String-Equality Program**: runs `2 ^ d₃` stages of Grover mismatch search over
`Fin k` (`0 < k`) using exact 4-query `charMismatchOracle`, negating the output bit. -/
noncomputable def stringEqProg {ι V : Type*} {k : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    (d₃ : ℕ) (hk : 0 < k) (a₁ a₂ : Fin k → ι) (inBounds forceBad : Fin k → Bool) :
    QueryProg ι V (StrEqWork V d₃ k) :=
  groverOrProg d₃ hk (charMismatchOracle a₁ a₂ inBounds forceBad)

@[simp]
theorem queries_stringEqProg {ι V : Type*} {k : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    (d₃ : ℕ) (hk : 0 < k) (a₁ a₂ : Fin k → ι) (inBounds forceBad : Fin k → Bool) :
    (stringEqProg (V := V) d₃ hk a₁ a₂ inBounds forceBad).queries = 2 ^ d₃ * orRange k * 4 := by
  simp [stringEqProg]

/-- **`G₃` Amplitude-Error Guarantee**: `stringEqProg` computes
`!(∃ r, forceBad r ∨ (inBounds r ∧ x (a₁ r) ≠ x (a₂ r)))` with wrong-output amplitude norm at most
`(3 / 4) ^ (2 ^ d₃)`. -/
theorem stringEqProg_computesAmp {ι V : Type*} {k : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    (d₃ : ℕ) (hk : 0 < k) (a₁ a₂ : Fin k → ι) (inBounds forceBad : Fin k → Bool) (x : ι → V) :
    ComputesAmp (stringEqProg d₃ hk a₁ a₂ inBounds forceBad) x (strEqInit hk d₃) (strEqAcc d₃ k)
      (!decide (∃ r : Fin k,
        (forceBad r || (inBounds r && decide (x (a₁ r) ≠ x (a₂ r)))) = true))
      (((3 : ℝ) / 4) ^ (2 ^ d₃)) := by
  let f : Fin k → Bool := fun r => forceBad r || (inBounds r && decide (x (a₁ r) ≠ x (a₂ r)))
  have hO : ∀ (r : Fin k) (b : Bool),
      ‖(charMismatchOracle a₁ a₂ inBounds forceBad).eval x (ket (none, 0, ((0, 0), (r, b)))) -
          (if b && f r then (-1 : ℂ) else 1) • ket (none, 0, ((0, 0), (r, b)))‖ ≤ (0 : ℝ) := by
    intro r b
    rw [charMismatchOracle_ket]
    simp [f]
  have hbase := groverOrProg_computesAmp d₃ hk (charMismatchOracle a₁ a₂ inBounds forceBad)
    x (0, 0) f le_rfl hO (charMismatchOracle_diag a₁ a₂ inBounds forceBad x)
  rw [mul_zero, add_zero] at hbase
  exact hbase.not

end StringEquality

/-! ### Level `G₂`: Segment Search Subroutine (`segSearchProg`) -/

section SegmentSearch

/-- Workspace of `G₂` (`segSearchProg`) searching a segment of cardinality `c` and width `k`. -/
abbrev SegSearchWork (V : Type*) (d₂ d₃ c k : ℕ) : Type _ :=
  SearchWork (StrEqWork V d₃ k) c (IterTwiceWork d₂ c)

/-- Initial clean workspace state for `segSearchProg`. -/
@[expose] def segSearchInit {V : Type*} [Zero V] {c k : ℕ} (hc : 0 < c) (hk : 0 < k)
    (d₂ d₃ : ℕ) : SegSearchWork V d₂ d₃ c k :=
  groverOrInit hc d₂ (strEqInit hk d₃)

/-- **`G₂` Segment Search Program**: searches over `s : Fin c` (`0 < c`) using `G₃`
(`stringEqProg`) as its inner oracle, making `8 * 2 ^ d₂ * 2 ^ d₃ * orRange c * orRange k`
QRAM queries. -/
noncomputable def segSearchProg {ι V : Type*} {c k : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    (d₂ d₃ : ℕ) (hc : 0 < c) (hk : 0 < k)
    (a₁ a₂ : Fin c → Fin k → ι) (inBounds forceBad : Fin c → Fin k → Bool) :
    QueryProg ι V (SegSearchWork V d₂ d₃ c k) :=
  groverOrProg d₂ hc
    (muxCtrlPhaseProg (2 ^ d₃ * orRange k * 4)
      (fun s => stringEqProg d₃ hk (a₁ s) (a₂ s) (inBounds s) (forceBad s))
      (fun _ => queries_stringEqProg _ _ _ _ _ _) (strEqAcc d₃ k))

@[simp]
theorem queries_segSearchProg {ι V : Type*} {c k : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    (d₂ d₃ : ℕ) (hc : 0 < c) (hk : 0 < k)
    (a₁ a₂ : Fin c → Fin k → ι) (inBounds forceBad : Fin c → Fin k → Bool) :
    (segSearchProg (V := V) d₂ d₃ hc hk a₁ a₂ inBounds forceBad).queries =
      8 * 2 ^ d₂ * 2 ^ d₃ * orRange c * orRange k := by
  rw [segSearchProg, queries_groverOrProg, queries_muxCtrlPhaseProg]
  ring

/-- **`G₂` Amplitude-Error Guarantee** for searching a family of `c` string comparisons of width
`k`. -/
theorem segSearchProg_computesAmp {ι V : Type*} {c k : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    (d₂ d₃ : ℕ) (hc : 0 < c) (hk : 0 < k)
    (a₁ a₂ : Fin c → Fin k → ι) (inBounds forceBad : Fin c → Fin k → Bool) (x : ι → V) :
    ComputesAmp (segSearchProg d₂ d₃ hc hk a₁ a₂ inBounds forceBad) x
      (segSearchInit hc hk d₂ d₃) (groverOrAcc d₂ c)
      (decide (∃ s : Fin c,
        (!decide (∃ r : Fin k,
          (forceBad s r || (inBounds s r && decide (x (a₁ s r) ≠ x (a₂ s r)))) = true)) = true))
      (((3 : ℝ) / 4) ^ (2 ^ d₂) +
        ((2 ^ d₂ * orRange c : ℕ) : ℝ) * (2 * ((3 : ℝ) / 4) ^ (2 ^ d₃))) :=
  groverOrProg_muxCtrlPhase_computesAmp d₂ hc (2 ^ d₃ * orRange k * 4)
    (fun s => stringEqProg d₃ hk (a₁ s) (a₂ s) (inBounds s) (forceBad s))
    (fun _ => queries_stringEqProg _ _ _ _ _ _) (strEqAcc d₃ k) x (strEqInit hk d₃)
    (fun s => !decide (∃ r : Fin k,
      (forceBad s r || (inBounds s r && decide (x (a₁ s r) ≠ x (a₂ s r)))) = true))
    (by positivity)
    (fun s => stringEqProg_computesAmp d₃ hk (a₁ s) (a₂ s) (inBounds s) (forceBad s) x)

/-! #### Instantiating `G₂` for `extPred`, `smPred`, and `pmPred` -/

/-- `G₂` program deciding `extPred (ofInstance sh inst) P i j`. -/
noncomputable def extProg (sh : GDShape) {m : ℕ} (α : Type*) [Fintype α]
    (d₂ d₃ : ℕ) (i : Fin sh.numSegments) (j : ℕ) :
    QueryProg (InputAddr sh m) (CharVal α)
      (SegSearchWork (CharVal α) d₂ d₃ (sh.seg i).card (sh.seg i).width) :=
  let ki := (sh.seg i).width
  segSearchProg d₂ d₃ (sh.seg i).card_pos (sh.seg i).width_pos
    (fun s r => InputAddr.seg i s r)
    (fun s r => if h : j + r.val < m then InputAddr.pat ⟨j + r.val, h⟩ else InputAddr.seg i s r)
    (fun _ _ => decide (j + ki ≤ m))
    (fun _ _ => !decide (j + ki ≤ m))

/-- `G₂` program deciding `smPred (ofInstance sh inst) P i j`. -/
noncomputable def smProg (sh : GDShape) {m : ℕ} (α : Type*) [Fintype α]
    (d₂ d₃ : ℕ) (i : Fin sh.numSegments) (j : ℕ) :
    QueryProg (InputAddr sh m) (CharVal α)
      (SegSearchWork (CharVal α) d₂ d₃ (sh.seg i).card (sh.seg i).width) :=
  let ki := (sh.seg i).width
  segSearchProg d₂ d₃ (sh.seg i).card_pos (sh.seg i).width_pos
    (fun s r => InputAddr.seg i s r)
    (fun s r => if h : j + r.val < m then InputAddr.pat ⟨j + r.val, h⟩ else InputAddr.seg i s r)
    (fun _ r => decide (j + r.val < m))
    (fun _ _ => !decide (j ≤ m ∧ m - j ≤ ki))

/-- `G₂` program deciding `pmPred (ofInstance sh inst) P i j'`. -/
noncomputable def pmProg (sh : GDShape) {m : ℕ} (α : Type*) [Fintype α]
    (d₂ d₃ : ℕ) (i : Fin sh.numSegments) (j' : ℕ) :
    QueryProg (InputAddr sh m) (CharVal α)
      (SegSearchWork (CharVal α) d₂ d₃ (sh.seg i).card (sh.seg i).width) :=
  let ki := (sh.seg i).width
  segSearchProg d₂ d₃ (sh.seg i).card_pos (sh.seg i).width_pos
    (fun s r => if h : ki - j' + r.val < ki then InputAddr.seg i s ⟨ki - j' + r.val, h⟩
      else InputAddr.seg i s r)
    (fun s r => if h : r.val < m then InputAddr.pat ⟨r.val, h⟩ else InputAddr.seg i s r)
    (fun _ r => decide (r.val < j'))
    (fun _ _ => !decide (j' ≤ m ∧ j' ≤ ki))

theorem extProg_computesAmp (sh : GDShape) {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (d₂ d₃ : ℕ) (i : Fin sh.numSegments) (j : ℕ) (P : Fin m → α) (inst : GDInstance sh α) :
    ComputesAmp (extProg sh α d₂ d₃ i j) (inputMem sh P inst)
      (segSearchInit (sh.seg i).card_pos (sh.seg i).width_pos d₂ d₃)
      (groverOrAcc d₂ (sh.seg i).card)
      (extPred (GDString.ofInstance sh inst) P i j)
      (((3 : ℝ) / 4) ^ (2 ^ d₂) +
        ((2 ^ d₂ * orRange (sh.seg i).card : ℕ) : ℝ) * (2 * ((3 : ℝ) / 4) ^ (2 ^ d₃))) := by
  have hbase := segSearchProg_computesAmp d₂ d₃ (sh.seg i).card_pos (sh.seg i).width_pos
    (fun s r => (InputAddr.seg i s r : InputAddr sh m))
    (fun s r => if h : j + r.val < m then InputAddr.pat ⟨j + r.val, h⟩ else InputAddr.seg i s r)
    (fun _ _ => decide (j + (sh.seg i).width ≤ m))
    (fun _ _ => !decide (j + (sh.seg i).width ≤ m))
    (inputMem sh P inst)
  have hpred :
      decide (∃ s : Fin (sh.seg i).card,
        (!decide (∃ r : Fin (sh.seg i).width,
          ((!decide (j + (sh.seg i).width ≤ m)) ||
            (decide (j + (sh.seg i).width ≤ m) &&
              decide (inputMem sh P inst (InputAddr.seg i s r) ≠
                inputMem sh P inst (if h : j + r.val < m then InputAddr.pat ⟨j + r.val, h⟩
                  else InputAddr.seg i s r)))) = true)) = true) =
        extPred (GDString.ofInstance sh inst) P i j := by
    apply Bool.eq_iff_iff.mpr
    have he := extPred_eq_true (GDString.ofInstance sh inst) P i j
    rw [he]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
      Bool.or_eq_true, Bool.and_eq_true, not_or, not_and, not_not]
    constructor
    · rintro ⟨s, hs⟩
      have h0 := hs ⟨0, (sh.seg i).width_pos⟩
      have hj : j + (sh.seg i).width ≤ m := h0.1
      refine ⟨hj, s, fun r => ?_⟩
      have hr := (hs r).2 hj
      have hr_lt : r.val < (sh.seg i).width := r.isLt
      have hlt : j + r.val < m := by omega
      simp only [hlt, ↓reduceDIte, inputMem] at hr
      exact encodeChar_injective hr
    · rintro ⟨hj, s, hs⟩
      refine ⟨s, fun r => ⟨hj, fun _ => ?_⟩⟩
      have hr_lt : r.val < (sh.seg i).width := r.isLt
      have hlt : j + r.val < m := by omega
      simp only [hlt, ↓reduceDIte, inputMem]
      exact congrArg encodeChar (hs r)
  simpa only [extProg, hpred] using hbase

theorem smProg_computesAmp (sh : GDShape) {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (d₂ d₃ : ℕ) (i : Fin sh.numSegments) (j : ℕ) (P : Fin m → α) (inst : GDInstance sh α) :
    ComputesAmp (smProg sh α d₂ d₃ i j) (inputMem sh P inst)
      (segSearchInit (sh.seg i).card_pos (sh.seg i).width_pos d₂ d₃)
      (groverOrAcc d₂ (sh.seg i).card)
      (smPred (GDString.ofInstance sh inst) P i j)
      (((3 : ℝ) / 4) ^ (2 ^ d₂) +
        ((2 ^ d₂ * orRange (sh.seg i).card : ℕ) : ℝ) * (2 * ((3 : ℝ) / 4) ^ (2 ^ d₃))) := by
  have hbase := segSearchProg_computesAmp d₂ d₃ (sh.seg i).card_pos (sh.seg i).width_pos
    (fun s r => (InputAddr.seg i s r : InputAddr sh m))
    (fun s r => if h : j + r.val < m then InputAddr.pat ⟨j + r.val, h⟩ else InputAddr.seg i s r)
    (fun _ r => decide (j + r.val < m))
    (fun _ _ => !decide (j ≤ m ∧ m - j ≤ (sh.seg i).width))
    (inputMem sh P inst)
  have hpred :
      decide (∃ s : Fin (sh.seg i).card,
        (!decide (∃ r : Fin (sh.seg i).width,
          ((!decide (j ≤ m ∧ m - j ≤ (sh.seg i).width)) ||
            (decide (j + r.val < m) &&
              decide (inputMem sh P inst (InputAddr.seg i s r) ≠
                inputMem sh P inst (if h : j + r.val < m then InputAddr.pat ⟨j + r.val, h⟩
                  else InputAddr.seg i s r)))) = true)) = true) =
        smPred (GDString.ofInstance sh inst) P i j := by
    apply Bool.eq_iff_iff.mpr
    have he := smPred_eq_true (GDString.ofInstance sh inst) P i j
    rw [he]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
      Bool.or_eq_true, Bool.and_eq_true, not_or, not_and, not_not]
    constructor
    · rintro ⟨s, hs⟩
      have h0 : j ≤ m ∧ m - j ≤ (sh.seg i).width := by
        have h := (hs ⟨0, (sh.seg i).width_pos⟩).1
        by_cases h1 : j ≤ m
        · by_cases h2 : m - j ≤ (sh.seg i).width
          · exact ⟨h1, h2⟩
          · exact absurd (fun _ => h2) h
        · exact absurd (fun h1' => absurd h1' h1) h
      refine ⟨h0, s, fun c => ?_⟩
      have hc_lt : c.val < (sh.seg i).width := by omega
      have hlt : j + c.val < m := by omega
      have hr := (hs ⟨c.val, hc_lt⟩).2 hlt
      simp only [hlt, ↓reduceDIte, inputMem] at hr
      exact encodeChar_injective hr
    · rintro ⟨hj, s, hs⟩
      refine ⟨s, fun r => ⟨fun h => h hj.1 hj.2, fun hlt => ?_⟩⟩
      simp only [hlt, ↓reduceDIte, inputMem]
      exact congrArg encodeChar (hs ⟨r.val, by omega⟩)
  simpa only [smProg, hpred] using hbase

theorem pmProg_computesAmp (sh : GDShape) {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (d₂ d₃ : ℕ) (i : Fin sh.numSegments) (j' : ℕ) (P : Fin m → α) (inst : GDInstance sh α) :
    ComputesAmp (pmProg sh α d₂ d₃ i j') (inputMem sh P inst)
      (segSearchInit (sh.seg i).card_pos (sh.seg i).width_pos d₂ d₃)
      (groverOrAcc d₂ (sh.seg i).card)
      (pmPred (GDString.ofInstance sh inst) P i j')
      (((3 : ℝ) / 4) ^ (2 ^ d₂) +
        ((2 ^ d₂ * orRange (sh.seg i).card : ℕ) : ℝ) * (2 * ((3 : ℝ) / 4) ^ (2 ^ d₃))) := by
  have hbase := segSearchProg_computesAmp d₂ d₃ (sh.seg i).card_pos (sh.seg i).width_pos
    (fun s r => if h : (sh.seg i).width - j' + r.val < (sh.seg i).width then
        (InputAddr.seg i s ⟨(sh.seg i).width - j' + r.val, h⟩ : InputAddr sh m)
      else InputAddr.seg i s r)
    (fun s r => if h : r.val < m then InputAddr.pat ⟨r.val, h⟩ else InputAddr.seg i s r)
    (fun _ r => decide (r.val < j'))
    (fun _ _ => !decide (j' ≤ m ∧ j' ≤ (sh.seg i).width))
    (inputMem sh P inst)
  have hpred :
      decide (∃ s : Fin (sh.seg i).card,
        (!decide (∃ r : Fin (sh.seg i).width,
          ((!decide (j' ≤ m ∧ j' ≤ (sh.seg i).width)) ||
            (decide (r.val < j') &&
              decide (inputMem sh P inst (if h : (sh.seg i).width - j' + r.val < (sh.seg i).width
                  then InputAddr.seg i s ⟨(sh.seg i).width - j' + r.val, h⟩
                  else InputAddr.seg i s r) ≠
                inputMem sh P inst (if h : r.val < m then InputAddr.pat ⟨r.val, h⟩
                  else InputAddr.seg i s r)))) = true)) = true) =
        pmPred (GDString.ofInstance sh inst) P i j' := by
    apply Bool.eq_iff_iff.mpr
    have he := pmPred_eq_true (GDString.ofInstance sh inst) P i j'
    rw [he]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
      Bool.or_eq_true, Bool.and_eq_true, not_or, not_and, not_not]
    constructor
    · rintro ⟨s, hs⟩
      have h0 : j' ≤ m ∧ j' ≤ (sh.seg i).width := by
        have h := (hs ⟨0, (sh.seg i).width_pos⟩).1
        by_cases h1 : j' ≤ m
        · by_cases h2 : j' ≤ (sh.seg i).width
          · exact ⟨h1, h2⟩
          · exact absurd (fun _ => h2) h
        · exact absurd (fun h1' => absurd h1' h1) h
      refine ⟨h0, s, fun c => ?_⟩
      have hc_lt : c.val < (sh.seg i).width := by omega
      have hr := (hs ⟨c.val, hc_lt⟩).2 c.isLt
      have h1 : (sh.seg i).width - j' + c.val < (sh.seg i).width := by omega
      have h2 : c.val < m := by omega
      simp only [h1, h2, ↓reduceDIte, inputMem] at hr
      exact encodeChar_injective hr
    · rintro ⟨hj, s, hs⟩
      refine ⟨s, fun r => ⟨fun h => h hj.1 hj.2, fun hlt => ?_⟩⟩
      have h1 : (sh.seg i).width - j' + r.val < (sh.seg i).width := by omega
      have h2 : r.val < m := by omega
      simp only [h1, h2, ↓reduceDIte, inputMem]
      exact congrArg encodeChar (hs ⟨r.val, hlt⟩)
  simpa only [pmProg, hpred] using hbase

end SegmentSearch

/-! ### Level `f₁`: Reversible Thread For-Loop (`f1LoopProg`) and Lemma 2 -/

section F1Loop

/-- Per-iteration ancilla register storing the reusable `G₂` workspace `segW`, the three oracle
results `(bExt, bSm, bPm)`, and the updated thread flags `(nextAct, nextMat)`. -/
@[ext]
structure StepAnc (W : Type*) where
  /-- Reusable `G₂` workspace returned cleanly to its initial state after each oracle call. -/
  segW : W
  /-- Output qubit of `extPred`. -/
  bExt : Bool
  /-- Output qubit of `smPred`. -/
  bSm : Bool
  /-- Output qubit of `pmPred`. -/
  bPm : Bool
  /-- Updated thread `active` flag after this segment. -/
  nextAct : Bool
  /-- Updated thread `matched` flag after this segment. -/
  nextMat : Bool

/-- Equivalence between `StepAnc W` and its nested product representation. -/
@[expose] def StepAnc.equiv {W : Type*} :
    StepAnc W ≃ W × (Bool × Bool × Bool) × (Bool × Bool) where
  toFun s := (s.segW, (s.bExt, s.bSm, s.bPm), (s.nextAct, s.nextMat))
  invFun p := ⟨p.1, p.2.1.1, p.2.1.2.1, p.2.1.2.2, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeStepAnc {W : Type*} [Fintype W] : Fintype (StepAnc W) :=
  Fintype.ofEquiv _ StepAnc.equiv.symm

instance instDecidableEqStepAnc {W : Type*} [DecidableEq W] : DecidableEq (StepAnc W) :=
  Equiv.decidableEq StepAnc.equiv

/-- Compact helper structure bundling the untouched registers during a single `cleanBitProg` call
inside `StepAnc`. -/
@[ext]
structure Rest4 (L : Type*) where
  /-- Previous loop prefix state. -/
  prev : L
  /-- First untouched ancilla bit. -/
  b1 : Bool
  /-- Second untouched ancilla bit. -/
  b2 : Bool
  /-- Third untouched ancilla bit. -/
  b3 : Bool
  /-- Fourth untouched ancilla bit. -/
  b4 : Bool

/-- Equivalence between `Rest4 L` and its nested product representation. -/
@[expose] def Rest4.equiv {L : Type*} : Rest4 L ≃ L × (Bool × Bool) × (Bool × Bool) where
  toFun r := (r.prev, (r.b1, r.b2), (r.b3, r.b4))
  invFun p := ⟨p.1, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeRest4 {L : Type*} [Fintype L] : Fintype (Rest4 L) :=
  Fintype.ofEquiv _ Rest4.equiv.symm

instance instDecidableEqRest4 {L : Type*} [DecidableEq L] : DecidableEq (Rest4 L) :=
  Equiv.decidableEq Rest4.equiv

private def focusExtEquiv {L W : Type*} : (W × Bool) × Rest4 L ≃ L × StepAnc W where
  toFun := fun ((w, bE), r) => (r.prev, ⟨w, bE, r.b1, r.b2, r.b3, r.b4⟩)
  invFun := fun (l, s) => ((s.segW, s.bExt), ⟨l, s.bSm, s.bPm, s.nextAct, s.nextMat⟩)
  left_inv := fun ((_, _), ⟨_, _, _, _, _⟩) => rfl
  right_inv := fun (_, ⟨_, _, _, _, _, _⟩) => rfl

private def focusSmEquiv {L W : Type*} : (W × Bool) × Rest4 L ≃ L × StepAnc W where
  toFun := fun ((w, bS), r) => (r.prev, ⟨w, r.b1, bS, r.b2, r.b3, r.b4⟩)
  invFun := fun (l, s) => ((s.segW, s.bSm), ⟨l, s.bExt, s.bPm, s.nextAct, s.nextMat⟩)
  left_inv := fun ((_, _), ⟨_, _, _, _, _⟩) => rfl
  right_inv := fun (_, ⟨_, _, _, _, _, _⟩) => rfl

private def focusPmEquiv {L W : Type*} : (W × Bool) × Rest4 L ≃ L × StepAnc W where
  toFun := fun ((w, bP), r) => (r.prev, ⟨w, r.b1, r.b2, bP, r.b3, r.b4⟩)
  invFun := fun (l, s) => ((s.segW, s.bPm), ⟨l, s.bExt, s.bSm, s.nextAct, s.nextMat⟩)
  left_inv := fun ((_, _), ⟨_, _, _, _, _⟩) => rfl
  right_inv := fun (_, ⟨_, _, _, _, _, _⟩) => rfl

private def initBitPerm {ι V : Type*} (b0 : Bool) :
    Equiv.Perm (Option ι × V × (Bool × Bool)) where
  toFun := fun (idx, v, (a, m)) => (idx, v, (a ^^ b0, m))
  invFun := fun (idx, v, (a, m)) => (idx, v, (a ^^ b0, m))
  left_inv := fun (_, _, (a, _)) => by dsimp only; cases a <;> cases b0 <;> rfl
  right_inv := fun (_, _, (a, _)) => by dsimp only; cases a <;> cases b0 <;> rfl

private def updateThreadPerm {ι V L W : Type*} (curAct curMat : L → Bool) (isExt : Bool) :
    Equiv.Perm (Option ι × V × (L × StepAnc W)) where
  toFun := fun (idx, v, (l, s)) =>
    let a := curAct l
    let m := curMat l
    let newA := if isExt then a && s.bExt else s.bPm
    let newM := if isExt then m else m || (s.bSm && a)
    (idx, v, (l, ⟨s.segW, s.bExt, s.bSm, s.bPm, s.nextAct ^^ newA, s.nextMat ^^ newM⟩))
  invFun := fun (idx, v, (l, s)) =>
    let a := curAct l
    let m := curMat l
    let newA := if isExt then a && s.bExt else s.bPm
    let newM := if isExt then m else m || (s.bSm && a)
    (idx, v, (l, ⟨s.segW, s.bExt, s.bSm, s.bPm, s.nextAct ^^ newA, s.nextMat ^^ newM⟩))
  left_inv := fun (_, _, (l, ⟨w, bE, bS, bP, nA, nM⟩)) => by
    dsimp only
    cases isExt <;> cases curAct l <;> cases curMat l <;> cases bE <;> cases bS <;> cases bP <;>
      cases nA <;> cases nM <;> rfl
  right_inv := fun (_, _, (l, ⟨w, bE, bS, bP, nA, nM⟩)) => by
    dsimp only
    cases isExt <;> cases curAct l <;> cases curMat l <;> cases bE <;> cases bS <;> cases bP <;>
      cases nA <;> cases nM <;> rfl

/-- Helper bounding a framed+relabelled `cleanBitProg` call on a parked basis state. -/
private theorem norm_cleanBit_frame_relabel_le {ι V W R Z : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W] [Fintype R] [Fintype Z] [DecidableEq Z]
    (P : QueryProg ι V W) (acc : W → Bool) (e : (W × Bool) × R ≃ Z)
    (x : ι → V) (initW : W) (b : Bool) (r : R) (targetVal : Bool) {ε : ℝ}
    (hP : ComputesAmp P x initW acc targetVal ε) :
    ‖(((cleanBitProg P acc).frame R).relabel e).eval x (ket (none, 0, e ((initW, b), r))) -
        ket (none, 0, e ((initW, b ^^ targetVal), r))‖ ≤ 2 * ε := by
  classical
  have h1 : (QueryProg.relabelUnitary (ι := ι) (V := V) e).symm
      (ket ((none : Option ι), (0 : V), e ((initW, b), r))) =
      QueryProg.embedSliceG r (ket ((none : Option ι), (0 : V), (initW, b))) := by
    rw [QueryProg.embedSliceG_ket]
    apply (QueryProg.relabelUnitary e).injective
    rw [LinearIsometryEquiv.apply_symm_apply, QueryProg.relabelUnitary_ket]
  have h2 : ket ((none : Option ι), (0 : V), e ((initW, b ^^ targetVal), r)) =
      QueryProg.relabelUnitary e
        (QueryProg.embedSliceG r (ket ((none : Option ι), (0 : V), (initW, b ^^ targetVal)))) := by
    rw [QueryProg.embedSliceG_ket, QueryProg.relabelUnitary_ket]
  rw [QueryProg.eval_relabel, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, h1,
    QueryProg.eval_frame_embedSliceG, h2, ← map_sub, LinearIsometryEquiv.norm_map]
  have hsub :
      QueryProg.embedSliceG r ((cleanBitProg P acc).eval x (ket (none, 0, (initW, b)))) -
          QueryProg.embedSliceG r (ket (none, 0, (initW, b ^^ targetVal))) =
        QueryProg.embedSliceG r
          ((cleanBitProg P acc).eval x (ket (none, 0, (initW, b))) -
            ket (none, 0, (initW, b ^^ targetVal))) := by
    ext ⟨idx, v, wb, r'⟩
    by_cases hr : r' = r <;> simp [QueryProg.embedSliceG_apply, hr]
  rw [hsub, QueryProg.norm_embedSliceG]
  exact norm_cleanBitProg_sub_le hP b

/-- Recursive workspace for the first `r ≤ sh.numSegments` iterations of the `f₁` for-loop.
Notice this workspace depends only on `(sh, V, d₂, d₃, r)` and is independent of `m` and `h`. -/
@[expose] def LoopWork (sh : GDShape) (V : Type) (d₂ d₃ : ℕ) :
    ∀ (r : ℕ), r ≤ sh.numSegments → Type
  | 0, _ => Bool × Bool
  | r + 1, hr =>
    LoopWork sh V d₂ d₃ r (Nat.le_of_succ_le hr) ×
      StepAnc (SegSearchWork V d₂ d₃ (sh.seg ⟨r, hr⟩).card (sh.seg ⟨r, hr⟩).width)

instance instFintypeLoopWork (sh : GDShape) (V : Type) [Fintype V] (d₂ d₃ : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ sh.numSegments), Fintype (LoopWork sh V d₂ d₃ r hr)
  | 0, _ => inferInstanceAs (Fintype (Bool × Bool))
  | r + 1, hr =>
    let _ := instFintypeLoopWork sh V d₂ d₃ r (Nat.le_of_succ_le hr)
    inferInstanceAs (Fintype (LoopWork sh V d₂ d₃ r (Nat.le_of_succ_le hr) ×
      StepAnc (SegSearchWork V d₂ d₃ (sh.seg ⟨r, hr⟩).card (sh.seg ⟨r, hr⟩).width)))

instance instDecidableEqLoopWork (sh : GDShape) (V : Type) [DecidableEq V] (d₂ d₃ : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ sh.numSegments), DecidableEq (LoopWork sh V d₂ d₃ r hr)
  | 0, _ => inferInstanceAs (DecidableEq (Bool × Bool))
  | r + 1, hr =>
    let _ := instDecidableEqLoopWork sh V d₂ d₃ r (Nat.le_of_succ_le hr)
    inferInstanceAs (DecidableEq (LoopWork sh V d₂ d₃ r (Nat.le_of_succ_le hr) ×
      StepAnc (SegSearchWork V d₂ d₃ (sh.seg ⟨r, hr⟩).card (sh.seg ⟨r, hr⟩).width)))

/-- Initial clean workspace state for `LoopWork` (independent of `h : Fin m`). -/
def loopInit (sh : GDShape) (V : Type) [Zero V] (d₂ d₃ : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ sh.numSegments), LoopWork sh V d₂ d₃ r hr
  | 0, _ => (false, false)
  | r + 1, hr =>
    (loopInit sh V d₂ d₃ r (Nat.le_of_succ_le hr),
      ⟨segSearchInit (sh.seg ⟨r, hr⟩).card_pos (sh.seg ⟨r, hr⟩).width_pos d₂ d₃,
        false, false, false, false, false⟩)

/-- Active-flag projection on `LoopWork`. -/
def loopActive (sh : GDShape) (V : Type) (d₂ d₃ : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ sh.numSegments), LoopWork sh V d₂ d₃ r hr → Bool
  | 0, _, p => p.1
  | _ + 1, _, p => p.2.nextAct

/-- Matched-flag projection on `LoopWork`. -/
def loopMatched (sh : GDShape) (V : Type) (d₂ d₃ : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ sh.numSegments), LoopWork sh V d₂ d₃ r hr → Bool
  | 0, _, p => p.2
  | _ + 1, _, p => p.2.nextMat

/-- Known compile-time prefix offset `j_{r, h} = (prefixWidth r + (m - h)) % m` of thread `h`
before segment `r`. -/
def threadPref (sh : GDShape) {m : ℕ} (h : Fin m) (r : ℕ) : ℕ :=
  (sh.prefixWidth r + (m - h.val)) % m

/-- Reversible quantum for-loop prefix processing segments `0..r-1` for thread `h : Fin m`. -/
noncomputable def f1LoopPrefixProg (sh : GDShape) {m : ℕ} (α : Type*) [Fintype α]
    (h : Fin m) (d₂ d₃ : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ sh.numSegments),
      QueryProg (InputAddr sh m) (CharVal α) (LoopWork sh (CharVal α) d₂ d₃ r hr)
  | 0, _ => QueryProg.ofPerm (W := Bool × Bool) (initBitPerm (decide (h.val = 0)))
  | r + 1, hr =>
    let i : Fin sh.numSegments := ⟨r, hr⟩
    let j := threadPref sh h r
    let ki := (sh.seg i).width
    let j' := (j + ki) % m
    let W := SegSearchWork (CharVal α) d₂ d₃ (sh.seg i).card ki
    let L := LoopWork sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr)
    let prev := (f1LoopPrefixProg sh α h d₂ d₃ r (Nat.le_of_succ_le hr)).frame (StepAnc W)
    let acc := groverOrAcc (W_in := StrEqWork (CharVal α) d₃ ki) d₂ (sh.seg i).card
    let stepExt := ((cleanBitProg (extProg sh α d₂ d₃ i j) acc).frame (Rest4 L)).relabel
      focusExtEquiv
    let stepSm := ((cleanBitProg (smProg sh α d₂ d₃ i j) acc).frame (Rest4 L)).relabel
      focusSmEquiv
    let stepPm := ((cleanBitProg (pmProg sh α d₂ d₃ i j') acc).frame (Rest4 L)).relabel
      focusPmEquiv
    let upd := QueryProg.ofPerm (updateThreadPerm
      (loopActive sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr))
      (loopMatched sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr))
      (decide (j + ki < m)))
    (((prev.comp stepExt).comp stepSm).comp stepPm).comp upd

/-- Exact query count of `f1LoopPrefixProg` (independent of `h : Fin m` and `m`). -/
theorem queries_f1LoopPrefixProg (sh : GDShape) {m : ℕ} (α : Type*) [Fintype α]
    (h : Fin m) (d₂ d₃ : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ sh.numSegments),
      (f1LoopPrefixProg sh α h d₂ d₃ r hr).queries =
        ∑ i ∈ univ.filter (fun i : Fin sh.numSegments => i.val < r),
          48 * 2 ^ d₂ * 2 ^ d₃ * orRange (sh.seg i).card * orRange (sh.seg i).width
  | 0, _ => by
      simp only [f1LoopPrefixProg, QueryProg.queries_ofPerm, Nat.not_lt_zero, filter_false,
        sum_empty]
  | r + 1, hr => by
    have ih := queries_f1LoopPrefixProg sh α h d₂ d₃ r (Nat.le_of_succ_le hr)
    have hdisj :
        univ.filter (fun j : Fin sh.numSegments => j.val < r + 1) =
          insert (⟨r, hr⟩ : Fin sh.numSegments)
            (univ.filter (fun j : Fin sh.numSegments => j.val < r)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hni : (⟨r, hr⟩ : Fin sh.numSegments) ∉
        univ.filter (fun j : Fin sh.numSegments => j.val < r) := by simp
    rw [hdisj, sum_insert hni]
    simp only [f1LoopPrefixProg, QueryProg.queries_comp, QueryProg.queries_frame,
      QueryProg.queries_relabel, QueryProg.queries_ofPerm, queries_cleanBitProg, extProg, smProg,
      pmProg, queries_segSearchProg, ih, add_zero]
    ring

/-- Ideal final workspace trace of `f1LoopPrefixProg` on `(P, inst)`. -/
private def loopIdealFinal (sh : GDShape) {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : Fin m → α) (inst : GDInstance sh α) (h : Fin m) (d₂ d₃ : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ sh.numSegments), LoopWork sh (CharVal α) d₂ d₃ r hr
  | 0, _ => (decide (h.val = 0), false)
  | r + 1, hr =>
    let T := GDString.ofInstance sh inst
    let i : Fin sh.numSegments := ⟨r, hr⟩
    let j := threadPref sh h r
    let ki := (sh.seg i).width
    let j' := (j + ki) % m
    let prevW := loopIdealFinal sh P inst h d₂ d₃ r (Nat.le_of_succ_le hr)
    let st := runThreadsPrefix T P h (r + 1)
    (prevW,
      ⟨segSearchInit (sh.seg i).card_pos (sh.seg i).width_pos d₂ d₃,
        extPred T P i j, smPred T P i j, pmPred T P i j', st.active, st.matched⟩)

private theorem loopIdealFinal_flags (sh : GDShape) {m : ℕ}
    {α : Type*} [Fintype α] [DecidableEq α]
    (P : Fin m → α) (inst : GDInstance sh α) (h : Fin m) (d₂ d₃ : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ sh.numSegments),
      loopActive sh (CharVal α) d₂ d₃ r hr (loopIdealFinal sh P inst h d₂ d₃ r hr) =
        (runThreadsPrefix (GDString.ofInstance sh inst) P h r).active ∧
      loopMatched sh (CharVal α) d₂ d₃ r hr (loopIdealFinal sh P inst h d₂ d₃ r hr) =
        (runThreadsPrefix (GDString.ofInstance sh inst) P h r).matched
  | 0, _ => ⟨rfl, rfl⟩
  | _ + 1, _ => ⟨rfl, rfl⟩

/-- Per-segment ket error contributed by the 3 cleanly uncomputed `G₂` calls in one iteration. -/
noncomputable def segStepErr (sh : GDShape) (d₂ d₃ : ℕ) (i : Fin sh.numSegments) : ℝ :=
  6 * (((3 : ℝ) / 4) ^ (2 ^ d₂) +
    ((2 ^ d₂ * orRange (sh.seg i).card : ℕ) : ℝ) * (2 * ((3 : ℝ) / 4) ^ (2 ^ d₃)))

theorem segStepErr_nonneg (sh : GDShape) (d₂ d₃ : ℕ) (i : Fin sh.numSegments) :
    0 ≤ segStepErr sh d₂ d₃ i := by
  unfold segStepErr
  positivity

/-- **Inductive Ket-Distance Invariant for `f1LoopPrefixProg`**: after `r` segments, the unitary
loop state stays within norm `∑_{i < r} segStepErr sh d₂ d₃ i` of the exact classical thread trace
`ket (none, 0, loopIdealFinal ...)`. -/
private theorem norm_f1LoopPrefixProg_sub_ideal_le (sh : GDShape) {m : ℕ} (hm : 0 < m)
    {α : Type*} [Fintype α] [DecidableEq α]
    (P : Fin m → α) (inst : GDInstance sh α) (h : Fin m) (d₂ d₃ : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ sh.numSegments),
      ‖(f1LoopPrefixProg sh α h d₂ d₃ r hr).eval (inputMem sh P inst)
            (ket (none, 0, loopInit sh (CharVal α) d₂ d₃ r hr)) -
          ket (none, 0, loopIdealFinal sh P inst h d₂ d₃ r hr)‖ ≤
        ∑ i ∈ univ.filter (fun i : Fin sh.numSegments => i.val < r), segStepErr sh d₂ d₃ i
  | 0, _ => by
    have h0 :
        ‖(QueryProg.ofPerm (W := Bool × Bool)
            (initBitPerm (decide (h.val = 0)))).eval (inputMem sh P inst)
            (ket (none, 0, (false, false))) -
          ket (none, 0, (decide (h.val = 0), false))‖ ≤
          ∑ i ∈ univ.filter (fun i : Fin sh.numSegments => i.val < 0), segStepErr sh d₂ d₃ i := by
      rw [QueryProg.eval_ofPerm_ket]
      simp [initBitPerm]
    exact h0
  | r + 1, hr => by
    set T := GDString.ofInstance sh inst
    set x := inputMem sh P inst
    set i : Fin sh.numSegments := ⟨r, hr⟩
    set j := threadPref sh h r
    set ki := (sh.seg i).width
    set j' := (j + ki) % m
    set W := SegSearchWork (CharVal α) d₂ d₃ (sh.seg i).card ki
    set L := LoopWork sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr)
    let _ : DecidableEq W := inferInstance
    let _ : DecidableEq L := inferInstance
    let _ : DecidableEq (StepAnc W) := inferInstance
    let _ : DecidableEq (L × StepAnc W) := inferInstance
    set initSeg : W := segSearchInit (sh.seg i).card_pos (sh.seg i).width_pos d₂ d₃
    set prevInit : L := loopInit sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr)
    set prevFin : L := loopIdealFinal sh P inst h d₂ d₃ r (Nat.le_of_succ_le hr)
    set bE := extPred T P i j
    set bS := smPred T P i j
    set bP := pmPred T P i j'
    set ε₂ : ℝ := ((3 : ℝ) / 4) ^ (2 ^ d₂) +
      ((2 ^ d₂ * orRange (sh.seg i).card : ℕ) : ℝ) * (2 * ((3 : ℝ) / 4) ^ (2 ^ d₃))
    have ih := norm_f1LoopPrefixProg_sub_ideal_le sh hm P inst h d₂ d₃ r (Nat.le_of_succ_le hr)
    let s0 : StepAnc W := ⟨initSeg, false, false, false, false, false⟩
    have hstep0 :
        ‖((f1LoopPrefixProg sh α h d₂ d₃ r (Nat.le_of_succ_le hr)).frame (StepAnc W)).eval x
              (ket (none, 0, (prevInit, s0))) - ket (none, 0, (prevFin, s0))‖ ≤
          ∑ t ∈ univ.filter (fun t : Fin sh.numSegments => t.val < r), segStepErr sh d₂ d₃ t := by
      have he1 : ket ((none : Option (InputAddr sh m)), (0 : CharVal α), (prevInit, s0)) =
          QueryProg.embedSliceG s0 (ket (none, 0, prevInit)) :=
        (QueryProg.embedSliceG_ket s0 none 0 prevInit).symm
      have he2 : ket ((none : Option (InputAddr sh m)), (0 : CharVal α), (prevFin, s0)) =
          QueryProg.embedSliceG s0 (ket (none, 0, prevFin)) :=
        (QueryProg.embedSliceG_ket s0 none 0 prevFin).symm
      rw [he1, QueryProg.eval_frame_embedSliceG, he2]
      have hsub :
          QueryProg.embedSliceG s0
              ((f1LoopPrefixProg sh α h d₂ d₃ r (Nat.le_of_succ_le hr)).eval x
                (ket (none, 0, prevInit))) -
              QueryProg.embedSliceG s0 (ket (none, 0, prevFin)) =
            QueryProg.embedSliceG s0
              ((f1LoopPrefixProg sh α h d₂ d₃ r (Nat.le_of_succ_le hr)).eval x
                (ket (none, 0, prevInit)) - ket (none, 0, prevFin)) := by
        ext ⟨idx, v, l, s'⟩
        by_cases hs : s' = s0 <;> simp [QueryProg.embedSliceG_apply, hs]
      rw [hsub, QueryProg.norm_embedSliceG]
      exact ih
    let s1 : StepAnc W := ⟨initSeg, bE, false, false, false, false⟩
    have hstep1 :
        ‖(((cleanBitProg (extProg sh α d₂ d₃ i j)
              (groverOrAcc d₂ (sh.seg i).card)).frame (Rest4 L)).relabel focusExtEquiv).eval x
            (ket (none, 0, (prevFin, s0))) - ket (none, 0, (prevFin, s1))‖ ≤ 2 * ε₂ := by
      simpa only [focusExtEquiv, Equiv.coe_fn_mk, Bool.false_xor, s0, s1] using
        norm_cleanBit_frame_relabel_le (extProg sh α d₂ d₃ i j) (groverOrAcc d₂ (sh.seg i).card)
          (focusExtEquiv (L := L) (W := W)) x initSeg false ⟨prevFin, false, false, false, false⟩ bE
          (extProg_computesAmp sh d₂ d₃ i j P inst)
    let s2 : StepAnc W := ⟨initSeg, bE, bS, false, false, false⟩
    have hstep2 :
        ‖(((cleanBitProg (smProg sh α d₂ d₃ i j)
              (groverOrAcc d₂ (sh.seg i).card)).frame (Rest4 L)).relabel focusSmEquiv).eval x
            (ket (none, 0, (prevFin, s1))) - ket (none, 0, (prevFin, s2))‖ ≤ 2 * ε₂ := by
      simpa only [focusSmEquiv, Equiv.coe_fn_mk, Bool.false_xor, s1, s2] using
        norm_cleanBit_frame_relabel_le (smProg sh α d₂ d₃ i j) (groverOrAcc d₂ (sh.seg i).card)
          (focusSmEquiv (L := L) (W := W)) x initSeg false ⟨prevFin, bE, false, false, false⟩ bS
          (smProg_computesAmp sh d₂ d₃ i j P inst)
    let s3 : StepAnc W := ⟨initSeg, bE, bS, bP, false, false⟩
    have hstep3 :
        ‖(((cleanBitProg (pmProg sh α d₂ d₃ i j')
              (groverOrAcc d₂ (sh.seg i).card)).frame (Rest4 L)).relabel focusPmEquiv).eval x
            (ket (none, 0, (prevFin, s2))) - ket (none, 0, (prevFin, s3))‖ ≤ 2 * ε₂ := by
      simpa only [focusPmEquiv, Equiv.coe_fn_mk, Bool.false_xor, s2, s3] using
        norm_cleanBit_frame_relabel_le (pmProg sh α d₂ d₃ i j') (groverOrAcc d₂ (sh.seg i).card)
          (focusPmEquiv (L := L) (W := W)) x initSeg false ⟨prevFin, bE, bS, false, false⟩ bP
          (pmProg_computesAmp sh d₂ d₃ i j' P inst)
    have hpref : (runThreadsPrefix T P h r).pref = j := by
      have hinv := (thread_invariant T hm P h r (Nat.le_of_succ_le hr)).1.2
      simpa [T, j, threadPref, GDString.prefixWidth_ofInstance] using hinv
    have hflags := loopIdealFinal_flags sh P inst h d₂ d₃ r (Nat.le_of_succ_le hr)
    let nextFin : L × StepAnc W := loopIdealFinal sh P inst h d₂ d₃ (r + 1) hr
    have hstep4 :
        ‖(QueryProg.ofPerm (updateThreadPerm
            (loopActive sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr))
            (loopMatched sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr))
            (decide (j + ki < m)))).eval x (ket (none, 0, (prevFin, s3))) -
          ket (none, 0, nextFin)‖ ≤ 0 := by
      rw [QueryProg.eval_ofPerm_ket]
      have hupd_eq :
          updateThreadPerm
              (loopActive sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr))
              (loopMatched sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr))
              (decide (j + ki < m))
              ((none : Option (InputAddr sh m)), (0 : CharVal α), (prevFin, s3)) =
            ((none : Option (InputAddr sh m)), (0 : CharVal α), nextFin) := by
        simp only [updateThreadPerm, Equiv.coe_fn_mk, s3, nextFin, loopIdealFinal, Bool.false_xor]
        change ((none : Option (InputAddr sh m)), (0 : CharVal α), (prevFin,
            StepAnc.mk initSeg bE bS bP
              (if decide (j + ki < m) = true then
                loopActive sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr) prevFin && bE
              else bP)
              (if decide (j + ki < m) = true then
                loopMatched sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr) prevFin
              else
                loopMatched sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr) prevFin ||
                  (bS && loopActive sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr) prevFin)))) =
          ((none : Option (InputAddr sh m)), (0 : CharVal α), (prevFin,
            StepAnc.mk initSeg bE bS bP
              (runThreadsPrefix T P h (r + 1)).active
              (runThreadsPrefix T P h (r + 1)).matched))
        have hrsucc : runThreadsPrefix T P h (r + 1) =
            threadStep T P i (runThreadsPrefix T P h r) :=
          runThreadsPrefix_succ T P h hr
        rw [hrsucc, show loopActive sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr) prevFin =
            (runThreadsPrefix T P h r).active from hflags.1,
          show loopMatched sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr) prevFin =
            (runThreadsPrefix T P h r).matched from hflags.2]
        have hki_eq : (T.segments i).width = ki := rfl
        by_cases hlt : j + ki < m
        · have hlt' : (runThreadsPrefix T P h r).pref + (T.segments i).width < m := by
            rw [hpref, hki_eq]; exact hlt
          rw [threadStep_of_lt T P i (runThreadsPrefix T P h r) hlt']
          simp [hlt, hpref, bE]
        · have hge' : m ≤ (runThreadsPrefix T P h r).pref + (T.segments i).width := by
            rw [hpref, hki_eq]; exact Nat.le_of_not_lt hlt
          rw [threadStep_of_ge T P i (runThreadsPrefix T P h r) hge']
          simp [hlt, hpref, hki_eq, bS, bP, j']
      rw [hupd_eq, sub_self, norm_zero]
    have hcomb1 := QueryProg.norm_eval_comp_ket_sub_ket_le _ _ x _ _ _ hstep0 hstep1
    have hcomb2 := QueryProg.norm_eval_comp_ket_sub_ket_le _ _ x _ _ _ hcomb1 hstep2
    have hcomb3 := QueryProg.norm_eval_comp_ket_sub_ket_le _ _ x _ _ _ hcomb2 hstep3
    have hcomb4 := QueryProg.norm_eval_comp_ket_sub_ket_le _ _ x _ _ _ hcomb3 hstep4
    have hdisj :
        univ.filter (fun t : Fin sh.numSegments => t.val < r + 1) =
          insert i (univ.filter (fun t : Fin sh.numSegments => t.val < r)) := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, i]
      omega
    have hni : i ∉ univ.filter (fun t : Fin sh.numSegments => t.val < r) := by simp [i]
    rw [hdisj, sum_insert hni]
    have herr_eq : segStepErr sh d₂ d₃ i = 2 * ε₂ + 2 * ε₂ + 2 * ε₂ := by
      dsimp only [segStepErr, ε₂]; ring
    have hbound : ∑ t ∈ univ.filter (fun t : Fin sh.numSegments => t.val < r),
        segStepErr sh d₂ d₃ t + 2 * ε₂ + 2 * ε₂ + 2 * ε₂ + 0 =
        segStepErr sh d₂ d₃ i +
          ∑ t ∈ univ.filter (fun t : Fin sh.numSegments => t.val < r), segStepErr sh d₂ d₃ t := by
      rw [herr_eq]; ring
    have heq_vec :
        (f1LoopPrefixProg sh α h d₂ d₃ (r + 1) hr).eval x
            (ket (none, 0, loopInit sh (CharVal α) d₂ d₃ (r + 1) hr)) -
          ket (none, 0, loopIdealFinal sh P inst h d₂ d₃ (r + 1) hr) =
        ((((((f1LoopPrefixProg sh α h d₂ d₃ r (Nat.le_of_succ_le hr)).frame (StepAnc W)).comp
            (((cleanBitProg (extProg sh α d₂ d₃ i j)
              (groverOrAcc d₂ (sh.seg i).card)).frame (Rest4 L)).relabel focusExtEquiv)).comp
            (((cleanBitProg (smProg sh α d₂ d₃ i j)
              (groverOrAcc d₂ (sh.seg i).card)).frame (Rest4 L)).relabel focusSmEquiv)).comp
            (((cleanBitProg (pmProg sh α d₂ d₃ i j')
              (groverOrAcc d₂ (sh.seg i).card)).frame (Rest4 L)).relabel focusPmEquiv)).comp
            (QueryProg.ofPerm (updateThreadPerm
              (loopActive sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr))
              (loopMatched sh (CharVal α) d₂ d₃ r (Nat.le_of_succ_le hr))
              (decide (j + ki < m))))).eval x (ket (none, 0, (prevInit, s0))) -
          ket (none, 0, nextFin) := by
      congr 1
    rw [heq_vec]
    exact hcomb4.trans_eq hbound

/-- Full `f₁` for-loop program scanning all `n = sh.numSegments` segments for thread `h : Fin m`. -/
noncomputable def f1LoopProg (sh : GDShape) {m : ℕ} (α : Type*) [Fintype α]
    (h : Fin m) (d₂ d₃ : ℕ) :
    QueryProg (InputAddr sh m) (CharVal α) (LoopWork sh (CharVal α) d₂ d₃ sh.numSegments le_rfl) :=
  f1LoopPrefixProg sh α h d₂ d₃ sh.numSegments le_rfl

@[simp]
theorem queries_f1LoopProg (sh : GDShape) {m : ℕ} (α : Type*) [Fintype α]
    (h : Fin m) (d₂ d₃ : ℕ) :
    (f1LoopProg sh α h d₂ d₃).queries =
      ∑ i : Fin sh.numSegments,
        48 * 2 ^ d₂ * 2 ^ d₃ * orRange (sh.seg i).card * orRange (sh.seg i).width := by
  have h := queries_f1LoopPrefixProg sh α h d₂ d₃ sh.numSegments le_rfl
  have hfilt : univ.filter (fun i : Fin sh.numSegments => i.val < sh.numSegments) = univ := by
    ext i; simp
  simpa only [f1LoopProg, hfilt] using h

/-- Amplitude-error guarantee for `f1LoopProg`: computes
`(runThreads (ofInstance sh inst) P h).matched` with amplitude error at most
`∑ i, segStepErr sh d₂ d₃ i`. -/
theorem f1LoopProg_computesAmp (sh : GDShape) {m : ℕ} (hm : 0 < m)
    {α : Type*} [Fintype α] [DecidableEq α]
    (P : Fin m → α) (inst : GDInstance sh α) (h : Fin m) (d₂ d₃ : ℕ) :
    ComputesAmp (f1LoopProg sh α h d₂ d₃) (inputMem sh P inst)
      (loopInit sh (CharVal α) d₂ d₃ sh.numSegments le_rfl)
      (loopMatched sh (CharVal α) d₂ d₃ sh.numSegments le_rfl)
      (runThreads (GDString.ofInstance sh inst) P h).matched
      (∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i) := by
  have hnorm := norm_f1LoopPrefixProg_sub_ideal_le sh hm P inst h d₂ d₃ sh.numSegments le_rfl
  have hfilt : univ.filter (fun i : Fin sh.numSegments => i.val < sh.numSegments) = univ := by
    ext i; simp
  rw [hfilt] at hnorm
  have hamp := computesAmp_of_norm_sub_ket
    (acc := loopMatched sh (CharVal α) d₂ d₃ sh.numSegments le_rfl) hnorm
  have hflag := (loopIdealFinal_flags sh P inst h d₂ d₃ sh.numSegments le_rfl).2
  rw [f1LoopProg, runThreads_eq_prefix]
  change ComputesAmp (f1LoopPrefixProg sh α h d₂ d₃ sh.numSegments le_rfl) (inputMem sh P inst)
    (loopInit sh (CharVal α) d₂ d₃ sh.numSegments le_rfl)
    (loopMatched sh (CharVal α) d₂ d₃ sh.numSegments le_rfl)
    (runThreadsPrefix (GDString.ofInstance sh inst) P h sh.numSegments).matched
    (∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i)
  rw [← hflag]
  exact hamp

/-- Uniform upper bound on `∑ i, segStepErr sh d₂ d₃ i` valid for all shapes. -/
theorem sum_segStepErr_le (sh : GDShape) (d₂ d₃ : ℕ) :
    ∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i ≤
      6 * (sh.numSegments : ℝ) * ((3 : ℝ) / 4) ^ (2 ^ d₂) +
        96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * ((3 : ℝ) / 4) ^ (2 ^ d₃) := by
  have hterm : ∀ i : Fin sh.numSegments,
      segStepErr sh d₂ d₃ i ≤
        6 * ((3 : ℝ) / 4) ^ (2 ^ d₂) +
          96 * (sh.size : ℝ) * (2 ^ d₂ : ℕ) * ((3 : ℝ) / 4) ^ (2 ^ d₃) := by
    intro i
    unfold segStepErr
    have hcard : orRange (sh.seg i).card ≤ 8 * sh.size :=
      (orRange_le_eight_mul (sh.seg i).card_pos).trans
        (Nat.mul_le_mul_left 8 (seg_card_le_size sh i))
    have hcardR : (orRange (sh.seg i).card : ℝ) ≤ 8 * (sh.size : ℝ) := by exact_mod_cast hcard
    have hmul : ((2 ^ d₂ * orRange (sh.seg i).card : ℕ) : ℝ) * (2 * ((3 : ℝ) / 4) ^ (2 ^ d₃)) ≤
        (8 * (sh.size : ℝ)) * (((2 ^ d₂ : ℕ) : ℝ) * (2 * ((3 : ℝ) / 4) ^ (2 ^ d₃))) := by
      push_cast
      have h1 : (orRange (sh.seg i).card : ℝ) * ((2 : ℝ) ^ d₂ * (2 * ((3 : ℝ) / 4) ^ 2 ^ d₃)) ≤
          8 * (sh.size : ℝ) * ((2 : ℝ) ^ d₂ * (2 * ((3 : ℝ) / 4) ^ 2 ^ d₃)) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
      linarith
    push_cast at hmul ⊢
    linarith
  calc
    ∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i
      ≤ ∑ _i : Fin sh.numSegments,
          (6 * ((3 : ℝ) / 4) ^ (2 ^ d₂) +
            96 * (sh.size : ℝ) * (2 ^ d₂ : ℕ) * ((3 : ℝ) / 4) ^ (2 ^ d₃)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 6 * (sh.numSegments : ℝ) * ((3 : ℝ) / 4) ^ (2 ^ d₂) +
          96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * ((3 : ℝ) / 4) ^ (2 ^ d₃) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Query-count upper bound for `f1LoopProg` in terms of `∑ i, √(|T[i]| * k_i)`. -/
theorem queries_f1LoopProg_le (sh : GDShape) {m : ℕ} (α : Type*) [Fintype α]
    (h : Fin m) (d₂ d₃ : ℕ) :
    ((f1LoopProg sh α h d₂ d₃).queries : ℝ) ≤
      3072 * (2 ^ d₂ : ℕ) * (2 ^ d₃ : ℕ) *
        ∑ i : Fin sh.numSegments, Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width) := by
  rw [queries_f1LoopProg]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hc := orRange_le_eight_sqrt (sh.seg i).card_pos
  have hk := orRange_le_eight_sqrt (sh.seg i).width_pos
  have hprod : (orRange (sh.seg i).card : ℝ) * (orRange (sh.seg i).width : ℝ) ≤
      64 * Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width) := by
    calc
      (orRange (sh.seg i).card : ℝ) * (orRange (sh.seg i).width : ℝ)
        ≤ (8 * Real.sqrt (sh.seg i).card) * (8 * Real.sqrt (sh.seg i).width) :=
          mul_le_mul hc hk (Nat.cast_nonneg _) (by positivity)
      _ = 64 * (Real.sqrt (sh.seg i).card * Real.sqrt (sh.seg i).width) := by ring
      _ = 64 * Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have hcoeff : (0 : ℝ) ≤ 48 * (2 : ℝ) ^ d₂ * (2 : ℝ) ^ d₃ := by positivity
  have hle := mul_le_mul_of_nonneg_left hprod hcoeff
  linarith

/-- **General Lemma 2**: for any finite alphabet `α`, pattern
length `m > 0`, GD shape `sh` with `n > 0` segments, and thread `h : Fin m`, there is an
input-independent Word-QRAM algorithm (`Cslib.Quantum.runValue Cslib.Quantum.addStep`) computing
`(runThreads (ofInstance sh inst) P h).matched` with success probability `> 2 / 3` using at most
`14000000 * (Nat.log 2 (n * N + 2) + 1)^2 * ∑ i, √(|T[i]| * k_i)` QRAM queries. -/
theorem lemma_f1_computation_general {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 0 < m) (sh : GDShape) (hn : 0 < sh.numSegments) (h : Fin m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (ψ₀ : ValueState (Option (InputAddr sh m)) (CharVal α) W)
      (U : ℕ → ValueState (Option (InputAddr sh m)) (CharVal α) W →ₗᵢ[ℂ]
        ValueState (Option (InputAddr sh m)) (CharVal α) W)
      (accept : Finset (Option (InputAddr sh m) × CharVal α × W))
      (Q : ℕ),
      ‖ψ₀‖ = 1 ∧
      (∀ (P : Fin m → α) (inst : GDInstance sh α),
        ((runThreads (GDString.ofInstance sh inst) P h).matched = true →
          (2 : ℝ) / 3 < measureProb (runValue addStep U ψ₀ (extendZero (inputMem sh P inst)) Q)
            accept) ∧
        ((runThreads (GDString.ofInstance sh inst) P h).matched = false →
          measureProb (runValue addStep U ψ₀ (extendZero (inputMem sh P inst)) Q) accept <
            (1 : ℝ) / 3)) ∧
      (Q : ℝ) ≤ 14000000 * ((Nat.log 2 (sh.numSegments * sh.size + 2) + 1 : ℕ) : ℝ) ^ 2 *
        ∑ i : Fin sh.numSegments, Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width) := by
  have hN : 0 < sh.size := sh.size_pos hn
  let M₂ : ℕ := 24 * sh.numSegments
  let d₂ : ℕ := ampDepth M₂
  let M₃ : ℕ := 384 * sh.numSegments * sh.size * 2 ^ d₂
  let d₃ : ℕ := ampDepth M₃
  let prog := f1LoopProg sh α h d₂ d₃
  let initW := loopInit sh (CharVal α) d₂ d₃ sh.numSegments le_rfl
  let accFn := loopMatched sh (CharVal α) d₂ d₃ sh.numSegments le_rfl
  refine ⟨LoopWork sh (CharVal α) d₂ d₃ sh.numSegments le_rfl, inferInstance, inferInstance,
    ket (none, 0, initW), prog.toRunStep,
    univ.filter (fun p => accFn p.2.2 = true), prog.queries, norm_ket _, ?_, ?_⟩
  · intro P inst
    have hamp := f1LoopProg_computesAmp sh hm P inst h d₂ d₃
    have herr_le : ∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i ≤ (1 : ℝ) / 2 := by
      have hM₂pos : 0 < M₂ := by dsimp [M₂]; omega
      have hM₃pos : 0 < M₃ := by
        dsimp [M₃]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hn) hN) (Nat.two_pow_pos d₂)
      have h1 : ((3 : ℝ) / 4) ^ (2 ^ d₂) ≤ (M₂ : ℝ)⁻¹ :=
        three_fourths_pow_two_pow_ampDepth_le hM₂pos
      have h2 : ((3 : ℝ) / 4) ^ (2 ^ d₃) ≤ (M₃ : ℝ)⁻¹ :=
        three_fourths_pow_two_pow_ampDepth_le hM₃pos
      have hpart1 : 6 * (sh.numSegments : ℝ) * ((3 : ℝ) / 4) ^ (2 ^ d₂) ≤ (1 : ℝ) / 4 := by
        have hnR : (0 : ℝ) < sh.numSegments := Nat.cast_pos.mpr hn
        calc
          6 * (sh.numSegments : ℝ) * ((3 : ℝ) / 4) ^ (2 ^ d₂)
            ≤ 6 * (sh.numSegments : ℝ) * (M₂ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / 4 := by dsimp [M₂]; push_cast; field_simp [hnR.ne']; norm_num
      have hpart2 :
          96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * ((3 : ℝ) / 4) ^ (2 ^ d₃) ≤
            (1 : ℝ) / 4 := by
        have hnR : (0 : ℝ) < sh.numSegments := Nat.cast_pos.mpr hn
        have hNR : (0 : ℝ) < sh.size := Nat.cast_pos.mpr hN
        calc
          96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * ((3 : ℝ) / 4) ^ (2 ^ d₃)
            ≤ 96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * (M₃ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 1 / 4 := by
              dsimp [M₃]; push_cast
              have h2ne : ((2 : ℝ) ^ d₂) ≠ 0 := by positivity
              field_simp [hnR.ne', hNR.ne', h2ne]; norm_num
      linarith [sum_segStepErr_le sh d₂ d₃]
    have hamp' : ComputesAmp prog (inputMem sh P inst) initW accFn
        (runThreads (GDString.ofInstance sh inst) P h).matched ((1 : ℝ) / 2) :=
      hamp.trans herr_le
    constructor
    · intro htrue
      rw [htrue] at hamp'
      have hp := hamp'.measureProb_true
      rw [QueryProg.eval_eq_runValue] at hp
      linarith
    · intro hfalse
      rw [hfalse] at hamp'
      have hp := hamp'.measureProb_false
      rw [QueryProg.eval_eq_runValue] at hp
      linarith
  · set B := sh.numSegments * sh.size + 2
    set L := Nat.log 2 B + 1
    have hM₂_le : M₂ ≤ 2 ^ 5 * B := by
      have h1 : sh.numSegments ≤ sh.numSegments * sh.size := Nat.le_mul_of_pos_right _ hN
      dsimp [M₂, B]; omega
    have hd₂_le : 2 ^ d₂ ≤ 42 * L := by
      have h1 : 2 ^ d₂ ≤ 6 * (Nat.log 2 M₂ + 1) := two_pow_ampDepth_le M₂
      have h2 := nat_log_le_mul_of_le_pow hM₂_le
      omega
    have hM₃_le : M₃ ≤ 2 ^ 14 * B * L := by
      have h1 : sh.numSegments * sh.size ≤ B := by dsimp [B]; omega
      calc
        M₃ = 384 * (sh.numSegments * sh.size) * 2 ^ d₂ := by dsimp [M₃]; ring
        _ ≤ 384 * B * (42 * L) := Nat.mul_le_mul (Nat.mul_le_mul_left 384 h1) hd₂_le
        _ = 16128 * B * L := by ring
        _ ≤ 2 ^ 14 * B * L := by
            have : 16128 ≤ 2 ^ 14 := by norm_num
            exact Nat.mul_le_mul_right L (Nat.mul_le_mul_right B this)
    have hd₃_le : 2 ^ d₃ ≤ 108 * L := by
      have h1 : 2 ^ d₃ ≤ 6 * (Nat.log 2 M₃ + 1) := two_pow_ampDepth_le M₃
      have h2 := nat_log_le_mul_of_le_pow_mul (le_refl L) hM₃_le
      omega
    have hd₂R : ((2 ^ d₂ : ℕ) : ℝ) ≤ 42 * (L : ℝ) := by exact_mod_cast hd₂_le
    have hd₃R : ((2 ^ d₃ : ℕ) : ℝ) ≤ 108 * (L : ℝ) := by exact_mod_cast hd₃_le
    have hsum_nn : (0 : ℝ) ≤ ∑ i : Fin sh.numSegments,
        Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hcoeff :
        3072 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) ≤ 14000000 * (L : ℝ) ^ 2 := by
      calc
        3072 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ)
          ≤ 3072 * (42 * (L : ℝ)) * (108 * (L : ℝ)) := by gcongr
        _ = 13934592 * (L : ℝ) ^ 2 := by ring
        _ ≤ 14000000 * (L : ℝ) ^ 2 := by gcongr; norm_num
    calc
      (prog.queries : ℝ)
        ≤ 3072 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) *
            ∑ i : Fin sh.numSegments, Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width) :=
          queries_f1LoopProg_le sh α h d₂ d₃
      _ ≤ 14000000 * (L : ℝ) ^ 2 *
            ∑ i : Fin sh.numSegments, Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width) :=
          mul_le_mul_of_nonneg_right hcoeff hsum_nn

/-- **Lemma 2**: under the Section 3–5 standing assumption
`∀ i, (sh.seg i).width < m`, the for-loop computes the oracle `f1Oracle (ofInstance sh inst) P h`
with success probability `> 2 / 3` using `O(log²(n N) * ∑ i, √(|T[i]| * k_i))` QRAM queries. -/
theorem lemma_f1_computation {α : Type*} [Fintype α]
    {m : ℕ} (hm : 0 < m) (sh : GDShape) (hn : 0 < sh.numSegments)
    (hshort : ∀ i : Fin sh.numSegments, (sh.seg i).width < m) (h : Fin m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (ψ₀ : ValueState (Option (InputAddr sh m)) (CharVal α) W)
      (U : ℕ → ValueState (Option (InputAddr sh m)) (CharVal α) W →ₗᵢ[ℂ]
        ValueState (Option (InputAddr sh m)) (CharVal α) W)
      (accept : Finset (Option (InputAddr sh m) × CharVal α × W))
      (Q : ℕ),
      ‖ψ₀‖ = 1 ∧
      (∀ (P : Fin m → α) (inst : GDInstance sh α),
        (f1Oracle (GDString.ofInstance sh inst) P h →
          (2 : ℝ) / 3 < measureProb (runValue addStep U ψ₀ (extendZero (inputMem sh P inst)) Q)
            accept) ∧
        (¬ f1Oracle (GDString.ofInstance sh inst) P h →
          measureProb (runValue addStep U ψ₀ (extendZero (inputMem sh P inst)) Q) accept <
            (1 : ℝ) / 3)) ∧
      (Q : ℝ) ≤ 14000000 * ((Nat.log 2 (sh.numSegments * sh.size + 2) + 1 : ℕ) : ℝ) ^ 2 *
        ∑ i : Fin sh.numSegments, Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width) := by
  classical
  obtain ⟨W, hF, hD, ψ₀, U, accept, Q, hnorm, hprob, hQ⟩ :=
    lemma_f1_computation_general (α := α) hm sh hn h
  refine ⟨W, hF, hD, ψ₀, U, accept, Q, hnorm, fun P inst => ?_, hQ⟩
  have hiff := runThreads_matched_iff_f1 (GDString.ofInstance sh inst) hm P hshort h
  constructor
  · intro hf1
    exact (hprob P inst).1 (hiff.mpr hf1)
  · intro hnf1
    have hfalse : (runThreads (GDString.ofInstance sh inst) P h).matched = false := by
      cases hm' : (runThreads (GDString.ofInstance sh inst) P h).matched with
      | false => rfl
      | true => exact absurd (hiff.mp hm') hnf1
    exact (hprob P inst).2 hfalse

end F1Loop

end Papers.arxiv_2603_16297
