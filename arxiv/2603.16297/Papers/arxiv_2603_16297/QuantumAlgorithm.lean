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

public import Papers.arxiv_2603_16297.F1Algorithm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Quantum Pattern Matching Algorithm for Generalised Degenerate Strings (Theorem 1)

Combines the outer Grover search `G₁` over `f1LoopProg` (`F1Algorithm.lean`) with the Section 6
in-segment Grover preprocessing search via `orCombineProg`,
proving **Theorem 1** of `arXiv:2603.16297` directly over
`Cslib.Quantum.runValue Cslib.Quantum.addStep` without the `k_i < m` restriction.

## Main definitions

* `FlatPos`, `flatPosEquiv`, `inSegAtProg`, `inSegPredAt`, `inSegSMGDProg`: Section 6 in-segment
  Grover preprocessing over all `N = sh.size` segment-string-offset positions.
* `crossSegSMGDProg`: outer Grover search `G₁` over threads `h : Fin m` using `f1LoopProg`.

## Main results

* `quantum_smgd_algorithm_short_segments`: Theorem 1 in the Sections 3–5 regime (`k_i < m`).
* `quantum_smgd_algorithm`: full **Theorem 1** for arbitrary GD
  shapes (`0 < m`, `0 < n`, no `k_i < m` restriction), solving SMGD with success probability
  `> 2 / 3` using at most `4000000000 * (Nat.log 2 (m * n * N + 2) + 1)^2 * √(m * n * N)` QRAM
  queries.
* `quantum_smgd_fig1_witness`, `quantum_smgd_long_segment_witness`: unconditional joint
  non-vacuity instantiations on Figure 1 (`figGD`, `figPattern`) and on a `k_i ≥ m` instance.
-/

public section

namespace Papers.arxiv_2603_16297

open Finset Real Cslib.Quantum

/-! ### Section 6 In-Segment Preprocessing and Outer Search `G₁` -/

section FullAlgorithm

/-- Flattened segment-string-offset position inside `sh` (cardinality equals `sh.size`). -/
abbrev FlatPos (sh : GDShape) : Type :=
  Σ i : Fin sh.numSegments, Fin (sh.seg i).card × Fin (sh.seg i).width

theorem card_flatPos (sh : GDShape) : Fintype.card (FlatPos sh) = sh.size := by
  rw [GDShape.size_eq_sum]
  simp [FlatPos]

/-- Bijection between `FlatPos sh` and `Fin sh.size`. -/
noncomputable def flatPosEquiv (sh : GDShape) : FlatPos sh ≃ Fin sh.size :=
  Fintype.equivFinOfCardEq (card_flatPos sh)

/-- Inner `G₃` test checking whether `P` matches inside segment `i`, string `s`, starting at
offset `a` for the flattened position `idx : Fin sh.size`. -/
noncomputable def inSegAtProg (sh : GDShape) {m : ℕ} (hm : 0 < m) (α : Type*) [Fintype α]
    (d_pre : ℕ) (idx : Fin sh.size) :
    QueryProg (InputAddr sh m) (CharVal α) (StrEqWork (CharVal α) d_pre m) :=
  let pos := (flatPosEquiv sh).symm idx
  let i := pos.1
  let s := pos.2.1
  let a := pos.2.2
  let ki := (sh.seg i).width
  stringEqProg d_pre hm
    (fun r => if h : a.val + r.val < ki then InputAddr.seg i s ⟨a.val + r.val, h⟩
      else InputAddr.pat r)
    (fun r => InputAddr.pat r)
    (fun _ => decide (a.val + m ≤ ki))
    (fun _ => !decide (a.val + m ≤ ki))

@[simp]
theorem queries_inSegAtProg (sh : GDShape) {m : ℕ} (hm : 0 < m) (α : Type*) [Fintype α]
    (d_pre : ℕ) (idx : Fin sh.size) :
    (inSegAtProg sh hm α d_pre idx).queries = 2 ^ d_pre * orRange m * 4 :=
  queries_stringEqProg _ _ _ _ _ _

/-- Boolean indicator of an in-segment match at flattened position `idx : Fin sh.size`. -/
noncomputable def inSegPredAt (sh : GDShape) {m : ℕ} {α : Type*} [DecidableEq α]
    (P : Fin m → α) (inst : GDInstance sh α) (idx : Fin sh.size) : Bool :=
  let pos := (flatPosEquiv sh).symm idx
  let i := pos.1
  let s := pos.2.1
  let a := pos.2.2
  if ha : a.val + m ≤ (sh.seg i).width then
    decide (∀ r : Fin m, inst i s ⟨a.val + r.val, by omega⟩ = P r)
  else
    false

theorem exists_inSegPredAt_iff (sh : GDShape) {m : ℕ} (hm : 0 < m)
    {α : Type*} [DecidableEq α] (P : Fin m → α) (inst : GDInstance sh α) :
    (∃ idx : Fin sh.size, inSegPredAt sh P inst idx = true) ↔
      HasInSegmentMatch (GDString.ofInstance sh inst) P := by
  constructor
  · rintro ⟨idx, hidx⟩
    unfold inSegPredAt at hidx
    dsimp only at hidx
    split_ifs at hidx with ha
    rw [decide_eq_true_eq] at hidx
    exact ⟨((flatPosEquiv sh).symm idx).1, ((flatPosEquiv sh).symm idx).2.1,
      ((flatPosEquiv sh).symm idx).2.2.val, ha, hidx⟩
  · rintro ⟨i, s, a, ha, hmatch⟩
    let i' : Fin sh.numSegments := i
    let s' : Fin (sh.seg i').card := s
    have ha' : a + m ≤ (sh.seg i').width := ha
    have ha_lt : a < (sh.seg i').width := by omega
    refine ⟨flatPosEquiv sh ⟨i', s', ⟨a, ha_lt⟩⟩, ?_⟩
    have hinv : (flatPosEquiv sh).symm (flatPosEquiv sh ⟨i', s', ⟨a, ha_lt⟩⟩) =
        ⟨i', s', ⟨a, ha_lt⟩⟩ := Equiv.symm_apply_apply _ _
    have hgen : ∀ (pos : FlatPos sh), pos = ⟨i', s', ⟨a, ha_lt⟩⟩ →
        (if h : pos.2.2.val + m ≤ (sh.seg pos.1).width then
          decide (∀ r : Fin m, inst pos.1 pos.2.1 ⟨pos.2.2.val + r.val, by omega⟩ = P r)
        else false) = true := by
      rintro pos rfl
      rw [dite_eq_left_of_eq_true (eq_true ha'), decide_eq_true_eq]
      exact hmatch
    exact hgen _ hinv

theorem inSegAtProg_computesAmp (sh : GDShape) {m : ℕ} (hm : 0 < m)
    {α : Type*} [Fintype α] [DecidableEq α]
    (d_pre : ℕ) (idx : Fin sh.size) (P : Fin m → α) (inst : GDInstance sh α) :
    ComputesAmp (inSegAtProg sh hm α d_pre idx) (inputMem sh P inst)
      (strEqInit hm d_pre) (strEqAcc d_pre m) (inSegPredAt sh P inst idx)
      (((3 : ℝ) / 4) ^ (2 ^ d_pre)) := by
  unfold inSegAtProg
  dsimp only
  let pos := (flatPosEquiv sh).symm idx
  let i := pos.1
  let s := pos.2.1
  let a := pos.2.2
  let ki := (sh.seg i).width
  have hbase := stringEqProg_computesAmp d_pre hm
    (fun r => if h : a.val + r.val < ki
      then (InputAddr.seg i s ⟨a.val + r.val, h⟩ : InputAddr sh m)
      else InputAddr.pat r)
    (fun r => InputAddr.pat r)
    (fun _ => decide (a.val + m ≤ ki))
    (fun _ => !decide (a.val + m ≤ ki))
    (inputMem sh P inst)
  have hpred :
      (!decide (∃ r : Fin m,
        ((!decide (a.val + m ≤ ki)) ||
          (decide (a.val + m ≤ ki) &&
            decide (inputMem sh P inst (if h : a.val + r.val < ki
                then InputAddr.seg i s ⟨a.val + r.val, h⟩ else InputAddr.pat r) ≠
              inputMem sh P inst (InputAddr.pat r)))) = true)) =
        inSegPredAt sh P inst idx := by
    apply Bool.eq_iff_iff.mpr
    unfold inSegPredAt
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, not_or, not_and, not_not]
    change (∀ r : Fin m, a.val + m ≤ ki ∧ _) ↔
      (if ha : a.val + m ≤ ki then decide (∀ r : Fin m, inst i s ⟨a.val + r.val, by omega⟩ = P r)
        else false) = true
    by_cases ha : a.val + m ≤ ki
    · rw [dite_eq_left_of_eq_true (eq_true ha), decide_eq_true_eq]
      constructor
      · intro hr r
        have hlt : a.val + r.val < ki := by omega
        have h := (hr r).2 ha
        simp only [hlt, ↓reduceDIte, inputMem_seg, inputMem_pat] at h
        exact encodeChar_injective h
      · intro hr r
        refine ⟨ha, fun _ => ?_⟩
        have hlt : a.val + r.val < ki := by omega
        simp only [hlt, ↓reduceDIte, inputMem_seg, inputMem_pat]
        exact congrArg encodeChar (hr r)
    · rw [dite_eq_right_of_eq_false (eq_false ha)]
      simp only [Bool.false_eq_true, iff_false, not_forall]
      exact ⟨⟨0, hm⟩, fun h => ha h.1⟩
  rw [hpred] at hbase
  exact hbase

/-- **Section 6 In-Segment Preprocessing Search (`inSegSMGDProg`)**: 4-stage (`2 ^ 2`) Grover
search over all `sh.size = N` segment-string-offset positions using `inSegAtProg`. -/
noncomputable def inSegSMGDProg (sh : GDShape) {m : ℕ} (hm : 0 < m) (hn : 0 < sh.numSegments)
    (α : Type*) [Fintype α] (d_pre : ℕ) :
    QueryProg (InputAddr sh m) (CharVal α)
      (SearchWork (StrEqWork (CharVal α) d_pre m) sh.size (IterTwiceWork 2 sh.size)) :=
  groverOrProg 2 (sh.size_pos hn)
    (muxCtrlPhaseProg (2 ^ d_pre * orRange m * 4)
      (fun idx => inSegAtProg sh hm α d_pre idx)
      (fun idx => queries_inSegAtProg sh hm α d_pre idx) (strEqAcc d_pre m))

@[simp]
theorem queries_inSegSMGDProg (sh : GDShape) {m : ℕ} (hm : 0 < m) (hn : 0 < sh.numSegments)
    (α : Type*) [Fintype α] (d_pre : ℕ) :
    (inSegSMGDProg sh hm hn α d_pre).queries = 32 * 2 ^ d_pre * orRange sh.size * orRange m := by
  rw [inSegSMGDProg, queries_groverOrProg, queries_muxCtrlPhaseProg]
  ring

/-- **Cross-Segment Outer Search `G₁` (`crossSegSMGDProg`)**: 4-stage (`2 ^ 2`) Grover search over
threads `h : Fin m` using `f1LoopProg` as its inner oracle. -/
noncomputable def crossSegSMGDProg (sh : GDShape) {m : ℕ} (hm : 0 < m)
    (α : Type*) [Fintype α] (d₂ d₃ : ℕ) :
    QueryProg (InputAddr sh m) (CharVal α)
      (SearchWork (LoopWork sh (CharVal α) d₂ d₃ sh.numSegments le_rfl) m (IterTwiceWork 2 m)) :=
  groverOrProg 2 hm
    (muxCtrlPhaseProg
      (∑ i : Fin sh.numSegments,
        48 * 2 ^ d₂ * 2 ^ d₃ * orRange (sh.seg i).card * orRange (sh.seg i).width)
      (fun h => f1LoopProg sh α h d₂ d₃)
      (fun h => queries_f1LoopProg sh α h d₂ d₃)
      (loopMatched sh (CharVal α) d₂ d₃ sh.numSegments le_rfl))

@[simp]
theorem queries_crossSegSMGDProg (sh : GDShape) {m : ℕ} (hm : 0 < m)
    (α : Type*) [Fintype α] (d₂ d₃ : ℕ) :
    (crossSegSMGDProg sh hm α d₂ d₃).queries =
      8 * orRange m * ∑ i : Fin sh.numSegments,
        48 * 2 ^ d₂ * 2 ^ d₃ * orRange (sh.seg i).card * orRange (sh.seg i).width := by
  rw [crossSegSMGDProg, queries_groverOrProg, queries_muxCtrlPhaseProg]
  ring

/-! ### Theorem 1 -/

/-- **Theorem 1 (Short-Segment Regime, Sections 3–5)**: under `∀ i, (sh.seg i).width < m`,
`crossSegSMGDProg` directly solves SMGD with success probability `> 2 / 3` using
`O(log²(m n N) * √(m n N))` QRAM queries. -/
theorem quantum_smgd_algorithm_short_segments {α : Type*} [Fintype α]
    {m : ℕ} (hm : 0 < m) (sh : GDShape) (hn : 0 < sh.numSegments)
    (hshort : ∀ i : Fin sh.numSegments, (sh.seg i).width < m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (ψ₀ : ValueState (Option (InputAddr sh m)) (CharVal α) W)
      (U : ℕ → ValueState (Option (InputAddr sh m)) (CharVal α) W →ₗᵢ[ℂ]
        ValueState (Option (InputAddr sh m)) (CharVal α) W)
      (accept : Finset (Option (InputAddr sh m) × CharVal α × W))
      (Q : ℕ),
      ‖ψ₀‖ = 1 ∧
      (∀ (P : Fin m → α) (inst : GDInstance sh α),
        (HasMatch (GDString.ofInstance sh inst) P →
          (2 : ℝ) / 3 < measureProb (runValue addStep U ψ₀ (extendZero (inputMem sh P inst)) Q)
            accept) ∧
        (¬ HasMatch (GDString.ofInstance sh inst) P →
          measureProb (runValue addStep U ψ₀ (extendZero (inputMem sh P inst)) Q) accept <
            (1 : ℝ) / 3)) ∧
      (Q : ℝ) ≤ 4000000000 * ((Nat.log 2 (m * sh.numSegments * sh.size + 2) + 1 : ℕ) : ℝ) ^ 2 *
        Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) := by
  classical
  have hN : 0 < sh.size := sh.size_pos hn
  let M₂ : ℕ := 49152 * m * sh.numSegments
  let d₂ : ℕ := ampDepth M₂
  let M₃ : ℕ := 786432 * m * sh.numSegments * sh.size * 2 ^ d₂
  let d₃ : ℕ := ampDepth M₃
  let prog := crossSegSMGDProg sh hm α d₂ d₃
  let initLoop := loopInit sh (CharVal α) d₂ d₃ sh.numSegments le_rfl
  let initW := groverOrInit hm 2 initLoop
  let accFn := groverOrAcc (W_in := LoopWork sh (CharVal α) d₂ d₃ sh.numSegments le_rfl) 2 m
  refine ⟨SearchWork (LoopWork sh (CharVal α) d₂ d₃ sh.numSegments le_rfl) m (IterTwiceWork 2 m),
    inferInstance, inferInstance, ket (none, 0, initW), prog.toRunStep,
    univ.filter (fun p => accFn p.2.2 = true), prog.queries, norm_ket _, ?_, ?_⟩
  · intro P inst
    let f : Fin m → Bool := fun h => (runThreads (GDString.ofInstance sh inst) P h).matched
    have hε_le : ∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i ≤ (1 : ℝ) / (4096 * m) := by
      have hM₂pos : 0 < M₂ := by dsimp [M₂]; positivity
      have hM₃pos : 0 < M₃ := by dsimp [M₃]; positivity
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hnR : (0 : ℝ) < sh.numSegments := Nat.cast_pos.mpr hn
      have hNR : (0 : ℝ) < sh.size := Nat.cast_pos.mpr hN
      have h1 : 6 * (sh.numSegments : ℝ) * ((3 : ℝ) / 4) ^ (2 ^ d₂) ≤ 1 / (8192 * (m : ℝ)) := by
        calc
          6 * (sh.numSegments : ℝ) * ((3 : ℝ) / 4) ^ (2 ^ d₂)
            ≤ 6 * (sh.numSegments : ℝ) * (M₂ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (three_fourths_pow_two_pow_ampDepth_le hM₂pos)
                (by positivity)
          _ = 1 / (8192 * (m : ℝ)) := by
              dsimp [M₂]; push_cast; field_simp [hmR.ne', hnR.ne']; norm_num
      have h2 :
          96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * ((3 : ℝ) / 4) ^ (2 ^ d₃) ≤
            1 / (8192 * (m : ℝ)) := by
        calc
          96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * ((3 : ℝ) / 4) ^ (2 ^ d₃)
            ≤ 96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * (M₃ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (three_fourths_pow_two_pow_ampDepth_le hM₃pos)
                (by positivity)
          _ = 1 / (8192 * (m : ℝ)) := by
              dsimp [M₃]; push_cast
              have h2ne : ((2 : ℝ) ^ d₂) ≠ 0 := by positivity
              field_simp [hmR.ne', hnR.ne', hNR.ne', h2ne]; norm_num
      have hsum_half : 1 / (8192 * (m : ℝ)) + 1 / (8192 * (m : ℝ)) = 1 / (4096 * (m : ℝ)) := by
        field_simp [hmR.ne']; norm_num
      linarith [sum_segStepErr_le sh d₂ d₃, hsum_half]
    have hamp := groverOrProg_muxCtrlPhase_computesAmp 2 hm
      (∑ i : Fin sh.numSegments,
        48 * 2 ^ d₂ * 2 ^ d₃ * orRange (sh.seg i).card * orRange (sh.seg i).width)
      (fun h => f1LoopProg sh α h d₂ d₃) (fun h => queries_f1LoopProg sh α h d₂ d₃)
      (loopMatched sh (CharVal α) d₂ d₃ sh.numSegments le_rfl) (inputMem sh P inst) initLoop f
      (Finset.sum_nonneg fun i _ => segStepErr_nonneg sh d₂ d₃ i)
      (fun h => f1LoopProg_computesAmp sh hm P inst h d₂ d₃)
    have herr_total :
        ((3 : ℝ) / 4) ^ (2 ^ 2) +
          ((2 ^ 2 * orRange m : ℕ) : ℝ) * (2 * ∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i) ≤
            (1 : ℝ) / 2 := by
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hor : (orRange m : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast orRange_le_eight_mul hm
      have hhyb :
          ((2 ^ 2 * orRange m : ℕ) : ℝ) * (2 * ∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i) ≤
            (1 : ℝ) / 64 := by
        calc
          ((2 ^ 2 * orRange m : ℕ) : ℝ) * (2 * ∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i)
            ≤ (4 * (8 * (m : ℝ))) * (2 * (1 / (4096 * (m : ℝ)))) := by
              push_cast
              exact mul_le_mul (by linarith) (by linarith)
                (mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun i _ => segStepErr_nonneg sh d₂ d₃ i))
                (by positivity)
          _ = 1 / 64 := by field_simp [hmR.ne']; norm_num
      have hpow : ((3 : ℝ) / 4) ^ (2 ^ 2) = 81 / 256 := by norm_num
      linarith
    have hamp' : ComputesAmp prog (inputMem sh P inst) initW accFn
        (decide (∃ h : Fin m, f h = true)) ((1 : ℝ) / 2) :=
      hamp.trans herr_total
    have hmatch_iff : (∃ h : Fin m, f h = true) ↔ HasMatch (GDString.ofInstance sh inst) P := by
      rw [hasMatch_iff_exists_f1 _ hm P]
      exact exists_congr fun h =>
        runThreads_matched_iff_f1 (GDString.ofInstance sh inst) hm P hshort h
    constructor
    · intro hmatch
      have htrue : decide (∃ h : Fin m, f h = true) = true :=
        decide_eq_true (hmatch_iff.mpr hmatch)
      rw [htrue] at hamp'
      have hp := hamp'.measureProb_true
      rw [QueryProg.eval_eq_runValue] at hp
      linarith
    · intro hnmatch
      have hfalse : decide (∃ h : Fin m, f h = true) = false :=
        decide_eq_false (fun hx => hnmatch (hmatch_iff.mp hx))
      rw [hfalse] at hamp'
      have hp := hamp'.measureProb_false
      rw [QueryProg.eval_eq_runValue] at hp
      linarith
  · set B := m * sh.numSegments * sh.size + 2
    set L := Nat.log 2 B + 1
    have hM₂_le : M₂ ≤ 2 ^ 16 * B := by
      have h1 : m * sh.numSegments ≤ m * sh.numSegments * sh.size := Nat.le_mul_of_pos_right _ hN
      calc
        M₂ = 49152 * (m * sh.numSegments) := by dsimp [M₂]; ring
        _ ≤ 2 ^ 16 * (m * sh.numSegments * sh.size) := Nat.mul_le_mul (by norm_num) h1
        _ ≤ 2 ^ 16 * B := Nat.mul_le_mul_left _ (by dsimp [B]; omega)
    have hd₂_le : 2 ^ d₂ ≤ 108 * L := by
      have h1 : 2 ^ d₂ ≤ 6 * (Nat.log 2 M₂ + 1) := two_pow_ampDepth_le M₂
      have h2 := nat_log_le_mul_of_le_pow hM₂_le
      omega
    have hM₃_le : M₃ ≤ 2 ^ 27 * B * L := by
      have h1 : m * sh.numSegments * sh.size ≤ B := by dsimp [B]; omega
      calc
        M₃ = 786432 * (m * sh.numSegments * sh.size) * 2 ^ d₂ := by dsimp [M₃]; ring
        _ ≤ 786432 * B * (108 * L) := Nat.mul_le_mul (Nat.mul_le_mul_left 786432 h1) hd₂_le
        _ = 84934656 * B * L := by ring
        _ ≤ 2 ^ 27 * B * L := by
            have : 84934656 ≤ 2 ^ 27 := by norm_num
            exact Nat.mul_le_mul_right L (Nat.mul_le_mul_right B this)
    have hd₃_le : 2 ^ d₃ ≤ 186 * L := by
      have h1 : 2 ^ d₃ ≤ 6 * (Nat.log 2 M₃ + 1) := two_pow_ampDepth_le M₃
      have h2 := nat_log_le_mul_of_le_pow_mul (le_refl L) hM₃_le
      omega
    have hd₂R : ((2 ^ d₂ : ℕ) : ℝ) ≤ 108 * (L : ℝ) := by exact_mod_cast hd₂_le
    have hd₃R : ((2 ^ d₃ : ℕ) : ℝ) ≤ 186 * (L : ℝ) := by exact_mod_cast hd₃_le
    have hloop := queries_f1LoopProg_le sh α ⟨0, hm⟩ d₂ d₃
    rw [queries_f1LoopProg] at hloop
    have hprod :
        (prog.queries : ℝ) ≤
          196608 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) *
            Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) := by
      have hm_or := orRange_le_eight_sqrt hm
      have hcs := sqrt_mul_sum_sqrt_segment_size_le_shape m sh
      calc
        (prog.queries : ℝ)
          = 8 * (orRange m : ℝ) *
              ((∑ i : Fin sh.numSegments,
                48 * 2 ^ d₂ * 2 ^ d₃ * orRange (sh.seg i).card * orRange (sh.seg i).width : ℕ) :
                  ℝ) := by
            simp only [prog, queries_crossSegSMGDProg]; push_cast; ring
        _ ≤ (8 * (8 * Real.sqrt m)) *
              (3072 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) *
                ∑ i : Fin sh.numSegments,
                  Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width)) :=
            mul_le_mul (by linarith) hloop (Nat.cast_nonneg _) (by positivity)
        _ = 196608 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) *
              (Real.sqrt m * ∑ i : Fin sh.numSegments,
                Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width)) := by ring
        _ ≤ 196608 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) *
              Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
    have hcoeff :
        196608 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) ≤ 4000000000 * (L : ℝ) ^ 2 := by
      calc
        196608 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ)
          ≤ 196608 * (108 * (L : ℝ)) * (186 * (L : ℝ)) := by gcongr
        _ = 3949461504 * (L : ℝ) ^ 2 := by ring
        _ ≤ 4000000000 * (L : ℝ) ^ 2 := by gcongr; norm_num
    exact hprod.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))

/-- **Theorem 1 (`\label{thm:main-quantum-algo}`, full general case via Section 6)**:
For every finite alphabet `α`, every non-empty pattern length `m > 0`, and every GD shape `sh` with
`n > 0` segments (with **no** `k_i < m` restriction), there is an input-independent unitary
Word-QRAM algorithm (`Cslib.Quantum.runValue Cslib.Quantum.addStep`) that decides `HasMatch T P`
(Problem 1) with success probability `> 2 / 3` using at most
`4000000000 * (Nat.log 2 (m * n * N + 2) + 1)^2 * √(m * n * N)` QRAM queries. -/
theorem quantum_smgd_algorithm {α : Type*} [Fintype α]
    {m : ℕ} (hm : 0 < m) (sh : GDShape) (hn : 0 < sh.numSegments) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (ψ₀ : ValueState (Option (InputAddr sh m)) (CharVal α) W)
      (U : ℕ → ValueState (Option (InputAddr sh m)) (CharVal α) W →ₗᵢ[ℂ]
        ValueState (Option (InputAddr sh m)) (CharVal α) W)
      (accept : Finset (Option (InputAddr sh m) × CharVal α × W))
      (Q : ℕ),
      ‖ψ₀‖ = 1 ∧
      (∀ (P : Fin m → α) (inst : GDInstance sh α),
        (HasMatch (GDString.ofInstance sh inst) P →
          (2 : ℝ) / 3 < measureProb (runValue addStep U ψ₀ (extendZero (inputMem sh P inst)) Q)
            accept) ∧
        (¬ HasMatch (GDString.ofInstance sh inst) P →
          measureProb (runValue addStep U ψ₀ (extendZero (inputMem sh P inst)) Q) accept <
            (1 : ℝ) / 3)) ∧
      (Q : ℝ) ≤ 4000000000 * ((Nat.log 2 (m * sh.numSegments * sh.size + 2) + 1 : ℕ) : ℝ) ^ 2 *
        Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) := by
  classical
  have hN : 0 < sh.size := sh.size_pos hn
  let M_pre : ℕ := 4096 * sh.size
  let d_pre : ℕ := ampDepth M_pre
  let M₂ : ℕ := 49152 * m * sh.numSegments
  let d₂ : ℕ := ampDepth M₂
  let M₃ : ℕ := 786432 * m * sh.numSegments * sh.size * 2 ^ d₂
  let d₃ : ℕ := ampDepth M₃
  let P₁ := inSegSMGDProg sh hm hn α d_pre
  let P₂ := crossSegSMGDProg sh hm α d₂ d₃
  let prog := orCombineProg P₁ P₂
  let init₁ := strEqInit (V := CharVal α) hm d_pre
  let init₂ := loopInit sh (CharVal α) d₂ d₃ sh.numSegments le_rfl
  let initPair := (groverOrInit hN 2 init₁, groverOrInit hm 2 init₂)
  let acc₁ := groverOrAcc (W_in := StrEqWork (CharVal α) d_pre m) 2 sh.size
  let acc₂ := groverOrAcc (W_in := LoopWork sh (CharVal α) d₂ d₃ sh.numSegments le_rfl) 2 m
  refine ⟨_, inferInstance, inferInstance, ket (none, 0, initPair), prog.toRunStep,
    orCombineAccept acc₁ acc₂, prog.queries, norm_ket _, ?_, ?_⟩
  · intro P inst
    let f₁ : Fin sh.size → Bool := inSegPredAt sh P inst
    let f₂ : Fin m → Bool := fun h => (runThreads (GDString.ofInstance sh inst) P h).matched
    have hη₁ :
        ‖P₁.eval (inputMem sh P inst) (ket (none, 0, groverOrInit hN 2 init₁)) -
            embedParkedState init₁
              (run (iterTwiceAlg 2 sh.size) (iterTwiceInit 2 sh.size) f₁
                (2 ^ 2 * orRange sh.size))‖ ≤ (1 : ℝ) / 64 := by
      have hdist := groverOrProg_muxCtrlPhase_norm_sub_ideal 2 hN (2 ^ d_pre * orRange m * 4)
        (fun idx => inSegAtProg sh hm α d_pre idx)
        (fun idx => queries_inSegAtProg sh hm α d_pre idx)
        (strEqAcc d_pre m) (inputMem sh P inst) init₁ f₁ (by positivity)
        (fun idx => inSegAtProg_computesAmp sh hm d_pre idx P inst)
      have hNR : (0 : ℝ) < sh.size := Nat.cast_pos.mpr hN
      have horN : (orRange sh.size : ℝ) ≤ 8 * (sh.size : ℝ) := by
        exact_mod_cast orRange_le_eight_mul hN
      have hMpre_pos : 0 < M_pre := by dsimp [M_pre]; positivity
      have hpow : ((3 : ℝ) / 4) ^ (2 ^ d_pre) ≤ (M_pre : ℝ)⁻¹ :=
        three_fourths_pow_two_pow_ampDepth_le hMpre_pos
      have hle : ((2 ^ 2 * orRange sh.size : ℕ) : ℝ) * (2 * ((3 : ℝ) / 4) ^ (2 ^ d_pre)) ≤
          (1 : ℝ) / 64 := by
        calc
          ((2 ^ 2 * orRange sh.size : ℕ) : ℝ) * (2 * ((3 : ℝ) / 4) ^ (2 ^ d_pre))
            ≤ (4 * (8 * (sh.size : ℝ))) * (2 * (M_pre : ℝ)⁻¹) := by
              push_cast
              exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          _ = 1 / 64 := by dsimp [M_pre]; push_cast; field_simp [hNR.ne']; norm_num
      exact hdist.trans hle
    have hη₂ :
        ‖P₂.eval (inputMem sh P inst) (ket (none, 0, groverOrInit hm 2 init₂)) -
            embedParkedState init₂
              (run (iterTwiceAlg 2 m) (iterTwiceInit 2 m) f₂ (2 ^ 2 * orRange m))‖ ≤
          (1 : ℝ) / 64 := by
      have hdist := groverOrProg_muxCtrlPhase_norm_sub_ideal 2 hm
        (∑ i : Fin sh.numSegments,
          48 * 2 ^ d₂ * 2 ^ d₃ * orRange (sh.seg i).card * orRange (sh.seg i).width)
        (fun h => f1LoopProg sh α h d₂ d₃) (fun h => queries_f1LoopProg sh α h d₂ d₃)
        (loopMatched sh (CharVal α) d₂ d₃ sh.numSegments le_rfl) (inputMem sh P inst) init₂ f₂
        (Finset.sum_nonneg fun i _ => segStepErr_nonneg sh d₂ d₃ i)
        (fun h => f1LoopProg_computesAmp sh hm P inst h d₂ d₃)
      have hM₂pos : 0 < M₂ := by dsimp [M₂]; positivity
      have hM₃pos : 0 < M₃ := by dsimp [M₃]; positivity
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hnR : (0 : ℝ) < sh.numSegments := Nat.cast_pos.mpr hn
      have hNR : (0 : ℝ) < sh.size := Nat.cast_pos.mpr hN
      have hε_le : ∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i ≤ (1 : ℝ) / (4096 * m) := by
        have h1 : 6 * (sh.numSegments : ℝ) * ((3 : ℝ) / 4) ^ (2 ^ d₂) ≤ 1 / (8192 * (m : ℝ)) := by
          calc
            6 * (sh.numSegments : ℝ) * ((3 : ℝ) / 4) ^ (2 ^ d₂)
              ≤ 6 * (sh.numSegments : ℝ) * (M₂ : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left (three_fourths_pow_two_pow_ampDepth_le hM₂pos)
                  (by positivity)
            _ = 1 / (8192 * (m : ℝ)) := by
                dsimp [M₂]; push_cast; field_simp [hmR.ne', hnR.ne']; norm_num
        have h2 :
            96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * ((3 : ℝ) / 4) ^ (2 ^ d₃) ≤
              1 / (8192 * (m : ℝ)) := by
          calc
            96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * ((3 : ℝ) / 4) ^ (2 ^ d₃)
              ≤ 96 * (sh.numSegments : ℝ) * sh.size * (2 ^ d₂ : ℕ) * (M₃ : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left (three_fourths_pow_two_pow_ampDepth_le hM₃pos)
                  (by positivity)
            _ = 1 / (8192 * (m : ℝ)) := by
                dsimp [M₃]; push_cast
                have h2ne : ((2 : ℝ) ^ d₂) ≠ 0 := by positivity
                field_simp [hmR.ne', hnR.ne', hNR.ne', h2ne]; norm_num
        have hsum_half : 1 / (8192 * (m : ℝ)) + 1 / (8192 * (m : ℝ)) = 1 / (4096 * (m : ℝ)) := by
          field_simp [hmR.ne']; norm_num
        linarith [sum_segStepErr_le sh d₂ d₃, hsum_half]
      have horM : (orRange m : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast orRange_le_eight_mul hm
      have hle :
          ((2 ^ 2 * orRange m : ℕ) : ℝ) * (2 * ∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i) ≤
            (1 : ℝ) / 64 := by
        calc
          ((2 ^ 2 * orRange m : ℕ) : ℝ) * (2 * ∑ i : Fin sh.numSegments, segStepErr sh d₂ d₃ i)
            ≤ (4 * (8 * (m : ℝ))) * (2 * (1 / (4096 * (m : ℝ)))) := by
              push_cast
              exact mul_le_mul (by linarith) (by linarith)
                (mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun i _ => segStepErr_nonneg sh d₂ d₃ i))
                (by positivity)
          _ = 1 / 64 := by field_simp [hmR.ne']; norm_num
      exact hdist.trans hle
    have hor := abs_measureProb_orCombine_grover_sub_le hN hm _ _ (inputMem sh P inst)
      init₁ init₂ f₁ f₂ hη₁ hη₂
    rw [QueryProg.eval_eq_runValue] at hor
    set p_act := measureProb
      (runValue addStep prog.toRunStep (ket (none, 0, initPair)) (extendZero (inputMem sh P inst))
        prog.queries) (orCombineAccept acc₁ acc₂)
    set p₁ := measureProb
      (run (iterTwiceAlg 2 sh.size) (iterTwiceInit 2 sh.size) f₁ (2 ^ 2 * orRange sh.size))
      (iterTwiceAccept 2 sh.size)
    set p₂ := measureProb
      (run (iterTwiceAlg 2 m) (iterTwiceInit 2 m) f₂ (2 ^ 2 * orRange m))
      (iterTwiceAccept 2 m)
    have hp₁_le : p₁ ≤ 1 := by
      have h := measureProb_le_measureProb_univ
        (run (iterTwiceAlg 2 sh.size) (iterTwiceInit 2 sh.size) f₁ (2 ^ 2 * orRange sh.size))
        (iterTwiceAccept 2 sh.size)
      rwa [measureProb_univ, norm_run, norm_iterTwiceInit 2 hN, one_pow] at h
    have hp₂_le : p₂ ≤ 1 := by
      have h := measureProb_le_measureProb_univ
        (run (iterTwiceAlg 2 m) (iterTwiceInit 2 m) f₂ (2 ^ 2 * orRange m))
        (iterTwiceAccept 2 m)
      rwa [measureProb_univ, norm_run, norm_iterTwiceInit 2 hm, one_pow] at h
    have hp₁_nn : 0 ≤ p₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp₂_nn : 0 ≤ p₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb₁ := iterTwice_prob_bounds 2 hN f₁
    have hb₂ := iterTwice_prob_bounds 2 hm f₂
    have hor_abs : |p_act - (1 - (1 - p₁) * (1 - p₂))| ≤ (1 : ℝ) / 16 := by
      have h16 : 2 * ((1 : ℝ) / 64 + 1 / 64) = 1 / 16 := by norm_num
      dsimp only [p_act, prog, P₁, P₂, initPair, acc₁, acc₂]
      unfold inSegSMGDProg crossSegSMGDProg
      convert hor.trans_eq h16
    rcases abs_le.mp hor_abs with ⟨hor_lo, hor_hi⟩
    constructor
    · intro hmatch
      rw [hasMatch_iff_inSegment_or_exists_thread _ hm P,
        ← exists_inSegPredAt_iff sh hm P inst] at hmatch
      have hprod_le : (1 - p₁) * (1 - p₂) ≤ ((9 : ℝ) / 16) ^ (2 ^ 2) := by
        rcases hmatch with hf₁ | hf₂
        · have hb1' : 1 - ((9 : ℝ) / 16) ^ (2 ^ 2) ≤ p₁ := hb₁.1 hf₁
          have h1 : 1 - p₁ ≤ ((9 : ℝ) / 16) ^ (2 ^ 2) := by linarith
          have h2 : 1 - p₂ ≤ 1 := by linarith
          nlinarith
        · have hb2' : 1 - ((9 : ℝ) / 16) ^ (2 ^ 2) ≤ p₂ := hb₂.1 hf₂
          have h1 : 1 - p₁ ≤ 1 := by linarith
          have h2 : 1 - p₂ ≤ ((9 : ℝ) / 16) ^ (2 ^ 2) := by linarith
          nlinarith
      have hpow9 : ((9 : ℝ) / 16) ^ (2 ^ 2) = 6561 / 65536 := by norm_num
      linarith
    · intro hnmatch
      rw [hasMatch_iff_inSegment_or_exists_thread _ hm P,
        ← exists_inSegPredAt_iff sh hm P inst, not_or] at hnmatch
      have hall₁ : ∀ idx : Fin sh.size, f₁ idx = false := fun idx => by
        cases h : f₁ idx with
        | false => rfl
        | true => exact absurd ⟨idx, h⟩ hnmatch.1
      have hall₂ : ∀ h : Fin m, f₂ h = false := fun h => by
        cases hf : f₂ h with
        | false => rfl
        | true => exact absurd ⟨h, hf⟩ hnmatch.2
      have hp10 : p₁ = 0 := hb₁.2 hall₁
      have hp20 : p₂ = 0 := hb₂.2 hall₂
      rw [hp10, hp20] at hor_hi
      linarith
  · set B := m * sh.numSegments * sh.size + 2
    set L := Nat.log 2 B + 1
    have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    have hMpre_le : M_pre ≤ 2 ^ 12 * B := by
      have h1 : sh.size ≤ m * sh.numSegments * sh.size :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hn)
      dsimp [M_pre, B]; omega
    have hdpre_le : 2 ^ d_pre ≤ 84 * L := by
      have h1 : 2 ^ d_pre ≤ 6 * (Nat.log 2 M_pre + 1) := two_pow_ampDepth_le M_pre
      have h2 := nat_log_le_mul_of_le_pow hMpre_le
      omega
    have hM₂_le : M₂ ≤ 2 ^ 16 * B := by
      have h1 : m * sh.numSegments ≤ m * sh.numSegments * sh.size := Nat.le_mul_of_pos_right _ hN
      calc
        M₂ = 49152 * (m * sh.numSegments) := by dsimp [M₂]; ring
        _ ≤ 2 ^ 16 * (m * sh.numSegments * sh.size) := Nat.mul_le_mul (by norm_num) h1
        _ ≤ 2 ^ 16 * B := Nat.mul_le_mul_left _ (by dsimp [B]; omega)
    have hd₂_le : 2 ^ d₂ ≤ 108 * L := by
      have h1 : 2 ^ d₂ ≤ 6 * (Nat.log 2 M₂ + 1) := two_pow_ampDepth_le M₂
      have h2 := nat_log_le_mul_of_le_pow hM₂_le
      omega
    have hM₃_le : M₃ ≤ 2 ^ 27 * B * L := by
      have h1 : m * sh.numSegments * sh.size ≤ B := by dsimp [B]; omega
      calc
        M₃ = 786432 * (m * sh.numSegments * sh.size) * 2 ^ d₂ := by dsimp [M₃]; ring
        _ ≤ 786432 * B * (108 * L) := Nat.mul_le_mul (Nat.mul_le_mul_left 786432 h1) hd₂_le
        _ = 84934656 * B * L := by ring
        _ ≤ 2 ^ 27 * B * L := by
            have : 84934656 ≤ 2 ^ 27 := by norm_num
            exact Nat.mul_le_mul_right L (Nat.mul_le_mul_right B this)
    have hd₃_le : 2 ^ d₃ ≤ 186 * L := by
      have h1 : 2 ^ d₃ ≤ 6 * (Nat.log 2 M₃ + 1) := two_pow_ampDepth_le M₃
      have h2 := nat_log_le_mul_of_le_pow_mul (le_refl L) hM₃_le
      omega
    have hP₁ : (P₁.queries : ℝ) ≤ 172032 * (L : ℝ) ^ 2 *
        Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) := by
      have horN := orRange_le_eight_sqrt hN
      have horm := orRange_le_eight_sqrt hm
      have hdpreR : ((2 ^ d_pre : ℕ) : ℝ) ≤ 84 * (L : ℝ) := by exact_mod_cast hdpre_le
      have hL_le_sq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
        nlinarith
      have hsqrt_le : Real.sqrt (sh.size : ℝ) * Real.sqrt (m : ℝ) ≤
          Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have hn1 : (1 : ℝ) ≤ sh.numSegments := by exact_mod_cast hn
        have hms : (0 : ℝ) ≤ (m : ℝ) * sh.size := by positivity
        nlinarith
      have hstep : (P₁.queries : ℝ) ≤
          2048 * ((2 ^ d_pre : ℕ) : ℝ) * (Real.sqrt sh.size * Real.sqrt m) := by
        calc
          (P₁.queries : ℝ)
            = 32 * ((2 ^ d_pre : ℕ) : ℝ) * ((orRange sh.size : ℝ) * (orRange m : ℝ)) := by
              simp only [P₁, queries_inSegSMGDProg]; push_cast; ring
          _ ≤ 32 * ((2 ^ d_pre : ℕ) : ℝ) * ((8 * Real.sqrt sh.size) * (8 * Real.sqrt m)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul horN horm (Nat.cast_nonneg _) (by positivity)) (by positivity)
          _ = 2048 * ((2 ^ d_pre : ℕ) : ℝ) * (Real.sqrt sh.size * Real.sqrt m) := by ring
      have hstep2 : 2048 * ((2 ^ d_pre : ℕ) : ℝ) ≤ 172032 * (L : ℝ) ^ 2 := by
        calc
          2048 * ((2 ^ d_pre : ℕ) : ℝ) ≤ 2048 * (84 * (L : ℝ)) := by gcongr
          _ = 172032 * (L : ℝ) := by ring
          _ ≤ 172032 * (L : ℝ) ^ 2 := by gcongr
      calc
        (P₁.queries : ℝ)
          ≤ 2048 * ((2 ^ d_pre : ℕ) : ℝ) * (Real.sqrt sh.size * Real.sqrt m) := hstep
        _ ≤ 2048 * ((2 ^ d_pre : ℕ) : ℝ) * Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ ≤ 172032 * (L : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) :=
            mul_le_mul_of_nonneg_right hstep2 (Real.sqrt_nonneg _)
    have hP₂ : (P₂.queries : ℝ) ≤ 3950000000 * (L : ℝ) ^ 2 *
        Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) := by
      have hd₂R : ((2 ^ d₂ : ℕ) : ℝ) ≤ 108 * (L : ℝ) := by exact_mod_cast hd₂_le
      have hd₃R : ((2 ^ d₃ : ℕ) : ℝ) ≤ 186 * (L : ℝ) := by exact_mod_cast hd₃_le
      have hloop := queries_f1LoopProg_le sh α ⟨0, hm⟩ d₂ d₃
      rw [queries_f1LoopProg] at hloop
      have hm_or := orRange_le_eight_sqrt hm
      have hcs := sqrt_mul_sum_sqrt_segment_size_le_shape m sh
      have hprod :
          (P₂.queries : ℝ) ≤
            196608 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) *
              Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) := by
        calc
          (P₂.queries : ℝ)
            = 8 * (orRange m : ℝ) *
                ((∑ i : Fin sh.numSegments,
                  48 * 2 ^ d₂ * 2 ^ d₃ * orRange (sh.seg i).card * orRange (sh.seg i).width : ℕ) :
                    ℝ) := by
              simp only [P₂, queries_crossSegSMGDProg]; push_cast; ring
          _ ≤ (8 * (8 * Real.sqrt m)) *
                (3072 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) *
                  ∑ i : Fin sh.numSegments,
                    Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width)) :=
              mul_le_mul (by linarith) hloop (Nat.cast_nonneg _) (by positivity)
          _ = 196608 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) *
                (Real.sqrt m * ∑ i : Fin sh.numSegments,
                  Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width)) := by ring
          _ ≤ 196608 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) *
                Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
      have hcoeff :
          196608 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ) ≤ 3950000000 * (L : ℝ) ^ 2 := by
        calc
          196608 * ((2 ^ d₂ : ℕ) : ℝ) * ((2 ^ d₃ : ℕ) : ℝ)
            ≤ 196608 * (108 * (L : ℝ)) * (186 * (L : ℝ)) := by gcongr
          _ = 3949461504 * (L : ℝ) ^ 2 := by ring
          _ ≤ 3950000000 * (L : ℝ) ^ 2 := by gcongr; norm_num
      exact hprod.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
    have htotal : (prog.queries : ℝ) = (P₁.queries : ℝ) + (P₂.queries : ℝ) := by
      simp only [prog, queries_orCombineProg, Nat.cast_add]
    rw [htotal]
    have hnn : (0 : ℝ) ≤ (L : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) := by
      positivity
    linarith

/-! ### Unconditional Joint Non-Vacuity Witnesses -/

/-- Non-vacuity witness instantiating `quantum_smgd_algorithm` on the concrete Figure 1 DNA
instance (`figGD`, `figPattern`, `n = 5`, `m = 7`, `N = 42`, cross-segment match). -/
theorem quantum_smgd_fig1_witness :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (ψ₀ : ValueState (Option (InputAddr figGD.shape 7)) (CharVal (Fin 4)) W)
      (U : ℕ → ValueState (Option (InputAddr figGD.shape 7)) (CharVal (Fin 4)) W →ₗᵢ[ℂ]
        ValueState (Option (InputAddr figGD.shape 7)) (CharVal (Fin 4)) W)
      (accept : Finset (Option (InputAddr figGD.shape 7) × CharVal (Fin 4) × W))
      (Q : ℕ),
      ‖ψ₀‖ = 1 ∧
      (2 : ℝ) / 3 < measureProb
        (runValue addStep U ψ₀ (extendZero (inputMem figGD.shape figPattern figGD.toInstance)) Q)
        accept ∧
      (Q : ℝ) ≤ 4000000000 * ((Nat.log 2 (7 * 5 * 42 + 2) + 1 : ℕ) : ℝ) ^ 2 *
        Real.sqrt ((7 : ℝ) * 5 * 42) := by
  obtain ⟨W, hF, hD, ψ₀, U, accept, Q, hnorm, hprob, hQ⟩ :=
    quantum_smgd_algorithm (α := Fin 4) (m := 7) (by decide) figGD.shape (by decide)
  have hfig := figGD_witness
  have hmatch : HasMatch (GDString.ofInstance figGD.shape figGD.toInstance) figPattern := by
    rw [GDString.ofInstance_toInstance]
    exact hfig.2.2.2.2.2.1
  have hn5 : figGD.shape.numSegments = 5 := hfig.1
  have hN42 : figGD.shape.size = 42 := hfig.2.2.1
  refine ⟨W, hF, hD, ψ₀, U, accept, Q, hnorm, (hprob figPattern figGD.toInstance).1 hmatch, ?_⟩
  simpa only [hn5, hN42, Nat.cast_ofNat] using hQ

/-- Non-vacuity witness for the general Section 6 regime (`k_i ≥ m`): a 1-segment GD string of
width `k₁ = 4 ≥ 2 = m` containing `P = [false, true]` inside a single string, together with a
non-matching pattern `P' = [false, false]` on the same shape. -/
theorem quantum_smgd_long_segment_witness :
    let sh : GDShape :=
      { numSegments := 1
        seg := fun _ => ⟨4, 2, by decide, by decide⟩ }
    let inst : GDInstance sh Bool := fun _ s c =>
      match s.val, c.val with
      | 0, _ => true
      | _, 0 => true
      | _, 1 => false
      | _, 2 => true
      | _, _ => true
    let P_yes : Fin 2 → Bool := ![false, true]
    let P_no : Fin 2 → Bool := ![false, false]
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (ψ₀ : ValueState (Option (InputAddr sh 2)) (CharVal Bool) W)
      (U : ℕ → ValueState (Option (InputAddr sh 2)) (CharVal Bool) W →ₗᵢ[ℂ]
        ValueState (Option (InputAddr sh 2)) (CharVal Bool) W)
      (accept : Finset (Option (InputAddr sh 2) × CharVal Bool × W))
      (Q : ℕ),
      ‖ψ₀‖ = 1 ∧
      2 ≤ (sh.seg ⟨0, by decide⟩).width ∧
      (2 : ℝ) / 3 < measureProb
        (runValue addStep U ψ₀ (extendZero (inputMem sh P_yes inst)) Q) accept ∧
      measureProb
        (runValue addStep U ψ₀ (extendZero (inputMem sh P_no inst)) Q) accept < (1 : ℝ) / 3 := by
  intro sh inst P_yes P_no
  obtain ⟨W, hF, hD, ψ₀, U, accept, Q, hnorm, hprob, _⟩ :=
    quantum_smgd_algorithm (α := Bool) (m := 2) (by decide) sh (by decide)
  have hyes : HasMatch (GDString.ofInstance sh inst) P_yes := by
    refine (hasMatch_iff_inSegment_or_crossSegment _ (by decide) P_yes).mpr (Or.inl ?_)
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, 1, by decide, fun r => ?_⟩
    fin_cases r <;> rfl
  have hno : ¬ HasMatch (GDString.ofInstance sh inst) P_no := by
    rw [hasMatch_iff_inSegment_or_exists_thread _ (by decide) P_no]
    rintro (⟨i, s, a, ha, hmatch⟩ | ⟨h, hm⟩)
    · fin_cases i
      have ha4 : a + 2 ≤ 4 := ha
      have hsh4 : (sh.seg ⟨0, by decide⟩).width = 4 := rfl
      fin_cases s
      · have h0 := hmatch ⟨0, by decide⟩
        change inst ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨a, by omega⟩ = P_no ⟨0, by decide⟩ at h0
        dsimp [inst, P_no] at h0
        exact Bool.noConfusion h0
      · have h0 := hmatch ⟨0, by decide⟩
        have h1 := hmatch ⟨1, by decide⟩
        change inst ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨a, by omega⟩ = P_no ⟨0, by decide⟩ at h0
        change inst ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨a + 1, by omega⟩ = P_no ⟨1, by decide⟩ at h1
        have ha_le : a ≤ 2 := by omega
        interval_cases a <;>
          (dsimp [inst, P_no] at h0 h1;
            first | exact Bool.noConfusion h0 | exact Bool.noConfusion h1)
    · have hf : (runThreads (GDString.ofInstance sh inst) P_no h).matched = false := by
        fin_cases h <;> decide
      rw [hf] at hm
      exact Bool.noConfusion hm
  exact ⟨W, hF, hD, ψ₀, U, accept, Q, hnorm, by decide,
    (hprob P_yes inst).1 hyes, (hprob P_no inst).2 hno⟩

end FullAlgorithm

end Papers.arxiv_2603_16297
