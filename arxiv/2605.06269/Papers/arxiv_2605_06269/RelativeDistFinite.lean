module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Mathew, Saina Sunny, "Edit Distance
   of Finite-Valued Transducers", arXiv:2605.06269, https://arxiv.org/abs/2605.06269. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06269.PartitionProd
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max

/-!
# Claim `claim:connected`, Condensation Paths, Claim `claim:distclaim`, and Lemma `lem:compreldis`

This module formalizes the structural characterization and decidability of finite relative distance
from Section 4.1 (`main.tex:524-675`):

* **Claim `claim:connected`** (`main.tex:596-598`): connected loops in a trim product transducer
  admit a common conjugate index whenever relative distance is finite.
* **Figure 1 (`fig`, `main.tex:524-591, 646`)**: concrete witness showing disconnected loops fail
  Claim `claim:connected` even when relative distance is `0`.
* SCC condensation DAG paths $\Pi$ and path subtransducers $\mathcal{T}_\pi$ (`main.tex:649-655`).
* **Claim `claim:distclaim`** (`main.tex:656-658`) and **Lemma `lem:compreldis`**
  (`main.tex:672-674`): computability of deciding $\overrightarrow{d}(f, R) < \infty$.

## Main definitions

* `Papers.arxiv_2605_06269.MultiOutLoop`, `Papers.arxiv_2605_06269.LoopsOnSingleRun`: loops
  and connected loop chains in a `MultiOutSeq`.
* `Papers.arxiv_2605_06269.figure1Prod`: Figure 1 product transducer (`main.tex:524-591`).
* `Papers.arxiv_2605_06269.condPaths`, `Papers.arxiv_2605_06269.pathAuto`,
  `Papers.arxiv_2605_06269.MultiOutSeq.pathRestrict`: SCC condensation paths $\Pi$ and path
  subtransducers $\mathcal{T}_\pi$.
* `Papers.arxiv_2605_06269.decideMultiOutFinite`,
  `Papers.arxiv_2605_06269.decideRelDistFinite`: computable finiteness tests.

## Main results

* `Papers.arxiv_2605_06269.claim_connected`: Claim `claim:connected` (`main.tex:596-598`).
* `Papers.arxiv_2605_06269.figure1_disconnected_loops_counterexample`: Figure 1 witness.
* `Papers.arxiv_2605_06269.claim_distclaim`: Claim `claim:distclaim` (`main.tex:656-658`).
* `Papers.arxiv_2605_06269.decideRelDistFinite_eq_true_iff`: Lemma `lem:compreldis`
  (`main.tex:672-674`).
-/

public section

namespace Papers.arxiv_2605_06269

/-! ### Claim `claim:connected` (`main.tex:596-598`) and Figure 1 witness (`main.tex:524-591`) -/

section ClaimConnected

variable {Q A B : Type*} {m : ℕ}

/-- A loop in `T : MultiOutSeq Q A B m`: a state `root` and word `word` with
`T.auto.runFrom root word = some root`. -/
structure MultiOutLoop (T : MultiOutSeq Q A B m) where
  /-- Base state of the loop. -/
  root : Q
  /-- Input word traversing the loop. -/
  word : List A
  /-- Proof that `word` loops back to `root`. -/
  isLoop : T.auto.runFrom root word = some root

/-- Output of the reference component `0` along a `MultiOutLoop`. -/
noncomputable def MultiOutLoop.out0 {T : MultiOutSeq Q A B m} (l : MultiOutLoop T) : List B :=
  (seqAuto_withOutputs_runFrom_of_runFrom T.auto T.out0 T.fin0 l.isLoop).choose

/-- Output of target component `i` along a `MultiOutLoop`. -/
noncomputable def MultiOutLoop.outT {T : MultiOutSeq Q A B m} (l : MultiOutLoop T) (i : Fin m) :
    List B :=
  (seqAuto_withOutputs_runFrom_of_runFrom T.auto (T.outT i) (T.finT i) l.isLoop).choose

theorem MultiOutLoop.runFrom_ref {T : MultiOutSeq Q A B m} (l : MultiOutLoop T) :
    T.refTrans.runFrom l.root l.word = some (l.root, l.out0) :=
  (seqAuto_withOutputs_runFrom_of_runFrom T.auto T.out0 T.fin0 l.isLoop).choose_spec

theorem MultiOutLoop.runFrom_tgt {T : MultiOutSeq Q A B m} (l : MultiOutLoop T) (i : Fin m) :
    (T.tgtTrans i).runFrom l.root l.word = some (l.root, l.outT i) :=
  (seqAuto_withOutputs_runFrom_of_runFrom T.auto (T.outT i) (T.finT i) l.isLoop).choose_spec

/-- A finite list of loops `ls` occurs in order along a single run of `T` (so `ls` is a connected
chain of loops in `T`, `main.tex:593`). -/
@[expose] def LoopsOnSingleRun (T : MultiOutSeq Q A B m) : List (MultiOutLoop T) → Prop
  | [] => True
  | [_] => True
  | l₁ :: l₂ :: rest =>
    (∃ c : List A, T.auto.runFrom l₁.root c = some l₂.root) ∧ LoopsOnSingleRun T (l₂ :: rest)

private theorem wordDist_lcs_ge_sub_right [DecidableEq B] (A₀ B₀ S₀ T₀ : List B) :
    wordDist .lcs A₀ B₀ ≤ wordDist .lcs (A₀ ++ S₀) (B₀ ++ T₀) + wordDist .lcs S₀ T₀ := by
  calc wordDist .lcs A₀ B₀
      = wordDist .lcs (A₀ ++ S₀) (B₀ ++ S₀) := (wordDist_lcs_append_right A₀ B₀ S₀).symm
    _ ≤ wordDist .lcs (A₀ ++ S₀) (B₀ ++ T₀) + wordDist .lcs (B₀ ++ T₀) (B₀ ++ S₀) :=
        wordDist_triangle .lcs _ _ _
    _ = wordDist .lcs (A₀ ++ S₀) (B₀ ++ T₀) + wordDist .lcs S₀ T₀ := by
        rw [wordDist_lcs_append_left, wordDist_comm .lcs T₀ S₀]

private theorem exists_exp_gt_of_not_conjugate [DecidableEq B] (P Q_w u v : List B)
    (hnc : ¬ WordConjugate u v) (B_val : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, B_val < wordDist .lcs (P ++ wordPow u k) (Q_w ++ wordPow v k) := by
  by_contra h
  push Not at h
  have hinf :
      ({k : ℕ | wordDist .lcs (P ++ wordPow u k) (Q_w ++ wordPow v k) ≤ B_val}).Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro a
    obtain ⟨k, hkge, hkle⟩ := h (a + 1)
    exact ⟨k, hkle, by omega⟩
  have hconj := (prop_conj .lcs P [] Q_w [] u v).mp ⟨B_val, _, hinf, fun k hk ↦ by
    simpa [List.append_nil] using hk⟩
  exact hnc hconj

private theorem runFrom_wordPow_loop (S : SeqTransducer Q A B)
    {q : Q} {w : List A} {u : List B}
    (h : S.runFrom q w = some (q, u)) (k : ℕ) :
    S.runFrom q (wordPow w k) = some (q, wordPow u k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wordPow_succ, SeqTransducer.runFrom_append, h, Option.bind_some, ih, Option.map_some,
      wordPow_succ]

/-- Core hierarchical-pumping lemma for Claim `claim:connected`: for any finite chain of loops
`ls` occurring along a single run of a trim `MultiOutSeq`, finiteness of relative distance implies
there is a common index `i : Fin m` whose loop outputs are conjugate to `out0` for every loop
in `ls`. -/
theorem claim_connected_finite_chain [DecidableEq B] (d : EditMetric)
    (T : MultiOutSeq Q A B m) (hTrim : T.auto.IsTrim)
    (hFin : T.relDistVal d < ⊤) (ls : List (MultiOutLoop T))
    (hchain : LoopsOnSingleRun T ls) :
    ∃ i : Fin m, ∀ l ∈ ls, WordConjugate l.out0 (l.outT i) := by
  classical
  obtain ⟨K, hK⟩ := (T.relDistVal_lt_top_iff d).mp hFin
  have hKlcs : ∀ w ∈ T.auto.lang, ∃ i : Fin m, ∃ v₀ vᵢ,
      T.refTrans.eval w = some v₀ ∧ (T.tgtTrans i).eval w = some vᵢ ∧
      wordDist .lcs v₀ vᵢ ≤ 2 * K := by
    intro w hw
    obtain ⟨i, v₀, vᵢ, h0, hi, hdist⟩ := (T.relDistVal_le_nat_iff d K).mp hK w hw
    exact ⟨i, v₀, vᵢ, h0, hi, (wordDist_equiv_lcs d v₀ vᵢ).2.trans (Nat.mul_le_mul_left 2 hdist)⟩
  cases ls with
  | nil =>
    -- If `T.auto.lang` is nonempty (guaranteed since `hTrim` holds if `Q` is nonempty;
    -- wait: if `ls = []`, we need `Fin m` nonempty when `T.auto.lang` is nonempty — wait!
    -- Even better: `T.auto.start : Q`, so `hTrim T.auto.start` implies `T.auto.lang.Nonempty`!)
    obtain ⟨_, w, qf, hw, hacc⟩ := hTrim T.auto.start
    obtain ⟨i, _⟩ := hKlcs w ⟨qf, hw, hacc⟩
    exact ⟨i, fun _ h ↦ by cases h⟩
  | cons l₀ ls' =>
    -- Assemble explicit connectors `c_0 : start → l_0.root`, `c_t : l_{t-1}.root → l_t.root`,
    -- and exit `c_end : l_last.root → qf`
    let r := ls'.length + 1
    let L : Fin r → MultiOutLoop T := fun t ↦ (l₀ :: ls')[t.1]'(by
      simp only [List.length_cons]; exact t.2)
    have hconn_in : ∃ c0, T.auto.runFrom T.auto.start c0 = some (L ⟨0, by omega⟩).root :=
      (hTrim l₀.root).1
    have hconn_step : ∀ (t : ℕ) (ht : t + 1 < r),
        ∃ c, T.auto.runFrom (L ⟨t, by omega⟩).root c = some (L ⟨t + 1, ht⟩).root := by
      have haux : ∀ (xs : List (MultiOutLoop T)), LoopsOnSingleRun T xs →
          ∀ (t : ℕ) (ht : t + 1 < xs.length),
            ∃ c, T.auto.runFrom (xs[t]'(by omega)).root c = some (xs[t + 1]'ht).root := by
        intro xs
        induction xs with
        | nil => intro _ t ht; simp at ht
        | cons a xs ih =>
          cases xs with
          | nil => intro _ t ht; simp at ht
          | cons b rest =>
            intro hch t ht
            cases t with
            | zero => exact hch.1
            | succ t => exact ih hch.2 t (by simp at ht ⊢; omega)
      exact haux (l₀ :: ls') hchain
    have hconn_out : ∃ c_end qf,
        T.auto.runFrom (L ⟨r - 1, by omega⟩).root c_end = some qf ∧ T.auto.accept qf = true :=
      (hTrim (L ⟨r - 1, by omega⟩).root).2
    obtain ⟨c0, hc0⟩ := hconn_in
    obtain ⟨c_end, qf, hc_end, hqf⟩ := hconn_out
    let conn : (t : ℕ) → t + 1 < r → List A := fun t ht ↦ (hconn_step t ht).choose
    have hconn : ∀ (t : ℕ) (ht : t + 1 < r),
        T.auto.runFrom (L ⟨t, by omega⟩).root (conn t ht) = some (L ⟨t + 1, ht⟩).root :=
      fun t ht ↦ (hconn_step t ht).choose_spec
    -- Extract outputs of connectors for component 0 and each `i : Fin m`
    let x0 := (seqAuto_withOutputs_runFrom_of_runFrom T.auto T.out0 T.fin0 hc0).choose
    have hx0 : T.refTrans.runFrom T.auto.start c0 = some ((L ⟨0, by omega⟩).root, x0) :=
      (seqAuto_withOutputs_runFrom_of_runFrom T.auto T.out0 T.fin0 hc0).choose_spec
    let y0 (i : Fin m) :=
      (seqAuto_withOutputs_runFrom_of_runFrom T.auto (T.outT i) (T.finT i) hc0).choose
    have hy0 : ∀ i,
        (T.tgtTrans i).runFrom T.auto.start c0 = some ((L ⟨0, by omega⟩).root, y0 i) :=
      fun i ↦
        (seqAuto_withOutputs_runFrom_of_runFrom T.auto (T.outT i) (T.finT i) hc0).choose_spec
    let xstep (t : ℕ) (ht : t + 1 < r) :=
      (seqAuto_withOutputs_runFrom_of_runFrom T.auto T.out0 T.fin0 (hconn t ht)).choose
    have hxstep : ∀ t ht,
        T.refTrans.runFrom (L ⟨t, by omega⟩).root (conn t ht) =
          some ((L ⟨t + 1, ht⟩).root, xstep t ht) :=
      fun t ht ↦
        (seqAuto_withOutputs_runFrom_of_runFrom T.auto T.out0 T.fin0 (hconn t ht)).choose_spec
    let ystep (i : Fin m) (t : ℕ) (ht : t + 1 < r) :=
      (seqAuto_withOutputs_runFrom_of_runFrom T.auto (T.outT i) (T.finT i) (hconn t ht)).choose
    have hystep : ∀ i t ht,
        (T.tgtTrans i).runFrom (L ⟨t, by omega⟩).root (conn t ht) =
          some ((L ⟨t + 1, ht⟩).root, ystep i t ht) :=
      fun i t ht ↦
        (seqAuto_withOutputs_runFrom_of_runFrom T.auto (T.outT i) (T.finT i)
          (hconn t ht)).choose_spec
    let xend := (seqAuto_withOutputs_runFrom_of_runFrom T.auto T.out0 T.fin0 hc_end).choose
    have hxend : T.refTrans.runFrom (L ⟨r - 1, by omega⟩).root c_end = some (qf, xend) :=
      (seqAuto_withOutputs_runFrom_of_runFrom T.auto T.out0 T.fin0 hc_end).choose_spec
    let yend (i : Fin m) :=
      (seqAuto_withOutputs_runFrom_of_runFrom T.auto (T.outT i) (T.finT i) hc_end).choose
    have hyend : ∀ i,
        (T.tgtTrans i).runFrom (L ⟨r - 1, by omega⟩).root c_end = some (qf, yend i) :=
      fun i ↦
        (seqAuto_withOutputs_runFrom_of_runFrom T.auto (T.outT i) (T.finT i) hc_end).choose_spec
    -- Prefix pumped words and outputs up to loop `t` (inclusive), parameterized by `e : ℕ → ℕ`
    let prefW : (e : ℕ → ℕ) → (t : ℕ) → t < r → List A := fun e t ↦
      Nat.rec (fun _ ↦ c0 ++ wordPow (L ⟨0, by omega⟩).word (e 0))
        (fun s ih hs ↦ ih (by omega) ++ conn s hs ++ wordPow (L ⟨s + 1, hs⟩).word (e (s + 1))) t
    let prefOut0 : (e : ℕ → ℕ) → (t : ℕ) → t < r → List B := fun e t ↦
      Nat.rec (fun _ ↦ x0 ++ wordPow (L ⟨0, by omega⟩).out0 (e 0))
        (fun s ih hs ↦ ih (by omega) ++ xstep s hs ++ wordPow (L ⟨s + 1, hs⟩).out0 (e (s + 1))) t
    let prefOutT : Fin m → (e : ℕ → ℕ) → (t : ℕ) → t < r → List B := fun i e t ↦
      Nat.rec (fun _ ↦ y0 i ++ wordPow ((L ⟨0, by omega⟩).outT i) (e 0))
        (fun s ih hs ↦
          ih (by omega) ++ ystep i s hs ++ wordPow ((L ⟨s + 1, hs⟩).outT i) (e (s + 1))) t
    -- Suffix outputs AFTER loop `t` up to final acceptance (by `Nat.rec` on remaining steps `d`)
    let sufOut0Aux : (e : ℕ → ℕ) → (d : ℕ) → (t : ℕ) → t < r → List B := fun e d ↦
      Nat.rec (fun _ _ ↦ xend ++ T.fin0 qf)
        (fun _ ih s _ ↦
          if hnext : s + 1 < r then
            xstep s hnext ++ wordPow (L ⟨s + 1, hnext⟩).out0 (e (s + 1)) ++ ih (s + 1) hnext
          else xend ++ T.fin0 qf) d
    let sufOut0 (e : ℕ → ℕ) (t : ℕ) (ht : t < r) : List B := sufOut0Aux e (r - 1 - t) t ht
    let sufOutTAux : Fin m → (e : ℕ → ℕ) → (d : ℕ) → (t : ℕ) → t < r → List B := fun i e d ↦
      Nat.rec (fun _ _ ↦ yend i ++ T.finT i qf)
        (fun _ ih s _ ↦
          if hnext : s + 1 < r then
            ystep i s hnext ++ wordPow ((L ⟨s + 1, hnext⟩).outT i) (e (s + 1)) ++ ih (s + 1) hnext
          else yend i ++ T.finT i qf) d
    let sufOutT (i : Fin m) (e : ℕ → ℕ) (t : ℕ) (ht : t < r) : List B :=
      sufOutTAux i e (r - 1 - t) t ht
    -- Reduction equations for `Nat.rec` helpers
    have prefW_zero (e : ℕ → ℕ) (ht : 0 < r) :
        prefW e 0 ht = c0 ++ wordPow (L ⟨0, ht⟩).word (e 0) := rfl
    have prefW_succ (e : ℕ → ℕ) (s : ℕ) (hs : s + 1 < r) :
        prefW e (s + 1) hs =
          prefW e s (by omega) ++ conn s hs ++ wordPow (L ⟨s + 1, hs⟩).word (e (s + 1)) := rfl
    have prefOut0_zero (e : ℕ → ℕ) (ht : 0 < r) :
        prefOut0 e 0 ht = x0 ++ wordPow (L ⟨0, ht⟩).out0 (e 0) := rfl
    have prefOut0_succ (e : ℕ → ℕ) (s : ℕ) (hs : s + 1 < r) :
        prefOut0 e (s + 1) hs =
          prefOut0 e s (by omega) ++ xstep s hs ++ wordPow (L ⟨s + 1, hs⟩).out0 (e (s + 1)) := rfl
    have prefOutT_zero (i : Fin m) (e : ℕ → ℕ) (ht : 0 < r) :
        prefOutT i e 0 ht = y0 i ++ wordPow ((L ⟨0, ht⟩).outT i) (e 0) := rfl
    have prefOutT_succ (i : Fin m) (e : ℕ → ℕ) (s : ℕ) (hs : s + 1 < r) :
        prefOutT i e (s + 1) hs =
          prefOutT i e s (by omega) ++ ystep i s hs ++
            wordPow ((L ⟨s + 1, hs⟩).outT i) (e (s + 1)) := rfl
    have sufOut0Aux_zero (e : ℕ → ℕ) (s : ℕ) (hs : s < r) :
        sufOut0Aux e 0 s hs = xend ++ T.fin0 qf := rfl
    have sufOut0Aux_succ (e : ℕ → ℕ) (d s : ℕ) (hs : s < r) (hnext : s + 1 < r) :
        sufOut0Aux e (d + 1) s hs =
          xstep s hnext ++ wordPow (L ⟨s + 1, hnext⟩).out0 (e (s + 1)) ++
            sufOut0Aux e d (s + 1) hnext := by
      change (if h : s + 1 < r then
        xstep s h ++ wordPow (L ⟨s + 1, h⟩).out0 (e (s + 1)) ++ sufOut0Aux e d (s + 1) h
        else xend ++ T.fin0 qf) = _
      simp only [hnext, ↓reduceDIte]
    have sufOutTAux_zero (i : Fin m) (e : ℕ → ℕ) (s : ℕ) (hs : s < r) :
        sufOutTAux i e 0 s hs = yend i ++ T.finT i qf := rfl
    have sufOutTAux_succ (i : Fin m) (e : ℕ → ℕ) (d s : ℕ) (hs : s < r) (hnext : s + 1 < r) :
        sufOutTAux i e (d + 1) s hs =
          ystep i s hnext ++ wordPow ((L ⟨s + 1, hnext⟩).outT i) (e (s + 1)) ++
            sufOutTAux i e d (s + 1) hnext := by
      change (if h : s + 1 < r then
        ystep i s h ++ wordPow ((L ⟨s + 1, h⟩).outT i) (e (s + 1)) ++ sufOutTAux i e d (s + 1) h
        else yend i ++ T.finT i qf) = _
      simp only [hnext, ↓reduceDIte]
    -- Full pumped word `fullW e = prefW e (r - 1) _ ++ c_end`
    have hpref_run : ∀ (e : ℕ → ℕ) (t : ℕ) (ht : t < r),
        T.refTrans.runFrom T.auto.start (prefW e t ht) = some ((L ⟨t, ht⟩).root, prefOut0 e t ht) ∧
        ∀ i, (T.tgtTrans i).runFrom T.auto.start (prefW e t ht) =
          some ((L ⟨t, ht⟩).root, prefOutT i e t ht) := by
      intro e t
      induction t with
      | zero =>
        intro ht
        refine ⟨?_, fun i ↦ ?_⟩
        · rw [prefW_zero, prefOut0_zero, SeqTransducer.runFrom_append, hx0, Option.bind_some]
          dsimp only
          rw [runFrom_wordPow_loop T.refTrans (L ⟨0, ht⟩).runFrom_ref, Option.map_some]
        · rw [prefW_zero, prefOutT_zero, SeqTransducer.runFrom_append, hy0 i, Option.bind_some]
          dsimp only
          rw [runFrom_wordPow_loop (T.tgtTrans i) ((L ⟨0, ht⟩).runFrom_tgt i), Option.map_some]
      | succ s ih =>
        intro hs
        obtain ⟨h0s, his⟩ := ih (by omega)
        refine ⟨?_, fun i ↦ ?_⟩
        · rw [prefW_succ, prefOut0_succ, SeqTransducer.runFrom_append,
            SeqTransducer.runFrom_append, h0s, Option.bind_some]
          dsimp only
          rw [hxstep s hs, Option.map_some, Option.bind_some]
          dsimp only
          rw [runFrom_wordPow_loop T.refTrans (L ⟨s + 1, hs⟩).runFrom_ref, Option.map_some]
        · rw [prefW_succ, prefOutT_succ, SeqTransducer.runFrom_append,
            SeqTransducer.runFrom_append, his i, Option.bind_some]
          dsimp only
          rw [hystep i s hs, Option.map_some, Option.bind_some]
          dsimp only
          rw [runFrom_wordPow_loop (T.tgtTrans i) ((L ⟨s + 1, hs⟩).runFrom_tgt i),
            Option.map_some]
    -- `prefOut` depends only on `e 0, ..., e t`, and splits cleanly into `pref ++ suf`
    have hpref_congr : ∀ (e₁ e₂ : ℕ → ℕ) (t : ℕ) (ht : t < r),
        (∀ s ≤ t, e₁ s = e₂ s) →
        prefOut0 e₁ t ht = prefOut0 e₂ t ht ∧ ∀ i, prefOutT i e₁ t ht = prefOutT i e₂ t ht := by
      intro e₁ e₂ t
      induction t with
      | zero =>
        intro ht heq
        rw [prefOut0_zero, prefOut0_zero, heq 0 le_rfl]
        refine ⟨rfl, fun i ↦ ?_⟩
        rw [prefOutT_zero, prefOutT_zero, heq 0 le_rfl]
      | succ s ih =>
        intro hs heq
        obtain ⟨h0, hi⟩ := ih (by omega) (fun u hu ↦ heq u (by omega))
        refine ⟨?_, fun i ↦ ?_⟩
        · rw [prefOut0_succ, prefOut0_succ, h0, heq (s + 1) le_rfl]
        · rw [prefOutT_succ, prefOutT_succ, hi i, heq (s + 1) le_rfl]
    have hsplit_full : ∀ (e : ℕ → ℕ) (t : ℕ) (ht : t < r),
        prefOut0 e (r - 1) (by omega) ++ xend ++ T.fin0 qf = prefOut0 e t ht ++ sufOut0 e t ht ∧
        ∀ i, prefOutT i e (r - 1) (by omega) ++ yend i ++ T.finT i qf =
          prefOutT i e t ht ++ sufOutT i e t ht := by
      intro e t ht
      suffices h : ∀ (d : ℕ) (t : ℕ) (ht : t < r), r - 1 - t = d →
          prefOut0 e (r - 1) (by omega) ++ xend ++ T.fin0 qf = prefOut0 e t ht ++ sufOut0 e t ht ∧
          ∀ i, prefOutT i e (r - 1) (by omega) ++ yend i ++ T.finT i qf =
            prefOutT i e t ht ++ sufOutT i e t ht from h (r - 1 - t) t ht rfl
      intro d
      induction d with
      | zero =>
        intro t ht hd
        have hteq : t = r - 1 := by omega
        subst hteq
        refine ⟨?_, fun i ↦ ?_⟩
        · simp only [sufOut0, hd]; rw [sufOut0Aux_zero, List.append_assoc]
        · simp only [sufOutT, hd]; rw [sufOutTAux_zero, List.append_assoc]
      | succ d ih =>
        intro t ht hd
        have hnext : t + 1 < r := by omega
        have hd' : r - 1 - (t + 1) = d := by omega
        obtain ⟨h0, hi⟩ := ih (t + 1) hnext hd'
        refine ⟨?_, fun i ↦ ?_⟩
        · rw [h0]
          simp only [sufOut0, hd, hd']
          rw [sufOut0Aux_succ e d t ht hnext, prefOut0_succ]
          simp only [List.append_assoc]
        · rw [hi i]
          simp only [sufOutT, hd, hd']
          rw [sufOutTAux_succ i e d t ht hnext, prefOutT_succ]
          simp only [List.append_assoc]
    -- Constant upper bound on suffix LCS distance when all later loops (> t) are conjugate
    have hsuf_bound : ∀ (i : Fin m) (t : ℕ) (ht : t < r),
        (∀ s (hs : s < r), t < s → WordConjugate (L ⟨s, hs⟩).out0 ((L ⟨s, hs⟩).outT i)) →
        ∃ M_tail : ℕ, ∀ e : ℕ → ℕ, wordDist .lcs (sufOut0 e t ht) (sufOutT i e t ht) ≤ M_tail := by
      intro i t ht hconj_tail
      suffices h : ∀ (d : ℕ) (t : ℕ) (ht : t < r), r - 1 - t = d →
          (∀ s (hs : s < r), t < s → WordConjugate (L ⟨s, hs⟩).out0 ((L ⟨s, hs⟩).outT i)) →
          ∃ M_tail : ℕ, ∀ e : ℕ → ℕ, wordDist .lcs (sufOut0 e t ht) (sufOutT i e t ht) ≤ M_tail from
        h (r - 1 - t) t ht rfl hconj_tail
      intro d
      induction d with
      | zero =>
        intro t ht hd _
        refine ⟨wordDist .lcs (xend ++ T.fin0 qf) (yend i ++ T.finT i qf), fun e ↦ ?_⟩
        simp only [sufOut0, sufOutT, hd]; rw [sufOut0Aux_zero, sufOutTAux_zero]
      | succ d ih =>
        intro t ht hd hct
        have hnext : t + 1 < r := by omega
        have hd' : r - 1 - (t + 1) = d := by omega
        obtain ⟨M', hM'⟩ := ih (t + 1) hnext hd' (fun s hs hts ↦ hct s hs (by omega))
        have hconj_next := hct (t + 1) hnext (by omega)
        refine ⟨wordDist .lcs (xstep t hnext) (ystep i t hnext) +
            2 * (L ⟨t + 1, hnext⟩).out0.length + M', fun e ↦ ?_⟩
        simp only [sufOut0, sufOutT, hd]
        rw [sufOut0Aux_succ e d t ht hnext, sufOutTAux_succ i e d t ht hnext]
        have h1 := wordDist_append_le .lcs
          (xstep t hnext ++ wordPow (L ⟨t + 1, hnext⟩).out0 (e (t + 1)))
          (sufOut0Aux e d (t + 1) hnext)
          (ystep i t hnext ++ wordPow ((L ⟨t + 1, hnext⟩).outT i) (e (t + 1)))
          (sufOutTAux i e d (t + 1) hnext)
        have h2 := wordDist_append_le .lcs (xstep t hnext)
          (wordPow (L ⟨t + 1, hnext⟩).out0 (e (t + 1))) (ystep i t hnext)
          (wordPow ((L ⟨t + 1, hnext⟩).outT i) (e (t + 1)))
        have h3 := wordDist_wordPow_le_of_conjugate .lcs hconj_next (e (t + 1))
        have h4 := hM' e
        simp only [sufOut0, sufOutT, hd'] at h4
        omega
    -- By contradiction: assume every `i : Fin m` fails conjugacy on some loop of `L`
    by_contra hno
    push Not at hno
    have hbad : ∀ i : Fin m, ∃ t : Fin r, ¬ WordConjugate (L t).out0 ((L t).outT i) := by
      intro i
      obtain ⟨l, hl_mem, hnc⟩ := hno i
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hl_mem
      exact ⟨⟨idx, by simpa [r] using hidx⟩, hnc⟩
    -- For each `i`, pick `lastBad i : Fin r` = LARGEST `t` failing conjugacy
    let badSet (i : Fin m) : Finset (Fin r) :=
      Finset.univ.filter fun t ↦ ¬ WordConjugate (L t).out0 ((L t).outT i)
    have hbad_ne : ∀ i : Fin m, (badSet i).Nonempty := fun i ↦ by
      obtain ⟨t, ht⟩ := hbad i
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    let lastBad (i : Fin m) : Fin r := (badSet i).max' (hbad_ne i)
    have hlastBad_nc : ∀ i, ¬ WordConjugate (L (lastBad i)).out0 ((L (lastBad i)).outT i) :=
      fun i ↦ (Finset.mem_filter.mp (Finset.max'_mem (badSet i) (hbad_ne i))).2
    have hlastBad_tail : ∀ i s (hs : s < r), (lastBad i).1 < s →
        WordConjugate (L ⟨s, hs⟩).out0 ((L ⟨s, hs⟩).outT i) := by
      intro i s hs hgt
      by_contra hnc
      have hmem : (⟨s, hs⟩ : Fin r) ∈ badSet i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩
      have hle : (⟨s, hs⟩ : Fin r) ≤ lastBad i := Finset.le_max' (badSet i) ⟨s, hs⟩ hmem
      exact absurd hgt (Nat.not_lt.mpr hle)
    let M_tail (i : Fin m) : ℕ :=
      (hsuf_bound i (lastBad i).1 (lastBad i).2 (hlastBad_tail i)).choose
    have hM_tail : ∀ i e,
        wordDist .lcs (sufOut0 e (lastBad i).1 (lastBad i).2)
          (sufOutT i e (lastBad i).1 (lastBad i).2) ≤ M_tail i :=
      fun i e ↦ (hsuf_bound i (lastBad i).1 (lastBad i).2 (hlastBad_tail i)).choose_spec e
    -- Build exponent vector `e : ℕ → ℕ` sequentially from `0` to `r - 1`
    have hex_e : ∀ (n : ℕ), n ≤ r →
        ∃ e : ℕ → ℕ, ∀ i : Fin m, (lastBad i).1 < n →
          2 * K + M_tail i <
            wordDist .lcs (prefOut0 e (lastBad i).1 (lastBad i).2)
              (prefOutT i e (lastBad i).1 (lastBad i).2) := by
      intro n
      induction n with
      | zero => intro _; exact ⟨fun _ ↦ 0, fun _ h ↦ by omega⟩
      | succ n ih =>
        intro hn
        obtain ⟨e_prev, he_prev⟩ := ih (by omega)
        -- Pick `k_n` large enough for every `i` with `(lastBad i).1 = n`
        have hstep_n : ∀ i : Fin m, (lastBad i).1 = n →
            ∃ N_i : ℕ, ∀ k ≥ N_i,
              2 * K + M_tail i <
                wordDist .lcs
                  (prefOut0 (Function.update e_prev n k) n hn)
                  (prefOutT i (Function.update e_prev n k) n hn) := by
          intro i hni
          have hnc : ¬ WordConjugate (L ⟨n, hn⟩).out0 ((L ⟨n, hn⟩).outT i) := by
            have := hlastBad_nc i; rwa [show lastBad i = ⟨n, hn⟩ from Fin.ext hni] at this
          cases n with
          | zero =>
            obtain ⟨N_i, hNi⟩ := exists_exp_gt_of_not_conjugate x0 (y0 i)
              (L ⟨0, hn⟩).out0 ((L ⟨0, hn⟩).outT i) hnc (2 * K + M_tail i)
            refine ⟨N_i, fun k hk ↦ ?_⟩
            rw [prefOut0_zero, prefOutT_zero, Function.update_self]
            exact hNi k hk
          | succ s =>
            let P := prefOut0 e_prev s (by omega) ++ xstep s hn
            let Qw := prefOutT i e_prev s (by omega) ++ ystep i s hn
            obtain ⟨N_i, hNi⟩ := exists_exp_gt_of_not_conjugate P Qw
              (L ⟨s + 1, hn⟩).out0 ((L ⟨s + 1, hn⟩).outT i) hnc (2 * K + M_tail i)
            refine ⟨N_i, fun k hk ↦ ?_⟩
            have hcongr := hpref_congr (Function.update e_prev (s + 1) k) e_prev s (by omega)
              (fun u hu ↦ Function.update_of_ne (by omega) k e_prev)
            have hupd : Function.update e_prev (s + 1) k (s + 1) = k := Function.update_self ..
            have h0eq : prefOut0 (Function.update e_prev (s + 1) k) (s + 1) hn =
                P ++ wordPow (L ⟨s + 1, hn⟩).out0 k := by
              rw [prefOut0_succ, hcongr.1, hupd]
            have hieq : prefOutT i (Function.update e_prev (s + 1) k) (s + 1) hn =
                Qw ++ wordPow ((L ⟨s + 1, hn⟩).outT i) k := by
              rw [prefOutT_succ, hcongr.2 i, hupd]
            rw [h0eq, hieq]; exact hNi k hk
        let kn := (Finset.univ : Finset (Fin m)).sup fun i ↦
          if h : (lastBad i).1 = n then (hstep_n i h).choose else 0
        let e_new := Function.update e_prev n kn
        refine ⟨e_new, fun i hi ↦ ?_⟩
        by_cases hlt : (lastBad i).1 < n
        · have hcongr := hpref_congr e_new e_prev (lastBad i).1 (lastBad i).2
            (fun u hu ↦ Function.update_of_ne (by omega) kn e_prev)
          rw [hcongr.1, hcongr.2 i]
          exact he_prev i hlt
        · have hni : (lastBad i).1 = n := by omega
          have hge : (hstep_n i hni).choose ≤ kn := by
            have hle := Finset.le_sup (f := fun j : Fin m ↦
              if h : (lastBad j).1 = n then (hstep_n j h).choose else 0) (Finset.mem_univ i)
            simpa [hni] using hle
          have hgt := (hstep_n i hni).choose_spec kn hge
          have hcongr_idx : ∀ (a b : ℕ) (ha : a < r) (hb : b < r), a = b →
              prefOut0 e_new a ha = prefOut0 e_new b hb ∧
              prefOutT i e_new a ha = prefOutT i e_new b hb := by
            rintro a _ ha _ rfl; exact ⟨rfl, rfl⟩
          obtain ⟨h0e, hie⟩ := hcongr_idx (lastBad i).1 n (lastBad i).2 hn hni
          rw [h0e, hie]
          exact hgt
    obtain ⟨e, he⟩ := hex_e r le_rfl
    -- Evaluate `T` on the accepting word `w = prefW e (r - 1) _ ++ c_end`
    let w := prefW e (r - 1) (by omega) ++ c_end
    obtain ⟨h0w, hiw⟩ := hpref_run e (r - 1) (by omega)
    have hrun0 : T.refTrans.runFrom T.auto.start w =
        some (qf, prefOut0 e (r - 1) (by omega) ++ xend) := by
      simp only [w, SeqTransducer.runFrom_append, h0w, Option.bind_some, hxend, Option.map_some]
    have hruni : ∀ i, (T.tgtTrans i).runFrom T.auto.start w =
        some (qf, prefOutT i e (r - 1) (by omega) ++ yend i) := fun i ↦ by
      simp only [w, SeqTransducer.runFrom_append, hiw i, Option.bind_some, hyend i, Option.map_some]
    have hwL : w ∈ T.auto.lang := by
      refine ⟨qf, ?_, hqf⟩
      have hfst := T.refTrans.runFrom_fst T.auto.start w
      have hund : T.refTrans.underlying = T.auto := T.auto.withOutputs_underlying T.out0 T.fin0
      rw [hund, hrun0, Option.map_some] at hfst
      exact hfst.symm
    obtain ⟨i, v₀, vᵢ, hev0, hevi, hdist⟩ := hKlcs w hwL
    have hv0_eq : v₀ = prefOut0 e (r - 1) (by omega) ++ xend ++ T.fin0 qf := by
      have hrun0' : T.refTrans.runFrom T.refTrans.start w =
          some (qf, prefOut0 e (r - 1) (by omega) ++ xend) := hrun0
      rw [T.refTrans.eval_of_runFrom_some hrun0'] at hev0
      simp only [MultiOutSeq.refTrans_accept, MultiOutSeq.refTrans_finalOut, hqf, ↓reduceIte,
        Option.some.injEq] at hev0
      exact hev0.symm
    have hvi_eq : vᵢ = prefOutT i e (r - 1) (by omega) ++ yend i ++ T.finT i qf := by
      have hruni' : (T.tgtTrans i).runFrom (T.tgtTrans i).start w =
          some (qf, prefOutT i e (r - 1) (by omega) ++ yend i) := hruni i
      rw [(T.tgtTrans i).eval_of_runFrom_some hruni'] at hevi
      simp only [MultiOutSeq.tgtTrans_accept, MultiOutSeq.tgtTrans_finalOut, hqf, ↓reduceIte,
        Option.some.injEq] at hevi
      exact hevi.symm
    have hsp := hsplit_full e (lastBad i).1 (lastBad i).2
    rw [hv0_eq, hvi_eq, hsp.1, hsp.2 i] at hdist
    have hlow := wordDist_lcs_ge_sub_right (prefOut0 e (lastBad i).1 (lastBad i).2)
      (prefOutT i e (lastBad i).1 (lastBad i).2)
      (sufOut0 e (lastBad i).1 (lastBad i).2) (sufOutT i e (lastBad i).1 (lastBad i).2)
    have htail := hM_tail i e
    have hgt := he i (lastBad i).2
    omega

/-- **Claim `claim:connected`** (`main.tex:596-598`): if a (possibly infinite) set `L` of loops in a
trim `MultiOutSeq` `T` is connected (every finite subset of `L` can be ordered into a chain
occurring along a single run of `T`) and `T.relDistVal d < ⊤`, then there exists a single common
index `i : Fin m` such that `l.out0` and `l.outT i` are conjugate for every `l ∈ L`. -/
theorem claim_connected [DecidableEq B] (d : EditMetric)
    (T : MultiOutSeq Q A B m) (hTrim : T.auto.IsTrim)
    (hFin : T.relDistVal d < ⊤) (L : Set (MultiOutLoop T))
    (hConn : ∀ F : Finset (MultiOutLoop T), (↑F : Set (MultiOutLoop T)) ⊆ L →
      ∃ ls : List (MultiOutLoop T), (∀ l ∈ F, l ∈ ls) ∧ LoopsOnSingleRun T ls) :
    ∃ i : Fin m, ∀ l ∈ L, WordConjugate l.out0 (l.outT i) := by
  classical
  by_contra hno
  push Not at hno
  let badLoop (i : Fin m) : MultiOutLoop T := (hno i).choose
  have hbad_mem : ∀ i, badLoop i ∈ L := fun i ↦ (hno i).choose_spec.1
  have hbad_nc : ∀ i, ¬ WordConjugate (badLoop i).out0 ((badLoop i).outT i) :=
    fun i ↦ (hno i).choose_spec.2
  let F : Finset (MultiOutLoop T) := (Finset.univ : Finset (Fin m)).image badLoop
  have hFsub : (↑F : Set (MultiOutLoop T)) ⊆ L := by
    intro l hl
    simp only [F, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hl
    obtain ⟨i, rfl⟩ := hl
    exact hbad_mem i
  obtain ⟨ls, hFls, hchain⟩ := hConn F hFsub
  obtain ⟨i, hi⟩ := claim_connected_finite_chain d T hTrim hFin ls hchain
  exact hbad_nc i (hi (badLoop i)
    (hFls (badLoop i) (Finset.mem_image_of_mem badLoop (Finset.mem_univ i))))

/-- **Figure 1 (`fig`, `main.tex:524-591, 646`)**: explicit trim product transducer $\mathcal{T}$
for $D : \sigma u \mapsto \sigma^{|u|+1}$ and $D_1 \cup D_2 : u \mapsto \{a^{|u|}, b^{|u|}\}$ (over
alphabet `Bool`, with `false = a`, `true = b`), demonstrating that `relDistVal = 0 < ⊤` yet its two
disconnected loops at `q2` (`1`) and `q3` (`2`) admit no common conjugate index in `{0, 1}`. -/
def figure1Prod : MultiOutSeq (Fin 3) Bool Bool 2 where
  auto := {
    start := 0
    step := fun q a ↦
      match q with
      | ⟨0, _⟩ => if a then some 2 else some 1
      | ⟨1, _⟩ => some 1
      | ⟨2, _⟩ => some 2
    accept := fun _ ↦ true
  }
  out0 q a := match q with
    | ⟨0, _⟩ => [a]
    | ⟨1, _⟩ => [false]
    | ⟨2, _⟩ => [true]
  fin0 _ := []
  outT i _ _ := if i.1 = 0 then [false] else [true]
  finT _ _ := []

theorem figure1_disconnected_loops_counterexample (d : EditMetric) :
    figure1Prod.auto.IsTrim ∧
    figure1Prod.relDistVal d = 0 ∧
    (∃ l₁ l₂ : MultiOutLoop figure1Prod,
      ∀ i : Fin 2, ¬ (WordConjugate l₁.out0 (l₁.outT i) ∧ WordConjugate l₂.out0 (l₂.outT i))) := by
  have htrim : figure1Prod.auto.IsTrim := by
    intro q
    fin_cases q
    · exact ⟨⟨[], rfl⟩, ⟨[], 0, rfl, rfl⟩⟩
    · exact ⟨⟨[false], rfl⟩, ⟨[], 1, rfl, rfl⟩⟩
    · exact ⟨⟨[true], rfl⟩, ⟨[], 2, rfl, rfl⟩⟩
  have hrun_const : ∀ (b : Bool) (q : Fin 3), (q = 1 ∧ b = false) ∨ (q = 2 ∧ b = true) →
      ∀ (w : List Bool),
        figure1Prod.refTrans.runFrom q w = some (q, List.replicate w.length b) ∧
        (figure1Prod.tgtTrans (if b then 1 else 0)).runFrom q w =
          some (q, List.replicate w.length b) := by
    intro b q hqb w
    induction w with
    | nil => exact ⟨rfl, rfl⟩
    | cons a w ih =>
      rcases hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
        constructor
        · rw [SeqTransducer.runFrom_cons]
          have hst : figure1Prod.refTrans.step 1 a = some (1, [false]) := rfl
          rw [hst]; dsimp only; rw [ih.1]; rfl
        · rw [SeqTransducer.runFrom_cons]
          have hst : (figure1Prod.tgtTrans 0).step 1 a = some (1, [false]) := rfl
          rw [hst]; dsimp only; rw [ih.2]; rfl
      · simp only [↓reduceIte] at ih ⊢
        constructor
        · rw [SeqTransducer.runFrom_cons]
          have hst : figure1Prod.refTrans.step 2 a = some (2, [true]) := rfl
          rw [hst]; dsimp only; rw [ih.1]; rfl
        · rw [SeqTransducer.runFrom_cons]
          have hst : (figure1Prod.tgtTrans 1).step 2 a = some (2, [true]) := rfl
          rw [hst]; dsimp only; rw [ih.2]; rfl
  have hzero : figure1Prod.relDistVal d = 0 := by
    apply le_antisymm _ zero_le
    rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, figure1Prod.relDistVal_le_nat_iff]
    intro w _
    cases w with
    | nil => exact ⟨0, [], [], rfl, rfl, by simp⟩
    | cons a w =>
      cases a
      · have h1 := hrun_const false 1 (Or.inl ⟨rfl, rfl⟩) w
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        refine ⟨0, false :: List.replicate w.length false, false :: List.replicate w.length false,
          ?_, ?_, by simp⟩
        · have hr : figure1Prod.refTrans.runFrom figure1Prod.refTrans.start (false :: w) =
              some (1, false :: List.replicate w.length false) := by
            have hst : figure1Prod.refTrans.step figure1Prod.refTrans.start false =
                some (1, [false]) := rfl
            rw [SeqTransducer.runFrom_cons, hst]; dsimp only; rw [h1.1]; rfl
          rw [figure1Prod.refTrans.eval_of_runFrom_some hr]; simp [figure1Prod]
        · have hr : (figure1Prod.tgtTrans 0).runFrom (figure1Prod.tgtTrans 0).start (false :: w) =
              some (1, false :: List.replicate w.length false) := by
            have hst : (figure1Prod.tgtTrans 0).step (figure1Prod.tgtTrans 0).start false =
                some (1, [false]) := rfl
            rw [SeqTransducer.runFrom_cons, hst]; dsimp only; rw [h1.2]; rfl
          rw [(figure1Prod.tgtTrans 0).eval_of_runFrom_some hr]; simp [figure1Prod]
      · have h2 := hrun_const true 2 (Or.inr ⟨rfl, rfl⟩) w
        simp only [↓reduceIte] at h2
        refine ⟨1, true :: List.replicate w.length true, true :: List.replicate w.length true,
          ?_, ?_, by simp⟩
        · have hr : figure1Prod.refTrans.runFrom figure1Prod.refTrans.start (true :: w) =
              some (2, true :: List.replicate w.length true) := by
            have hst : figure1Prod.refTrans.step figure1Prod.refTrans.start true =
                some (2, [true]) := rfl
            rw [SeqTransducer.runFrom_cons, hst]; dsimp only; rw [h2.1]; rfl
          rw [figure1Prod.refTrans.eval_of_runFrom_some hr]; simp [figure1Prod]
        · have hr : (figure1Prod.tgtTrans 1).runFrom (figure1Prod.tgtTrans 1).start (true :: w) =
              some (2, true :: List.replicate w.length true) := by
            have hst : (figure1Prod.tgtTrans 1).step (figure1Prod.tgtTrans 1).start true =
                some (2, [true]) := rfl
            rw [SeqTransducer.runFrom_cons, hst]; dsimp only; rw [h2.2]; rfl
          rw [(figure1Prod.tgtTrans 1).eval_of_runFrom_some hr]; simp [figure1Prod]
  refine ⟨htrim, hzero, ⟨1, [false], rfl⟩, ⟨2, [false], rfl⟩, fun i ⟨h1, h2⟩ ↦ ?_⟩
  have h10 : (⟨1, [false], rfl⟩ : MultiOutLoop figure1Prod).out0 = [false] := by
    have := (⟨1, [false], rfl⟩ : MultiOutLoop figure1Prod).runFrom_ref
    exact (Prod.mk.inj (Option.some.inj this)).2.symm
  have h20 : (⟨2, [false], rfl⟩ : MultiOutLoop figure1Prod).out0 = [true] := by
    have := (⟨2, [false], rfl⟩ : MultiOutLoop figure1Prod).runFrom_ref
    exact (Prod.mk.inj (Option.some.inj this)).2.symm
  fin_cases i
  · dsimp only at h1 h2
    have h2t : (⟨2, [false], rfl⟩ : MultiOutLoop figure1Prod).outT ⟨0, by decide⟩ = [false] := by
      have := (⟨2, [false], rfl⟩ : MultiOutLoop figure1Prod).runFrom_tgt ⟨0, by decide⟩
      exact (Prod.mk.inj (Option.some.inj this)).2.symm
    rw [h20, h2t] at h2
    obtain ⟨n, hn⟩ := h2
    simp at hn
  · dsimp only at h1 h2
    have h1t : (⟨1, [false], rfl⟩ : MultiOutLoop figure1Prod).outT ⟨1, by decide⟩ = [true] := by
      have := (⟨1, [false], rfl⟩ : MultiOutLoop figure1Prod).runFrom_tgt ⟨1, by decide⟩
      exact (Prod.mk.inj (Option.some.inj this)).2.symm
    rw [h10, h1t] at h1
    obtain ⟨n, hn⟩ := h1
    simp at hn

end ClaimConnected

/-! ### SCC condensation paths $\Pi$, Claim `claim:distclaim`, and Lemma `lem:compreldis` -/

section CondensationPaths

variable {Q A B : Type*} {m : ℕ}

/-- Computable SCC containing state `q` in a `SeqAutomaton M`. -/
def seqSCC [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A) (q : Q) : Finset Q :=
  Finset.univ.filter fun r ↦ r ∈ reachableSet M.edge {q} ∧ q ∈ reachableSet M.edge {r}

theorem mem_seqSCC_iff [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A) (p q : Q) :
    q ∈ seqSCC M p ↔ (∃ w₁, M.runFrom p w₁ = some q) ∧ (∃ w₂, M.runFrom q w₂ = some p) := by
  simp only [seqSCC, Finset.mem_filter, Finset.mem_univ, true_and, mem_reachableSet_iff,
    Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨⟨n₁, g₁⟩, ⟨n₂, g₂⟩⟩
    obtain ⟨w₁, _, hw₁⟩ := (M.graphWalk_iff_exists_word).mp g₁
    obtain ⟨w₂, _, hw₂⟩ := (M.graphWalk_iff_exists_word).mp g₂
    exact ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    exact ⟨⟨w₁.length, (M.graphWalk_iff_exists_word).mpr ⟨w₁, rfl, hw₁⟩⟩,
      ⟨w₂.length, (M.graphWalk_iff_exists_word).mpr ⟨w₂, rfl, hw₂⟩⟩⟩

theorem self_mem_seqSCC [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A) (p : Q) :
    p ∈ seqSCC M p := (mem_seqSCC_iff M p p).mpr ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩

theorem seqSCC_eq_of_mem [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A)
    {p q : Q} (h : q ∈ seqSCC M p) : seqSCC M q = seqSCC M p := by
  obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := (mem_seqSCC_iff M p q).mp h
  ext r; rw [mem_seqSCC_iff, mem_seqSCC_iff]
  constructor
  · rintro ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
    exact ⟨⟨w1 ++ u1, by rw [M.runFrom_append, hw1, Option.bind_some, hu1]⟩,
      ⟨u2 ++ w2, by rw [M.runFrom_append, hu2, Option.bind_some, hw2]⟩⟩
  · rintro ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
    exact ⟨⟨w2 ++ u1, by rw [M.runFrom_append, hw2, Option.bind_some, hu1]⟩,
      ⟨u2 ++ w1, by rw [M.runFrom_append, hu2, Option.bind_some, hw1]⟩⟩

/-- Predicate characterizing a valid SCC condensation path `edges` starting at SCC `seqSCC M curr`
and ending at an SCC containing a final state (`main.tex:650`). -/
@[expose] def IsCondPathFrom [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A) :
    Q → List (Q × A × Q) → Prop
  | curr, [] => ∃ qf ∈ seqSCC M curr, M.accept qf = true
  | curr, (p, a, q) :: rest =>
    p ∈ seqSCC M curr ∧ M.step p a = some q ∧ q ∉ seqSCC M curr ∧ IsCondPathFrom M q rest

/-- Computable enumeration of all valid condensation paths from `curr` of length `≤ d`. -/
def condPathsFrom [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) : ℕ → Q → Finset (List (Q × A × Q))
  | 0, curr =>
    if ∃ qf ∈ seqSCC M curr, M.accept qf = true then {[]} else ∅
  | d + 1, curr =>
    let base : Finset (List (Q × A × Q)) :=
      if ∃ qf ∈ seqSCC M curr, M.accept qf = true then {[]} else ∅
    let step : Finset (List (Q × A × Q)) :=
      (Finset.univ : Finset (Q × A × Q)).biUnion fun e ↦
        if e.1 ∈ seqSCC M curr ∧ M.step e.1 e.2.1 = some e.2.2 ∧ e.2.2 ∉ seqSCC M curr then
          (condPathsFrom M d e.2.2).image (e :: ·)
        else ∅
    base ∪ step

/-- Computable finite set $\Pi$ of all SCC condensation paths of `M` (`main.tex:650`). -/
def condPaths [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) : Finset (List (Q × A × Q)) :=
  condPathsFrom M (Fintype.card Q) M.start

private theorem isCondPathFrom_length_lt [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) {curr : Q} {edges : List (Q × A × Q)}
    (h : IsCondPathFrom M curr edges) : edges.length < Fintype.card Q := by
  -- Collect representatives `reps = curr :: edges.map (·.2.2)` and show pairwise distinct SCCs!
  have hreach : ∀ (c : Q) (es : List (Q × A × Q)), IsCondPathFrom M c es →
      ∀ e ∈ es, ∃ w, M.runFrom c w = some e.2.2 := by
    intro c es
    induction es generalizing c with
    | nil => intro _ _ h; cases h
    | cons e rest ih =>
      rcases e with ⟨p, a, q⟩
      rintro ⟨hp, hstep, _, hrest⟩ e' he'
      obtain ⟨⟨w1, hw1⟩, _⟩ := (mem_seqSCC_iff M c p).mp hp
      have hcq : M.runFrom c (w1 ++ [a]) = some q := by
        rw [M.runFrom_append, hw1, Option.bind_some, SeqAutomaton.runFrom_cons, hstep]; rfl
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he''
      · exact ⟨w1 ++ [a], hcq⟩
      · obtain ⟨w2, hw2⟩ := ih q hrest e' he''
        exact ⟨w1 ++ [a] ++ w2, by rw [M.runFrom_append, hcq, Option.bind_some, hw2]⟩
  have hnodup : ∀ (c : Q) (es : List (Q × A × Q)), IsCondPathFrom M c es →
      (c :: es.map (fun e ↦ e.2.2)).Nodup := by
    intro c es
    induction es generalizing c with
    | nil => intro _; exact List.nodup_singleton c
    | cons e rest ih =>
      rcases e with ⟨p, a, q⟩
      rintro ⟨hp, hstep, hnq, hrest⟩
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih q hrest⟩
      intro hmem
      simp only [List.mem_cons, List.mem_map] at hmem
      rcases hmem with rfl | ⟨e', he', he'q⟩
      · exact hnq (self_mem_seqSCC M c)
      · obtain ⟨w_back, hw_back⟩ := hreach q rest hrest e' he'
        rw [he'q] at hw_back
        obtain ⟨⟨w1, hw1⟩, _⟩ := (mem_seqSCC_iff M c p).mp hp
        have hcq : M.runFrom c (w1 ++ [a]) = some q := by
          rw [M.runFrom_append, hw1, Option.bind_some, SeqAutomaton.runFrom_cons, hstep]; rfl
        exact hnq ((mem_seqSCC_iff M c q).mpr ⟨⟨w1 ++ [a], hcq⟩, ⟨w_back, hw_back⟩⟩)
  have hle := (hnodup curr edges h).length_le_card
  simp only [List.length_cons, List.length_map] at hle
  omega

theorem mem_condPathsFrom_iff [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) (d : ℕ) (curr : Q) (edges : List (Q × A × Q)) :
    edges ∈ condPathsFrom M d curr ↔ edges.length ≤ d ∧ IsCondPathFrom M curr edges := by
  induction d generalizing curr edges with
  | zero =>
    simp only [condPathsFrom, Nat.le_zero, List.length_eq_zero_iff]
    split_ifs with hacc
    · simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, hacc⟩
      · rintro ⟨rfl, _⟩; rfl
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, h⟩; exact hacc h
  | succ d ih =>
    simp only [condPathsFrom, Finset.mem_union]
    constructor
    · rintro (hb | hs)
      · split_ifs at hb with hacc
        · rw [Finset.mem_singleton] at hb; subst hb
          exact ⟨Nat.zero_le _, hacc⟩
        · cases hb
      · rw [Finset.mem_biUnion] at hs
        obtain ⟨⟨p, a, q⟩, _, hmem⟩ := hs
        split_ifs at hmem with hcond
        · rw [Finset.mem_image] at hmem
          obtain ⟨rest, hrest, rfl⟩ := hmem
          obtain ⟨hlen, hpath⟩ := (ih q rest).mp hrest
          exact ⟨by simp only [List.length_cons]; omega, hcond.1, hcond.2.1, hcond.2.2, hpath⟩
        · cases hmem
    · rintro ⟨hlen, hpath⟩
      cases edges with
      | nil =>
        left
        simp only [IsCondPathFrom] at hpath
        simp [hpath]
      | cons e rest =>
        rcases e with ⟨p, a, q⟩
        rcases hpath with ⟨hp, hstep, hnq, hrest⟩
        right
        rw [Finset.mem_biUnion]
        refine ⟨(p, a, q), Finset.mem_univ _, ?_⟩
        have hcond : p ∈ seqSCC M curr ∧ M.step p a = some q ∧ q ∉ seqSCC M curr :=
          ⟨hp, hstep, hnq⟩
        dsimp only
        simp only [hcond, not_false_eq_true, and_self, ↓reduceIte, Finset.mem_image]
        exact ⟨rest, (ih q rest).mpr ⟨by simp only [List.length_cons] at hlen; omega, hrest⟩, rfl⟩

theorem mem_condPaths_iff [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) (edges : List (Q × A × Q)) :
    edges ∈ condPaths M ↔ IsCondPathFrom M M.start edges := by
  rw [condPaths, mem_condPathsFrom_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.le_of_lt (isCondPathFrom_length_lt M h), h⟩⟩

/-- States belonging to the SCCs along a condensation path `edges` from `curr`. -/
def pathSCCs [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A) :
    Q → List (Q × A × Q) → Finset Q
  | curr, [] => seqSCC M curr
  | curr, (_, _, q) :: rest => seqSCC M curr ∪ pathSCCs M q rest

/-- Final SCC along a condensation path `edges` from `curr`. -/
def lastSCC [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A) :
    Q → List (Q × A × Q) → Finset Q
  | curr, [] => seqSCC M curr
  | _, (_, _, q) :: rest => lastSCC M q rest

theorem start_mem_pathSCCs [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A)
    (curr : Q) (edges : List (Q × A × Q)) : curr ∈ pathSCCs M curr edges := by
  cases edges with
  | nil => exact self_mem_seqSCC M curr
  | cons e rest => exact Finset.mem_union_left _ (self_mem_seqSCC M curr)

theorem lastSCC_subset_pathSCCs [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A)
    (curr : Q) (edges : List (Q × A × Q)) : lastSCC M curr edges ⊆ pathSCCs M curr edges := by
  induction edges generalizing curr with
  | nil => exact Finset.Subset.refl _
  | cons e rest ih =>
    rcases e with ⟨p, a, q⟩
    exact (ih q).trans Finset.subset_union_right

/-- Path subautomaton $\mathcal{A}_\pi$ (`main.tex:650`) keeping only intra-SCC transitions inside
the SCCs of `edges`, the designated inter-SCC transitions `edges`, and accepting states in
`lastSCC`. -/
@[expose] def pathAuto [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) (edges : List (Q × A × Q)) :
    SeqAutomaton {q : Q // q ∈ pathSCCs M M.start edges} A where
  start := ⟨M.start, start_mem_pathSCCs M M.start edges⟩
  step p a := match M.step p.1 a with
    | none => none
    | some q =>
      if hq : q ∈ pathSCCs M M.start edges ∧ (q ∈ seqSCC M p.1 ∨ (p.1, a, q) ∈ edges) then
        some ⟨q, hq.1⟩
      else none
  accept p := decide (p.1 ∈ lastSCC M M.start edges) && M.accept p.1

theorem pathAuto_step_hom [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) (edges : List (Q × A × Q))
    (p : {q : Q // q ∈ pathSCCs M M.start edges}) (a : A)
    (q : {q : Q // q ∈ pathSCCs M M.start edges})
    (h : (pathAuto M edges).step p a = some q) : M.step p.1 a = some q.1 := by
  simp only [pathAuto] at h
  cases hs : M.step p.1 a with
  | none => rw [hs] at h; simp at h
  | some r =>
    rw [hs] at h; dsimp only at h
    by_cases hcond : r ∈ pathSCCs M M.start edges ∧ (r ∈ seqSCC M p.1 ∨ (p.1, a, r) ∈ edges)
    · simp only [hcond, and_self, ↓reduceDIte, Option.some.injEq] at h; rw [← h]
    · simp only [hcond, ↓reduceDIte] at h; cases h

theorem pathAuto_accept_hom [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) (edges : List (Q × A × Q))
    (q : {q : Q // q ∈ pathSCCs M M.start edges})
    (h : (pathAuto M edges).accept q = true) : M.accept q.1 = true := by
  simp only [pathAuto, Bool.and_eq_true] at h; exact h.2

/-- Every intra-SCC walk in `M` between vertices of `seqSCC M curr` (with
`seqSCC M curr ⊆ pathSCCs`) lifts directly to a walk in `pathAuto M edges`. -/
private theorem lift_intraSCC_walk_pathAuto [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) (edges : List (Q × A × Q))
    {curr : Q} (hsub : seqSCC M curr ⊆ pathSCCs M M.start edges)
    {p q : Q} (hp : p ∈ seqSCC M curr) (hq : q ∈ seqSCC M curr) {w : List A}
    (hw : M.runFrom p w = some q) :
    (pathAuto M edges).runFrom ⟨p, hsub hp⟩ w = some ⟨q, hsub hq⟩ := by
  induction w generalizing p with
  | nil =>
    simp only [SeqAutomaton.runFrom_nil, Option.some.injEq] at hw ⊢
    exact Subtype.ext hw
  | cons a w ih =>
    simp only [SeqAutomaton.runFrom_cons] at hw ⊢
    cases hs : M.step p a with
    | none => rw [hs] at hw; simp at hw
    | some r =>
      rw [hs] at hw; dsimp only at hw
      have hr_scc : r ∈ seqSCC M curr := by
        obtain ⟨⟨w1, hw1⟩, _⟩ := (mem_seqSCC_iff M curr p).mp hp
        obtain ⟨_, ⟨w2, hw2⟩⟩ := (mem_seqSCC_iff M curr q).mp hq
        exact (mem_seqSCC_iff M curr r).mpr
          ⟨⟨w1 ++ [a], by
              rw [M.runFrom_append, hw1, Option.bind_some, SeqAutomaton.runFrom_cons, hs]; rfl⟩,
           ⟨w ++ w2, by rw [M.runFrom_append, hw, Option.bind_some, hw2]⟩⟩
      have hr_same : r ∈ seqSCC M p := by rw [seqSCC_eq_of_mem M hp]; exact hr_scc
      have hstep_pa : (pathAuto M edges).step ⟨p, hsub hp⟩ a = some ⟨r, hsub hr_scc⟩ := by
        simp only [pathAuto, hs]
        have hcond : r ∈ pathSCCs M M.start edges ∧ (r ∈ seqSCC M p ∨ (p, a, r) ∈ edges) :=
          ⟨hsub hr_scc, Or.inl hr_same⟩
        simp [hcond]
      rw [hstep_pa]
      exact ih hr_scc hw

/-- Every valid condensation path subautomaton `pathAuto M edges` is automatically trim. -/
theorem pathAuto_isTrim [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) (edges : List (Q × A × Q))
    (hvalid : IsCondPathFrom M M.start edges) : (pathAuto M edges).IsTrim := by
  -- Prove reachability between consecutive SCCs along any tail `es` of `edges`
  have hchain_reach : ∀ (c : Q) (es : List (Q × A × Q)),
      IsCondPathFrom M c es →
      (∀ e ∈ es, e ∈ edges) →
      ∀ (hsub : pathSCCs M c es ⊆ pathSCCs M M.start edges),
      (∀ q (hq : q ∈ pathSCCs M c es),
        ∃ w, (pathAuto M edges).runFrom ⟨c, hsub (start_mem_pathSCCs M c es)⟩ w =
          some ⟨q, hsub hq⟩) ∧
      (∀ q (hq : q ∈ pathSCCs M c es),
        ∃ w qf, ∃ hqf : qf ∈ lastSCC M c es, M.accept qf = true ∧
          (pathAuto M edges).runFrom ⟨q, hsub hq⟩ w =
            some ⟨qf, hsub (lastSCC_subset_pathSCCs M c es hqf)⟩) := by
    intro c es
    induction es generalizing c with
    | nil =>
      intro hval _ hsub
      obtain ⟨qf, hqf, hacc⟩ := hval
      refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
      · obtain ⟨⟨w, hw⟩, _⟩ := (mem_seqSCC_iff M c q).mp hq
        exact ⟨w, lift_intraSCC_walk_pathAuto M edges hsub (self_mem_seqSCC M c) hq hw⟩
      · have hqf_q : qf ∈ seqSCC M q := by rw [seqSCC_eq_of_mem M hq]; exact hqf
        obtain ⟨⟨w, hw⟩, _⟩ := (mem_seqSCC_iff M q qf).mp hqf_q
        exact ⟨w, qf, hqf, hacc, lift_intraSCC_walk_pathAuto M edges hsub hq hqf hw⟩
    | cons e rest ih =>
      rcases e with ⟨p, a, q_next⟩
      rintro ⟨hp, hstep, _, hrest⟩ hmem hsub
      have hsub_c : seqSCC M c ⊆ pathSCCs M M.start edges :=
        Finset.subset_union_left.trans hsub
      have hsub_r : pathSCCs M q_next rest ⊆ pathSCCs M M.start edges :=
        Finset.subset_union_right.trans hsub
      obtain ⟨hreach_r, hcoreach_r⟩ :=
        ih q_next hrest (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hsub_r
      have hstep_pa : (pathAuto M edges).step ⟨p, hsub_c hp⟩ a =
          some ⟨q_next, hsub_r (start_mem_pathSCCs M q_next rest)⟩ := by
        simp only [pathAuto, hstep]
        have hcond : q_next ∈ pathSCCs M M.start edges ∧
            (q_next ∈ seqSCC M p ∨ (p, a, q_next) ∈ edges) :=
          ⟨hsub_r (start_mem_pathSCCs M q_next rest), Or.inr (hmem _ (List.mem_cons_self ..))⟩
        simp [hcond]
      obtain ⟨⟨wc_p, hwc_p⟩, _⟩ := (mem_seqSCC_iff M c p).mp hp
      have hc_to_qn : (pathAuto M edges).runFrom ⟨c, hsub_c (self_mem_seqSCC M c)⟩ (wc_p ++ [a]) =
          some ⟨q_next, hsub_r (start_mem_pathSCCs M q_next rest)⟩ := by
        rw [SeqAutomaton.runFrom_append,
          lift_intraSCC_walk_pathAuto M edges hsub_c (self_mem_seqSCC M c) hp hwc_p,
          Option.bind_some, SeqAutomaton.runFrom_cons, hstep_pa]; rfl
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [pathSCCs, Finset.mem_union] at hx
        rcases hx with hxc | hxr
        · obtain ⟨⟨w, hw⟩, _⟩ := (mem_seqSCC_iff M c x).mp hxc
          exact ⟨w, lift_intraSCC_walk_pathAuto M edges hsub_c (self_mem_seqSCC M c) hxc hw⟩
        · obtain ⟨w, hw⟩ := hreach_r x hxr
          exact ⟨wc_p ++ [a] ++ w, by
            rw [SeqAutomaton.runFrom_append, hc_to_qn, Option.bind_some, hw]⟩
      · rw [pathSCCs, Finset.mem_union] at hx
        rcases hx with hxc | hxr
        · have hp_x : p ∈ seqSCC M x := by rw [seqSCC_eq_of_mem M hxc]; exact hp
          obtain ⟨⟨wx_p, hwx_p⟩, _⟩ := (mem_seqSCC_iff M x p).mp hp_x
          obtain ⟨w2, qf, hqf, hacc, hw2⟩ := hcoreach_r q_next (start_mem_pathSCCs M q_next rest)
          refine ⟨wx_p ++ [a] ++ w2, qf, hqf, hacc, ?_⟩
          have hstep1 : (pathAuto M edges).runFrom ⟨p, hsub_c hp⟩ [a] =
              some ⟨q_next, hsub_r (start_mem_pathSCCs M q_next rest)⟩ := by
            rw [SeqAutomaton.runFrom_cons, hstep_pa]; rfl
          rw [SeqAutomaton.runFrom_append, SeqAutomaton.runFrom_append,
            lift_intraSCC_walk_pathAuto M edges hsub_c hxc hp hwx_p, Option.bind_some,
            hstep1, Option.bind_some, hw2]
        · exact hcoreach_r x hxr
  obtain ⟨hreach, hcoreach⟩ :=
    hchain_reach M.start edges hvalid (fun _ h ↦ h) (Finset.Subset.refl _)
  intro q
  obtain ⟨w₁, hw₁⟩ := hreach q.1 q.2
  obtain ⟨w₂, qf, hqf, hacc, hw₂⟩ := hcoreach q.1 q.2
  refine ⟨⟨w₁, hw₁⟩, ⟨w₂, ⟨qf, lastSCC_subset_pathSCCs M M.start edges hqf⟩, hw₂, ?_⟩⟩
  simp [pathAuto, hqf, hacc]

/-- Extract the sequence of inter-SCC transitions taken by a run of `M` from `p` on word `w`. -/
def extractCondPath [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A) :
    Q → List A → List (Q × A × Q)
  | _, [] => []
  | p, a :: w =>
    match M.step p a with
    | none => []
    | some r =>
      if r ∈ seqSCC M p then extractCondPath M r w
      else (p, a, r) :: extractCondPath M r w

private theorem pathSCCs_eq_of_mem_scc [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) {p r : Q} (hr : r ∈ seqSCC M p) (edges : List (Q × A × Q)) :
    pathSCCs M p edges = pathSCCs M r edges ∧ lastSCC M p edges = lastSCC M r edges := by
  cases edges with
  | nil =>
    simp only [pathSCCs, lastSCC, seqSCC_eq_of_mem M hr, and_self]
  | cons e rest =>
    rcases e with ⟨_, _, q⟩
    simp only [pathSCCs, lastSCC, seqSCC_eq_of_mem M hr, and_self]

private theorem isCondPathFrom_of_mem_scc [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) {p r : Q} (hr : r ∈ seqSCC M p) (edges : List (Q × A × Q)) :
    IsCondPathFrom M r edges → IsCondPathFrom M p edges := by
  cases edges with
  | nil => simp only [IsCondPathFrom, seqSCC_eq_of_mem M hr, imp_self]
  | cons e rest =>
    rcases e with ⟨x, a, y⟩
    simp only [IsCondPathFrom, seqSCC_eq_of_mem M hr, imp_self]

/-- Every accepting word of `M` belongs to `pathAuto M edges` for some `edges ∈ condPaths M`,
and conversely every word in `pathAuto M edges` belongs to `M.lang`. -/
theorem lang_eq_biUnion_pathAuto [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) :
    M.lang = ⋃ edges ∈ condPaths M, (pathAuto M edges).lang := by
  ext w
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨qf, hrun, hacc⟩
    have hex1 : ∀ (w' : List A) (p : Q), M.runFrom p w' = some qf →
        IsCondPathFrom M p (extractCondPath M p w') ∧
        qf ∈ lastSCC M p (extractCondPath M p w') := by
      intro w'
      induction w' with
      | nil =>
        intro p hr
        simp only [SeqAutomaton.runFrom_nil, Option.some.injEq] at hr; subst hr
        exact ⟨⟨p, self_mem_seqSCC M p, hacc⟩, self_mem_seqSCC M p⟩
      | cons a w' ih =>
        intro p hr
        rw [SeqAutomaton.runFrom_cons] at hr
        cases hs : M.step p a with
        | none => rw [hs] at hr; simp at hr
        | some r =>
          rw [hs] at hr
          obtain ⟨hval_r, hqf_r⟩ := ih r hr
          simp only [extractCondPath, hs]
          by_cases hsc : r ∈ seqSCC M p
          · simp only [hsc, ↓reduceIte]
            exact ⟨isCondPathFrom_of_mem_scc M hsc _ hval_r,
              (pathSCCs_eq_of_mem_scc M hsc _).2.symm ▸ hqf_r⟩
          · simp only [hsc, ↓reduceIte]
            exact ⟨⟨self_mem_seqSCC M p, hs, hsc, hval_r⟩, hqf_r⟩
    have hlift : ∀ (allE : List (Q × A × Q)) (w' : List A) (p : Q) (hr : M.runFrom p w' = some qf),
        (∀ e ∈ extractCondPath M p w', e ∈ allE) →
        (hsub : pathSCCs M p (extractCondPath M p w') ⊆ pathSCCs M M.start allE) →
        (pathAuto M allE).runFrom ⟨p, hsub (start_mem_pathSCCs M p _)⟩ w' =
          some ⟨qf, hsub (lastSCC_subset_pathSCCs M p _ (hex1 w' p hr).2)⟩ := by
      intro allE w'
      induction w' with
      | nil =>
        intro p hr _ hsub
        simp only [SeqAutomaton.runFrom_nil, Option.some.injEq] at hr ⊢
        exact Subtype.ext hr
      | cons a w' ih =>
        intro p hr hmem hsub
        rw [SeqAutomaton.runFrom_cons] at hr ⊢
        cases hs : M.step p a with
        | none => rw [hs] at hr; simp at hr
        | some r =>
          rw [hs] at hr
          simp only [extractCondPath, hs] at hmem hsub
          by_cases hsc : r ∈ seqSCC M p
          · simp only [hsc, ↓reduceIte] at hmem hsub
            have hsub_r : pathSCCs M r (extractCondPath M r w') ⊆ pathSCCs M M.start allE := by
              rw [← (pathSCCs_eq_of_mem_scc M hsc _).1]; exact hsub
            have hr_in : r ∈ pathSCCs M M.start allE := hsub_r (start_mem_pathSCCs M r _)
            have hp_in : p ∈ pathSCCs M M.start allE := hsub (start_mem_pathSCCs M p _)
            have hstep_pa : (pathAuto M allE).step ⟨p, hp_in⟩ a = some ⟨r, hr_in⟩ := by
              simp only [pathAuto, hs]
              have hcond : r ∈ pathSCCs M M.start allE ∧ (r ∈ seqSCC M p ∨ (p, a, r) ∈ allE) :=
                ⟨hr_in, Or.inl hsc⟩
              simp [hcond]
            rw [hstep_pa]
            simpa using ih r hr hmem hsub_r
          · simp only [hsc, ↓reduceIte] at hmem hsub
            have hsub_r : pathSCCs M r (extractCondPath M r w') ⊆ pathSCCs M M.start allE :=
              Finset.subset_union_right.trans hsub
            have hr_in : r ∈ pathSCCs M M.start allE := hsub_r (start_mem_pathSCCs M r _)
            have hp_in : p ∈ pathSCCs M M.start allE := hsub (start_mem_pathSCCs M p _)
            have hstep_pa : (pathAuto M allE).step ⟨p, hp_in⟩ a = some ⟨r, hr_in⟩ := by
              simp only [pathAuto, hs]
              have hcond : r ∈ pathSCCs M M.start allE ∧ (r ∈ seqSCC M p ∨ (p, a, r) ∈ allE) :=
                ⟨hr_in, Or.inr (hmem _ (List.mem_cons_self ..))⟩
              simp [hcond]
            rw [hstep_pa]
            simpa using ih r hr (fun e he ↦ hmem e (List.mem_cons_of_mem _ he)) hsub_r
    let es := extractCondPath M M.start w
    obtain ⟨hval, hqf_last⟩ := hex1 w M.start hrun
    refine ⟨es, (mem_condPaths_iff M es).mpr hval,
      ⟨qf, lastSCC_subset_pathSCCs M M.start es hqf_last⟩, ?_, ?_⟩
    · exact hlift es w M.start hrun (fun _ h ↦ h) (Finset.Subset.refl _)
    · simp [pathAuto, es, hqf_last, hacc]
  · rintro ⟨edges, _, q, hrun, hacc⟩
    have hrunM : ∀ (p : {x : Q // x ∈ pathSCCs M M.start edges}) (w' : List A)
        (r : {x : Q // x ∈ pathSCCs M M.start edges}),
        (pathAuto M edges).runFrom p w' = some r → M.runFrom p.1 w' = some r.1 := by
      intro p w'
      induction w' generalizing p with
      | nil =>
        intro r h
        simp only [SeqAutomaton.runFrom_nil, Option.some.injEq] at h ⊢
        exact congrArg Subtype.val h
      | cons a w' ih =>
        intro r h
        rw [SeqAutomaton.runFrom_cons] at h ⊢
        cases hs : (pathAuto M edges).step p a with
        | none => rw [hs] at h; simp at h
        | some s => rw [hs] at h; rw [pathAuto_step_hom M edges p a s hs]; exact ih s r h
    exact ⟨q.1, hrunM _ w q hrun, pathAuto_accept_hom M edges q hacc⟩

/-- Path subtransducer $\mathcal{T}_\pi$ (`main.tex:650-655`) restricting a `MultiOutSeq` `T` to a
condensation path `edges`. -/
@[expose] def MultiOutSeq.pathRestrict [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (T : MultiOutSeq Q A B m) (edges : List (Q × A × Q)) :
    MultiOutSeq {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} A B m where
  auto := pathAuto T.auto edges
  out0 p a := T.out0 p.1 a
  fin0 p := T.fin0 p.1
  outT i p a := T.outT i p.1 a
  finT i p := T.finT i p.1

/-- Earliest SCC position along a condensation path `edges` containing vertex `x`. -/
private def sccPos [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A) :
    Q → List (Q × A × Q) → Q → ℕ
  | _, [], _ => 0
  | curr, (_, _, q) :: rest, x =>
    if x ∈ seqSCC M curr then 0 else 1 + sccPos M q rest x

/-- Any two vertices in `pathAuto M edges` ordered by `sccPos` admit a connecting run in
`pathAuto M edges`. -/
private theorem pathAuto_reach_of_sccPos_le [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (M : SeqAutomaton Q A) (edges : List (Q × A × Q))
    (hvalid : IsCondPathFrom M M.start edges)
    (u v : {q : Q // q ∈ pathSCCs M M.start edges})
    (hle : sccPos M M.start edges u.1 ≤ sccPos M M.start edges v.1) :
    ∃ w : List A, (pathAuto M edges).runFrom u w = some v := by
  have haux : ∀ (c : Q) (es : List (Q × A × Q)),
      IsCondPathFrom M c es →
      (∀ e ∈ es, e ∈ edges) →
      (hsub : pathSCCs M c es ⊆ pathSCCs M M.start edges) →
      ∀ (x y : Q) (hx : x ∈ pathSCCs M c es) (hy : y ∈ pathSCCs M c es),
        sccPos M c es x ≤ sccPos M c es y →
        ∃ w : List A, (pathAuto M edges).runFrom ⟨x, hsub hx⟩ w = some ⟨y, hsub hy⟩ := by
    intro c es
    induction es generalizing c with
    | nil =>
      intro _ _ hsub x y hx hy _
      have hy_x : y ∈ seqSCC M x := by rw [seqSCC_eq_of_mem M hx]; exact hy
      obtain ⟨⟨w, hw⟩, _⟩ := (mem_seqSCC_iff M x y).mp hy_x
      exact ⟨w, lift_intraSCC_walk_pathAuto M edges hsub hx hy hw⟩
    | cons e rest ih =>
      rcases e with ⟨p, a, q_next⟩
      rintro ⟨hp, hstep, _, hrest⟩ hmem hsub x y hx hy hpos
      have hsub_c : seqSCC M c ⊆ pathSCCs M M.start edges := Finset.subset_union_left.trans hsub
      have hsub_r : pathSCCs M q_next rest ⊆ pathSCCs M M.start edges :=
        Finset.subset_union_right.trans hsub
      simp only [sccPos] at hpos
      by_cases hxc : x ∈ seqSCC M c
      · by_cases hyc : y ∈ seqSCC M c
        · have hy_x : y ∈ seqSCC M x := by rw [seqSCC_eq_of_mem M hxc]; exact hyc
          obtain ⟨⟨w, hw⟩, _⟩ := (mem_seqSCC_iff M x y).mp hy_x
          exact ⟨w, lift_intraSCC_walk_pathAuto M edges hsub_c hxc hyc hw⟩
        · have hyr : y ∈ pathSCCs M q_next rest := by
            rw [pathSCCs, Finset.mem_union] at hy; exact hy.resolve_left hyc
          have hp_x : p ∈ seqSCC M x := by rw [seqSCC_eq_of_mem M hxc]; exact hp
          obtain ⟨⟨wxp, hwxp⟩, _⟩ := (mem_seqSCC_iff M x p).mp hp_x
          have hstep_pa : (pathAuto M edges).step ⟨p, hsub_c hp⟩ a =
              some ⟨q_next, hsub_r (start_mem_pathSCCs M q_next rest)⟩ := by
            simp only [pathAuto, hstep]
            have hcond : q_next ∈ pathSCCs M M.start edges ∧
                (q_next ∈ seqSCC M p ∨ (p, a, q_next) ∈ edges) :=
              ⟨hsub_r (start_mem_pathSCCs M q_next rest), Or.inr (hmem _ (List.mem_cons_self ..))⟩
            simp [hcond]
          have hpos_qn : sccPos M q_next rest q_next = 0 := by
            cases rest with
            | nil => rfl
            | cons e' _ => simp [sccPos, self_mem_seqSCC M q_next]
          obtain ⟨w2, hw2⟩ := ih q_next hrest (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
            hsub_r q_next y (start_mem_pathSCCs M q_next rest) hyr
            (by rw [hpos_qn]; exact Nat.zero_le _)
          refine ⟨wxp ++ [a] ++ w2, ?_⟩
          have hstep1 : (pathAuto M edges).runFrom ⟨p, hsub_c hp⟩ [a] =
              some ⟨q_next, hsub_r (start_mem_pathSCCs M q_next rest)⟩ := by
            rw [SeqAutomaton.runFrom_cons, hstep_pa]; rfl
          rw [SeqAutomaton.runFrom_append, SeqAutomaton.runFrom_append,
            lift_intraSCC_walk_pathAuto M edges hsub_c hxc hp hwxp, Option.bind_some,
            hstep1, Option.bind_some, hw2]
      · have hxr : x ∈ pathSCCs M q_next rest := by
          rw [pathSCCs, Finset.mem_union] at hx; exact hx.resolve_left hxc
        have hyc : y ∉ seqSCC M c := by
          intro h; simp [hxc, h] at hpos
        have hyr : y ∈ pathSCCs M q_next rest := by
          rw [pathSCCs, Finset.mem_union] at hy; exact hy.resolve_left hyc
        simp only [hxc, hyc, ↓reduceIte] at hpos
        exact ih q_next hrest (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz)) hsub_r x y hxr hyr
          (by omega)
  exact haux M.start edges hvalid (fun _ h ↦ h) (Finset.Subset.refl _) u.1 v.1 u.2 v.2 hle

/-- **Claim `claim:distclaim`** (`main.tex:656-658`): $\overrightarrow{d}(T) < \infty$ if and only
if for every SCC condensation path $\pi \in \Pi$ of `T.auto`, there exists `i : Fin m`
such that $d(\mathcal{T}_{\pi(0)}, \mathcal{T}_{\pi(i)}) < \infty$. -/
theorem claim_distclaim [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [DecidableEq B]
    (d : EditMetric) (T : MultiOutSeq Q A B m) :
    T.relDistVal d < ⊤ ↔
      ∀ edges ∈ condPaths T.auto, ∃ i : Fin m,
        relDistance (wordDist d) (T.pathRestrict edges).refTrans.rel
          ((T.pathRestrict edges).tgtTrans i).rel < ⊤ := by
  classical
  constructor
  · intro hFin edges hedges
    have hvalid : IsCondPathFrom T.auto T.auto.start edges :=
      (mem_condPaths_iff T.auto edges).mp hedges
    let Tπ := T.pathRestrict edges
    have htrimπ : Tπ.auto.IsTrim := pathAuto_isTrim T.auto edges hvalid
    -- `Tπ.relDistVal d < ⊤` because `(pathAuto T.auto edges).lang ⊆ T.auto.lang`
    have hFinπ : Tπ.relDistVal d < ⊤ := by
      obtain ⟨K, hK⟩ := (T.relDistVal_lt_top_iff d).mp hFin
      refine (Tπ.relDistVal_lt_top_iff d).mpr ⟨K, (Tπ.relDistVal_le_nat_iff d K).mpr fun w hw ↦ ?_⟩
      have hwT : w ∈ T.auto.lang := by
        rw [lang_eq_biUnion_pathAuto T.auto]
        exact Set.mem_biUnion hedges hw
      obtain ⟨i, v₀, vᵢ, h0, hi, hdist⟩ := (T.relDistVal_le_nat_iff d K).mp hK w hwT
      have he0 := seqAuto_hom_eval Subtype.val rfl (pathAuto_step_hom T.auto edges)
        (pathAuto_accept_hom T.auto edges) T.out0 T.fin0 hw
      have hei := seqAuto_hom_eval Subtype.val rfl (pathAuto_step_hom T.auto edges)
        (pathAuto_accept_hom T.auto edges) (T.outT i) (T.finT i) hw
      exact ⟨i, v₀, vᵢ, he0.trans h0, hei.trans hi, hdist⟩
    -- All loops in `Tπ` are connected: sort any finite set `F` by `sccPos`
    have hConn : ∀ F : Finset (MultiOutLoop Tπ), (↑F : Set (MultiOutLoop Tπ)) ⊆ Set.univ →
        ∃ ls : List (MultiOutLoop Tπ), (∀ l ∈ F, l ∈ ls) ∧ LoopsOnSingleRun Tπ ls := by
      intro F _
      let key : MultiOutLoop Tπ → ℕ := fun l ↦ sccPos T.auto T.auto.start edges l.root.1
      let ls := F.toList.mergeSort (fun l₁ l₂ ↦ decide (key l₁ ≤ key l₂))
      have hperm : ls.Perm F.toList := List.mergeSort_perm F.toList _
      have hsorted : ls.Pairwise (fun l₁ l₂ ↦ decide (key l₁ ≤ key l₂) = true) :=
        List.pairwise_mergeSort
          (trans := fun a b c h1 h2 ↦ by
            simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
          (total := fun a b ↦ by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (key a) (key b))
          (l := F.toList)
      have hchain : ∀ xs : List (MultiOutLoop Tπ),
          xs.Pairwise (fun l₁ l₂ ↦ decide (key l₁ ≤ key l₂) = true) → LoopsOnSingleRun Tπ xs := by
        intro xs
        induction xs with
        | nil => intro _; trivial
        | cons l₁ xs ih =>
          cases xs with
          | nil => intro _; trivial
          | cons l₂ rest =>
            intro hpw
            rw [List.pairwise_cons] at hpw
            have hle : key l₁ ≤ key l₂ :=
              decide_eq_true_eq.mp (hpw.1 l₂ (List.mem_cons_self ..))
            exact ⟨pathAuto_reach_of_sccPos_le T.auto edges hvalid l₁.root l₂.root hle, ih hpw.2⟩
      exact ⟨ls, fun l hl ↦ hperm.mem_iff.mpr (Finset.mem_toList.mpr hl), hchain ls hsorted⟩
    obtain ⟨i, hi⟩ := claim_connected d Tπ htrimπ hFinπ Set.univ hConn
    refine ⟨i, (pairedSeq_dist_finite_iff d Tπ.auto htrimπ
      Tπ.out0 (Tπ.outT i) Tπ.fin0 (Tπ.finT i)).mpr ?_⟩
    intro p w qs hw hend
    -- Convert `PairedGraph` walk into `MultiOutLoop Tπ`
    have hwalk_run : ∀ (q : {x : Q // x ∈ pathSCCs T.auto T.auto.start edges}) (w' : List A)
        (rs : List {x : Q // x ∈ pathSCCs T.auto T.auto.start edges}),
        (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).IsWalk q w' rs →
        Tπ.auto.runFrom q w' = some (pathEnd q rs) ∧
        Tπ.refTrans.runFrom q w' =
          some (pathEnd q rs, (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).walkOutL q w' rs) ∧
        (Tπ.tgtTrans i).runFrom q w' =
          some (pathEnd q rs, (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).walkOutR q w' rs) := by
      intro q w'
      induction w' generalizing q with
      | nil => intro rs h; cases rs with | nil => exact ⟨rfl, rfl, rfl⟩ | cons _ _ => exact h.elim
      | cons a w' ih =>
        intro rs h
        cases rs with
        | nil => exact h.elim
        | cons r rs =>
          have hed := h.1
          simp only [pairedSeqGraph_edge] at hed
          cases hs : Tπ.auto.step q a with
          | none => rw [hs] at hed; cases hed
          | some r' =>
            rw [hs, decide_eq_true_eq] at hed; subst hed
            obtain ⟨hm, h0, h1⟩ := ih r rs h.2
            refine ⟨by rw [SeqAutomaton.runFrom_cons, hs]; exact hm, ?_, ?_⟩
            · rw [SeqTransducer.runFrom_cons]
              have hst : Tπ.refTrans.step q a = (Tπ.auto.step q a).map fun z ↦ (z, Tπ.out0 q a) :=
                rfl
              rw [hst, hs, Option.map_some]; dsimp only; rw [h0, Option.map_some]; rfl
            · rw [SeqTransducer.runFrom_cons]
              have hst : (Tπ.tgtTrans i).step q a =
                  (Tπ.auto.step q a).map fun z ↦ (z, Tπ.outT i q a) := rfl
              rw [hst, hs, Option.map_some]; dsimp only; rw [h1, Option.map_some]; rfl
    obtain ⟨hm, h0, h1⟩ := hwalk_run p w qs hw
    rw [hend] at hm h0 h1
    let lp : MultiOutLoop Tπ := ⟨p, w, hm⟩
    have h0eq : lp.out0 = (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).walkOutL p w qs :=
      (Prod.mk.inj (Option.some.inj (lp.runFrom_ref.symm.trans h0))).2
    have h1eq : lp.outT i = (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).walkOutR p w qs :=
      (Prod.mk.inj (Option.some.inj ((lp.runFrom_tgt i).symm.trans h1))).2
    rw [← h0eq, ← h1eq]
    exact hi lp trivial
  · intro hall
    -- Bound each path `edges ∈ condPaths T.auto` by a finite `K_e`, take `Finset.sup`
    have hbound_e : ∀ edges ∈ condPaths T.auto, ∃ i : Fin m, ∃ K_e : ℕ,
        relDistance (wordDist d) (T.pathRestrict edges).refTrans.rel
          ((T.pathRestrict edges).tgtTrans i).rel ≤ K_e := by
      intro edges hedges
      obtain ⟨i, hi⟩ := hall edges hedges
      obtain ⟨K_e, hKe⟩ := relDistance_lt_top_iff.mp hi
      exact ⟨i, K_e, hKe⟩
    let K := (condPaths T.auto).sup fun edges ↦
      if h : edges ∈ condPaths T.auto then (hbound_e edges h).choose_spec.choose else 0
    refine (T.relDistVal_lt_top_iff d).mpr ⟨K, (T.relDistVal_le_nat_iff d K).mpr fun w hw ↦ ?_⟩
    rw [lang_eq_biUnion_pathAuto T.auto] at hw
    simp only [Set.mem_iUnion, exists_prop] at hw
    obtain ⟨edges, hedges, hwπ⟩ := hw
    let i := (hbound_e edges hedges).choose
    let K_e := (hbound_e edges hedges).choose_spec.choose
    have hKe : relDistance (wordDist d) (T.pathRestrict edges).refTrans.rel
        ((T.pathRestrict edges).tgtTrans i).rel ≤ K_e :=
      (hbound_e edges hedges).choose_spec.choose_spec
    have hKe_le : K_e ≤ K := by
      have := Finset.le_sup (f := fun e ↦
        if h : e ∈ condPaths T.auto then (hbound_e e h).choose_spec.choose else 0) hedges
      simpa [hedges, K_e] using this
    obtain ⟨v₀, hv₀⟩ := ((T.pathRestrict edges).dom_refTrans ▸ hwπ :
      w ∈ relDom (T.pathRestrict edges).refTrans.rel)
    obtain ⟨vᵢ, hvᵢ, hdist⟩ := (relDistance_le_nat_iff.mp hKe).2.1 w v₀ hv₀
    have he0 := seqAuto_hom_eval Subtype.val rfl (pathAuto_step_hom T.auto edges)
      (pathAuto_accept_hom T.auto edges) T.out0 T.fin0 hwπ
    have hei := seqAuto_hom_eval Subtype.val rfl (pathAuto_step_hom T.auto edges)
      (pathAuto_accept_hom T.auto edges) (T.outT i) (T.finT i) hwπ
    exact ⟨i, v₀, vᵢ, he0.symm.trans hv₀, hei.symm.trans hvᵢ, hdist.trans hKe_le⟩

/-- Computable decision procedure checking whether a `MultiOutSeq` has finite relative distance. -/
def decideMultiOutFinite [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [DecidableEq B]
    (T : MultiOutSeq Q A B m) : Bool :=
  decide (∀ edges ∈ condPaths T.auto, ∃ i : Fin m,
    (pairedSeqGraph (pathAuto T.auto edges) (T.pathRestrict edges).out0
      ((T.pathRestrict edges).outT i)).decideAllSCCsConjugate = true)

theorem decideMultiOutFinite_eq_true_iff [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    [DecidableEq B] (d : EditMetric) (T : MultiOutSeq Q A B m) :
    decideMultiOutFinite T = true ↔ T.relDistVal d < ⊤ := by
  rw [decideMultiOutFinite, decide_eq_true_eq, claim_distclaim d T]
  constructor <;> intro h edges hedges
  · obtain ⟨i, hi⟩ := h edges hedges
    have htrim := pathAuto_isTrim T.auto edges ((mem_condPaths_iff T.auto edges).mp hedges)
    exact ⟨i, (decidePairedSeqDistFinite_eq_true_iff d (pathAuto T.auto edges) htrim _ _ _ _).mp hi⟩
  · obtain ⟨i, hi⟩ := h edges hedges
    have htrim := pathAuto_isTrim T.auto edges ((mem_condPaths_iff T.auto edges).mp hedges)
    exact ⟨i, (decidePairedSeqDistFinite_eq_true_iff d
      (pathAuto T.auto edges) htrim _ _ _ _).mpr hi⟩

/-- **Lemma `lem:compreldis`** (`main.tex:672-674`): computable decision procedure testing whether
$\overrightarrow{d}(D_0, R) < \infty$ for any sequential transducer `D0` and multi-sequential
transducer `R` (uniformly across `d ∈ {d_lcs, d_l, d_dl}`). -/
def decideRelDistFinite {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] [DecidableEq B]
    (D0 : SeqTransducer Q₀ A B) (R : MultiSeqTransducer Q A B) : Bool :=
  seqSubsetMultiDecide D0 R &&
  decide (∀ mask : Fin R.components.length → Bool, (∃ i, mask i = true) →
    decideMultiOutFinite (partitionProd D0 R.components mask) = true)

theorem decideRelDistFinite_eq_true_iff {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [DecidableEq B]
    (d : EditMetric) (D0 : SeqTransducer Q₀ A B) (R : MultiSeqTransducer Q A B) :
    decideRelDistFinite D0 R = true ↔ relDist (wordDist d) D0.eval R.rel < ⊤ := by
  rw [decideRelDistFinite, Bool.and_eq_true, seqSubsetMultiDecide_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hsub, hall⟩
    rw [relDist_eq_sup_partition d D0 R hsub]
    have hbd : ∀ (mask : Fin R.components.length → Bool) (_ : ∃ i, mask i = true),
        ∃ k : ℕ, relDist (wordDist d)
          (restrictPartialFun D0.eval (partitionClass D0 R.components mask)) R.rel ≤ k := by
      intro mask hne
      have hfin := (decideMultiOutFinite_eq_true_iff d (partitionProd D0 R.components mask)).mp
        (hall mask hne)
      obtain ⟨k, hk⟩ := (MultiOutSeq.relDistVal_lt_top_iff d _).mp hfin
      exact ⟨k, (partitionProd_relDistVal_le_iff d D0 R mask k).mp hk⟩
    classical
    let K := (Finset.univ : Finset (Fin R.components.length → Bool)).sup fun mask ↦
      if h : ∃ i, mask i = true then (hbd mask h).choose else 0
    have hleK : (⨆ (mask : Fin R.components.length → Bool) (_ : ∃ i, mask i = true),
        relDist (wordDist d) (restrictPartialFun D0.eval (partitionClass D0 R.components mask))
          R.rel) ≤ K := by
      refine iSup₂_le fun mask hne ↦ ?_
      have hk := (hbd mask hne).choose_spec
      have hkle : (hbd mask hne).choose ≤ K := by
        have := Finset.le_sup (f := fun m' : Fin R.components.length → Bool ↦
          if h : ∃ i, m' i = true then (hbd m' h).choose else 0) (Finset.mem_univ mask)
        simpa [hne] using this
      exact hk.trans (Nat.cast_le.mpr hkle)
    exact lt_of_le_of_lt hleK (ENat.natCast_lt_top K)
  · intro hlt
    obtain ⟨K, hK⟩ := relDist_lt_top_iff.mp hlt
    have hsub : relDom D0.rel ⊆ relDom R.rel := fun w ⟨v₀, hv₀⟩ ↦
      let ⟨v', hv', _⟩ := relDist_le_nat_iff.mp hK w v₀ hv₀
      ⟨v', hv'⟩
    refine ⟨hsub, fun mask hne ↦ ?_⟩
    rw [decideMultiOutFinite_eq_true_iff d, MultiOutSeq.relDistVal_lt_top_iff]
    refine ⟨K, (partitionProd_relDistVal_le_iff d D0 R mask K).mpr ?_⟩
    rw [relDist_eq_sup_partition d D0 R hsub] at hK
    exact (le_iSup₂ (f := fun (m' : Fin R.components.length → Bool) (_ : ∃ i, m' i = true) ↦
      relDist (wordDist d) (restrictPartialFun D0.eval (partitionClass D0 R.components m'))
        R.rel) mask hne).trans hK

end CondensationPaths

end Papers.arxiv_2605_06269

