module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Nickel, Justo Puerto, Simon Ramoser,
   Alberto Torrejon, "Revisiting transportation problems under Monge costs with applications to
   the Discrete Ordered Median Problem", arXiv:2602.15151 (v1), https://arxiv.org/abs/2602.15151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15151.StaircaseIndices
public import PaperLib.Optimization.LinearProgramming.Transportation

/-!
# Dual Recursion Algorithms and Closed-Form Monge Optimality

This module formalizes the backward and forward dual recursion algorithms along the
northwest-corner staircase path, initialization shift invariance, and closed-form optimal dual
potentials under Monge costs from Section 2 of Stefan Nickel, Justo Puerto, Simon Ramoser, and
Alberto Torrejon, *Revisiting transportation problems under Monge costs with applications to the
Discrete Ordered Median Problem* (`arXiv:2602.15151` (`v1`)).

## Main declarations

- `DualState`, `dualState_ext`: dual potential state `(u, v)`.
- `dualBackwardStep`, `dualBackwardAt`, `dualBackward`, `dualBackward_snd_last`,
  `dualBackward_add_eq_of_mem_nwPath`: Algorithm 2 (backward dual recursion) and slackness.
- `dualForwardStep`, `dualForwardAt`, `dualForwardWithInitU`, `dualForwardWithInitV`,
  `dualForward`, `dualForwardWithInitU_fst_zero`, `dualForwardWithInitV_snd_zero`:
  Algorithm 3 (forward dual recursion) with general `u_0` and `v_0` initializations.
- `eq_shift_of_add_eq_on_nwPath`: constant-shift uniqueness on `nwPath s d`.
- `uFormula`, `vFormula`, `uAltFormula`, `vAltFormula`,
  `isTransportDualFeasible_uFormula_vFormula`, `isTransportDualFeasible_uAltFormula_vAltFormula`,
  `isTransportDualFeasible_of_add_eq_on_nwPath`: closed-form duals and direct Monge feasibility.
- `dualForward_eq_dualBackward_shift`, `isTransportDualOptimal_dualBackward`,
  `isTransportDualOptimal_dualForward`, `isTransportPrimalOptimal_nwMatrix_of_isMonge`,
  `dualForward_dotProduct_eq_dualBackward`: Lemma 2.3 (correctness and Monge optimality).
- `dualForwardWithInitU_eq_shift`, `dualForwardWithInitV_eq_shift`: Lemma 2.4.
- `dualForward_fst_eq`, `dualForward_snd_eq`, `dualForwardInitV_fst_eq`,
  `dualForwardInitV_snd_eq`, `dualForwardInitV_zero_eq_dualForward_shift`: Lemmas 2.5 and 2.6.
- `exists_monge_tp_nw_dual_witness`: non-degenerate `2 × 3` Monge primal-dual witness.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`lines 225–326`):
dual LP `\eqref{transportation_dual}` (`lines 226–232`), Algorithm 2 (`\label{dual_algo_backward}`,
`lines 235–250`), Algorithm 3 (`\label{dual_algo_forward}`, `lines 254–269`), Lemma 2.3
(`\label{lemma_correctness}`, `lines 271–283`), Lemma 2.4 (`\label{lemma_initialization}`,
`lines 287–294`), Lemma 2.5 (`\label{lemma_u_v_formulas}`, `\eqref{u_formula}`, `\eqref{v_formula}`,
`lines 302–313`), and Lemma 2.6 (`\label{lemma_u_v_formulas_alternative}`,
`\eqref{u_formula_alternative}`, `\eqref{v_formula_alternative}`, `lines 317–325`). All proofs rely
solely on standard Lean axioms; no external megatheorems are used. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2602_15151

/-! ### 1. Dual state and Algorithm 2 (backward dual recursion) -/

/-- Dual potential state `(u, v)` maintained during backward and forward recursions. -/
@[ext]
structure DualState (p q : ℕ) where
  /-- Row potentials `u : Fin p → ℝ`. -/
  u : Fin p → ℝ
  /-- Column potentials `v : Fin q → ℝ`. -/
  v : Fin q → ℝ

/-- Extensionality principle for `DualState`. -/
theorem dualState_ext {p q : ℕ} {st₁ st₂ : DualState p q}
    (hu : st₁.u = st₂.u) (hv : st₁.v = st₂.v) : st₁ = st₂ := DualState.ext hu hv

/-- Definitional equation for `DualState.mk`. -/
lemma dualState_eta {p q : ℕ} (st : DualState p q) : ⟨st.u, st.v⟩ = st := rfl

/-- Single backward update at `0`-indexed step `t` in Algorithm 2 (`dual_algo_backward`). -/
noncomputable def dualBackwardStep {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (t : ℕ) (st : DualState p q) : DualState p q :=
  if ht : t < p + q - 1 then
    let a := nwCell s d hp hq ⟨t, ht⟩
    match (if hlt : t < p + q - 2 then nwMove s d ⟨t, hlt⟩ else .down) with
    | .down => ⟨Function.update st.u a.1 (c a.1 a.2 - st.v a.2), st.v⟩
    | .right => ⟨st.u, Function.update st.v a.2 (c a.1 a.2 - st.u a.1)⟩
  else st

/-- Unapplied definitional equation for `dualBackwardStep`. -/
lemma dualBackwardStep_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (t : ℕ) :
    dualBackwardStep c s d hp hq t = fun st ↦
      if ht : t < p + q - 1 then
        let a := nwCell s d hp hq ⟨t, ht⟩
        match (if hlt : t < p + q - 2 then nwMove s d ⟨t, hlt⟩ else .down) with
        | .down => ⟨Function.update st.u a.1 (c a.1 a.2 - st.v a.2), st.v⟩
        | .right => ⟨st.u, Function.update st.v a.2 (c a.1 a.2 - st.u a.1)⟩
      else st := by rfl

/-- Pointwise evaluation of `dualBackwardStep`. -/
@[grind =]
lemma dualBackwardStep_apply {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (t : ℕ) (st : DualState p q) :
    dualBackwardStep c s d hp hq t st =
      if ht : t < p + q - 1 then
        let a := nwCell s d hp hq ⟨t, ht⟩
        match (if hlt : t < p + q - 2 then nwMove s d ⟨t, hlt⟩ else .down) with
        | .down => ⟨Function.update st.u a.1 (c a.1 a.2 - st.v a.2), st.v⟩
        | .right => ⟨st.u, Function.update st.v a.2 (c a.1 a.2 - st.u a.1)⟩
      else st := by rfl

/-- Backward recursion state after completing iterations `p + q - 2` down to `t`. -/
noncomputable def dualBackwardAt {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (t : ℕ) : DualState p q :=
  if _ht : t < p + q - 1 then
    dualBackwardStep c s d hp hq t (dualBackwardAt c s d hp hq (t + 1))
  else ⟨0, Function.update 0 ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ 0⟩
termination_by p + q - 1 - t

/-- Unapplied definitional equation for `dualBackwardAt`. -/
lemma dualBackwardAt_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) :
    dualBackwardAt c s d hp hq = fun t ↦
      if _ht : t < p + q - 1 then
        dualBackwardStep c s d hp hq t (dualBackwardAt c s d hp hq (t + 1))
      else ⟨0, Function.update 0 ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ 0⟩ := by
  ext1 t; rw [dualBackwardAt]

/-- Step equation for `dualBackwardAt` when `t < p + q - 1`. -/
lemma dualBackwardAt_of_lt {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) {t : ℕ} (ht : t < p + q - 1) :
    dualBackwardAt c s d hp hq t =
      dualBackwardStep c s d hp hq t (dualBackwardAt c s d hp hq (t + 1)) := by
  rw [dualBackwardAt]; split_ifs; rfl

/-- Base equation for `dualBackwardAt` when `p + q - 1 ≤ t`. -/
lemma dualBackwardAt_of_le {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) {t : ℕ} (ht : p + q - 1 ≤ t) :
    dualBackwardAt c s d hp hq t =
      ⟨0, Function.update 0 ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ 0⟩ := by
  rw [dualBackwardAt]; split_ifs with h <;> [omega; rfl]

/-- Algorithm 2: returns `(u, v)` computed backward along `nwPath`
from `v_{q - 1} := 0` and `η_{T - 1} := .down`. -/
noncomputable def dualBackward {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) : (Fin p → ℝ) × (Fin q → ℝ) :=
  let st := dualBackwardAt c s d hp hq 0; (st.u, st.v)

/-- Definitional equation for `dualBackward`. -/
@[grind =]
lemma dualBackward_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) :
    dualBackward c s d hp hq =
      ((dualBackwardAt c s d hp hq 0).u, (dualBackwardAt c s d hp hq 0).v) := by rfl

private lemma nwCell_fst_lt_of_down_lt {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) {t₁ : ℕ} {t₂ : Fin (p + q - 1)}
    (hlt : t₁ < p + q - 2) (hdir : nwMove s d ⟨t₁, hlt⟩ = .down) (hcmp : t₁ < t₂.val) :
    (nwCell s d hp hq ⟨t₁, by omega⟩).1 < (nwCell s d hp hq t₂).1 := by
  have h1 := congrArg (fun x ↦ x.1.val) (nwCell_succ_of_down hp hq hs hd hmass hdir)
  have h2 := nwCell_fst_monotone hp hq hs hd hmass
    (show (⟨t₁ + 1, by omega⟩ : Fin (p + q - 1)) ≤ t₂ from hcmp)
  rw [Fin.le_def] at h2; exact Fin.lt_def.mpr (by dsimp only at h1 h2; omega)

private lemma nwCell_snd_lt_of_right_lt {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) {t₁ : ℕ} {t₂ : Fin (p + q - 1)}
    (hlt : t₁ < p + q - 2) (hdir : nwMove s d ⟨t₁, hlt⟩ = .right) (hcmp : t₁ < t₂.val) :
    (nwCell s d hp hq ⟨t₁, by omega⟩).2 < (nwCell s d hp hq t₂).2 := by
  have h1 := congrArg (fun x ↦ x.2.val) (nwCell_succ_of_right hp hq hs hd hmass hdir)
  have h2 := nwCell_snd_monotone hp hq hs hd hmass
    (show (⟨t₁ + 1, by omega⟩ : Fin (p + q - 1)) ≤ t₂ from hcmp)
  rw [Fin.le_def] at h2; exact Fin.lt_def.mpr (by dsimp only at h1 h2; omega)

private lemma nwCell_fst_lt_of_lt_down {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) {t' : Fin (p + q - 1)} {n : ℕ} (hn : n < p + q - 1)
    (hn0 : 0 < n) (hdir : nwMove s d ⟨n - 1, by omega⟩ = .down) (hlt : t'.val < n) :
    (nwCell s d hp hq t').1 < (nwCell s d hp hq ⟨n, hn⟩).1 :=
  (nwCell_fst_monotone hp hq hs hd hmass (Fin.le_def.mpr (show t'.val ≤ n - 1 by omega))).trans_lt
    (nwCell_fst_lt_of_down_lt hp hq hs hd hmass (t₂ := ⟨n, hn⟩) (by omega) hdir (by dsimp; omega))

private lemma nwCell_snd_lt_of_lt_right {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) {t' : Fin (p + q - 1)} {n : ℕ} (hn : n < p + q - 1)
    (hn0 : 0 < n) (hdir : nwMove s d ⟨n - 1, by omega⟩ = .right) (hlt : t'.val < n) :
    (nwCell s d hp hq t').2 < (nwCell s d hp hq ⟨n, hn⟩).2 :=
  (nwCell_snd_monotone hp hq hs hd hmass (Fin.le_def.mpr (show t'.val ≤ n - 1 by omega))).trans_lt
    (nwCell_snd_lt_of_right_lt hp hq hs hd hmass (t₂ := ⟨n, hn⟩) (by omega) hdir (by dsimp; omega))

private lemma dualBackwardAt_snd_last {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    ∀ k t : ℕ, p + q - 1 - t = k →
      (dualBackwardAt c s d hp hq t).v ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ = 0 := by
  intro k; induction k with
  | zero => intro t hk; rw [dualBackwardAt_of_le c s d hp hq (by omega)]; simp
  | succ k ih =>
    intro t hk; have ht : t < p + q - 1 := by omega
    have hnext := ih (t + 1) (by omega)
    rw [dualBackwardAt_of_lt c s d hp hq ht, dualBackwardStep_apply]; simp only [ht, ↓reduceDIte]
    split_ifs with hlt
    · rcases hdir : nwMove s d ⟨t, hlt⟩ with _ | _
      · exact hnext
      · have hsnd := nwCell_snd_lt_of_right hp hq hs hd hmass hdir
        have hne : ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ ≠ (nwCell s d hp hq ⟨t, ht⟩).2 := by
          intro heq; have hv := congrArg Fin.val heq; dsimp at hv hsnd; omega
        dsimp only; rw [Function.update_of_ne hne]; exact hnext
    · exact hnext

/-- Algorithm 2 fixes the final column potential `v (q - 1) = 0`. -/
@[simp]
theorem dualBackward_snd_last {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    (dualBackward c s d hp hq).2 ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ = 0 := by
  rw [dualBackward_def]; exact dualBackwardAt_snd_last c hp hq hs hd hmass (p + q - 1) 0 (by omega)

private lemma dualBackwardAt_add_eq {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    ∀ k t : ℕ, p + q - 1 - t = k → ∀ t' : Fin (p + q - 1), t ≤ t'.val →
      (dualBackwardAt c s d hp hq t).u (nwCell s d hp hq t').1 +
        (dualBackwardAt c s d hp hq t).v (nwCell s d hp hq t').2 =
        c (nwCell s d hp hq t').1 (nwCell s d hp hq t').2 := by
  intro k; induction k with
  | zero => intro t hk t' ht'; have := t'.isLt; omega
  | succ k ih =>
    intro t hk t' ht'; have ht : t < p + q - 1 := by omega
    have hih := ih (t + 1) (by omega) t'
    rw [dualBackwardAt_of_lt c s d hp hq ht, dualBackwardStep_apply]; simp only [ht, ↓reduceDIte]
    rcases eq_or_lt_of_le ht' with hteq | htlt
    · rw [show t' = ⟨t, ht⟩ from Fin.ext hteq.symm]
      split_ifs with hlt
      · cases nwMove s d ⟨t, hlt⟩ <;> dsimp only <;> rw [Function.update_self] <;> ring
      · dsimp only; rw [Function.update_self]; ring
    · have hnext := hih (by omega)
      split_ifs with hlt
      · rcases hdir : nwMove s d ⟨t, hlt⟩ with _ | _
        · dsimp only
          rw [Function.update_of_ne (ne_of_gt
            (nwCell_fst_lt_of_down_lt hp hq hs hd hmass hlt hdir htlt))]
          exact hnext
        · dsimp only
          rw [Function.update_of_ne (ne_of_gt
            (nwCell_snd_lt_of_right_lt hp hq hs hd hmass hlt hdir htlt))]
          exact hnext
      · omega

/-- Complementary slackness along `nwPath s d` for Algorithm 2 (`dualBackward`). -/
theorem dualBackward_add_eq_of_mem_nwPath {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j)
    {i : Fin p} {j : Fin q} (hmem : (i, j) ∈ nwPath s d) :
    (dualBackward c s d hp hq).1 i + (dualBackward c s d hp hq).2 j = c i j := by
  rw [nwPath_eq_range s d hp hq, Set.mem_range] at hmem; obtain ⟨t', ht'⟩ := hmem
  obtain ⟨rfl, rfl⟩ : i = (nwCell s d hp hq t').1 ∧ j = (nwCell s d hp hq t').2 := by simp [ht']
  rw [dualBackward_def]
  exact dualBackwardAt_add_eq c hp hq hs hd hmass (p + q - 1) 0 (by omega) t' (Nat.zero_le _)

/-! ### 2. Algorithm 3 (forward dual recursion) -/

/-- Single forward update at `0`-indexed step `t` in Algorithm 3 (`dual_algo_forward`) with
initial direction `dir₀` used at `t = 0`. -/
noncomputable def dualForwardStep {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (dir₀ : NwDir) (t : ℕ)
    (st : DualState p q) : DualState p q :=
  if ht : t < p + q - 1 then
    let a := nwCell s d hp hq ⟨t, ht⟩
    match (if ht0 : t = 0 then dir₀ else nwMove s d ⟨t - 1, by omega⟩) with
    | .down => ⟨Function.update st.u a.1 (c a.1 a.2 - st.v a.2), st.v⟩
    | .right => ⟨st.u, Function.update st.v a.2 (c a.1 a.2 - st.u a.1)⟩
  else st

/-- Unapplied definitional equation for `dualForwardStep`. -/
lemma dualForwardStep_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (dir₀ : NwDir) (t : ℕ) :
    dualForwardStep c s d hp hq dir₀ t = fun st ↦
      if ht : t < p + q - 1 then
        let a := nwCell s d hp hq ⟨t, ht⟩
        match (if ht0 : t = 0 then dir₀ else nwMove s d ⟨t - 1, by omega⟩) with
        | .down => ⟨Function.update st.u a.1 (c a.1 a.2 - st.v a.2), st.v⟩
        | .right => ⟨st.u, Function.update st.v a.2 (c a.1 a.2 - st.u a.1)⟩
      else st := by rfl

/-- Pointwise evaluation of `dualForwardStep`. -/
@[grind =]
lemma dualForwardStep_apply {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (dir₀ : NwDir) (t : ℕ) (st : DualState p q) :
    dualForwardStep c s d hp hq dir₀ t st =
      if ht : t < p + q - 1 then
        let a := nwCell s d hp hq ⟨t, ht⟩
        match (if ht0 : t = 0 then dir₀ else nwMove s d ⟨t - 1, by omega⟩) with
        | .down => ⟨Function.update st.u a.1 (c a.1 a.2 - st.v a.2), st.v⟩
        | .right => ⟨st.u, Function.update st.v a.2 (c a.1 a.2 - st.u a.1)⟩
      else st := by rfl

/-- Forward recursion state after `n` iterations from `init` and initial direction `dir₀`. -/
noncomputable def dualForwardAt {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (dir₀ : NwDir) (init : DualState p q) :
    ℕ → DualState p q
  | 0 => init
  | n + 1 => dualForwardStep c s d hp hq dir₀ n (dualForwardAt c s d hp hq dir₀ init n)

/-- Unapplied definitional equation for `dualForwardAt`. -/
lemma dualForwardAt_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (dir₀ : NwDir) (init : DualState p q) :
    dualForwardAt c s d hp hq dir₀ init = fun n ↦
      match n with
      | 0 => init
      | k + 1 => dualForwardStep c s d hp hq dir₀ k (dualForwardAt c s d hp hq dir₀ init k) := by
  ext1 n; cases n <;> rfl

/-- Base equation `dualForwardAt ... 0 = init`. -/
@[simp, grind =]
lemma dualForwardAt_zero {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (dir₀ : NwDir) (init : DualState p q) :
    dualForwardAt c s d hp hq dir₀ init 0 = init := by rw [dualForwardAt]

/-- Recurrence equation for `dualForwardAt`. -/
@[simp, grind =]
lemma dualForwardAt_succ {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (dir₀ : NwDir) (init : DualState p q) (n : ℕ) :
    dualForwardAt c s d hp hq dir₀ init (n + 1) =
      dualForwardStep c s d hp hq dir₀ n (dualForwardAt c s d hp hq dir₀ init n) := by
  rw [dualForwardAt]

/-- Forward dual recursion initialized with `u 0 := b` and `η_{-1} := .right`. -/
noncomputable def dualForwardWithInitU {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (b : ℝ) :
    (Fin p → ℝ) × (Fin q → ℝ) :=
  let st := dualForwardAt c s d hp hq .right ⟨Function.update 0 ⟨0, hp⟩ b, 0⟩ (p + q - 1)
  (st.u, st.v)

/-- Definitional equation for `dualForwardWithInitU`. -/
@[grind =]
lemma dualForwardWithInitU_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (b : ℝ) :
    dualForwardWithInitU c s d hp hq b =
      ((dualForwardAt c s d hp hq .right ⟨Function.update 0 ⟨0, hp⟩ b, 0⟩ (p + q - 1)).u,
        (dualForwardAt c s d hp hq .right ⟨Function.update 0 ⟨0, hp⟩ b, 0⟩ (p + q - 1)).v) := by
  rfl

/-- Forward dual recursion initialized with `v 0 := b` and `η_{-1} := .down`. -/
noncomputable def dualForwardWithInitV {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (b : ℝ) :
    (Fin p → ℝ) × (Fin q → ℝ) :=
  let st := dualForwardAt c s d hp hq .down ⟨0, Function.update 0 ⟨0, hq⟩ b⟩ (p + q - 1)
  (st.u, st.v)

/-- Definitional equation for `dualForwardWithInitV`. -/
@[grind =]
lemma dualForwardWithInitV_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) (b : ℝ) :
    dualForwardWithInitV c s d hp hq b =
      ((dualForwardAt c s d hp hq .down ⟨0, Function.update 0 ⟨0, hq⟩ b⟩ (p + q - 1)).u,
        (dualForwardAt c s d hp hq .down ⟨0, Function.update 0 ⟨0, hq⟩ b⟩ (p + q - 1)).v) := by
  rfl

/-- Algorithm 3: forward dual recursion at `u 0 := 0`. -/
noncomputable def dualForward {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) : (Fin p → ℝ) × (Fin q → ℝ) :=
  dualForwardWithInitU c s d hp hq 0

/-- Definitional equation for `dualForward`. -/
lemma dualForward_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (s : Fin p → ℝ)
    (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) :
    dualForward c s d hp hq = dualForwardWithInitU c s d hp hq 0 := by rfl

/-- `dualForwardWithInitU` fixes `u 0 = b`. -/
@[simp]
theorem dualForwardWithInitU_fst_zero {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (b : ℝ) :
    (dualForwardWithInitU c s d hp hq b).1 ⟨0, hp⟩ = b := by
  suffices ∀ n ≤ p + q - 1,
      (dualForwardAt c s d hp hq .right ⟨Function.update 0 ⟨0, hp⟩ b, 0⟩ n).u ⟨0, hp⟩ = b from
    this (p + q - 1) le_rfl
  intro n hn; induction n with
  | zero => simp
  | succ n ih =>
    have hih := ih (by omega)
    rw [dualForwardAt_succ, dualForwardStep_apply]
    simp only [show n < p + q - 1 by omega, ↓reduceDIte]
    split_ifs with hn0
    · exact hih
    · rcases hdir : nwMove s d ⟨n - 1, by omega⟩ with _ | _
      · have hlt := nwCell_fst_lt_of_lt_down hp hq hs hd hmass (t' := ⟨0, by omega⟩)
          (show n < p + q - 1 by omega) (by omega) hdir (by dsimp; omega)
        rw [nwCell_zero] at hlt; dsimp only; rw [Function.update_of_ne (ne_of_lt hlt)]; exact hih
      · exact hih

/-- `dualForward` fixes `u 0 = 0`. -/
@[simp]
theorem dualForward_fst_zero {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    (dualForward c s d hp hq).1 ⟨0, hp⟩ = 0 := by
  rw [dualForward_def]; exact dualForwardWithInitU_fst_zero c hp hq hs hd hmass 0

/-- `dualForwardWithInitV` fixes `v 0 = b`. -/
@[simp]
theorem dualForwardWithInitV_snd_zero {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (b : ℝ) :
    (dualForwardWithInitV c s d hp hq b).2 ⟨0, hq⟩ = b := by
  suffices ∀ n ≤ p + q - 1,
      (dualForwardAt c s d hp hq .down ⟨0, Function.update 0 ⟨0, hq⟩ b⟩ n).v ⟨0, hq⟩ = b from
    this (p + q - 1) le_rfl
  intro n hn; induction n with
  | zero => simp
  | succ n ih =>
    have hih := ih (by omega)
    rw [dualForwardAt_succ, dualForwardStep_apply]
    simp only [show n < p + q - 1 by omega, ↓reduceDIte]
    split_ifs with hn0
    · exact hih
    · rcases hdir : nwMove s d ⟨n - 1, by omega⟩ with _ | _
      · exact hih
      · have hlt := nwCell_snd_lt_of_lt_right hp hq hs hd hmass (t' := ⟨0, by omega⟩)
          (show n < p + q - 1 by omega) (by omega) hdir (by dsimp; omega)
        rw [nwCell_zero] at hlt; dsimp only; rw [Function.update_of_ne (ne_of_lt hlt)]; exact hih

private lemma dualForwardAt_add_eq {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j)
    (dir₀ : NwDir) (init : DualState p q) :
    ∀ n ≤ p + q - 1, ∀ t' : Fin (p + q - 1), t'.val < n →
      (dualForwardAt c s d hp hq dir₀ init n).u (nwCell s d hp hq t').1 +
        (dualForwardAt c s d hp hq dir₀ init n).v (nwCell s d hp hq t').2 =
        c (nwCell s d hp hq t').1 (nwCell s d hp hq t').2 := by
  intro n hn; induction n with
  | zero => intro t' ht'; omega
  | succ n ih =>
    intro t' ht'; have hlt_n : n < p + q - 1 := by omega
    rw [dualForwardAt_succ, dualForwardStep_apply]; simp only [hlt_n, ↓reduceDIte]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht') with ht'lt | ht'eq
    · have hih := ih (by omega) t' ht'lt
      split_ifs with hn0
      · omega
      · rcases hdir : nwMove s d ⟨n - 1, by omega⟩ with _ | _
        · dsimp only
          rw [Function.update_of_ne (ne_of_lt
            (nwCell_fst_lt_of_lt_down hp hq hs hd hmass hlt_n (by omega) hdir ht'lt))]
          exact hih
        · dsimp only
          rw [Function.update_of_ne (ne_of_lt
            (nwCell_snd_lt_of_lt_right hp hq hs hd hmass hlt_n (by omega) hdir ht'lt))]
          exact hih
    · rw [show t' = ⟨n, hlt_n⟩ from Fin.ext ht'eq]
      split_ifs with hn0
      · cases dir₀ <;> dsimp only <;> rw [Function.update_self] <;> ring
      · cases nwMove s d ⟨n - 1, by omega⟩ <;> dsimp only <;> rw [Function.update_self] <;> ring

private lemma dualForwardAt_add_eq_of_mem_nwPath {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j)
    (dir₀ : NwDir) (init : DualState p q) {i : Fin p} {j : Fin q} (hmem : (i, j) ∈ nwPath s d) :
    (dualForwardAt c s d hp hq dir₀ init (p + q - 1)).u i +
      (dualForwardAt c s d hp hq dir₀ init (p + q - 1)).v j = c i j := by
  rw [nwPath_eq_range s d hp hq, Set.mem_range] at hmem; obtain ⟨t', ht'⟩ := hmem
  obtain ⟨rfl, rfl⟩ : i = (nwCell s d hp hq t').1 ∧ j = (nwCell s d hp hq t').2 := by simp [ht']
  exact dualForwardAt_add_eq c hp hq hs hd hmass dir₀ init (p + q - 1) le_rfl t' t'.isLt

/-- Complementary slackness along `nwPath s d` for `dualForwardWithInitU`. -/
theorem dualForwardWithInitU_add_eq_of_mem_nwPath {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (b : ℝ) {i : Fin p} {j : Fin q}
    (hmem : (i, j) ∈ nwPath s d) :
    (dualForwardWithInitU c s d hp hq b).1 i + (dualForwardWithInitU c s d hp hq b).2 j =
      c i j := by
  rw [dualForwardWithInitU_def]
  exact dualForwardAt_add_eq_of_mem_nwPath c hp hq hs hd hmass .right _ hmem

/-- Complementary slackness along `nwPath s d` for `dualForwardWithInitV`. -/
theorem dualForwardWithInitV_add_eq_of_mem_nwPath {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (b : ℝ) {i : Fin p} {j : Fin q}
    (hmem : (i, j) ∈ nwPath s d) :
    (dualForwardWithInitV c s d hp hq b).1 i + (dualForwardWithInitV c s d hp hq b).2 j =
      c i j := by
  rw [dualForwardWithInitV_def]
  exact dualForwardAt_add_eq_of_mem_nwPath c hp hq hs hd hmass .down _ hmem

/-- Complementary slackness along `nwPath s d` for Algorithm 3 (`dualForward`). -/
theorem dualForward_add_eq_of_mem_nwPath {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) {i : Fin p} {j : Fin q}
    (hmem : (i, j) ∈ nwPath s d) :
    (dualForward c s d hp hq).1 i + (dualForward c s d hp hq).2 j = c i j :=
  dualForwardWithInitU_add_eq_of_mem_nwPath c hp hq hs hd hmass 0 hmem

/-! ### 3. Uniqueness up to constant shift along the northwest-corner staircase -/

private lemma eq_shift_on_nwCell {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) {u u' : Fin p → ℝ} {v v' : Fin q → ℝ}
    (huv : ∀ i j, (i, j) ∈ nwPath s d → u i + v j = c i j)
    (huv' : ∀ i j, (i, j) ∈ nwPath s d → u' i + v' j = c i j) :
    ∀ t (ht : t < p + q - 1),
      u' (nwCell s d hp hq ⟨t, ht⟩).1 = u (nwCell s d hp hq ⟨t, ht⟩).1 -
        (u ⟨0, hp⟩ - u' ⟨0, hp⟩) ∧
      v' (nwCell s d hp hq ⟨t, ht⟩).2 = v (nwCell s d hp hq ⟨t, ht⟩).2 +
        (u ⟨0, hp⟩ - u' ⟨0, hp⟩) := by
  intro t; induction t with
  | zero =>
    intro ht
    have h0 := huv ⟨0, hp⟩ ⟨0, hq⟩ (zero_mem_nwPath s d hp hq)
    have h0' := huv' ⟨0, hp⟩ ⟨0, hq⟩ (zero_mem_nwPath s d hp hq)
    rw [nwCell_zero s d hp hq]; exact ⟨by ring, by linarith⟩
  | succ t ih =>
    intro ht; obtain ⟨ihu, ihv⟩ := ih (by omega)
    set tm : Fin (p + q - 2) := ⟨t, by omega⟩
    have hmem : nwCell s d hp hq ⟨t + 1, ht⟩ ∈ nwPath s d := nwCell_mem_nwPath s d hp hq _
    have h1 := huv _ _ hmem; have h1' := huv' _ _ hmem
    rcases hdir : nwMove s d tm with _ | _
    · have hv_eq : (nwCell s d hp hq ⟨t + 1, ht⟩).2 = (nwCell s d hp hq ⟨t, by omega⟩).2 := by
        simpa [tm] using congrArg Prod.snd (nwCell_succ_of_down hp hq hs hd hmass hdir)
      rw [hv_eq] at h1 h1' ⊢; exact ⟨by linarith, ihv⟩
    · have hu_eq : (nwCell s d hp hq ⟨t + 1, ht⟩).1 = (nwCell s d hp hq ⟨t, by omega⟩).1 := by
        simpa [tm] using congrArg Prod.fst (nwCell_succ_of_right hp hq hs hd hmass hdir)
      rw [hu_eq] at h1 h1' ⊢; exact ⟨ihu, by linarith⟩

/-- Any two dual potential pairs satisfying complementary slackness `u i + v j = c i j` on
`nwPath s d` differ by a global constant shift `δ = u 0 - u' 0`. -/
theorem eq_shift_of_add_eq_on_nwPath {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) {u u' : Fin p → ℝ} {v v' : Fin q → ℝ}
    (huv : ∀ i j, (i, j) ∈ nwPath s d → u i + v j = c i j)
    (huv' : ∀ i j, (i, j) ∈ nwPath s d → u' i + v' j = c i j) :
    (∀ i : Fin p, u' i = u i - (u ⟨0, hp⟩ - u' ⟨0, hp⟩)) ∧
      (∀ j : Fin q, v' j = v j + (u ⟨0, hp⟩ - u' ⟨0, hp⟩)) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j, hj⟩ := exists_mem_nwPath_row hq hs hd hmass i
    rw [nwPath_eq_range s d hp hq, Set.mem_range] at hj; obtain ⟨t, ht⟩ := hj
    have hi : i = (nwCell s d hp hq t).1 := by simp [ht]
    rw [hi]; exact (eq_shift_on_nwCell hp hq hs hd hmass huv huv' t.val t.isLt).1
  · obtain ⟨i, hi⟩ := exists_mem_nwPath_col hp hs hd hmass j
    rw [nwPath_eq_range s d hp hq, Set.mem_range] at hi; obtain ⟨t, ht⟩ := hi
    have hj : j = (nwCell s d hp hq t).2 := by simp [ht]
    rw [hj]; exact (eq_shift_on_nwCell hp hq hs hd hmass huv huv' t.val t.isLt).2

private lemma eq_shift_of_add_eq_const {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) {u u' : Fin p → ℝ} {v v' : Fin q → ℝ}
    (huv : ∀ i j, (i, j) ∈ nwPath s d → u i + v j = c i j)
    (huv' : ∀ i j, (i, j) ∈ nwPath s d → u' i + v' j = c i j) {δ : ℝ}
    (hδ : u ⟨0, hp⟩ - u' ⟨0, hp⟩ = -δ) :
    (∀ i : Fin p, u' i = u i + δ) ∧ (∀ j : Fin q, v' j = v j - δ) := by
  have h := eq_shift_of_add_eq_on_nwPath hp hq hs hd hmass huv huv'
  exact ⟨fun i ↦ by rw [h.1 i, hδ]; ring, fun j ↦ by rw [h.2 j, hδ]; ring⟩

/-! ### 4. Closed-form dual formulas and direct Monge dual feasibility -/

/-- Closed-form row potential `\eqref{u_formula}` parameterized by `jFun : Fin p → Fin q`. -/
def uFormula {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (jFun : Fin p → Fin q) (i : Fin p) : ℝ :=
  ∑ k : Fin p with 0 < k.val ∧ k ≤ i, (c k (jFun k) - c ⟨k.val - 1, by omega⟩ (jFun k))

/-- Unapplied definitional equation for `uFormula`. -/
lemma uFormula_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (jFun : Fin p → Fin q) :
    uFormula c jFun = fun i ↦ ∑ k : Fin p with 0 < k.val ∧ k ≤ i,
      (c k (jFun k) - c ⟨k.val - 1, by omega⟩ (jFun k)) := by rfl

/-- Pointwise evaluation of `uFormula`. -/
@[grind =]
lemma uFormula_apply {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (jFun : Fin p → Fin q) (i : Fin p) :
    uFormula c jFun i = ∑ k : Fin p with 0 < k.val ∧ k ≤ i,
      (c k (jFun k) - c ⟨k.val - 1, by omega⟩ (jFun k)) := by rfl

/-- At row `0`, `uFormula c jFun ⟨0, hp⟩ = 0`. -/
@[simp]
lemma uFormula_zero {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (jFun : Fin p → Fin q)
    (hp : 0 < p) : uFormula c jFun ⟨0, hp⟩ = 0 := by
  rw [uFormula_apply]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨hk0, hle⟩ := (Finset.mem_filter.mp hk).2
  rw [Fin.le_def] at hle; dsimp only at hle; omega

/-- Closed-form column potential `\eqref{v_formula}` parameterized by `jFun : Fin p → Fin q`. -/
def vFormula {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (jFun : Fin p → Fin q)
    (hp : 0 < p) (j : Fin q) : ℝ :=
  c ⟨0, hp⟩ j + ∑ k : Fin p with 0 < k.val ∧ jFun k ≤ j,
    (c k j - c ⟨k.val - 1, by omega⟩ j - c k (jFun k) + c ⟨k.val - 1, by omega⟩ (jFun k))

/-- Unapplied definitional equation for `vFormula`. -/
lemma vFormula_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (jFun : Fin p → Fin q) (hp : 0 < p) :
    vFormula c jFun hp = fun j ↦ c ⟨0, hp⟩ j + ∑ k : Fin p with 0 < k.val ∧ jFun k ≤ j,
      (c k j - c ⟨k.val - 1, by omega⟩ j - c k (jFun k) +
        c ⟨k.val - 1, by omega⟩ (jFun k)) := by rfl

/-- Pointwise evaluation of `vFormula`. -/
@[grind =]
lemma vFormula_apply {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (jFun : Fin p → Fin q)
    (hp : 0 < p) (j : Fin q) :
    vFormula c jFun hp j = c ⟨0, hp⟩ j + ∑ k : Fin p with 0 < k.val ∧ jFun k ≤ j,
      (c k j - c ⟨k.val - 1, by omega⟩ j - c k (jFun k) +
        c ⟨k.val - 1, by omega⟩ (jFun k)) := by rfl

private lemma telescope_col {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (hp : 0 < p) (j : Fin q) :
    ∀ m (hm : m < p), c ⟨m, hm⟩ j - c ⟨0, hp⟩ j =
      ∑ k : Fin p with 0 < k.val ∧ k ≤ ⟨m, hm⟩, (c k j - c ⟨k.val - 1, by omega⟩ j) := by
  intro m; induction m with
  | zero =>
    intro hm; rw [show (⟨0, hm⟩ : Fin p) = ⟨0, hp⟩ from rfl, sub_self, eq_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hk0, hle⟩ := (Finset.mem_filter.mp hk).2
    rw [Fin.le_def] at hle; dsimp only at hle; omega
  | succ m ih =>
    intro hm
    let im : Fin p := ⟨m, by omega⟩; let isucc : Fin p := ⟨m + 1, hm⟩
    let S := Finset.univ.filter fun k : Fin p ↦ 0 < k.val ∧ k ≤ im
    let S' := Finset.univ.filter fun k : Fin p ↦ 0 < k.val ∧ k ≤ isucc
    have hS' : S' = insert isucc S := by
      ext k; simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, Fin.le_def, isucc, im]; omega
    have hnot : isucc ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, isucc, im]; omega
    have hpred : (⟨isucc.val - 1, by omega⟩ : Fin p) = im := Fin.ext (by simp [isucc, im])
    change c isucc j - c ⟨0, hp⟩ j = ∑ k ∈ S', (c k j - c ⟨k.val - 1, by omega⟩ j)
    rw [hS', Finset.sum_insert hnot, hpred, ← ih (by omega)]; ring

private lemma uFormula_add_vFormula_sub_eq {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (jFun : Fin p → Fin q) (hp : 0 < p) (i : Fin p) (j : Fin q) :
    uFormula c jFun i + vFormula c jFun hp j - c i j =
      (∑ k : Fin p with 0 < k.val ∧ i < k ∧ jFun k ≤ j,
          (c k j - c ⟨k.val - 1, by omega⟩ j - c k (jFun k) +
            c ⟨k.val - 1, by omega⟩ (jFun k))) +
        ∑ k : Fin p with 0 < k.val ∧ k ≤ i ∧ j < jFun k,
          (c ⟨k.val - 1, by omega⟩ j + c k (jFun k) -
            c ⟨k.val - 1, by omega⟩ (jFun k) - c k j) := by
  let A : Fin p → ℝ := fun k ↦
    c k j - c ⟨k.val - 1, by omega⟩ j - c k (jFun k) + c ⟨k.val - 1, by omega⟩ (jFun k)
  have htel : c ⟨0, hp⟩ j - c i j =
      -∑ k : Fin p with 0 < k.val ∧ k ≤ i, (c k j - c ⟨k.val - 1, by omega⟩ j) := by
    have h := telescope_col c hp j i.val i.isLt; rw [Fin.eta i i.isLt] at h; linarith
  have hdiff : uFormula c jFun i + vFormula c jFun hp j - c i j =
      (∑ k : Fin p with 0 < k.val ∧ jFun k ≤ j, A k) -
        ∑ k : Fin p with 0 < k.val ∧ k ≤ i, A k := by
    rw [uFormula_apply, vFormula_apply]
    have hsub : (∑ k : Fin p with 0 < k.val ∧ k ≤ i,
          (c k (jFun k) - c ⟨k.val - 1, by omega⟩ (jFun k))) -
        (∑ k : Fin p with 0 < k.val ∧ k ≤ i, (c k j - c ⟨k.val - 1, by omega⟩ j)) =
        -∑ k : Fin p with 0 < k.val ∧ k ≤ i, A k := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [A]; ring
    linarith
  rw [hdiff]; simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk0 : 0 < k.val
  · rcases lt_or_ge i k with hik | hki <;> rcases le_or_gt (jFun k) j with hjk | hkj
    · simp [hk0, hik, hjk, not_le.mpr hik, not_lt.mpr hjk, A]
    · simp [hk0, hik, hkj, not_le.mpr hik, not_le.mpr hkj]
    · simp [hk0, hki, hjk, not_lt.mpr hki, not_lt.mpr hjk]
    · simp [hk0, hki, hkj, not_lt.mpr hki, not_le.mpr hkj, A]; ring
  · simp [hk0]

/-- Direct Monge dual feasibility for `(uFormula c jFun, vFormula c jFun hp)` for **any**
row-index map `jFun : Fin p → Fin q`. -/
theorem isTransportDualFeasible_uFormula_vFormula {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    (hMonge : c.IsMonge) (jFun : Fin p → Fin q) (hp : 0 < p) :
    c.IsTransportDualFeasible (uFormula c jFun) (vFormula c jFun hp) := by
  rw [Matrix.isTransportDualFeasible_iff]; rw [Matrix.isMonge_iff] at hMonge
  intro i j; rw [← sub_nonpos, uFormula_add_vFormula_sub_eq]
  refine add_nonpos (Finset.sum_nonpos fun k hk ↦ ?_) (Finset.sum_nonpos fun k hk ↦ ?_)
  · obtain ⟨hk0, _, hjk⟩ := (Finset.mem_filter.mp hk).2
    rcases eq_or_lt_of_le hjk with heq | hlt
    · rw [heq]; ring_nf; exact le_rfl
    · have hklt : (⟨k.val - 1, by omega⟩ : Fin p) < k := by rw [Fin.lt_def]; dsimp; omega
      linarith [hMonge hklt hlt]
  · obtain ⟨hk0, _, hkj⟩ := (Finset.mem_filter.mp hk).2
    have hklt : (⟨k.val - 1, by omega⟩ : Fin p) < k := by rw [Fin.lt_def]; dsimp; omega
    linarith [hMonge hklt hkj]

/-- Exact complementary slackness `uFormula + vFormula = c i j` whenever `jFun` is monotone and
`j` lies in `[jFun i, jFun (i + 1)]`. -/
theorem uFormula_add_vFormula_eq_of_row_bounds {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {jFun : Fin p → Fin q} (hjMono : Monotone jFun) (hp : 0 < p) {i : Fin p} {j : Fin q}
    (hlo : jFun i ≤ j) (hhi : ∀ (hi : i.val + 1 < p), j ≤ jFun ⟨i.val + 1, hi⟩) :
    uFormula c jFun i + vFormula c jFun hp j = c i j := by
  rw [← sub_eq_zero, uFormula_add_vFormula_sub_eq]
  have hs1 : (∑ k : Fin p with 0 < k.val ∧ i < k ∧ jFun k ≤ j,
      (c k j - c ⟨k.val - 1, by omega⟩ j - c k (jFun k) +
        c ⟨k.val - 1, by omega⟩ (jFun k))) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    obtain ⟨_, hik, hjk⟩ := (Finset.mem_filter.mp hk).2
    have hi1 : i.val + 1 < p := by rw [Fin.lt_def] at hik; omega
    have hle : (⟨i.val + 1, hi1⟩ : Fin p) ≤ k := by
      rw [Fin.lt_def] at hik; rw [Fin.le_def]; dsimp; omega
    rw [le_antisymm hjk ((hhi hi1).trans (hjMono hle))]; ring
  have hs2 : (∑ k : Fin p with 0 < k.val ∧ k ≤ i ∧ j < jFun k,
      (c ⟨k.val - 1, by omega⟩ j + c k (jFun k) -
        c ⟨k.val - 1, by omega⟩ (jFun k) - c k j)) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    obtain ⟨_, hki, hkj⟩ := (Finset.mem_filter.mp hk).2
    exact absurd ((hjMono hki).trans hlo) (not_le_of_gt hkj)
  rw [hs1, hs2, add_zero]

/-- Closed-form alternative row potential `\eqref{u_formula_alternative}` parameterized by
`iFun : Fin (q - 1) → Fin p`. -/
def uAltFormula {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (iFun : Fin (q - 1) → Fin p) (hq : 0 < q) (i : Fin p) : ℝ :=
  c i ⟨0, hq⟩ + ∑ k : Fin (q - 1) with iFun k ≤ i,
    (c i ⟨k.val + 1, by omega⟩ - c i ⟨k.val, by omega⟩ -
      c (iFun k) ⟨k.val + 1, by omega⟩ + c (iFun k) ⟨k.val, by omega⟩)

/-- Unapplied definitional equation for `uAltFormula`. -/
lemma uAltFormula_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (iFun : Fin (q - 1) → Fin p) (hq : 0 < q) :
    uAltFormula c iFun hq = fun i ↦ c i ⟨0, hq⟩ + ∑ k : Fin (q - 1) with iFun k ≤ i,
      (c i ⟨k.val + 1, by omega⟩ - c i ⟨k.val, by omega⟩ -
        c (iFun k) ⟨k.val + 1, by omega⟩ + c (iFun k) ⟨k.val, by omega⟩) := by rfl

/-- Pointwise evaluation of `uAltFormula`. -/
@[grind =]
lemma uAltFormula_apply {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (iFun : Fin (q - 1) → Fin p) (hq : 0 < q) (i : Fin p) :
    uAltFormula c iFun hq i = c i ⟨0, hq⟩ + ∑ k : Fin (q - 1) with iFun k ≤ i,
      (c i ⟨k.val + 1, by omega⟩ - c i ⟨k.val, by omega⟩ -
        c (iFun k) ⟨k.val + 1, by omega⟩ + c (iFun k) ⟨k.val, by omega⟩) := by rfl

/-- Closed-form alternative column potential `\eqref{v_formula_alternative}` parameterized by
`iFun : Fin (q - 1) → Fin p`. -/
def vAltFormula {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (iFun : Fin (q - 1) → Fin p) (j : Fin q) : ℝ :=
  ∑ k : Fin (q - 1) with k.val < j.val,
    (c (iFun k) ⟨k.val + 1, by omega⟩ - c (iFun k) ⟨k.val, by omega⟩)

/-- Unapplied definitional equation for `vAltFormula`. -/
lemma vAltFormula_def {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ) (iFun : Fin (q - 1) → Fin p) :
    vAltFormula c iFun = fun j ↦ ∑ k : Fin (q - 1) with k.val < j.val,
      (c (iFun k) ⟨k.val + 1, by omega⟩ - c (iFun k) ⟨k.val, by omega⟩) := by rfl

/-- Pointwise evaluation of `vAltFormula`. -/
@[grind =]
lemma vAltFormula_apply {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (iFun : Fin (q - 1) → Fin p) (j : Fin q) :
    vAltFormula c iFun j = ∑ k : Fin (q - 1) with k.val < j.val,
      (c (iFun k) ⟨k.val + 1, by omega⟩ - c (iFun k) ⟨k.val, by omega⟩) := by rfl

/-- At column `0`, `vAltFormula c iFun ⟨0, hq⟩ = 0`. -/
@[simp]
lemma vAltFormula_zero {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (iFun : Fin (q - 1) → Fin p) (hq : 0 < q) : vAltFormula c iFun ⟨0, hq⟩ = 0 := by
  rw [vAltFormula_apply]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hlt : k.val < (⟨0, hq⟩ : Fin q).val := (Finset.mem_filter.mp hk).2; dsimp at hlt; omega

private lemma uAltFormula_eq_vFormula_transpose {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (iFun : Fin (q - 1) → Fin p) (hp : 0 < p) (hq : 0 < q) (i : Fin p) :
    let jFun' : Fin q → Fin p := fun k ↦
      if hk : 0 < k.val then iFun ⟨k.val - 1, by omega⟩ else ⟨0, hp⟩
    uAltFormula c iFun hq i = vFormula c.transpose jFun' hq i := by
  intro jFun'; rw [uAltFormula_apply, vFormula_apply, Matrix.transpose_apply]; congr 1
  refine Finset.sum_nbij (fun k : Fin (q - 1) ↦ (⟨k.val + 1, by omega⟩ : Fin q))
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega))
    (fun k' hk' ↦ ?_) (fun k _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨Nat.succ_pos _, by simpa [jFun'] using hk⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    refine ⟨⟨k'.val - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [jFun', hk'.1, ↓reduceDIte] at hk'; exact hk'.2
  · simp only [jFun', Nat.succ_pos, ↓reduceDIte, Matrix.transpose_apply]; rfl

private lemma vAltFormula_eq_uFormula_transpose {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    (iFun : Fin (q - 1) → Fin p) (hp : 0 < p) (j : Fin q) :
    let jFun' : Fin q → Fin p := fun k ↦
      if hk : 0 < k.val then iFun ⟨k.val - 1, by omega⟩ else ⟨0, hp⟩
    vAltFormula c iFun j = uFormula c.transpose jFun' j := by
  intro jFun'; rw [vAltFormula_apply, uFormula_apply]
  refine Finset.sum_nbij (fun k : Fin (q - 1) ↦ (⟨k.val + 1, by omega⟩ : Fin q))
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega))
    (fun k' hk' ↦ ?_) (fun k _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk ⊢
    exact ⟨Nat.succ_pos _, hk⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk'
    refine ⟨⟨k'.val - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · simp only [jFun', Nat.succ_pos, ↓reduceDIte, Matrix.transpose_apply]; rfl

/-- Direct Monge dual feasibility for `(uAltFormula c iFun hq, vAltFormula c iFun)` for **any**
column-index map `iFun : Fin (q - 1) → Fin p`. -/
theorem isTransportDualFeasible_uAltFormula_vAltFormula {p q : ℕ}
    {c : Matrix (Fin p) (Fin q) ℝ} (hMonge : c.IsMonge)
    (iFun : Fin (q - 1) → Fin p) (hq : 0 < q) :
    c.IsTransportDualFeasible (uAltFormula c iFun hq) (vAltFormula c iFun) := by
  rw [Matrix.isTransportDualFeasible_iff]; intro i j; have hp : 0 < p := i.pos
  let jFun' : Fin q → Fin p := fun k ↦
    if hk : 0 < k.val then iFun ⟨k.val - 1, by omega⟩ else ⟨0, hp⟩
  rw [uAltFormula_eq_vFormula_transpose c iFun hp hq i,
    vAltFormula_eq_uFormula_transpose c iFun hp j, add_comm]
  exact Matrix.isTransportDualFeasible_iff.mp
    (isTransportDualFeasible_uFormula_vFormula hMonge.transpose jFun' hq) j i

/-- Exact complementary slackness `uAltFormula + vAltFormula = c i j` whenever `iFun` is monotone
and `i` lies in `[iFun (j - 1), iFun j]`. -/
theorem uAltFormula_add_vAltFormula_eq_of_col_bounds {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {iFun : Fin (q - 1) → Fin p} (hiMono : Monotone iFun) (hq : 0 < q) {i : Fin p} {j : Fin q}
    (hlo : ∀ (hj : 0 < j.val), iFun ⟨j.val - 1, by omega⟩ ≤ i)
    (hhi : ∀ (hj : j.val + 1 < q), i ≤ iFun ⟨j.val, by omega⟩) :
    uAltFormula c iFun hq i + vAltFormula c iFun j = c i j := by
  have hp : 0 < p := i.pos
  let jFun' : Fin q → Fin p := fun k ↦
    if hk : 0 < k.val then iFun ⟨k.val - 1, by omega⟩ else ⟨0, hp⟩
  have hjMono' : Monotone jFun' := fun a b hab ↦ by
    rw [Fin.le_def] at hab; by_cases ha : 0 < a.val
    · simp only [jFun', ha, show 0 < b.val by omega, ↓reduceDIte]
      exact hiMono (Fin.le_def.mpr (by dsimp; omega))
    · simp only [jFun', ha, ↓reduceDIte]; exact Fin.le_def.mpr (Nat.zero_le _)
  have hlo' : jFun' j ≤ i := by
    by_cases hj : 0 < j.val
    · simp only [jFun', hj, ↓reduceDIte]; exact hlo hj
    · simp only [jFun', hj, ↓reduceDIte]; exact Fin.le_def.mpr (Nat.zero_le _)
  rw [uAltFormula_eq_vFormula_transpose c iFun hp hq i,
    vAltFormula_eq_uFormula_transpose c iFun hp j, add_comm]
  exact uFormula_add_vFormula_eq_of_row_bounds c.transpose hjMono' hq hlo'
    fun hj ↦ by simp only [jFun', Nat.succ_pos, ↓reduceDIte]; exact hhi hj

private lemma rowFormula_add_eq_on_nwPath {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (i : Fin p) (j : Fin q)
    (hij : (i, j) ∈ nwPath s d) :
    uFormula c (nwRowStart s d hq) i + vFormula c (nwRowStart s d hq) hp j = c i j := by
  obtain ⟨hlo, hhi⟩ := (mem_nwPath_iff_row_bounds hq hs hd hmass i j).mp hij
  exact uFormula_add_vFormula_eq_of_row_bounds c (nwRowStart_monotone hq hs hd hmass) hp hlo hhi

/-- Any dual pair `(u, v)` satisfying complementary slackness `u i + v j = c i j` on `nwPath s d`
is dual feasible whenever `c.IsMonge`. -/
theorem isTransportDualFeasible_of_add_eq_on_nwPath {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (hMonge : c.IsMonge)
    {u : Fin p → ℝ} {v : Fin q → ℝ} (huv : ∀ i j, (i, j) ∈ nwPath s d → u i + v j = c i j) :
    c.IsTransportDualFeasible u v := by
  obtain ⟨hu_eq, hv_eq⟩ := eq_shift_of_add_eq_const hp hq hs hd hmass
    (rowFormula_add_eq_on_nwPath c hp hq hs hd hmass) huv
    (δ := u ⟨0, hp⟩) (by rw [uFormula_zero]; ring)
  rw [show u = fun i ↦ uFormula c (nwRowStart s d hq) i + u ⟨0, hp⟩ from funext hu_eq,
      show v = fun j ↦ vFormula c (nwRowStart s d hq) hp j - u ⟨0, hp⟩ from funext hv_eq]
  exact (isTransportDualFeasible_uFormula_vFormula hMonge (nwRowStart s d hq) hp).shift (u ⟨0, hp⟩)

/-! ### 5. Lemmas 2.3 and 2.4: Correctness, Monge optimality, and general initializations -/

private lemma nwMatrix_complementary_slackness {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} {u : Fin p → ℝ} {v : Fin q → ℝ}
    (huv : ∀ i j, (i, j) ∈ nwPath s d → u i + v j = c i j) :
    ∀ i j, nwMatrix s d i j ≠ 0 → u i + v j = c i j := fun i j hne ↦ by
  refine huv i j ?_; by_contra hnot; exact hne (nwMatrix_apply_of_notMem_nwPath hnot)

private lemma isTransportDualOptimal_of_add_eq_on_nwPath {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (hMonge : c.IsMonge)
    {u : Fin p → ℝ} {v : Fin q → ℝ} (huv : ∀ i j, (i, j) ∈ nwPath s d → u i + v j = c i j) :
    c.IsTransportDualOptimal s d u v :=
  Matrix.isTransportDualOptimal_of_complementary_slackness
    (nwMatrix_mem_transportPolytope hp hq hs hd hmass)
    (isTransportDualFeasible_of_add_eq_on_nwPath hp hq hs hd hmass hMonge huv)
    (nwMatrix_complementary_slackness huv)

private lemma dotProduct_eq_of_shift {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hmass : ∑ i, s i = ∑ j, d j) {u u' : Fin p → ℝ} {v v' : Fin q → ℝ} (δ : ℝ)
    (hu : ∀ i, u' i = u i + δ) (hv : ∀ j, v' j = v j - δ) :
    s ⬝ᵥ u' + d ⬝ᵥ v' = s ⬝ᵥ u + d ⬝ᵥ v := by
  rw [show u' = fun i ↦ u i + δ from funext hu, show v' = fun j ↦ v j - δ from funext hv]
  exact Matrix.dotProduct_shift_add_sub_eq hmass u v δ

/-- Lemma 2.3 (`\label{lemma_correctness}`, shift identity): Algorithm 3 (`dualForward`) differs
from Algorithm 2 (`dualBackward`) by shifting `u` by `-u 0` and `v` by `+u 0`. -/
theorem dualForward_eq_dualBackward_shift {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    (∀ i : Fin p, (dualForward c s d hp hq).1 i =
        (dualBackward c s d hp hq).1 i - (dualBackward c s d hp hq).1 ⟨0, hp⟩) ∧
      (∀ j : Fin q, (dualForward c s d hp hq).2 j =
        (dualBackward c s d hp hq).2 j + (dualBackward c s d hp hq).1 ⟨0, hp⟩) := by
  simpa [dualForward_fst_zero c hp hq hs hd hmass] using eq_shift_of_add_eq_on_nwPath hp hq hs hd
    hmass (fun _ _ hij ↦ dualBackward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij)
    (fun _ _ hij ↦ dualForward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij)

/-- Dual feasibility of Algorithm 2 (`dualBackward`) under Monge costs. -/
theorem isTransportDualFeasible_dualBackward {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (hMonge : c.IsMonge) :
    c.IsTransportDualFeasible (dualBackward c s d hp hq).1 (dualBackward c s d hp hq).2 :=
  isTransportDualFeasible_of_add_eq_on_nwPath hp hq hs hd hmass hMonge
    (fun _ _ hij ↦ dualBackward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij)

/-- Dual feasibility of Algorithm 3 (`dualForward`) under Monge costs. -/
theorem isTransportDualFeasible_dualForward {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (hMonge : c.IsMonge) :
    c.IsTransportDualFeasible (dualForward c s d hp hq).1 (dualForward c s d hp hq).2 :=
  isTransportDualFeasible_of_add_eq_on_nwPath hp hq hs hd hmass hMonge
    (fun _ _ hij ↦ dualForward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij)

/-- Dual optimality of Algorithm 2 (`dualBackward`) under Monge costs. -/
theorem isTransportDualOptimal_dualBackward {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (hMonge : c.IsMonge) :
    c.IsTransportDualOptimal s d (dualBackward c s d hp hq).1 (dualBackward c s d hp hq).2 :=
  isTransportDualOptimal_of_add_eq_on_nwPath hp hq hs hd hmass hMonge
    (fun _ _ hij ↦ dualBackward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij)

/-- Dual optimality of Algorithm 3 (`dualForward`) under Monge costs. -/
theorem isTransportDualOptimal_dualForward {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (hMonge : c.IsMonge) :
    c.IsTransportDualOptimal s d (dualForward c s d hp hq).1 (dualForward c s d hp hq).2 :=
  isTransportDualOptimal_of_add_eq_on_nwPath hp hq hs hd hmass hMonge
    (fun _ _ hij ↦ dualForward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij)

/-- Primal optimality of `nwMatrix s d` under Monge costs (`Hoffman 1963`). -/
theorem isTransportPrimalOptimal_nwMatrix_of_isMonge {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (hMonge : c.IsMonge) :
    c.IsTransportPrimalOptimal s d (nwMatrix s d) :=
  Matrix.isTransportPrimalOptimal_of_complementary_slackness
    (nwMatrix_mem_transportPolytope hp hq hs hd hmass)
    (isTransportDualFeasible_dualForward hp hq hs hd hmass hMonge)
    (nwMatrix_complementary_slackness
      (fun _ _ hij ↦ dualForward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij))

/-- Lemma 2.3 (objective invariance): Algorithm 3 attains the same dual objective as
Algorithm 2. -/
theorem dualForward_dotProduct_eq_dualBackward {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    s ⬝ᵥ (dualForward c s d hp hq).1 + d ⬝ᵥ (dualForward c s d hp hq).2 =
      s ⬝ᵥ (dualBackward c s d hp hq).1 + d ⬝ᵥ (dualBackward c s d hp hq).2 :=
  let ⟨hu, hv⟩ := dualForward_eq_dualBackward_shift c hp hq hs hd hmass
  dotProduct_eq_of_shift hmass (-(dualBackward c s d hp hq).1 ⟨0, hp⟩)
    (fun i ↦ by rw [hu i]; ring) (fun j ↦ by rw [hv j]; ring)

/-- Lemma 2.4(i): initializing `u 0 := b` shifts
`dualForward` to `(ū + b, v̄ - b)`. -/
theorem dualForwardWithInitU_eq_shift {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (b : ℝ) :
    (∀ i : Fin p, (dualForwardWithInitU c s d hp hq b).1 i =
        (dualForward c s d hp hq).1 i + b) ∧
      (∀ j : Fin q, (dualForwardWithInitU c s d hp hq b).2 j =
        (dualForward c s d hp hq).2 j - b) :=
  eq_shift_of_add_eq_const hp hq hs hd hmass
    (fun _ _ hij ↦ dualForward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij)
    (fun _ _ hij ↦ dualForwardWithInitU_add_eq_of_mem_nwPath c hp hq hs hd hmass b hij)
    (by rw [dualForward_fst_zero c hp hq hs hd hmass,
      dualForwardWithInitU_fst_zero c hp hq hs hd hmass b]; ring)

/-- Dual optimality of `dualForwardWithInitU` under Monge costs for any `b : ℝ`. -/
theorem isTransportDualOptimal_dualForwardWithInitU {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (hMonge : c.IsMonge) (b : ℝ) :
    c.IsTransportDualOptimal s d
      (dualForwardWithInitU c s d hp hq b).1 (dualForwardWithInitU c s d hp hq b).2 :=
  isTransportDualOptimal_of_add_eq_on_nwPath hp hq hs hd hmass hMonge
    (fun _ _ hij ↦ dualForwardWithInitU_add_eq_of_mem_nwPath c hp hq hs hd hmass b hij)

/-- Lemma 2.4(i) (objective invariance): `dualForwardWithInitU` preserves the dual objective. -/
theorem dualForwardWithInitU_dotProduct_eq {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (b : ℝ) :
    s ⬝ᵥ (dualForwardWithInitU c s d hp hq b).1 +
        d ⬝ᵥ (dualForwardWithInitU c s d hp hq b).2 =
      s ⬝ᵥ (dualForward c s d hp hq).1 + d ⬝ᵥ (dualForward c s d hp hq).2 :=
  let ⟨hu, hv⟩ := dualForwardWithInitU_eq_shift c hp hq hs hd hmass b
  dotProduct_eq_of_shift hmass b hu hv

/-- Lemma 2.4(ii): initializing `v 0 := b` and `η_{-1} := .down`
shifts `dualForward` to `(ū + (v̄ 0 - b), v̄ - (v̄ 0 - b))`. -/
theorem dualForwardWithInitV_eq_shift {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (b : ℝ) :
    (∀ i : Fin p, (dualForwardWithInitV c s d hp hq b).1 i =
        (dualForward c s d hp hq).1 i + ((dualForward c s d hp hq).2 ⟨0, hq⟩ - b)) ∧
      (∀ j : Fin q, (dualForwardWithInitV c s d hp hq b).2 j =
        (dualForward c s d hp hq).2 j - ((dualForward c s d hp hq).2 ⟨0, hq⟩ - b)) := by
  have hshift := eq_shift_of_add_eq_on_nwPath hp hq hs hd hmass
    (fun _ _ hij ↦ dualForward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij)
    (fun _ _ hij ↦ dualForwardWithInitV_add_eq_of_mem_nwPath c hp hq hs hd hmass b hij)
  have h := hshift.2 ⟨0, hq⟩
  rw [dualForwardWithInitV_snd_zero c hp hq hs hd hmass b] at h
  exact ⟨fun i ↦ by rw [hshift.1 i]; linarith, fun j ↦ by rw [hshift.2 j]; linarith⟩

/-- Dual optimality of `dualForwardWithInitV` under Monge costs for any `b : ℝ`. -/
theorem isTransportDualOptimal_dualForwardWithInitV {p q : ℕ} {c : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (hMonge : c.IsMonge) (b : ℝ) :
    c.IsTransportDualOptimal s d
      (dualForwardWithInitV c s d hp hq b).1 (dualForwardWithInitV c s d hp hq b).2 :=
  isTransportDualOptimal_of_add_eq_on_nwPath hp hq hs hd hmass hMonge
    (fun _ _ hij ↦ dualForwardWithInitV_add_eq_of_mem_nwPath c hp hq hs hd hmass b hij)

/-- Lemma 2.4(ii) (objective invariance): `dualForwardWithInitV` preserves the dual objective. -/
theorem dualForwardWithInitV_dotProduct_eq {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (b : ℝ) :
    s ⬝ᵥ (dualForwardWithInitV c s d hp hq b).1 +
        d ⬝ᵥ (dualForwardWithInitV c s d hp hq b).2 =
      s ⬝ᵥ (dualForward c s d hp hq).1 + d ⬝ᵥ (dualForward c s d hp hq).2 :=
  let ⟨hu, hv⟩ := dualForwardWithInitV_eq_shift c hp hq hs hd hmass b
  dotProduct_eq_of_shift hmass ((dualForward c s d hp hq).2 ⟨0, hq⟩ - b) hu hv

/-! ### 6. Lemmas 2.5 and 2.6: Compact closed-form dual formulas -/

private lemma dualForward_eq_uFormula_vFormula {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    (∀ i : Fin p, (dualForward c s d hp hq).1 i = uFormula c (nwRowStart s d hq) i) ∧
      (∀ j : Fin q, (dualForward c s d hp hq).2 j = vFormula c (nwRowStart s d hq) hp j) := by
  simpa [uFormula_zero, dualForward_fst_zero c hp hq hs hd hmass] using
    eq_shift_of_add_eq_on_nwPath hp hq hs hd hmass (rowFormula_add_eq_on_nwPath c hp hq hs hd hmass)
      (fun _ _ hij ↦ dualForward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij)

/-- Lemma 2.5 (`\label{lemma_u_v_formulas}`, `\eqref{u_formula}`): row potential computed by
`dualForward` equals `uFormula c (nwRowStart s d hq)`. -/
theorem dualForward_fst_eq {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (i : Fin p) :
    (dualForward c s d hp hq).1 i = uFormula c (nwRowStart s d hq) i :=
  (dualForward_eq_uFormula_vFormula c hp hq hs hd hmass).1 i

/-- Lemma 2.5 (`\label{lemma_u_v_formulas}`, `\eqref{v_formula}`): column potential computed by
`dualForward` equals `vFormula c (nwRowStart s d hq) hp`. -/
theorem dualForward_snd_eq {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (j : Fin q) :
    (dualForward c s d hp hq).2 j = vFormula c (nwRowStart s d hq) hp j :=
  (dualForward_eq_uFormula_vFormula c hp hq hs hd hmass).2 j

private lemma dualForwardInitV_shift_zero {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    (∀ i : Fin p, (dualForwardWithInitV c s d hp hq 0).1 i =
        uAltFormula c (fun k ↦ nwColEnd s d hp ⟨k.val, by omega⟩) hq i) ∧
      (∀ j : Fin q, (dualForwardWithInitV c s d hp hq 0).2 j =
        vAltFormula c (fun k ↦ nwColEnd s d hp ⟨k.val, by omega⟩) j) := by
  let iFun : Fin (q - 1) → Fin p := fun k ↦ nwColEnd s d hp ⟨k.val, by omega⟩
  have hcol : ∀ i' j', (i', j') ∈ nwPath s d →
      uAltFormula c iFun hq i' + vAltFormula c iFun j' = c i' j' := fun i' j' hij ↦ by
    obtain ⟨hlo, hhi⟩ := (mem_nwPath_iff_col_bounds hp hs hd hmass i' j').mp hij
    exact uAltFormula_add_vAltFormula_eq_of_col_bounds c
      (fun _ _ hab ↦ nwColEnd_monotone hp hs hd hmass (Fin.le_def.mpr hab)) hq hlo
      (fun hj ↦ by simpa [iFun] using hhi)
  have hshift := eq_shift_of_add_eq_on_nwPath hp hq hs hd hmass hcol
    (fun _ _ hij ↦ dualForwardWithInitV_add_eq_of_mem_nwPath c hp hq hs hd hmass 0 hij)
  have h := hshift.2 ⟨0, hq⟩
  rw [dualForwardWithInitV_snd_zero c hp hq hs hd hmass 0, vAltFormula_zero] at h
  exact ⟨fun i ↦ by rw [hshift.1 i]; linarith, fun j ↦ by rw [hshift.2 j]; linarith⟩

/-- Lemma 2.6 (`\label{lemma_u_v_formulas_alternative}`, `\eqref{u_formula_alternative}`):
row potential computed by `dualForwardWithInitV ... 0` equals `uAltFormula`. -/
theorem dualForwardInitV_fst_eq {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (i : Fin p) :
    (dualForwardWithInitV c s d hp hq 0).1 i =
      uAltFormula c (fun k ↦ nwColEnd s d hp ⟨k.val, by omega⟩) hq i :=
  (dualForwardInitV_shift_zero c hp hq hs hd hmass).1 i

/-- Lemma 2.6 (`\label{lemma_u_v_formulas_alternative}`, `\eqref{v_formula_alternative}`):
column potential computed by `dualForwardWithInitV ... 0` equals `vAltFormula`. -/
theorem dualForwardInitV_snd_eq {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) (j : Fin q) :
    (dualForwardWithInitV c s d hp hq 0).2 j =
      vAltFormula c (fun k ↦ nwColEnd s d hp ⟨k.val, by omega⟩) j :=
  (dualForwardInitV_shift_zero c hp hq hs hd hmass).2 j

/-- Lemma 2.6 shift and optimality: `dualForwardWithInitV c s d hp hq 0` equals
`(ū + c 0 0, v̄ - c 0 0)` and is dual optimal whenever `c.IsMonge`. -/
theorem dualForwardInitV_zero_eq_dualForward_shift {p q : ℕ} (c : Matrix (Fin p) (Fin q) ℝ)
    {s : Fin p → ℝ} {d : Fin q → ℝ} (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i)
    (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    ((∀ i : Fin p, (dualForwardWithInitV c s d hp hq 0).1 i =
        (dualForward c s d hp hq).1 i + c ⟨0, hp⟩ ⟨0, hq⟩) ∧
      (∀ j : Fin q, (dualForwardWithInitV c s d hp hq 0).2 j =
        (dualForward c s d hp hq).2 j - c ⟨0, hp⟩ ⟨0, hq⟩)) ∧
      (c.IsMonge → c.IsTransportDualOptimal s d
        (dualForwardWithInitV c s d hp hq 0).1 (dualForwardWithInitV c s d hp hq 0).2) := by
  have hshift := dualForwardWithInitV_eq_shift c hp hq hs hd hmass 0
  have hv0 : (dualForward c s d hp hq).2 ⟨0, hq⟩ = c ⟨0, hp⟩ ⟨0, hq⟩ := by
    have h0 := dualForward_add_eq_of_mem_nwPath c hp hq hs hd hmass (zero_mem_nwPath s d hp hq)
    rw [dualForward_fst_zero c hp hq hs hd hmass] at h0; linarith
  rw [hv0, sub_zero] at hshift
  exact ⟨hshift,
    fun hMonge ↦ isTransportDualOptimal_dualForwardWithInitV hp hq hs hd hmass hMonge 0⟩

/-! ### 7. Non-degenerate `2 × 3` Monge transportation optimality witness -/

/-- Non-degenerate `2 × 3` Monge transportation witness verifying joint satisfiability of
`c.IsMonge`, `nwMatrix_mem_transportPolytope`, primal optimality of `nwMatrix`, dual optimality
of `dualBackward`, `dualForward`, and `dualForwardWithInitV`, and zero duality gap. -/
theorem exists_monge_tp_nw_dual_witness :
    ∃ (c : Matrix (Fin 2) (Fin 3) ℝ) (s : Fin 2 → ℝ) (d : Fin 3 → ℝ),
      c.IsMonge ∧ (∀ i, 0 < s i) ∧ (∀ j, 0 < d j) ∧ ∑ i, s i = ∑ j, d j ∧
      c 0 0 + c 1 1 < c 0 1 + c 1 0 ∧ nwMatrix s d ∈ Matrix.transportPolytope s d ∧
      c.IsTransportPrimalOptimal s d (nwMatrix s d) ∧
      c.IsTransportDualOptimal s d
        (dualBackward c s d (by decide) (by decide)).1
        (dualBackward c s d (by decide) (by decide)).2 ∧
      c.IsTransportDualOptimal s d
        (dualForward c s d (by decide) (by decide)).1
        (dualForward c s d (by decide) (by decide)).2 ∧
      c.IsTransportDualOptimal s d
        (dualForwardWithInitV c s d (by decide) (by decide) 0).1
        (dualForwardWithInitV c s d (by decide) (by decide) 0).2 ∧
      Matrix.transportCost c (nwMatrix s d) =
        s ⬝ᵥ (dualForward c s d (by decide) (by decide)).1 +
          d ⬝ᵥ (dualForward c s d (by decide) (by decide)).2 := by
  let s : Fin 2 → ℝ := ![2, 3]; let d : Fin 3 → ℝ := ![1, 2, 2]
  let a : Fin 2 → ℝ := fun i ↦ 2 - (i.val : ℝ); let b : Fin 3 → ℝ := fun j ↦ (j.val : ℝ) + 1
  let c : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ a i * b j
  have hMonge : c.IsMonge := Matrix.isMonge_of_antitone_monotone_mul
    (fun _ _ h ↦ by dsimp [a]; linarith [show (_ : ℝ) ≤ _ from Nat.cast_le.mpr h])
    (fun _ _ h ↦ by dsimp [b]; linarith [show (_ : ℝ) ≤ _ from Nat.cast_le.mpr h])
  have hs_pos : ∀ i : Fin 2, 0 < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hd_pos : ∀ j : Fin 3, 0 < d j := fun j ↦ by fin_cases j <;> norm_num [d]
  have hs : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ (hs_pos i).le
  have hd : ∀ j : Fin 3, 0 ≤ d j := fun j ↦ (hd_pos j).le
  have hmass : ∑ i : Fin 2, s i = ∑ j : Fin 3, d j := by
    simp [Fin.sum_univ_two, Fin.sum_univ_three, s, d]; norm_num
  have hp : 0 < (2 : ℕ) := by decide
  have hq : 0 < (3 : ℕ) := by decide
  have hPmem : nwMatrix s d ∈ Matrix.transportPolytope s d :=
    nwMatrix_mem_transportPolytope hp hq hs hd hmass
  have hgap : Matrix.transportCost c (nwMatrix s d) =
      s ⬝ᵥ (dualForward c s d hp hq).1 + d ⬝ᵥ (dualForward c s d hp hq).2 :=
    Matrix.transportCost_eq_of_complementary_slackness hPmem
      (isTransportDualFeasible_dualForward hp hq hs hd hmass hMonge)
      (nwMatrix_complementary_slackness
        (fun _ _ hij ↦ dualForward_add_eq_of_mem_nwPath c hp hq hs hd hmass hij))
  exact ⟨c, s, d, hMonge, hs_pos, hd_pos, hmass, by norm_num [c, a, b], hPmem,
    isTransportPrimalOptimal_nwMatrix_of_isMonge hp hq hs hd hmass hMonge,
    isTransportDualOptimal_dualBackward hp hq hs hd hmass hMonge,
    isTransportDualOptimal_dualForward hp hq hs hd hmass hMonge,
    isTransportDualOptimal_dualForwardWithInitV hp hq hs hd hmass hMonge 0, hgap⟩

end Papers.arxiv_2602_15151
