module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08706.CounterexampleCRT
public import Papers.arxiv_2609_08706.CounterexampleModR

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage Construction and Invariants for the Literal Lemma 1 Counterexample

Constructs the inductive stage sequence (`stageState`, `stageEntry`, `stageModQ`, `stageBBlock`)
over moduli `39`, `48001`, and `R_r = 48 * S_r + 1`, and proves all arithmetic, coprimality,
size, and `4`-lacunarity invariants (`stageStateInv`, `stageModQ_dvd`, `stageValidPre_iff`)
supporting the counterexample refuting literal Lemma 1 (`\label{lem1}`, missing cofinality
of `c ∈ C` in branch `(4)(a)`) of Shi-Qiang Chen and Quan-Hui Yang, *On a problem of Erdős and
Nathanson related to minimal asymptotic bases of order $h$* (`arXiv:2609.08706`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08706.StageState`, `Papers.arxiv_2609_08706.stageValidPre`,
  `Papers.arxiv_2609_08706.stageStep`, `Papers.arxiv_2609_08706.stageState`,
  `Papers.arxiv_2609_08706.stageEntry`, `Papers.arxiv_2609_08706.stageModQ`,
  `Papers.arxiv_2609_08706.stageBBlock`.
* `Papers.arxiv_2609_08706.StageStateInv`, `Papers.arxiv_2609_08706.stageStateInv`,
  `Papers.arxiv_2609_08706.stageModQ_dvd`, `Papers.arxiv_2609_08706.stageValidPre_iff`.

## Source correspondence

Supports the counterexample refuting literal Lemma 1 (`\label{lem1}`,
`Chenyang20260908.tex:122–169`, `arXiv:2609.08706`).

## Formalization Notes

See `README.md#formalization-notes` for the cofinality omission in Lemma 1 (`line 149`).
-/

@[expose] public section

namespace Papers.arxiv_2609_08706

/-! ### 1. Inductive Stage State and Stage Entries -/

section StageConstruction

/-- Inductive state carried across stages of the counterexample construction. -/
structure StageState where
  /-- List of stage entries constructed prior to stage `r`. -/
  entries : List StageEntry
  /-- Product `∏_{j < r} R_j` of prior stage moduli. -/
  Pprod : ℕ
  /-- Prior cumulative modulus `Q_{r-1} = 39 * 48001 * Pprod`. -/
  Qprev : ℕ
  /-- Prefix of all `B_CE` elements generated across prior stages. -/
  allB : List ℕ
  /-- Largest `B_CE` element generated so far. -/
  lastB : ℕ
  /-- Previous `preB` upper threshold `U_{r-1}`. -/
  Uprev : ℕ

/-- Decidable validity filter for `preB_r` candidate residues modulo `Q_r`. -/
noncomputable def stageValidPre (st : StageState) (S R g : ℕ) : Bool := by
  classical
  exact decide (isBaseRG g ∧
    ((isFixRG g ∧
      (∀ (j : ℕ) (hj : j < st.entries.length),
        isStageRG_R st.entries[j].S g ∨ g % st.entries[j].R = 6 * st.entries[j].S + 17) ∧
      (isStageRG_R S g ∨ g % R = 6 * S + 17)) ∨
     (g % 48001 = 6017 ∧
      (∀ (j : ℕ) (hj : j < st.entries.length), isStageRG_R st.entries[j].S g) ∧
      isStageRG_R S g)))

/-- Definitional unfolding of `stageValidPre`. -/
theorem stageValidPre_def (st : StageState) (S R g : ℕ) :
    stageValidPre st S R g = by
      classical
      exact decide (isBaseRG g ∧
        ((isFixRG g ∧
          (∀ (j : ℕ) (hj : j < st.entries.length),
            isStageRG_R st.entries[j].S g ∨ g % st.entries[j].R = 6 * st.entries[j].S + 17) ∧
          (isStageRG_R S g ∨ g % R = 6 * S + 17)) ∨
         (g % 48001 = 6017 ∧
          (∀ (j : ℕ) (hj : j < st.entries.length), isStageRG_R st.entries[j].S g) ∧
          isStageRG_R S g))) :=
  rfl

/-- Single inductive step building stage `r` from `st = stageState r`. -/
noncomputable def stageStep (r : ℕ) (st : StageState) : StageState :=
  let Knext : ℕ := r + 10
  let T := max 1000 (max (100 * st.lastB) (max (100 * st.Uprev) (max (2 ^ 20)
    ((1000 * st.Qprev) ^ 2))))
  let S := max 100 (100 * T) * (13 * 48001 * st.Pprod)
  let R := 48 * S + 1
  let Q := st.Qprev * R
  let validList := (List.range Q).filter (stageValidPre st S R)
  let preOut := appendPreList (2 * Knext) Q validList T
  let preB := preOut.1
  let U := max (100 * preOut.2) (max (2 ^ 20) ((1000 * Q) ^ 2))
  let cStarRaw := stageCRT st.entries R 30 39851
    (fun j ↦ if j = r then 40 * S + 1 else 132)
  let cStar := shiftAbove (100 * U + 132) Q cStarRaw
  let g2 := cStar - 132
  let bStarRaw := stageCRT st.entries R 6 32151
    (fun j ↦ if j = r then 32 * S + 1 else 0)
  let bStar := shiftAbove (5 * cStar) Q bStarRaw
  let crt39Zero : ℕ → ℕ := fun g39 ↦ stageCRT st.entries R g39 0 (fun _ ↦ 0)
  let mid4 := appendMidCond4List Q crt39Zero baseCond4PairList bStar bStar
  let mid3 := appendMidSingleList Q crt39Zero baseRGResidues mid4.2
  let crtGw : ℕ → ℕ := fun j ↦
    stageCRT st.entries R 0 40000
      (fun k ↦ if k = j then
        (if h : k < st.entries.length then 40 * st.entries[k].S else 40 * S) else 0)
  let midGw := appendMidSingleList Q crtGw (List.range (r + 1)) mid3.2
  let midB := mid4.1 ++ mid3.1 ++ midGw.1
  let entry : StageEntry := ⟨T, S, R, U, cStar, g2, bStar, preB, midB, Q⟩
  let newAllB := st.allB ++ (preB ++ [g2, bStar] ++ midB)
  ⟨st.entries ++ [entry], st.Pprod * R, Q, newAllB, midGw.2, U⟩

/-- Definitional unfolding of `stageStep`. -/
theorem stageStep_def (r : ℕ) (st : StageState) :
    stageStep r st =
      let Knext : ℕ := r + 10
      let T := max 1000 (max (100 * st.lastB) (max (100 * st.Uprev) (max (2 ^ 20)
        ((1000 * st.Qprev) ^ 2))))
      let S := max 100 (100 * T) * (13 * 48001 * st.Pprod)
      let R := 48 * S + 1
      let Q := st.Qprev * R
      let validList := (List.range Q).filter (stageValidPre st S R)
      let preOut := appendPreList (2 * Knext) Q validList T
      let preB := preOut.1
      let U := max (100 * preOut.2) (max (2 ^ 20) ((1000 * Q) ^ 2))
      let cStarRaw := stageCRT st.entries R 30 39851
        (fun j ↦ if j = r then 40 * S + 1 else 132)
      let cStar := shiftAbove (100 * U + 132) Q cStarRaw
      let g2 := cStar - 132
      let bStarRaw := stageCRT st.entries R 6 32151
        (fun j ↦ if j = r then 32 * S + 1 else 0)
      let bStar := shiftAbove (5 * cStar) Q bStarRaw
      let crt39Zero : ℕ → ℕ := fun g39 ↦ stageCRT st.entries R g39 0 (fun _ ↦ 0)
      let mid4 := appendMidCond4List Q crt39Zero baseCond4PairList bStar bStar
      let mid3 := appendMidSingleList Q crt39Zero baseRGResidues mid4.2
      let crtGw : ℕ → ℕ := fun j ↦
        stageCRT st.entries R 0 40000
          (fun k ↦ if k = j then
            (if h : k < st.entries.length then 40 * st.entries[k].S else 40 * S) else 0)
      let midGw := appendMidSingleList Q crtGw (List.range (r + 1)) mid3.2
      let midB := mid4.1 ++ mid3.1 ++ midGw.1
      let entry : StageEntry := ⟨T, S, R, U, cStar, g2, bStar, preB, midB, Q⟩
      let newAllB := st.allB ++ (preB ++ [g2, bStar] ++ midB)
      ⟨st.entries ++ [entry], st.Pprod * R, Q, newAllB, midGw.2, U⟩ :=
  rfl

/-- State after constructing stages `0, ..., r - 1`. -/
noncomputable def stageState : ℕ → StageState
  | 0 => ⟨[], 1, 39 * 48001, [19, 85], 85, 0⟩
  | r + 1 => stageStep r (stageState r)

/-- Base value of `stageState` at `0`. -/
theorem stageState_zero : stageState 0 = ⟨[], 1, 39 * 48001, [19, 85], 85, 0⟩ := rfl

/-- Step equation for `stageState` at `r + 1`. -/
theorem stageState_succ (r : ℕ) : stageState (r + 1) = stageStep r (stageState r) := rfl

/-- The `r`-th stage entry of the counterexample construction. -/
noncomputable def stageEntry (r : ℕ) : StageEntry :=
  stageStep r (stageState r) |>.entries.getLast!

/-- Definitional unfolding of `stageEntry`. -/
theorem stageEntry_def (r : ℕ) :
    stageEntry r = (stageStep r (stageState r)).entries.getLast! := rfl

/-- The cumulative stage modulus `Q_r = 39 * 48001 * ∏_{j ≤ r} R_j`. -/
noncomputable def stageModQ (r : ℕ) : ℕ :=
  (stageEntry r).Q

/-- Definitional unfolding of `stageModQ`. -/
theorem stageModQ_def (r : ℕ) : stageModQ r = (stageEntry r).Q := rfl

/-- The `r`-th stage block of `B`-elements: `preB_r ++ [g2_r, b^*_r] ++ midB_r`. -/
noncomputable def stageBBlock (r : ℕ) : List ℕ :=
  let e := stageEntry r
  e.preB ++ [e.g2, e.bStar] ++ e.midB

/-- Definitional unfolding of `stageBBlock`. -/
theorem stageBBlock_def (r : ℕ) :
    stageBBlock r =
      (stageEntry r).preB ++ [(stageEntry r).g2, (stageEntry r).bStar] ++ (stageEntry r).midB :=
  rfl

end StageConstruction

/-! ### 2. Inductive Invariants and Stage Consistency -/

section StageInvariants

/-- Congruence invariance of `isBaseRG` modulo `39`. -/
lemma isBaseRG_of_modEq {x y : ℕ} (h : x ≡ y [MOD 39]) (hy : isBaseRG y) : isBaseRG x := by
  rw [isBaseRG_iff] at hy ⊢
  change x % 39 = y % 39 at h
  simpa [h] using hy

/-- Congruence invariance of `isFixRG` modulo `48001`. -/
lemma isFixRG_of_modEq {x y : ℕ} (h : x ≡ y [MOD 48001]) (hy : isFixRG y) : isFixRG x := by
  rw [isFixRG_iff] at hy ⊢
  change x % 48001 = y % 48001 at h
  simpa [h] using hy

/-- Congruence invariance of `isStageRG_R` modulo `48 * S + 1`. -/
lemma isStageRG_R_of_modEq {S x y : ℕ}
    (h : x ≡ y [MOD (48 * S + 1)]) (hy : isStageRG_R S y) : isStageRG_R S x := by
  rw [isStageRG_R_iff] at hy ⊢
  change x % (48 * S + 1) = y % (48 * S + 1) at h
  simpa [h] using hy

private lemma le_of_four_mul_lt {a x : ℕ} (h : 4 * a < x) : a ≤ x := by omega

/-- A `4`-lacunary chain in `ℕ` is strictly increasing. -/
lemma pairwise_of_isChain_4lt {l : List ℕ}
    (hch : List.IsChain (fun a b ↦ 4 * a < b) l) : l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      rw [List.isChain_cons_cons] at hch
      have hpw := ih hch.2
      refine List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, hpw⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · omega
      · exact lt_trans (by omega) ((List.pairwise_cons.mp hpw).1 c hc')

/-- Any two ordered members of a `4`-lacunary chain satisfy `4 * a < b`. -/
lemma isChain_4lt_rel {l : List ℕ}
    (hch : List.IsChain (fun a b ↦ 4 * a < b) l) {a b : ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : 4 * a < b := by
  induction l with
  | nil => simp at ha
  | cons x tl ih =>
    have hpw := pairwise_of_isChain_4lt hch
    have hch_tl : List.IsChain (fun a b ↦ 4 * a < b) tl := by
      cases tl with
      | nil => simp
      | cons _ _ => exact (List.isChain_cons_cons.mp hch).2
    rcases List.mem_cons.mp ha with rfl | ha_tl <;> rcases List.mem_cons.mp hb with rfl | hb_tl
    · omega
    · cases tl with
      | nil => simp at hb_tl
      | cons y tl' =>
        rw [List.isChain_cons_cons] at hch
        rcases List.mem_cons.mp hb_tl with rfl | hy
        · exact hch.1
        · have hy_lt := (List.pairwise_cons.mp (pairwise_of_isChain_4lt hch.2)).1 b hy
          omega
    · have := (List.pairwise_cons.mp hpw).1 a ha_tl
      omega
    · exact ih hch_tl ha_tl hb_tl

/-- Inductive invariants maintained at stage `r` of `stageState`. -/
structure StageStateInv (r : ℕ) : Prop where
  len : (stageState r).entries.length = r
  Pprod_pos : 0 < (stageState r).Pprod
  Qprev_eq : (stageState r).Qprev = 39 * 48001 * (stageState r).Pprod
  Pprod_eq : (stageState r).Pprod = ((stageState r).entries.map StageEntry.R).prod
  co : CumulativeCoprime (39 * 48001) (entryModPairs (stageState r).entries (fun _ ↦ 0))
  entries_eq : ∀ (j : ℕ) (hj : j < r), (stageState r).entries[j] = stageEntry j
  take_eq : ∀ k ≤ r, (stageState r).entries.take k = (stageState k).entries
  allB_ne : (stageState r).allB ≠ []
  allB_last : (stageState r).allB.getLast? = some (stageState r).lastB
  allB_pos : 1 ≤ (stageState r).lastB
  allB_mem : ∀ x ∈ (stageState r).allB, 1 ≤ x ∧ x ≤ (stageState r).lastB
  allB_chain : List.IsChain (fun a b ↦ 4 * a < b) (stageState r).allB
  allB_split : ∀ j < r, ∃ tail : List ℕ,
    (stageState r).allB = (stageState j).allB ++ tail ∧ ∀ x ∈ tail, (stageEntry j).T ≤ x
  allB_lt_T : ∀ j < r, ∀ x ∈ (stageState j).allB, 100 * x ≤ (stageEntry j).T
  cStar_gap : ∀ j < r, ∀ x ∈ (stageState r).allB,
    x ≤ (stageEntry j).g2 ∨ (stageEntry j).bStar ≤ x
  cStar_bounds : ∀ j < r, 200 < (stageEntry j).cStar ∧
    (stageEntry j).cStar = (stageEntry j).g2 + 132 ∧
    100 * (stageEntry j).U ≤ (stageEntry j).g2 ∧
    5 * (stageEntry j).cStar ≤ (stageEntry j).bStar ∧
    (stageEntry j).bStar ≤ (stageState r).lastB ∧
    (stageEntry j).g2 ∈ (stageState r).allB ∧
    (stageEntry j).bStar ∈ (stageState r).allB
  bStar_lt_cStar : ∀ j k : ℕ, j < k → k < r → (stageEntry j).bStar < (stageEntry k).cStar
  Uprev_eq : (r = 0 → (stageState r).Uprev = 0) ∧
    (∀ k, r = k + 1 → (stageState r).Uprev = (stageEntry k).U ∧
      (stageEntry k).U ≤ (stageState r).lastB)
  entry_S : ∀ j < r, (stageEntry j).R = 48 * (stageEntry j).S + 1 ∧ 100 ≤ (stageEntry j).S ∧
    100 * (stageEntry j).T ≤ (stageEntry j).S ∧ 1000 ≤ (stageEntry j).T ∧
    (stageEntry j).T ≤ (stageEntry j).U

/-- Helper for reading the appended stage entry via `List.getLast!`. -/
lemma list_getLast!_append_singleton {α : Type*} [Inhabited α] (l : List α) (a : α) :
    (l ++ [a]).getLast! = a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => simpa using ih

private lemma list_getLast?_append_of_ne_nil {α : Type*} (l₁ l₂ : List α) (h₂ : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? :=
  List.getLast?_append_of_ne_nil l₁ h₂

/-- Main inductive invariant theorem for `stageState r`. -/
theorem stageStateInv (r : ℕ) : StageStateInv r := by
  induction r with
  | zero =>
    refine ⟨rfl, by norm_num [stageState], rfl, rfl, trivial, fun _ hj ↦ by omega, fun k hk ↦ ?_,
      by simp [stageState], rfl, by norm_num [stageState], ?_, ?_, fun _ hj ↦ by omega,
      fun _ hj ↦ by omega, fun _ hj ↦ by omega, fun _ hj ↦ by omega,
      fun _ _ _ h ↦ by omega, ⟨fun _ ↦ rfl, fun _ h ↦ by omega⟩, fun _ h ↦ by omega⟩
    · have : k = 0 := by omega
      subst this; rfl
    · intro x hx
      simp only [stageState, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [stageState]
    · simp only [stageState, List.isChain_cons_cons, List.IsChain.singleton, and_true]
      omega
  | succ r ih =>
    let st := stageState r
    let Knext : ℕ := r + 10
    let T := max 1000 (max (100 * st.lastB) (max (100 * st.Uprev) (max (2 ^ 20)
      ((1000 * st.Qprev) ^ 2))))
    let S := max 100 (100 * T) * (13 * 48001 * st.Pprod)
    let R := 48 * S + 1
    let Q := st.Qprev * R
    have hT_1000 : 1000 ≤ T := le_max_left _ _
    have hT_lastB : 100 * st.lastB ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have hT_pos : 1 ≤ T := by omega
    have hlastB_le_T : st.lastB ≤ T := by omega
    have hlastB_lt_T : st.lastB < T := by omega
    have hQprev_pos : 0 < st.Qprev := by have := ih.Pprod_pos; rw [ih.Qprev_eq]; omega
    have hS_dvd : 13 * 48001 * st.Pprod ∣ S := dvd_mul_left _ _
    have hR_cop : R.Coprime (39 * 48001 * st.Pprod) := coprime_stageR_base hS_dvd
    have hQr : st.Qprev.Coprime R := by
      have h1 : st.Qprev = 39 * 48001 * st.Pprod := ih.Qprev_eq
      rw [h1]
      exact hR_cop.symm
    have hPprod_1 : 1 ≤ st.Pprod := ih.Pprod_pos
    have h13_ge1 : 1 ≤ 13 * 48001 * st.Pprod := by nlinarith
    have hS_100T : 100 * T ≤ S := by
      have h1 : 100 * T ≤ max 100 (100 * T) := le_max_right _ _
      exact calc 100 * T ≤ max 100 (100 * T) * 1 := by omega
        _ ≤ max 100 (100 * T) * (13 * 48001 * st.Pprod) := Nat.mul_le_mul_left _ h13_ge1
    have hS_100 : 100 ≤ S := by omega
    have hR_pos : 0 < R := by omega
    have hQ_pos : 0 < Q := Nat.mul_pos hQprev_pos hR_pos
    let validList := (List.range Q).filter (stageValidPre st S R)
    have hQprev_prod : st.Qprev = 39 * 48001 * (st.entries.map StageEntry.R).prod :=
      ih.Qprev_eq.trans (congrArg (39 * 48001 * ·) ih.Pprod_eq)
    have hvalid_ne : validList ≠ [] := by
      let g0 := stageCRT st.entries R 0 0 (fun _ ↦ 0)
      have hg0_spec := stageCRT_spec hQprev_prod ih.co hR_pos hQr 0 0 (fun _ ↦ 0)
      have hg0_base : isBaseRG g0 :=
        isBaseRG_of_modEq hg0_spec.2.1 (by rw [isBaseRG_iff]; simp)
      have hg0_fix : isFixRG g0 :=
        isFixRG_of_modEq hg0_spec.2.2.1 (by rw [isFixRG_iff]; simp)
      have hg0_prev : ∀ (j : ℕ) (hj : j < st.entries.length),
          isStageRG_R st.entries[j].S g0 ∨ g0 % st.entries[j].R = 6 * st.entries[j].S + 17 := by
        intro j hj
        left
        have hjr : j < r := ih.len ▸ hj
        have hmod := hg0_spec.2.2.2.1 j hj
        rw [ih.entries_eq j hjr] at hmod ⊢
        have hep := ih.entry_S j hjr
        exact isStageRG_R_of_modEq (hep.1 ▸ hmod) (by rw [isStageRG_R_iff]; simp)
      have hg0_R : isStageRG_R S g0 ∨ g0 % R = 6 * S + 17 :=
        Or.inl (isStageRG_R_of_modEq hg0_spec.2.2.2.2 (by rw [isStageRG_R_iff]; simp))
      have hg0_valid : stageValidPre st S R g0 = true := by
        dsimp only [stageValidPre]
        classical
        exact decide_eq_true ⟨hg0_base, Or.inl ⟨hg0_fix, hg0_prev, hg0_R⟩⟩
      have hg0_mem : g0 ∈ validList :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hg0_spec.1, hg0_valid⟩
      exact List.ne_nil_of_mem hg0_mem
    let preOut := appendPreList (2 * Knext) Q validList T
    let preB := preOut.1
    have hvalid_lt : ∀ g ∈ validList, g < Q := fun g hg ↦
      List.mem_range.mp (List.mem_filter.mp hg).1
    have hpre := appendPreList_spec hQ_pos (by omega : 0 < 2 * Knext) validList hvalid_lt hT_pos
    change T ≤ preOut.2 ∧
      (validList ≠ [] → T < preOut.2 ∧ preB.getLast? = some preOut.2) ∧
      (∀ x ∈ preB, x % Q ∈ validList ∧ 4 * T < x ∧ x ≤ preOut.2) ∧
      List.IsChain (fun a b ↦ 4 * a < b) preB ∧
      (∀ x ∈ preB.head?, 4 * T < x) ∧
      (∀ z ∈ validList, ∃ sub : List ℕ, sub.length = 2 * Knext ∧
        (∀ x ∈ sub, x ∈ preB ∧ x % Q = z) ∧
        List.IsChain (fun a b ↦ 4 * a < b) sub) at hpre
    rcases hpre with ⟨hpre_le, hpre_ne, hpre_mem, hpre_ch, hpre_hd, _⟩
    have hpre_ne_props := hpre_ne hvalid_ne
    have hpre_pos : 1 ≤ preOut.2 := hT_pos.trans hpre_le
    let U := max (100 * preOut.2) (max (2 ^ 20) ((1000 * Q) ^ 2))
    have h100pre_le_U : 100 * preOut.2 ≤ U := le_max_left _ _
    have hTU_le : T ≤ U := by
      have h1 : T ≤ 100 * preOut.2 := by omega
      exact h1.trans h100pre_le_U
    let cStarRaw := stageCRT st.entries R 30 39851
      (fun j ↦ if j = r then 40 * S + 1 else 132)
    let cStar := shiftAbove (100 * U + 132) Q cStarRaw
    let g2 := cStar - 132
    let bStarRaw := stageCRT st.entries R 6 32151
      (fun j ↦ if j = r then 32 * S + 1 else 0)
    let bStar := shiftAbove (5 * cStar) Q bStarRaw
    have hcStar_ge : 100 * U + 132 ≤ cStar := le_shiftAbove _ _ _
    have hg2_ge_U : 100 * U ≤ g2 := by omega
    have hg2_gt_pre : 4 * preOut.2 < g2 := by omega
    have hcStar_eq : cStar = g2 + 132 := by omega
    have hcStar_200 : 200 < cStar := by omega
    have hbStar_ge : 5 * cStar ≤ bStar := le_shiftAbove _ _ _
    have hbStar_gt_g2 : 4 * g2 < bStar := by omega
    have hbStar_pos : 1 ≤ bStar := by omega
    let crt39Zero : ℕ → ℕ := fun g39 ↦ stageCRT st.entries R g39 0 (fun _ ↦ 0)
    let mid4 := appendMidCond4List Q crt39Zero baseCond4PairList bStar bStar
    have hmid4 := appendMidCond4List_spec Q crt39Zero baseCond4PairList bStar bStar
      hQ_pos hbStar_pos
    change bStar ≤ mid4.2 ∧
      (∀ x ∈ mid4.1, bStar ≤ x ∧ 4 * bStar < x ∧ x ≤ mid4.2) ∧
      List.IsChain (fun a b ↦ 4 * a < b) mid4.1 ∧
      (∀ x ∈ mid4.1.head?, 4 * bStar < x) ∧
      (baseCond4PairList ≠ [] → ∃ last ∈ mid4.1, mid4.1.getLast? = some last ∧ last = mid4.2) ∧
      (∀ q ∈ baseCond4PairList, ∃ g₁ ∈ mid4.1, ∃ g₂ ∈ mid4.1,
        4 * g₁ < g₂ ∧ g₁ < g₂ + 1 ∧ g₁ % Q = crt39Zero q.1 % Q ∧
        g₂ % Q = crt39Zero q.2 % Q ∧ g₂ ≤ 4 * g₁ + 1 + Q) at hmid4
    rcases hmid4 with ⟨hmid4_le, hmid4_mem, hmid4_ch, hmid4_hd, hmid4_last, _⟩
    obtain ⟨last4, hlast4_mem, hlast4_eq, hlast4_val⟩ := hmid4_last baseCond4PairList_ne_nil
    have hmid4_pos : 1 ≤ mid4.2 := hbStar_pos.trans hmid4_le
    let mid3 := appendMidSingleList Q crt39Zero baseRGResidues mid4.2
    have hmid3 := appendMidSingleList_spec Q crt39Zero baseRGResidues mid4.2 hQ_pos hmid4_pos
    change mid4.2 ≤ mid3.2 ∧
      (∀ x ∈ mid3.1, 4 * mid4.2 < x ∧ x ≤ mid3.2) ∧
      List.IsChain (fun a b ↦ 4 * a < b) mid3.1 ∧
      (∀ x ∈ mid3.1.head?, 4 * mid4.2 < x) ∧
      (baseRGResidues ≠ [] → ∃ last ∈ mid3.1, mid3.1.getLast? = some last ∧ last = mid3.2) ∧
      (∀ a ∈ baseRGResidues, ∃ g ∈ mid3.1, g % Q = crt39Zero a % Q) at hmid3
    rcases hmid3 with ⟨hmid3_le, hmid3_mem, hmid3_ch, hmid3_hd, hmid3_last, _⟩
    obtain ⟨last3, hlast3_mem, hlast3_eq, hlast3_val⟩ := hmid3_last baseRGResidues_ne_nil
    have hmid3_pos : 1 ≤ mid3.2 := hmid4_pos.trans hmid3_le
    let crtGw : ℕ → ℕ := fun j ↦
      stageCRT st.entries R 0 40000
        (fun k ↦ if k = j then
          (if h : k < st.entries.length then 40 * st.entries[k].S else 40 * S) else 0)
    let midGw := appendMidSingleList Q crtGw (List.range (r + 1)) mid3.2
    have hmidGw := appendMidSingleList_spec Q crtGw (List.range (r + 1)) mid3.2 hQ_pos hmid3_pos
    change mid3.2 ≤ midGw.2 ∧
      (∀ x ∈ midGw.1, 4 * mid3.2 < x ∧ x ≤ midGw.2) ∧
      List.IsChain (fun a b ↦ 4 * a < b) midGw.1 ∧
      (∀ x ∈ midGw.1.head?, 4 * mid3.2 < x) ∧
      (List.range (r + 1) ≠ [] →
        ∃ last ∈ midGw.1, midGw.1.getLast? = some last ∧ last = midGw.2) ∧
      (∀ a ∈ List.range (r + 1), ∃ g ∈ midGw.1, g % Q = crtGw a % Q) at hmidGw
    rcases hmidGw with ⟨hmidGw_le, hmidGw_mem, hmidGw_ch, hmidGw_hd, hmidGw_last, _⟩
    obtain ⟨lastGw, hlastGw_mem, hlastGw_eq, hlastGw_val⟩ := hmidGw_last (by simp)
    let midB := mid4.1 ++ mid3.1 ++ midGw.1
    let entry : StageEntry := ⟨T, S, R, U, cStar, g2, bStar, preB, midB, Q⟩
    let newAllB := st.allB ++ (preB ++ [g2, bStar] ++ midB)
    have hst_eq : stageState (r + 1) =
        ⟨st.entries ++ [entry], st.Pprod * R, Q, newAllB, midGw.2, U⟩ := rfl
    have hentry_eq : stageEntry r = entry := list_getLast!_append_singleton st.entries entry
    have hpre_list_ne : preB ≠ [] := fun h ↦ by
      have h2 := hpre_ne_props.2
      rw [h, List.getLast?_nil] at h2
      cases h2
    have hmid4_ne : mid4.1 ≠ [] := fun h ↦ by rw [h] at hlast4_mem; simp at hlast4_mem
    have hmid3_ne : mid3.1 ≠ [] := fun h ↦ by rw [h] at hlast3_mem; simp at hlast3_mem
    have hmidGw_ne : midGw.1 ≠ [] := fun h ↦ by rw [h] at hlastGw_mem; simp at hlastGw_mem
    have hmidB_ne : midB ≠ [] := by simp [midB, hmidGw_ne]
    have hmidB_last : midB.getLast? = some midGw.2 := by
      rw [show midB = (mid4.1 ++ mid3.1) ++ midGw.1 from rfl,
        list_getLast?_append_of_ne_nil _ _ hmidGw_ne, hlastGw_eq, hlastGw_val]
    have hmidB_hd : ∀ x ∈ midB.head?, 4 * bStar < x := by
      intro x hx
      cases hm4 : mid4.1 with
      | nil => exact absurd hm4 hmid4_ne
      | cons a l =>
        have hhd : midB.head? = some a := by simp [midB, hm4]
        rw [hhd, Option.mem_some_iff] at hx
        subst hx
        exact hmid4_hd a (by rw [hm4]; simp)
    have hmidB_ch : List.IsChain (fun a b ↦ 4 * a < b) midB := by
      have h43 : List.IsChain (fun a b ↦ 4 * a < b) (mid4.1 ++ mid3.1) := by
        rw [List.isChain_append]
        refine ⟨hmid4_ch, hmid3_ch, fun a ha b hb ↦ ?_⟩
        rw [hlast4_eq, Option.mem_some_iff] at ha
        subst ha
        rw [hlast4_val]
        exact hmid3_hd b hb
      have h43_last : (mid4.1 ++ mid3.1).getLast? = some mid3.2 := by
        rw [list_getLast?_append_of_ne_nil _ _ hmid3_ne, hlast3_eq, hlast3_val]
      rw [show midB = (mid4.1 ++ mid3.1) ++ midGw.1 from rfl, List.isChain_append]
      refine ⟨h43, hmidGw_ch, fun a ha b hb ↦ ?_⟩
      rw [h43_last, Option.mem_some_iff] at ha
      subst ha
      exact hmidGw_hd b hb
    have hnew_seg_ne : (preB ++ [g2, bStar] ++ midB) ≠ [] := by simp
    have hnew_seg_last : (preB ++ [g2, bStar] ++ midB).getLast? = some midGw.2 := by
      rw [list_getLast?_append_of_ne_nil _ _ hmidB_ne]
      exact hmidB_last
    have hpre_gb_ch : List.IsChain (fun a b ↦ 4 * a < b) (preB ++ [g2, bStar]) := by
      rw [List.isChain_append]
      refine ⟨hpre_ch, by simp [hbStar_gt_g2], fun a ha b hb ↦ ?_⟩
      rw [hpre_ne_props.2, Option.mem_some_iff] at ha
      subst ha
      simp only [List.head?_cons, Option.mem_some_iff] at hb
      subst hb
      exact hg2_gt_pre
    have hpre_gb_last : (preB ++ [g2, bStar]).getLast? = some bStar := by
      rw [list_getLast?_append_of_ne_nil _ _ (by simp)]
      rfl
    have hnew_seg_ch : List.IsChain (fun a b ↦ 4 * a < b) (preB ++ [g2, bStar] ++ midB) := by
      rw [List.isChain_append]
      refine ⟨hpre_gb_ch, hmidB_ch, fun a ha b hb ↦ ?_⟩
      rw [hpre_gb_last, Option.mem_some_iff] at ha
      subst ha
      exact hmidB_hd b hb
    have hnewAllB_ch : List.IsChain (fun a b ↦ 4 * a < b) newAllB := by
      rw [show newAllB = st.allB ++ (preB ++ [g2, bStar] ++ midB) from rfl, List.isChain_append]
      refine ⟨ih.allB_chain, hnew_seg_ch, fun a ha b hb ↦ ?_⟩
      rw [ih.allB_last, Option.mem_some_iff] at ha
      subst ha
      cases hpb : preB with
      | nil => exact absurd hpb hpre_list_ne
      | cons hd tl =>
        have hhd_seg : (preB ++ [g2, bStar] ++ midB).head? = some hd := by simp [hpb]
        rw [hhd_seg, Option.mem_some_iff] at hb
        subst hb
        have hhd_lt := hpre_hd hd (by rw [hpb]; simp)
        have h4a : 4 * (stageState r).lastB < 4 * T := by
          have := hT_lastB
          dsimp only [st] at this
          omega
        exact lt_trans h4a hhd_lt
    have hbStar_le_midGw : bStar ≤ midGw.2 :=
      hmid4_le.trans (hmid3_le.trans hmidGw_le)
    have hg2_le_bStar : g2 ≤ bStar := by omega
    have hpre2_le_g2 : preOut.2 ≤ g2 := by omega
    have hT_le_g2 : T ≤ g2 := hpre_le.trans hpre2_le_g2
    have hU_le_bStar : U ≤ bStar := by omega
    have hU_le_midGw : U ≤ midGw.2 := hU_le_bStar.trans hbStar_le_midGw
    have hT_le_midGw : T ≤ midGw.2 := hTU_le.trans hU_le_midGw
    have hlastB_le_midGw : st.lastB ≤ midGw.2 := hlastB_le_T.trans hT_le_midGw
    have hnew_seg_mem : ∀ x ∈ (preB ++ [g2, bStar] ++ midB), T ≤ x ∧ x ≤ midGw.2 := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx_mid
      · rcases List.mem_append.mp hx1 with hx_pre | hx_gb
        · obtain ⟨_, hgt, hle⟩ := hpre_mem x hx_pre
          exact ⟨le_of_four_mul_lt hgt,
            hle.trans (hpre2_le_g2.trans (hg2_le_bStar.trans hbStar_le_midGw))⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_gb
          rcases hx_gb with hxg | hxb
          · rw [hxg]; exact ⟨hT_le_g2, hg2_le_bStar.trans hbStar_le_midGw⟩
          · rw [hxb]; exact ⟨hT_le_g2.trans hg2_le_bStar, hbStar_le_midGw⟩
      · rcases List.mem_append.mp hx_mid with hx43 | hx_gw
        · rcases List.mem_append.mp hx43 with hx4 | hx3
          · obtain ⟨_, hgt, hle⟩ := hmid4_mem x hx4
            exact ⟨(hT_le_g2.trans hg2_le_bStar).trans (le_of_four_mul_lt hgt),
              hle.trans (hmid3_le.trans hmidGw_le)⟩
          · obtain ⟨hgt, hle⟩ := hmid3_mem x hx3
            exact ⟨(hT_le_g2.trans hg2_le_bStar).trans (hmid4_le.trans (le_of_four_mul_lt hgt)),
              hle.trans hmidGw_le⟩
        · obtain ⟨hgt, hle⟩ := hmidGw_mem x hx_gw
          exact ⟨(hT_le_g2.trans hg2_le_bStar).trans
            (hmid4_le.trans (hmid3_le.trans (le_of_four_mul_lt hgt))), hle⟩
    have hco_next : CumulativeCoprime (39 * 48001)
        (entryModPairs (st.entries ++ [entry]) (fun _ ↦ 0)) := by
      rw [entryModPairs_append_singleton]
      refine cumulativeCoprime_append ih.co ?_
      have hprod_eq : 39 * 48001 *
          ((entryModPairs st.entries (fun _ ↦ 0)).map Prod.fst).prod = st.Qprev := by
        rw [prod_fst_entryModPairs]
        exact hQprev_prod.symm
      rw [hprod_eq]
      exact ⟨hR_pos, hQr, trivial⟩
    have hentries_eq : ∀ (j : ℕ) (hj : j < r + 1),
        (st.entries ++ [entry])[j]'(by
          rw [List.length_append, List.length_singleton]
          exact Nat.lt_of_lt_of_eq hj
            (congrArg (· + 1) (show st.entries.length = r from ih.len).symm)) =
        stageEntry j := by
      intro j hj
      by_cases hjr : j < r
      · rw [List.getElem_append_left (by rw [ih.len]; exact hjr)]
        exact ih.entries_eq j hjr
      · have hj_eq : j = r := by omega
        subst hj_eq
        rw [List.getElem_append_right (by rw [ih.len])]
        simp only [show st.entries.length = j from ih.len, Nat.sub_self, List.getElem_cons_zero]
        exact hentry_eq.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst_eq]; dsimp only; rw [List.length_append, List.length_singleton, ih.len]
    · rw [hst_eq]; exact Nat.mul_pos ih.Pprod_pos hR_pos
    · rw [hst_eq]; dsimp only
      rw [show Q = st.Qprev * R from rfl, show st.Qprev = 39 * 48001 * st.Pprod from ih.Qprev_eq]
      ring
    · rw [hst_eq]; dsimp only
      rw [List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← ih.Pprod_eq]
    · exact hco_next
    · intro j hj; exact hentries_eq j hj
    · intro k hk
      by_cases hkr : k ≤ r
      · rw [hst_eq, List.take_append_of_le_length (by rw [ih.len]; exact hkr)]
        exact ih.take_eq k hkr
      · have : k = r + 1 := by omega
        subst this
        rw [hst_eq, List.take_of_length_le
          (by rw [List.length_append, List.length_singleton, ih.len])]
    · rw [hst_eq]; dsimp only; exact List.append_ne_nil_of_left_ne_nil ih.allB_ne _
    · rw [hst_eq]; simp only
      rw [show newAllB = st.allB ++ (preB ++ [g2, bStar] ++ midB) from rfl,
        list_getLast?_append_of_ne_nil _ _ hnew_seg_ne]
      exact hnew_seg_last
    · rw [hst_eq]; exact hbStar_pos.trans hbStar_le_midGw
    · intro x hx
      rw [hst_eq] at hx
      rcases List.mem_append.mp hx with hx_old | hx_new
      · obtain ⟨h1, h2⟩ := ih.allB_mem x hx_old
        exact ⟨h1, h2.trans hlastB_le_midGw⟩
      · obtain ⟨h1, h2⟩ := hnew_seg_mem x hx_new
        exact ⟨hT_pos.trans h1, h2⟩
    · exact hnewAllB_ch
    · intro j hj
      by_cases hjr : j < r
      · obtain ⟨tail, hsp, htail⟩ := ih.allB_split j hjr
        refine ⟨tail ++ (preB ++ [g2, bStar] ++ midB), ?_, fun x hx ↦ ?_⟩
        · rw [hst_eq]; dsimp only [newAllB]
          rw [show st.allB = (stageState j).allB ++ tail from hsp, List.append_assoc]
        · rcases List.mem_append.mp hx with hx1 | hx2
          · exact htail x hx1
          · have hx_ge_T : T ≤ x := (hnew_seg_mem x hx2).1
            have h1 := (ih.cStar_bounds j hjr).2.2.2.2.2.1
            have h2 : (stageEntry j).g2 ≤ st.lastB := (ih.allB_mem _ h1).2
            have h3 : (stageEntry j).T ≤ (stageEntry j).U := (ih.entry_S j hjr).2.2.2.2
            have h4 : 100 * (stageEntry j).U ≤ (stageEntry j).g2 :=
              (ih.cStar_bounds j hjr).2.2.1
            have hTj : (stageEntry j).T ≤ st.lastB :=
              (h3.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 100) |>.trans h4)).trans h2
            exact hTj.trans (hlastB_le_T.trans hx_ge_T)
      · have hj_eq : j = r := by omega
        subst hj_eq
        refine ⟨preB ++ [g2, bStar] ++ midB, rfl, fun x hx ↦ ?_⟩
        rw [hentry_eq]
        exact (hnew_seg_mem x hx).1
    · intro j hj x hx
      by_cases hjr : j < r
      · exact ih.allB_lt_T j hjr x hx
      · have hj_eq : j = r := by omega
        subst hj_eq
        rw [hentry_eq]
        exact le_trans (Nat.mul_le_mul_left 100 (ih.allB_mem x hx).2) hT_lastB
    · intro j hj x hx
      rw [hst_eq] at hx
      by_cases hjr : j < r
      · rcases List.mem_append.mp hx with hx_old | hx_new
        · exact ih.cStar_gap j hjr x hx_old
        · right
          have hx_ge : T ≤ x := (hnew_seg_mem x hx_new).1
          have hb_le : (stageEntry j).bStar ≤ st.lastB :=
            (ih.cStar_bounds j hjr).2.2.2.2.1
          exact (hb_le.trans hlastB_le_T).trans hx_ge
      · have hj_eq : j = r := by omega
        subst hj_eq
        rw [hentry_eq]
        rcases List.mem_append.mp hx with hx_old | hx_new
        · left
          exact (ih.allB_mem x hx_old).2.trans (hlastB_le_T.trans hT_le_g2)
        · rcases List.mem_append.mp hx_new with hx1 | hx_mid
          · rcases List.mem_append.mp hx1 with hx_pre | hx_gb
            · left
              exact (hpre_mem x hx_pre).2.2.trans hpre2_le_g2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_gb
              rcases hx_gb with hxg | hxb
              · rw [hxg]; exact Or.inl le_rfl
              · rw [hxb]; exact Or.inr le_rfl
          · right
            rcases List.mem_append.mp hx_mid with hx43 | hx_gw
            · rcases List.mem_append.mp hx43 with hx4 | hx3
              · exact (hmid4_mem x hx4).1
              · exact hmid4_le.trans (le_of_four_mul_lt (hmid3_mem x hx3).1)
            · exact hmid4_le.trans (hmid3_le.trans (le_of_four_mul_lt (hmidGw_mem x hx_gw).1))
    · intro j hj
      by_cases hjr : j < r
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih.cStar_bounds j hjr
        refine ⟨h1, h2, h3, h4, h5.trans hlastB_le_midGw, ?_, ?_⟩
        · rw [hst_eq]; exact List.mem_append_left _ h6
        · rw [hst_eq]; exact List.mem_append_left _ h7
      · have hj_eq : j = r := by omega
        subst hj_eq
        rw [hentry_eq, hst_eq]
        refine ⟨hcStar_200, hcStar_eq, hg2_ge_U, hbStar_ge, hbStar_le_midGw,
          List.mem_append_right _
            (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)),
          List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
    · intro j k hjk hkr
      by_cases hkr' : k < r
      · exact ih.bStar_lt_cStar j k hjk hkr'
      · have hk_eq : k = r := by omega
        subst hk_eq
        rw [hentry_eq]
        have hb_le : (stageEntry j).bStar ≤ st.lastB :=
          (ih.cStar_bounds j (by omega)).2.2.2.2.1
        have hT_le_c : T ≤ cStar := hT_le_g2.trans (hcStar_eq ▸ Nat.le_add_right _ _)
        exact lt_of_le_of_lt hb_le (lt_of_lt_of_le hlastB_lt_T hT_le_c)
    · refine ⟨fun h ↦ by omega, fun k hk ↦ ?_⟩
      have hkr : k = r := by omega
      subst hkr
      rw [hst_eq, hentry_eq]
      exact ⟨rfl, hU_le_midGw⟩
    · intro j hj
      by_cases hjr : j < r
      · exact ih.entry_S j hjr
      · have hj_eq : j = r := by omega
        subst hj_eq
        rw [hentry_eq]
        exact ⟨rfl, hS_100, hS_100T, hT_1000, hTU_le⟩

end StageInvariants

/-! ### 3. Stage State Transition, Divisibility, and Filter Equivalences -/

section StageStateLemmas

/-- Appending the `r`-th entry gives `(stageState (r + 1)).entries`. -/
lemma stageState_entries_succ (r : ℕ) :
    (stageState (r + 1)).entries = (stageState r).entries ++ [stageEntry r] := by
  have h : stageEntry r = (stageStep r (stageState r)).entries.getLast! := rfl
  dsimp only [stageState, stageStep] at h ⊢
  rw [list_getLast!_append_singleton] at h
  rw [h]

/-- Appending `stageBBlock r` gives `(stageState (r + 1)).allB`. -/
lemma stageState_allB_succ (r : ℕ) :
    (stageState (r + 1)).allB = (stageState r).allB ++ stageBBlock r := by
  have h : stageEntry r = (stageStep r (stageState r)).entries.getLast! := rfl
  dsimp only [stageBBlock, stageState, stageStep] at h ⊢
  rw [list_getLast!_append_singleton] at h
  rw [h]

/-- Previous cumulative modulus at stage `r + 1` equals `(stageEntry r).Q`. -/
lemma stageState_Qprev_succ (r : ℕ) :
    (stageState (r + 1)).Qprev = (stageEntry r).Q := by
  have h : (stageStep r (stageState r)).entries.getLast! = stageEntry r := rfl
  dsimp only [stageState, stageStep] at h ⊢
  rw [list_getLast!_append_singleton] at h
  exact h ▸ rfl

private lemma stageState_Qprev_dvd (r : ℕ) :
    39 ∣ (stageState r).Qprev ∧ 48001 ∣ (stageState r).Qprev ∧
      ∀ j < r, (stageEntry j).R ∣ (stageState r).Qprev := by
  induction r with
  | zero => exact ⟨dvd_mul_right 39 48001, dvd_mul_left 48001 39, fun _ hj ↦ by omega⟩
  | succ k ih =>
    let st := stageState k
    have hQ : (stageState (k + 1)).Qprev = st.Qprev * (stageEntry k).R := by
      have hent : stageEntry k = (stageStep k st).entries.getLast! := rfl
      dsimp only [stageStep] at hent
      rw [list_getLast!_append_singleton] at hent
      dsimp only [stageState, stageStep]
      rw [hent]
    rw [hQ]
    refine ⟨dvd_mul_of_dvd_left ih.1 _, dvd_mul_of_dvd_left ih.2.1 _, fun j hj ↦ ?_⟩
    by_cases hjk : j < k
    · exact dvd_mul_of_dvd_left (ih.2.2 j hjk) _
    · have hjk_eq : j = k := by omega
      subst hjk_eq
      exact dvd_mul_left _ _

/-- Every stage modulus `(stageEntry r).Q` is divisible by `39`, `48001`, and `(stageEntry j).R`
for all `j ≤ r`. -/
theorem stageModQ_dvd (r : ℕ) :
    39 ∣ (stageEntry r).Q ∧ 48001 ∣ (stageEntry r).Q ∧
      ∀ j ≤ r, (stageEntry j).R ∣ (stageEntry r).Q := by
  have h := stageState_Qprev_dvd (r + 1)
  rw [stageState_Qprev_succ] at h
  exact ⟨h.1, h.2.1, fun j hj ↦ h.2.2 j (Nat.lt_succ_of_le hj)⟩

/-- Modular invariance under `shiftAbove lo Q x` for divisors `m ∣ Q`. -/
lemma shiftAbove_mod_of_dvd {lo Q x m : ℕ} (hQ : 0 < Q) (hm : m ∣ Q) :
    shiftAbove lo Q x % m = x % m := by
  rw [← Nat.mod_mod_of_dvd (shiftAbove lo Q x) hm, shiftAbove_mod hQ, Nat.mod_mod_of_dvd x hm]

/-- Filter correctness equivalence for `stageValidPre (stageState r) S R g = true`. -/
lemma stageValidPre_iff (r S R g : ℕ) :
    stageValidPre (stageState r) S R g = true ↔
      isBaseRG g ∧
      ((isFixRG g ∧
        (∀ j < r, isStageRG_R (stageEntry j).S g ∨
          g % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∧
        (isStageRG_R S g ∨ g % R = 6 * S + 17)) ∨
       (g % 48001 = 6017 ∧
        (∀ j < r, isStageRG_R (stageEntry j).S g) ∧
        isStageRG_R S g)) := by
  have ih := stageStateInv r
  let st := stageState r
  dsimp only [stageValidPre]
  classical
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hb, hdisj⟩
    refine ⟨hb, ?_⟩
    rcases hdisj with ⟨hfix, hprev, hcur⟩ | ⟨hgex, hprev, hcur⟩
    · refine Or.inl ⟨hfix, fun j hjr ↦ ?_, hcur⟩
      have h := hprev j (ih.len.symm ▸ hjr)
      simpa only [ih.entries_eq j hjr] using h
    · refine Or.inr ⟨hgex, fun j hjr ↦ ?_, hcur⟩
      have h := hprev j (ih.len.symm ▸ hjr)
      simpa only [ih.entries_eq j hjr] using h
  · rintro ⟨hb, hdisj⟩
    refine ⟨hb, ?_⟩
    rcases hdisj with ⟨hfix, hprev, hcur⟩ | ⟨hgex, hprev, hcur⟩
    · refine Or.inl ⟨hfix, fun j hj ↦ ?_, hcur⟩
      have hjr : j < r := ih.len ▸ hj
      have h := hprev j hjr
      simpa only [ih.entries_eq j hjr] using h
    · refine Or.inr ⟨hgex, fun j hj ↦ ?_, hcur⟩
      have hjr : j < r := ih.len ▸ hj
      have h := hprev j hjr
      simpa only [ih.entries_eq j hjr] using h

end StageStateLemmas

end Papers.arxiv_2609_08706

end
