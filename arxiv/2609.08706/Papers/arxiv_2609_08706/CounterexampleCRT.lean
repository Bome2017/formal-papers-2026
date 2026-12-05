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

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2609_08706.CounterexampleMod39
public import Papers.arxiv_2609_08706.CounterexampleMod48001

import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chinese Remainder and List Builders for the Literal Lemma 1 Counterexample

Provides the interval-shifting function `shiftAbove`, iterated Chinese Remainder solvers
`crtModList` / `crtStageQ` / `stageCRT`, coprimality helpers for `39`, `48001`, and `R_r`,
explicit `(4)(b)` residue pairing `baseCond4Pair`, and lacunary list-building combinators
`appendCopies`, `appendPreList`, `appendMidCond4List`, and `appendMidSingleList` used by
`CounterexampleStages`.

## Main declarations

* `Papers.arxiv_2609_08706.shiftAbove`, `Papers.arxiv_2609_08706.le_shiftAbove`,
  `Papers.arxiv_2609_08706.shiftAbove_lt`, `Papers.arxiv_2609_08706.shiftAbove_mod`.
* `Papers.arxiv_2609_08706.coprime_39_48001`,
  `Papers.arxiv_2609_08706.coprime_stageR_base`.
* `Papers.arxiv_2609_08706.CumulativeCoprime`, `Papers.arxiv_2609_08706.crtModList`,
  `Papers.arxiv_2609_08706.crtModList_modEq`, `Papers.arxiv_2609_08706.crtModList_lt`.
* `Papers.arxiv_2609_08706.StageEntry`, `Papers.arxiv_2609_08706.stageCRT`,
  `Papers.arxiv_2609_08706.stageCRT_spec`, `Papers.arxiv_2609_08706.crtStageQ`,
  `Papers.arxiv_2609_08706.crtStageQ_spec`.
* `Papers.arxiv_2609_08706.appendPreList`, `Papers.arxiv_2609_08706.appendPreList_spec`,
  `Papers.arxiv_2609_08706.appendMidCond4List`,
  `Papers.arxiv_2609_08706.appendMidCond4List_spec`,
  `Papers.arxiv_2609_08706.appendMidSingleList`,
  `Papers.arxiv_2609_08706.appendMidSingleList_spec`.

## Source correspondence

Supports `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson`
(`Chenyang20260908.tex:122–169`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2609_08706

/-! ### 1. Interval Shifting, Coprimality, and Chinese Remainder Helpers -/

section StageCRT

/-- Shift `r` into `[lo, lo + Q)` preserving residue modulo `Q` (for `0 < Q`). -/
def shiftAbove (lo Q r : ℕ) : ℕ :=
  lo + (Q + r % Q - lo % Q) % Q

/-- `shiftAbove lo Q r` is at least `lo`. -/
theorem le_shiftAbove (lo Q r : ℕ) : lo ≤ shiftAbove lo Q r :=
  Nat.le_add_right lo _

/-- For `0 < Q`, `shiftAbove lo Q r < lo + Q`. -/
theorem shiftAbove_lt {lo Q r : ℕ} (hQ : 0 < Q) : shiftAbove lo Q r < lo + Q := by
  dsimp [shiftAbove]
  exact Nat.add_lt_add_left (Nat.mod_lt _ hQ) lo

/-- For `0 < Q`, `shiftAbove lo Q r ≡ r [MOD Q]`. -/
theorem shiftAbove_mod {lo Q r : ℕ} (hQ : 0 < Q) : shiftAbove lo Q r % Q = r % Q := by
  dsimp [shiftAbove]
  have h1 : lo % Q < Q := Nat.mod_lt _ hQ
  have h2 : r % Q < Q := Nat.mod_lt _ hQ
  have hsub : (Q + r % Q - lo % Q) % Q =
      if lo % Q ≤ r % Q then r % Q - lo % Q else Q + r % Q - lo % Q := by
    split_ifs with hle
    · rw [show Q + r % Q - lo % Q = (r % Q - lo % Q) + Q by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.add_mod, hsub]
  split_ifs with hle
  · have hm : (r % Q - lo % Q) % Q = r % Q - lo % Q := Nat.mod_eq_of_lt (by omega)
    rw [hm, show lo % Q + (r % Q - lo % Q) = r % Q by omega, Nat.mod_eq_of_lt h2]
  · have hm : (Q + r % Q - lo % Q) % Q = Q + r % Q - lo % Q := Nat.mod_eq_of_lt (by omega)
    rw [hm, show lo % Q + (Q + r % Q - lo % Q) = r % Q + Q by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt h2]

/-- Coprimality of `39` and `48001`. -/
theorem coprime_39_48001 : Nat.Coprime 39 48001 := by
  decide

/-- Stage modulus `48 * K + 1` is coprime to `39 * 48001 * P` whenever `13 * 48001 * P ∣ K`. -/
theorem coprime_stageR_base {P K : ℕ} (hS : 13 * 48001 * P ∣ K) :
    (48 * K + 1).Coprime (39 * 48001 * P) := by
  have h3 : (48 * K + 1).Coprime 3 := by
    rw [Nat.coprime_comm, show 48 * K + 1 = (16 * K) * 3 + 1 by ring]
    exact (Nat.coprime_mul_right_add_right 3 1 (16 * K)).mpr (Nat.coprime_one_right 3)
  obtain ⟨t, ht⟩ := hS
  have h13P : (48 * K + 1).Coprime (13 * 48001 * P) := by
    rw [Nat.coprime_comm, show 48 * K + 1 = (48 * t) * (13 * 48001 * P) + 1 by rw [ht]; ring]
    exact (Nat.coprime_mul_right_add_right (13 * 48001 * P) 1 (48 * t)).mpr
      (Nat.coprime_one_right _)
  have hmul : (3 : ℕ) * (13 * 48001 * P) = 39 * 48001 * P := by ring
  rw [← hmul]
  exact h3.mul_right h13P

/-- Cumulative pairwise coprimality condition for iterated CRT starting at modulus `Q`. -/
def CumulativeCoprime (Q : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (m, _) :: rest => 0 < m ∧ Q.Coprime m ∧ CumulativeCoprime (Q * m) rest

/-- `CumulativeCoprime Q` depends only on the modulus projections `Prod.fst`. -/
theorem cumulativeCoprime_congr_fst {Q : ℕ} {xs ys : List (ℕ × ℕ)}
    (h : xs.map Prod.fst = ys.map Prod.fst) :
    CumulativeCoprime Q xs ↔ CumulativeCoprime Q ys := by
  induction xs generalizing Q ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rcases x with ⟨mx, _⟩
      rcases y with ⟨my, _⟩
      dsimp only at h
      obtain ⟨rfl, htl⟩ := h
      simp only [CumulativeCoprime, ih htl]

/-- Concatenation preserves `CumulativeCoprime`. -/
theorem cumulativeCoprime_append {Q : ℕ} {xs ys : List (ℕ × ℕ)}
    (hx : CumulativeCoprime Q xs)
    (hy : CumulativeCoprime (Q * (xs.map Prod.fst).prod) ys) :
    CumulativeCoprime Q (xs ++ ys) := by
  induction xs generalizing Q with
  | nil => simpa using hy
  | cons x xs ih =>
    rcases x with ⟨m, _⟩
    rcases hx with ⟨hm, hqm, htl⟩
    refine ⟨hm, hqm, ih htl ?_⟩
    simpa [List.map_cons, List.prod_cons, mul_assoc] using hy

/-- Positivity of the combined modulus under `0 < Q` and `CumulativeCoprime Q xs`. -/
theorem cumulativeCoprime_mul_pos {Q : ℕ} {xs : List (ℕ × ℕ)} (hQ : 0 < Q)
    (hco : CumulativeCoprime Q xs) : 0 < Q * (xs.map Prod.fst).prod := by
  induction xs generalizing Q with
  | nil => simpa using hQ
  | cons hd tl ih =>
    rcases hd with ⟨m, t⟩
    rcases hco with ⟨hm, _, htl⟩
    have := ih (Nat.mul_pos hQ hm) htl
    simpa [List.map_cons, List.prod_cons, mul_assoc] using this

/-- Iterated Chinese Remainder solver on `List (ℕ × ℕ)`. -/
def crtModList (acc Q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => acc % Q
  | (m, t) :: rest =>
    if h : Q.Coprime m then
      crtModList (Nat.chineseRemainder h acc t).1 (Q * m) rest
    else 0

/-- Strict upper bound `crtModList acc Q xs < Q * ∏ p ∈ xs, p.1`. -/
theorem crtModList_lt {acc Q : ℕ} {xs : List (ℕ × ℕ)} (hQ : 0 < Q)
    (hco : CumulativeCoprime Q xs) :
    crtModList acc Q xs < Q * (xs.map Prod.fst).prod := by
  induction xs generalizing acc Q with
  | nil =>
    simp only [crtModList, List.map_nil, List.prod_nil, mul_one]
    exact Nat.mod_lt _ hQ
  | cons hd tl ih =>
    rcases hd with ⟨m, t⟩
    rcases hco with ⟨hm, hqm, htl⟩
    have hcrt : crtModList acc Q ((m, t) :: tl) =
        crtModList (Nat.chineseRemainder hqm acc t).1 (Q * m) tl := by
      dsimp only [crtModList]
      split_ifs
      rfl
    rw [hcrt]
    have hnext := ih (acc := (Nat.chineseRemainder hqm acc t).1) (Nat.mul_pos hQ hm) htl
    simpa [List.map_cons, List.prod_cons, mul_assoc] using hnext

/-- Congruence correctness of `crtModList` modulo `Q` and all pairs in `xs`. -/
theorem crtModList_modEq {acc Q : ℕ} {xs : List (ℕ × ℕ)} (hQ : 0 < Q)
    (hco : CumulativeCoprime Q xs) :
    crtModList acc Q xs ≡ acc [MOD Q] ∧
      ∀ p ∈ xs, crtModList acc Q xs ≡ p.2 [MOD p.1] := by
  classical
  induction xs generalizing acc Q with
  | nil =>
    simp only [List.not_mem_nil, false_implies, implies_true, and_true]
    exact Nat.mod_modEq acc Q
  | cons hd tl ih =>
    rcases hd with ⟨m, t⟩
    rcases hco with ⟨hm, hqm, htl⟩
    have hd_spec := (Nat.chineseRemainder hqm acc t).2
    have hnext := ih (acc := (Nat.chineseRemainder hqm acc t).1)
      (Q := Q * m) (Nat.mul_pos hQ hm) htl
    have hcrt : crtModList acc Q ((m, t) :: tl) =
        crtModList (Nat.chineseRemainder hqm acc t).1 (Q * m) tl := by
      dsimp only [crtModList]
      split_ifs
      rfl
    rw [hcrt]
    have hmodQ : crtModList (Nat.chineseRemainder hqm acc t).1 (Q * m) tl ≡
        (Nat.chineseRemainder hqm acc t).1 [MOD Q] :=
      Nat.ModEq.of_mul_right m hnext.1
    have hmodM : crtModList (Nat.chineseRemainder hqm acc t).1 (Q * m) tl ≡
        (Nat.chineseRemainder hqm acc t).1 [MOD m] :=
      Nat.ModEq.of_mul_left Q hnext.1
    refine ⟨hmodQ.trans hd_spec.1, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp_tl
    · exact hmodM.trans hd_spec.2
    · exact hnext.2 p hp_tl

/-- Explicit list of `(g₁, g₂) ∈ RG₀ × RG₀` pairs used for `(4)(b)` modulo `39`. -/
def baseCond4PairList : List (ℕ × ℕ) :=
  [(0, 14), (5, 24), (0, 24), (0, 19), (5, 10), (0, 10), (0, 5), (5, 33), (5, 30), (0, 34)]

/-- Explicit pair `(g₁, g₂) ∈ RG₀ × RG₀` with `(b + g₁ + g₂) % 39 = 29` for `b ∈ 15 :: RG₀`. -/
def baseCond4Pair (b : ℕ) : ℕ × ℕ :=
  match b % 39 with
  | 15 => (0, 14)
  | 0 => (5, 24)
  | 5 => (0, 24)
  | 10 => (0, 19)
  | 14 => (5, 10)
  | 19 => (0, 10)
  | 24 => (0, 5)
  | 30 => (5, 33)
  | 33 => (5, 30)
  | 34 => (0, 34)
  | _ => (0, 0)

/-- Correctness of `baseCond4Pair b` for `isBaseRG b ∨ b % 39 = 15`. -/
theorem baseCond4Pair_spec {b : ℕ} (hb : isBaseRG b ∨ b % 39 = 15) :
    let p := baseCond4Pair b
    p ∈ baseCond4PairList ∧ isBaseRG p.1 ∧ isBaseRG p.2 ∧ (b + p.1 + p.2) % 39 = 29 := by
  simp only [isBaseRG_iff] at hb ⊢
  rcases hb with (h | h | h | h | h | h | h | h | h) | h <;>
    simp [baseCond4Pair, h, baseCond4PairList] <;> omega

theorem baseCond4PairList_def :
    baseCond4PairList =
      [(0, 14), (5, 24), (0, 24), (0, 19), (5, 10), (0, 10), (0, 5), (5, 33), (5, 30), (0, 34)] :=
  rfl

/-- `baseCond4PairList` is nonempty. -/
theorem baseCond4PairList_ne_nil : baseCond4PairList ≠ [] := by
  simp [baseCond4PairList_def]

/-- Every pair in `baseCond4PairList` consists of `isBaseRG` residues. -/
theorem baseCond4PairList_isBaseRG {q : ℕ × ℕ} (hq : q ∈ baseCond4PairList) :
    isBaseRG q.1 ∧ isBaseRG q.2 := by
  simp only [baseCond4PairList_def, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [isBaseRG_iff]

/-- List of base `RG₀` residues modulo `39`. -/
def baseRGResidues : List ℕ :=
  [0, 5, 10, 14, 19, 24, 30, 33, 34]

theorem baseRGResidues_def : baseRGResidues = [0, 5, 10, 14, 19, 24, 30, 33, 34] := rfl

/-- `baseRGResidues` is nonempty. -/
theorem baseRGResidues_ne_nil : baseRGResidues ≠ [] := by
  simp [baseRGResidues_def]

/-- Every element of `baseRGResidues` satisfies `isBaseRG`. -/
theorem baseRGResidues_spec {x : ℕ} : x ∈ baseRGResidues → isBaseRG x := by
  intro hx
  rw [isBaseRG_iff]
  simp only [baseRGResidues_def, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Every `x < 39` satisfying `isBaseRG` belongs to `baseRGResidues`. -/
theorem mem_baseRGResidues_of_isBaseRG {x : ℕ} (hx : isBaseRG x) (hx39 : x < 39) :
    x ∈ baseRGResidues := by
  rw [isBaseRG_iff, Nat.mod_eq_of_lt hx39] at hx
  simp only [baseRGResidues_def, List.mem_cons, List.not_mem_nil, or_false]
  exact hx

end StageCRT

/-! ### 2. Stage Entries, Stage CRT, and Lacunary List Builders -/

section StageBuilders

/-- Data generated at a single stage `r` of the counterexample construction. -/
structure StageEntry where
  /-- Lower threshold `T_r` starting stage `r`. -/
  T : ℕ
  /-- Scaling parameter `S_r ≥ 100 * T_r` divisible by prior stage moduli. -/
  S : ℕ
  /-- Stage modulus `R_r = 48 * S_r + 1`. -/
  R : ℕ
  /-- Upper `preB_r` threshold `U_r`. -/
  U : ℕ
  /-- Stage-`r` special element `c^*_r ∈ C_CE`. -/
  cStar : ℕ
  /-- Paired element `g_{2,r} = c^*_r - 132 ∈ B_CE`. -/
  g2 : ℕ
  /-- Stage-`r` special element `b^*_r ∈ B_CE`. -/
  bStar : ℕ
  /-- Pre-`U_r` block of `B`-elements generated for stage `r`. -/
  preB : List ℕ
  /-- Post-`b^*_r` block of `B`-elements generated for stage `r`. -/
  midB : List ℕ
  /-- Cumulative Chinese Remainder modulus `Q_r = 39 * 48001 * ∏_{j ≤ r} R_j`. -/
  Q : ℕ
  deriving Inhabited

/-- Append `k` copies congruent to `res` modulo `Q` with `5 * prev ≤ x` at each step. -/
noncomputable def appendCopies : ℕ → ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, _, _, prev => ([], prev)
  | k + 1, Q, res, prev =>
    let x := shiftAbove (5 * prev) Q res
    let tl := appendCopies k Q res x
    (x :: tl.1, tl.2)

/-- Specification of `appendCopies`: length, endpoint, congruence, and `4`-lacunary chain. -/
theorem appendCopies_spec (k Q res prev : ℕ) (hQ : 0 < Q) (hprev : 1 ≤ prev) :
    let out := appendCopies k Q res prev
    out.1.length = k ∧
    (k = 0 → out.2 = prev) ∧
    (0 < k → prev < out.2 ∧ out.2 ∈ out.1 ∧ out.1.getLast? = some out.2) ∧
    (∀ x ∈ out.1, x % Q = res % Q ∧ 4 * prev < x ∧ x ≤ out.2) ∧
    List.IsChain (fun a b ↦ 4 * a < b) out.1 ∧
    (∀ x ∈ out.1.head?, 4 * prev < x) := by
  induction k generalizing prev with
  | zero => simp [appendCopies]
  | succ k ih =>
    let x := shiftAbove (5 * prev) Q res
    have hx_ge : 5 * prev ≤ x := le_shiftAbove _ _ _
    have hx_gt : 4 * prev < x := by omega
    have hx_pos : 1 ≤ x := by omega
    have hx_mod : x % Q = res % Q := shiftAbove_mod hQ
    have htl := ih x hx_pos
    rcases htl with ⟨hlen, h0, hkpos, hmem, hch, hhead⟩
    dsimp only [appendCopies]
    refine ⟨by change (appendCopies k Q res x).1.length + 1 = k + 1; omega,
      by omega, fun _ ↦ ?_, fun y hy ↦ ?_, ?_, ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0
        simp only [appendCopies]
        exact ⟨by omega, List.mem_singleton.mpr rfl, rfl⟩
      · obtain ⟨hlt, hin, hlast⟩ := hkpos (Nat.pos_of_ne_zero hk0)
        refine ⟨lt_trans (by omega) hlt, List.mem_cons_of_mem _ hin, ?_⟩
        cases hlist : (appendCopies k Q res x).1 with
        | nil => simp [hlist] at hin
        | cons _ _ =>
          simpa [List.getLast?_cons_cons, hlist] using hlast
    · rcases List.mem_cons.mp hy with rfl | hytl
      · refine ⟨hx_mod, hx_gt, ?_⟩
        by_cases hk0 : k = 0
        · rw [h0 hk0]
        · exact le_of_lt (hkpos (Nat.pos_of_ne_zero hk0)).1
      · obtain ⟨hm, hgt, hle⟩ := hmem y hytl
        exact ⟨hm, lt_trans (by omega) hgt, hle⟩
    · cases hlist : (appendCopies k Q res x).1 with
      | nil => simp
      | cons a l =>
        rw [hlist] at hch hhead
        exact List.isChain_cons_cons.mpr ⟨hhead a (by simp), hch⟩
    · simp only [List.head?_cons, Option.mem_some_iff]
      rintro y rfl
      exact hx_gt

/-- Append `K` copies for each residue `r ∈ rs` modulo `Q`. -/
noncomputable def appendPreList (K Q : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], prev => ([], prev)
  | res :: rs, prev =>
    let p1 := appendCopies K Q res prev
    let p2 := appendPreList K Q rs p1.2
    (p1.1 ++ p2.1, p2.2)

/-- Specification of `appendPreList`: monotonicity, `4`-lacunary chain, and `K`-copy blocks. -/
theorem appendPreList_spec {K Q : ℕ} (hQ : 0 < Q) (hK : 0 < K)
    (rs : List ℕ) (hrs : ∀ r ∈ rs, r < Q) {prev : ℕ} (hprev : 1 ≤ prev) :
    let out := appendPreList K Q rs prev
    prev ≤ out.2 ∧
    (rs ≠ [] → prev < out.2 ∧ out.1.getLast? = some out.2) ∧
    (∀ x ∈ out.1, x % Q ∈ rs ∧ 4 * prev < x ∧ x ≤ out.2) ∧
    List.IsChain (fun a b ↦ 4 * a < b) out.1 ∧
    (∀ x ∈ out.1.head?, 4 * prev < x) ∧
    (∀ r ∈ rs, ∃ sub : List ℕ, sub.length = K ∧
      (∀ x ∈ sub, x ∈ out.1 ∧ x % Q = r) ∧
      List.IsChain (fun a b ↦ 4 * a < b) sub) := by
  induction rs generalizing prev with
  | nil => simp [appendPreList]
  | cons r rs ih =>
    have hrQ : r < Q := hrs r List.mem_cons_self
    have hrsQ : ∀ z ∈ rs, z < Q := fun z hz ↦ hrs z (List.mem_cons_of_mem _ hz)
    have hp1 := appendCopies_spec K Q r prev hQ hprev
    rcases hp1 with ⟨hp1_len, _, hp1_pos, hp1_mem, hp1_ch, hp1_hd⟩
    have hp1_last_lt := (hp1_pos hK).1
    have hp1_last_eq := (hp1_pos hK).2.2
    have hp1_last_pos : 1 ≤ (appendCopies K Q r prev).2 := by omega
    have hp2 := ih hrsQ hp1_last_pos
    rcases hp2 with ⟨hp2_le, hp2_ne, hp2_mem, hp2_ch, hp2_hd, hp2_sub⟩
    dsimp only [appendPreList]
    refine ⟨le_trans (le_of_lt hp1_last_lt) hp2_le, fun _ ↦ ?_, fun x hx ↦ ?_, ?_, ?_, ?_⟩
    · by_cases hrs0 : rs = []
      · subst hrs0
        simpa [appendPreList] using ⟨hp1_last_lt, hp1_last_eq⟩
      · obtain ⟨hlt2, hlast2⟩ := hp2_ne hrs0
        refine ⟨lt_trans hp1_last_lt hlt2, ?_⟩
        cases hlist2 : (appendPreList K Q rs (appendCopies K Q r prev).2).1 with
        | nil =>
          exfalso
          obtain ⟨sub, hlen, hsub, _⟩ := hp2_sub (rs.head hrs0) (List.head_mem hrs0)
          cases sub with
          | nil => simp at hlen; omega
          | cons a _ => exact absurd (hsub a List.mem_cons_self).1 (by simp [hlist2])
        | cons _ _ =>
          rw [← hlist2]
          rw [List.getLast?_append_of_ne_nil _ (by simp [hlist2])]
          exact hlast2
    · rcases List.mem_append.mp hx with hx1 | hx2
      · obtain ⟨hm, hgt, hle⟩ := hp1_mem x hx1
        rw [Nat.mod_eq_of_lt hrQ] at hm
        exact ⟨hm ▸ List.mem_cons_self, hgt, le_trans hle hp2_le⟩
      · obtain ⟨hm, hgt, hle⟩ := hp2_mem x hx2
        exact ⟨List.mem_cons_of_mem _ hm, lt_trans (by omega) hgt, hle⟩
    · rw [List.isChain_append]
      refine ⟨hp1_ch, hp2_ch, fun a ha b hb ↦ ?_⟩
      rw [hp1_last_eq, Option.mem_some_iff] at ha
      subst ha
      exact hp2_hd b hb
    · intro x hx
      cases h1 : (appendCopies K Q r prev).1 with
      | nil =>
        have hlen0 : (0 : ℕ) = K := by simpa [h1] using hp1_len
        omega
      | cons _ _ =>
        rw [h1] at hx hp1_hd
        exact hp1_hd x (by simpa using hx)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz_tl
      · refine ⟨(appendCopies K Q z prev).1, hp1_len, fun x hx ↦ ?_, hp1_ch⟩
        exact ⟨List.mem_append_left _ hx,
          (hp1_mem x hx).1.trans (Nat.mod_eq_of_lt hrQ)⟩
      · obtain ⟨sub, hlen, hsub, hch_sub⟩ := hp2_sub z hz_tl
        exact ⟨sub, hlen, fun x hx ↦ ⟨List.mem_append_right _ (hsub x hx).1, (hsub x hx).2⟩,
          hch_sub⟩

/-- Congruence constraints `(e.R, tgtR idx)` for all entries `e ∈ es`. -/
def entryModPairs (es : List StageEntry) (tgtR : ℕ → ℕ) : List (ℕ × ℕ) :=
  (es.zipIdx).map fun ⟨e, idx⟩ ↦ (e.R, tgtR idx)

private lemma map_fst_zipIdx_map (es : List StageEntry) (tgtR : ℕ → ℕ) (k : ℕ) :
    ((es.zipIdx k).map fun ⟨e, idx⟩ ↦ (e.R, tgtR idx)).map Prod.fst = es.map StageEntry.R := by
  induction es generalizing k with
  | nil => simp
  | cons e es ih =>
    have hzip : (e :: es).zipIdx k = (e, k) :: es.zipIdx (k + 1) := rfl
    rw [hzip, List.map_cons, List.map_cons, List.map_cons, ih (k + 1)]

private lemma getElem_mem_zipIdx_aux (es : List StageEntry) (k j : ℕ) (hj : j < es.length) :
    (es[j], k + j) ∈ es.zipIdx k := by
  induction es generalizing k j with
  | nil => simp at hj
  | cons e es ih =>
    have hzip : (e :: es).zipIdx k = (e, k) :: es.zipIdx (k + 1) := rfl
    rw [hzip]
    cases j with
    | zero => simp
    | succ j =>
      refine List.mem_cons_of_mem _ ?_
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih (k + 1) j (Nat.succ_lt_succ_iff.mp hj)

/-- The modulus list of `entryModPairs es tgtR` equals `es.map StageEntry.R`. -/
theorem map_fst_entryModPairs (es : List StageEntry) (tgtR : ℕ → ℕ) :
    (entryModPairs es tgtR).map Prod.fst = es.map StageEntry.R :=
  map_fst_zipIdx_map es tgtR 0

/-- The product of moduli in `entryModPairs es tgtR` equals `(es.map StageEntry.R).prod`. -/
theorem prod_fst_entryModPairs (es : List StageEntry) (tgtR : ℕ → ℕ) :
    ((entryModPairs es tgtR).map Prod.fst).prod = (es.map StageEntry.R).prod := by
  rw [map_fst_entryModPairs]

/-- Appending a single `StageEntry` appends `(e.R, tgtR es.length)` to `entryModPairs`. -/
theorem entryModPairs_append_singleton (es : List StageEntry) (e : StageEntry) (tgtR : ℕ → ℕ) :
    entryModPairs (es ++ [e]) tgtR = entryModPairs es tgtR ++ [(e.R, tgtR es.length)] := by
  simp [entryModPairs, List.zipIdx_append]

/-- Solve Chinese Remainder equations over `(39, 48001)` and all `e.R` in `es`. -/
noncomputable def crtStageQ (es : List StageEntry) (tgt39 tgt48 : ℕ) (tgtR : ℕ → ℕ) : ℕ :=
  let acc0 := (Nat.chineseRemainder coprime_39_48001 (tgt39 % 39) (tgt48 % 48001)).1
  crtModList acc0 (39 * 48001) (entryModPairs es tgtR)

/-- Range and congruence specification of `crtStageQ`. -/
theorem crtStageQ_spec {es : List StageEntry} {Q : ℕ}
    (hQ : Q = 39 * 48001 * (es.map StageEntry.R).prod)
    (hco_es : CumulativeCoprime (39 * 48001) (entryModPairs es (fun _ ↦ 0)))
    (tgt39 tgt48 : ℕ) (tgtR : ℕ → ℕ) :
    let x := crtStageQ es tgt39 tgt48 tgtR
    x < Q ∧ x ≡ tgt39 [MOD 39] ∧ x ≡ tgt48 [MOD 48001] ∧
      ∀ (j : ℕ) (hj : j < es.length), x ≡ tgtR j [MOD es[j].R] := by
  let acc0 := (Nat.chineseRemainder coprime_39_48001 (tgt39 % 39) (tgt48 % 48001)).1
  have hacc0_spec := (Nat.chineseRemainder coprime_39_48001 (tgt39 % 39) (tgt48 % 48001)).2
  have hco_prefix : CumulativeCoprime (39 * 48001) (entryModPairs es tgtR) :=
    (cumulativeCoprime_congr_fst (by simp [map_fst_entryModPairs])).mpr hco_es
  have hlt := crtModList_lt (acc := acc0) (by omega : 0 < 39 * 48001) hco_prefix
  have hmod := crtModList_modEq (acc := acc0) (by omega : 0 < 39 * 48001) hco_prefix
  have hprod : 39 * 48001 * ((entryModPairs es tgtR).map Prod.fst).prod = Q := by
    rw [prod_fst_entryModPairs, hQ]
  rw [hprod] at hlt
  have hm39 : crtStageQ es tgt39 tgt48 tgtR ≡ tgt39 [MOD 39] :=
    (Nat.ModEq.of_mul_right 48001 hmod.1).trans (hacc0_spec.1.trans (Nat.mod_modEq tgt39 39))
  have hm48 : crtStageQ es tgt39 tgt48 tgtR ≡ tgt48 [MOD 48001] :=
    (Nat.ModEq.of_mul_left 39 hmod.1).trans (hacc0_spec.2.trans (Nat.mod_modEq tgt48 48001))
  refine ⟨hlt, hm39, hm48, fun j hj ↦ ?_⟩
  have hmem : (es[j].R, tgtR j) ∈ entryModPairs es tgtR := by
    rw [entryModPairs, List.mem_map]
    exact ⟨(es[j], j), by simpa using getElem_mem_zipIdx_aux es 0 j hj, rfl⟩
  exact hmod.2 _ hmem

/-- Solve stage Chinese Remainder equations over `39`, `48001`, previous `e.R`, and `rMod`. -/
noncomputable def stageCRT (es : List StageEntry) (rMod : ℕ)
    (tgt39 tgt48 : ℕ) (tgtR : ℕ → ℕ) : ℕ :=
  let n := es.length
  let acc0 := (Nat.chineseRemainder coprime_39_48001 (tgt39 % 39) (tgt48 % 48001)).1
  let pairs := entryModPairs es tgtR ++ [(rMod, tgtR n)]
  crtModList acc0 (39 * 48001) pairs

/-- Range and congruence specification of `stageCRT`. -/
theorem stageCRT_spec {es : List StageEntry} {rMod Qprev : ℕ}
    (hQprev : Qprev = 39 * 48001 * (es.map StageEntry.R).prod)
    (hco_es : CumulativeCoprime (39 * 48001) (entryModPairs es (fun _ ↦ 0)))
    (hr0 : 0 < rMod) (hQr : Qprev.Coprime rMod)
    (tgt39 tgt48 : ℕ) (tgtR : ℕ → ℕ) :
    let x := stageCRT es rMod tgt39 tgt48 tgtR
    x < Qprev * rMod ∧
    x ≡ tgt39 [MOD 39] ∧
    x ≡ tgt48 [MOD 48001] ∧
    (∀ (j : ℕ) (hj : j < es.length), x ≡ tgtR j [MOD es[j].R]) ∧
    x ≡ tgtR es.length [MOD rMod] := by
  let n := es.length
  let acc0 := (Nat.chineseRemainder coprime_39_48001 (tgt39 % 39) (tgt48 % 48001)).1
  have hacc0_spec := (Nat.chineseRemainder coprime_39_48001 (tgt39 % 39) (tgt48 % 48001)).2
  let pairs := entryModPairs es tgtR ++ [(rMod, tgtR n)]
  have hco_prefix : CumulativeCoprime (39 * 48001) (entryModPairs es tgtR) :=
    (cumulativeCoprime_congr_fst (by simp [map_fst_entryModPairs])).mpr hco_es
  have hprod_prefix : 39 * 48001 * ((entryModPairs es tgtR).map Prod.fst).prod = Qprev := by
    rw [prod_fst_entryModPairs, hQprev]
  have hco_tail : CumulativeCoprime Qprev [(rMod, tgtR n)] := ⟨hr0, hQr, trivial⟩
  have hco : CumulativeCoprime (39 * 48001) pairs :=
    cumulativeCoprime_append hco_prefix (hprod_prefix ▸ hco_tail)
  have hlt := crtModList_lt (acc := acc0) (by omega : 0 < 39 * 48001) hco
  have hmod := crtModList_modEq (acc := acc0) (by omega : 0 < 39 * 48001) hco
  have hprod : 39 * 48001 * (pairs.map Prod.fst).prod = Qprev * rMod := by
    simp only [pairs, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [prod_fst_entryModPairs, ← mul_assoc, ← hQprev]
  rw [hprod] at hlt
  have hm39 : stageCRT es rMod tgt39 tgt48 tgtR ≡ tgt39 [MOD 39] :=
    (Nat.ModEq.of_mul_right 48001 hmod.1).trans (hacc0_spec.1.trans (Nat.mod_modEq tgt39 39))
  have hm48 : stageCRT es rMod tgt39 tgt48 tgtR ≡ tgt48 [MOD 48001] :=
    (Nat.ModEq.of_mul_left 39 hmod.1).trans (hacc0_spec.2.trans (Nat.mod_modEq tgt48 48001))
  refine ⟨hlt, hm39, hm48, fun j hj ↦ ?_, ?_⟩
  · have hmem : (es[j].R, tgtR j) ∈ pairs := by
      refine List.mem_append_left _ ?_
      rw [entryModPairs, List.mem_map]
      exact ⟨(es[j], j), by simpa using getElem_mem_zipIdx_aux es 0 j hj, rfl⟩
    exact hmod.2 _ hmem
  · exact hmod.2 (rMod, tgtR n) (List.mem_append_right _ (by simp))

/-- Append pairs `(g₁, g₂)` for `(4)(b)` starting above `U`. -/
noncomputable def appendMidCond4List (Q : ℕ) (crtFn : ℕ → ℕ) :
    List (ℕ × ℕ) → ℕ → ℕ → List ℕ × ℕ
  | [], prev, _ => ([], prev)
  | (g1Res, g2Res) :: rest, prev, U =>
    let g1 := shiftAbove (max (5 * prev) U) Q (crtFn g1Res)
    let g2 := shiftAbove (4 * g1 + 1) Q (crtFn g2Res)
    let tl := appendMidCond4List Q crtFn rest g2 U
    (g1 :: g2 :: tl.1, tl.2)

/-- Specification of `appendMidCond4List`: lower bounds, `4`-lacunary chain, and pair witnesses. -/
theorem appendMidCond4List_spec (Q : ℕ) (crtFn : ℕ → ℕ) (ps : List (ℕ × ℕ))
    (prev U : ℕ) (hQ : 0 < Q) (hprev : 1 ≤ prev) :
    let out := appendMidCond4List Q crtFn ps prev U
    prev ≤ out.2 ∧
    (∀ x ∈ out.1, U ≤ x ∧ 4 * prev < x ∧ x ≤ out.2) ∧
    List.IsChain (fun a b ↦ 4 * a < b) out.1 ∧
    (∀ x ∈ out.1.head?, 4 * prev < x) ∧
    (ps ≠ [] → ∃ last ∈ out.1, out.1.getLast? = some last ∧ last = out.2) ∧
    (∀ p ∈ ps, ∃ g₁ ∈ out.1, ∃ g₂ ∈ out.1,
      4 * g₁ < g₂ ∧ g₁ < g₂ + 1 ∧ g₁ % Q = crtFn p.1 % Q ∧ g₂ % Q = crtFn p.2 % Q ∧
      g₂ ≤ 4 * g₁ + 1 + Q) := by
  induction ps generalizing prev with
  | nil => simp [appendMidCond4List]
  | cons p rest ih =>
    rcases p with ⟨r1, r2⟩
    let g1 := shiftAbove (max (5 * prev) U) Q (crtFn r1)
    let g2 := shiftAbove (4 * g1 + 1) Q (crtFn r2)
    have hg1_ge_max : max (5 * prev) U ≤ g1 := le_shiftAbove _ _ _
    have hg1_ge_U : U ≤ g1 := (le_max_right _ _).trans hg1_ge_max
    have hg1_gt : 4 * prev < g1 := by
      have := (le_max_left (5 * prev) U).trans hg1_ge_max
      omega
    have hg2_gt : 4 * g1 < g2 := by
      have := le_shiftAbove (4 * g1 + 1) Q (crtFn r2)
      omega
    have hg2_lt : g2 < 4 * g1 + 1 + Q := shiftAbove_lt hQ
    have hg2_pos : 1 ≤ g2 := by omega
    have hg1_mod : g1 % Q = crtFn r1 % Q := shiftAbove_mod hQ
    have hg2_mod : g2 % Q = crtFn r2 % Q := shiftAbove_mod hQ
    have hg1_le_g2 : g1 ≤ g2 := by omega
    have htl := ih g2 hg2_pos
    rcases htl with ⟨hle2, hmem2, hch2, hhd2, hlast2, hpair2⟩
    dsimp only [appendMidCond4List]
    refine ⟨le_trans (by omega : prev ≤ g2) hle2, fun x hx ↦ ?_, ?_, ?_, ?_, fun q hq ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hg1_ge_U, hg1_gt, le_trans hg1_le_g2 hle2⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨le_trans hg1_ge_U hg1_le_g2, lt_trans (by omega) hg2_gt, hle2⟩
        · obtain ⟨hxU, hxgt, hxle⟩ := hmem2 x hx
          exact ⟨hxU, lt_trans (by omega) hxgt, hxle⟩
    · refine List.isChain_cons_cons.mpr ⟨hg2_gt, ?_⟩
      cases hlist : (appendMidCond4List Q crtFn rest g2 U).1 with
      | nil => simp
      | cons a l =>
        rw [hlist] at hch2 hhd2
        exact List.isChain_cons_cons.mpr ⟨hhd2 a (by simp), hch2⟩
    · simp only [List.head?_cons, Option.mem_some_iff]
      rintro y rfl
      exact hg1_gt
    · intro _
      by_cases hr0 : rest = []
      · subst hr0
        exact ⟨g2, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨last, hlast_mem, hlast_eq, hlast_val⟩ := hlast2 hr0
        refine ⟨last, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hlast_mem), ?_, hlast_val⟩
        cases hlist : (appendMidCond4List Q crtFn rest g2 U).1 with
        | nil => simp [hlist] at hlast_mem
        | cons _ _ =>
          rw [hlist] at hlast_eq
          simpa [List.getLast?_cons_cons, hlist] using hlast_eq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨g1, List.mem_cons_self, g2, List.mem_cons_of_mem _ List.mem_cons_self,
          hg2_gt, by omega, hg1_mod, hg2_mod, le_of_lt hg2_lt⟩
      · obtain ⟨a, ha, b, hb, hab, hlt, hma, hmb, hbd⟩ := hpair2 q hq
        exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha),
          b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), hab, hlt, hma, hmb, hbd⟩

/-- Append single elements modulo `Q` with `5 * prev ≤ g` at each step. -/
noncomputable def appendMidSingleList (Q : ℕ) (crtFn : ℕ → ℕ) :
    List ℕ → ℕ → List ℕ × ℕ
  | [], prev => ([], prev)
  | a :: rest, prev =>
    let g := shiftAbove (5 * prev) Q (crtFn a)
    let tl := appendMidSingleList Q crtFn rest g
    (g :: tl.1, tl.2)

/-- Specification of `appendMidSingleList`: bounds, `4`-lacunary chain, and residue witnesses. -/
theorem appendMidSingleList_spec (Q : ℕ) (crtFn : ℕ → ℕ) (xs : List ℕ) (prev : ℕ)
    (hQ : 0 < Q) (hprev : 1 ≤ prev) :
    let out := appendMidSingleList Q crtFn xs prev
    prev ≤ out.2 ∧
    (∀ x ∈ out.1, 4 * prev < x ∧ x ≤ out.2) ∧
    List.IsChain (fun a b ↦ 4 * a < b) out.1 ∧
    (∀ x ∈ out.1.head?, 4 * prev < x) ∧
    (xs ≠ [] → ∃ last ∈ out.1, out.1.getLast? = some last ∧ last = out.2) ∧
    (∀ a ∈ xs, ∃ g ∈ out.1, g % Q = crtFn a % Q) := by
  induction xs generalizing prev with
  | nil => simp [appendMidSingleList]
  | cons a rest ih =>
    let g := shiftAbove (5 * prev) Q (crtFn a)
    have hg_ge : 5 * prev ≤ g := le_shiftAbove _ _ _
    have hg_gt : 4 * prev < g := by omega
    have hg_pos : 1 ≤ g := by omega
    have hg_mod : g % Q = crtFn a % Q := shiftAbove_mod hQ
    have htl := ih g hg_pos
    rcases htl with ⟨hle2, hmem2, hch2, hhd2, hlast2, hex2⟩
    dsimp only [appendMidSingleList]
    refine ⟨le_trans (by omega : prev ≤ g) hle2, fun x hx ↦ ?_, ?_, ?_, ?_, fun z hz ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hg_gt, hle2⟩
      · obtain ⟨hxgt, hxle⟩ := hmem2 x hx
        exact ⟨lt_trans (by omega) hxgt, hxle⟩
    · cases hlist : (appendMidSingleList Q crtFn rest g).1 with
      | nil => simp
      | cons _ _ =>
        rw [hlist] at hch2 hhd2
        exact List.isChain_cons_cons.mpr ⟨hhd2 _ (by simp), hch2⟩
    · simp only [List.head?_cons, Option.mem_some_iff]
      rintro y rfl
      exact hg_gt
    · intro _
      by_cases hr0 : rest = []
      · subst hr0
        exact ⟨g, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨last, hlast_mem, hlast_eq, hlast_val⟩ := hlast2 hr0
        refine ⟨last, List.mem_cons_of_mem _ hlast_mem, ?_, hlast_val⟩
        cases hlist : (appendMidSingleList Q crtFn rest g).1 with
        | nil => simp [hlist] at hlast_mem
        | cons _ _ =>
          rw [hlist] at hlast_eq
          simpa [List.getLast?_cons_cons, hlist] using hlast_eq
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨g, List.mem_cons_self, hg_mod⟩
      · obtain ⟨g', hg', hm'⟩ := hex2 z hz
        exact ⟨g', List.mem_cons_of_mem _ hg', hm'⟩

end StageBuilders

end Papers.arxiv_2609_08706

end
