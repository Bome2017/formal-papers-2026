module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11212.ExteriorOrderBound
public import PaperLib.Computability.Automata.DeterministicMortality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Letter Quadratic Definite Automaton and 17-State Pair DAG (`figureSharp2`)

This module defines the `n`-state two-letter deterministic definite automaton of Section 5
(`soficMeasures.tex:926-975`) of Marie-Pierre Béal, Vincent Jugé, Eugene Gilburg, Jean Mairesse,
and Dominique Perrin, *Sofic measures* (`arXiv:2604.11212` v2), proves its acyclicity/definiteness
and quadratic synchronization lower bound, and verifies the `36`-step synchronization bound and
`35`-step counterexample for `n = 17` (`Figure~\ref{figureSharp2}`, `soficMeasures.tex:986-1017`).
-/

public section

namespace Papers.arxiv_2604_11212

/-! ### 1. Two-Letter Definite Automaton (`soficMeasures.tex:937-946`) -/

section AutomatonDef

/-- The unique odd integer `m ∈ {⌊n/2⌋ - 1, ⌊n/2⌋}` (defaulting to `0` for `n ≤ 1`). -/
@[expose] def twoLetterMid (n : ℕ) : ℕ :=
  let k := n / 2
  if k % 2 = 1 then k else k - 1

theorem twoLetterMid_le (n : ℕ) : twoLetterMid n ≤ n / 2 := by
  dsimp [twoLetterMid]; split_ifs <;> omega

theorem twoLetterMid_odd {n : ℕ} (hn : 2 ≤ n) : twoLetterMid n % 2 = 1 := by
  dsimp [twoLetterMid]; split_ifs <;> omega

theorem le_twoLetterMid_add_one (n : ℕ) : n / 2 ≤ twoLetterMid n + 1 := by
  dsimp [twoLetterMid]; split_ifs <;> omega

/-- Partial transition function of the `n`-state two-letter automaton over `Bool`
(`false = a`, `true = b`), indexing `{1, ..., n}` as `x : Fin n` with `v = x.1 + 1`. -/
@[expose] def twoLetterStep (n : ℕ) : Bool → Fin n → Option (Fin n)
  | false, x =>
    if h : x.1 + 1 < n then some ⟨x.1 + 1, h⟩ else none
  | true, x =>
    let k := n / 2
    let m := twoLetterMid n
    let v := x.1 + 1
    if _h₁ : 3 ≤ v ∧ v ≤ m - 2 ∧ v % 2 = 1 then
      some ⟨x.1 + 3, by have := twoLetterMid_le n; omega⟩
    else if _h₂ : m + 2 ≤ v ∧ v ≤ 2 * k - 5 ∧ v % 2 = 1 then
      some ⟨x.1 + 1, by omega⟩
    else if _h₃ : 2 * k ≤ v then
      some ⟨0, by omega⟩
    else none

/-- The `n`-state two-letter automaton `A` as a partial deterministic `NFA Bool (Fin n)`. -/
@[expose] def twoLetterAut (n : ℕ) : NFA Bool (Fin n) :=
  NFA.ofPartialStep (fun x c ↦ twoLetterStep n c x)

/-- `twoLetterAut n` is deterministic. -/
theorem twoLetterAut_isDeterministic (n : ℕ) : (twoLetterAut n).IsDeterministic :=
  NFA.isDeterministic_ofPartialStep _

/-- Computable partial transition evaluation along a word `w : List Bool`. -/
@[expose] def twoLetterExec (n : ℕ) (q : Fin n) : List Bool → Option (Fin n)
  | [] => some q
  | c :: w => (twoLetterStep n c q).bind fun q' ↦ twoLetterExec n q' w

@[simp] theorem twoLetterExec_nil (n : ℕ) (q : Fin n) : twoLetterExec n q [] = some q := rfl

@[simp] theorem twoLetterExec_cons (n : ℕ) (q : Fin n) (c : Bool) (w : List Bool) :
    twoLetterExec n q (c :: w) = (twoLetterStep n c q).bind fun q' ↦ twoLetterExec n q' w := rfl

theorem twoLetterExec_append (n : ℕ) (q : Fin n) (u v : List Bool) :
    twoLetterExec n q (u ++ v) = (twoLetterExec n q u).bind fun q' ↦ twoLetterExec n q' v := by
  induction u generalizing q with
  | nil => simp
  | cons c u ih =>
    simp only [List.cons_append, twoLetterExec_cons]
    cases twoLetterStep n c q with | none => rfl | some q' => exact ih q'

theorem mem_evalFrom_twoLetterAut_iff {n : ℕ} {q r : Fin n} {w : List Bool} :
    r ∈ (twoLetterAut n).evalFrom {q} w ↔ twoLetterExec n q w = some r := by
  induction w generalizing q with
  | nil => simp [eq_comm]
  | cons c w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, twoLetterExec_cons]
    cases hstep : twoLetterStep n c q with
    | none =>
      have hemp : (twoLetterAut n).step q c = ∅ := by ext z; simp [twoLetterAut, hstep]
      simp [hemp]
    | some q' =>
      have hsing : (twoLetterAut n).step q c = {q'} := by ext z; simp [twoLetterAut, hstep, eq_comm]
      simpa [hsing] using ih (q := q')

theorem mem_evalFrom_univ_twoLetterAut_iff {n : ℕ} {r : Fin n} {w : List Bool} :
    r ∈ (twoLetterAut n).evalFrom Set.univ w ↔ ∃ q : Fin n, twoLetterExec n q w = some r := by
  rw [NFA.mem_evalFrom_iff_exists]; simp [mem_evalFrom_twoLetterAut_iff]

theorem twoLetterStep_true_last {n : ℕ} (hn : 2 ≤ n) :
    twoLetterStep n true ⟨n - 1, by omega⟩ = some ⟨0, by omega⟩ := by
  have hm := twoLetterMid_le n; simp only [twoLetterStep]; split_ifs <;> first | rfl | omega

theorem twoLetterStep_false_apply {n : ℕ} (x : Fin n) (hx : x.1 + 1 < n) :
    twoLetterStep n false x = some ⟨x.1 + 1, hx⟩ := by simp [twoLetterStep, hx]

theorem twoLetterStep_false_none {n : ℕ} (x : Fin n) (hx : ¬ x.1 + 1 < n) :
    twoLetterStep n false x = none := by simp [twoLetterStep, hx]

theorem twoLetterStep_false_eq_some_iff {n : ℕ} (x y : Fin n) :
    twoLetterStep n false x = some y ↔ x.1 + 1 = y.1 := by
  by_cases hx : x.1 + 1 < n
  · simp [twoLetterStep_false_apply x hx, Fin.ext_iff]
  · simp [twoLetterStep_false_none x hx]; have := y.isLt; omega

theorem twoLetterStep_false_isSome_of_lt {n : ℕ} (x : Fin n) (hx : x.1 + 1 < n) :
    (twoLetterStep n false x).isSome := by
  rw [twoLetterStep_false_apply x hx]; rfl

theorem twoLetterStep_exists_isSome {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (twoLetterStep n false i).isSome ∨ (twoLetterStep n true i).isSome := by
  by_cases hi : i.1 + 1 < n
  · left; simp [twoLetterStep, hi]
  · right; have := i.isLt
    rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), twoLetterStep_true_last hn]; rfl

theorem twoLetterStep_true_none_after {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (hij : twoLetterStep n true i = some j) : twoLetterStep n true j = none := by
  have hm_le := twoLetterMid_le n; have hle_m := le_twoLetterMid_add_one n
  simp only [twoLetterStep] at hij ⊢
  split_ifs at hij with h₁ h₂ h₃ <;> injection hij with hj <;> subst hj <;>
    dsimp <;> split_ifs <;> first | rfl | omega

end AutomatonDef

/-! ### 2. Acyclicity and Definiteness (`soficMeasures.tex:950-968`) -/

section AcyclicityDefiniteness

/-- Single `ℕ`-valued pair potential on `Fin n × Fin n` strictly decreasing along every
non-merging transition of `twoLetterAut n` on ordered pairs `p.1.1 < p.2.1`. -/
@[expose] def twoLetterPairPot (n : ℕ) (p : Fin n × Fin n) : ℕ :=
  let k := n / 2
  let c₁ := if (p.2.1 - p.1.1) % 2 = 0 then 2 else 0
  let c₂ := Int.natAbs (2 * ((p.2.1 : ℤ) - p.1.1) - (2 * (k : ℤ) + 1))
  c₁ * (4 * n * n) +
    (if (p.2.1 - p.1.1) % 2 = 0 then n - p.1.1 else c₂ * (2 * n) + (2 * k - p.2.1))

private lemma twoLetterPairPot_even {n : ℕ} {p : Fin n × Fin n} (h : (p.2.1 - p.1.1) % 2 = 0) :
    twoLetterPairPot n p = 8 * n * n + (n - p.1.1) := by
  simp only [twoLetterPairPot, h, ↓reduceIte]; ring

private lemma twoLetterPairPot_odd {n : ℕ} {p : Fin n × Fin n} (h : (p.2.1 - p.1.1) % 2 ≠ 0) :
    twoLetterPairPot n p =
      Int.natAbs (2 * ((p.2.1 : ℤ) - p.1.1) - (2 * ((n / 2 : ℕ) : ℤ) + 1)) * (2 * n) +
        (2 * (n / 2) - p.2.1) := by
  simp only [twoLetterPairPot, h, ↓reduceIte, zero_mul, zero_add]

private lemma twoLetterPairPot_odd_lt {n : ℕ} (hn : 2 ≤ n) {p : Fin n × Fin n}
    (hp : p.1.1 < p.2.1) (h : (p.2.1 - p.1.1) % 2 ≠ 0) :
    twoLetterPairPot n p < 8 * n * n := by
  rw [twoLetterPairPot_odd h]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hc : Int.natAbs (2 * ((p.2.1 : ℤ) - p.1.1) - (2 * (((2 + m) / 2 : ℕ) : ℤ) + 1)) ≤ m + 1 :=
    by have := p.2.isLt; omega
  have h1 := Nat.mul_le_mul_right (2 * (2 + m)) hc
  have hd : 2 * ((2 + m) / 2) - p.2.1 ≤ 2 + m := by omega
  nlinarith

theorem twoLetterPairPot_le {n : ℕ} (hn : 2 ≤ n) {p : Fin n × Fin n} (hp : p.1.1 < p.2.1) :
    twoLetterPairPot n p ≤ 8 * n * n + n := by
  by_cases hev : (p.2.1 - p.1.1) % 2 = 0
  · rw [twoLetterPairPot_even hev]; omega
  · exact le_trans (le_of_lt (twoLetterPairPot_odd_lt hn hp hev)) (Nat.le_add_right _ _)

private lemma odd_b_c2_drop {n a y : ℕ} (hm : twoLetterMid n ≤ n / 2)
    (hm1 : n / 2 ≤ twoLetterMid n + 1) (hy_lo : 2 * (n / 2) ≤ y + 1) (hy_hi : y < n)
    (hy_odd : (y - a) % 2 ≠ 0) :
    ((3 ≤ a + 1 ∧ a + 1 ≤ twoLetterMid n - 2 ∧ (a + 1) % 2 = 1) →
      Int.natAbs (2 * (((a + 3 : ℕ) : ℤ) - 0) - (2 * ((n / 2 : ℕ) : ℤ) + 1)) + 2 ≤
        Int.natAbs (2 * ((y : ℤ) - a) - (2 * ((n / 2 : ℕ) : ℤ) + 1))) ∧
    ((twoLetterMid n + 2 ≤ a + 1 ∧ a + 1 ≤ 2 * (n / 2) - 5 ∧ (a + 1) % 2 = 1) →
      Int.natAbs (2 * (((a + 1 : ℕ) : ℤ) - 0) - (2 * ((n / 2 : ℕ) : ℤ) + 1)) + 2 ≤
        Int.natAbs (2 * ((y : ℤ) - a) - (2 * ((n / 2 : ℕ) : ℤ) + 1))) := by
  constructor <;> intro ⟨_, _, _⟩ <;> omega

private lemma twoLetterPairPot_odd_b_drop {n : ℕ} (u₀ y x : Fin n) (h0 : 0 < n)
    (hc2 : Int.natAbs (2 * ((u₀.1 : ℤ) - 0) - (2 * ((n / 2 : ℕ) : ℤ) + 1)) + 2 ≤
      Int.natAbs (2 * ((y.1 : ℤ) - x.1) - (2 * ((n / 2 : ℕ) : ℤ) + 1)))
    (hpar : (u₀.1 - 0) % 2 ≠ 0) (hev : (y.1 - x.1) % 2 ≠ 0) :
    twoLetterPairPot n (⟨0, h0⟩, u₀) < twoLetterPairPot n (x, y) := by
  rw [twoLetterPairPot_odd (by dsimp; exact hpar), twoLetterPairPot_odd hev]
  dsimp only; rw [Nat.cast_zero]
  set a := Int.natAbs (2 * ((u₀.1 : ℤ) - 0) - (2 * ((n / 2 : ℕ) : ℤ) + 1))
  set b := Int.natAbs (2 * ((y.1 : ℤ) - x.1) - (2 * ((n / 2 : ℕ) : ℤ) + 1))
  have hmul : (a + 2) * (2 * n) ≤ b * (2 * n) := Nat.mul_le_mul_right _ hc2
  have hadd : a * (2 * n) + 4 * n = (a + 2) * (2 * n) := by ring
  have hu := u₀.isLt; omega

theorem twoLetterPairPot_step_lt {n : ℕ} (hn : 2 ≤ n) {x y u v : Fin n} (hxy : x.1 < y.1)
    (c : Bool) (hu : twoLetterStep n c x = some u) (hv : twoLetterStep n c y = some v)
    (huv : u ≠ v) :
    twoLetterPairPot n (if u.1 < v.1 then (u, v) else (v, u)) < twoLetterPairPot n (x, y) := by
  have hm_le := twoLetterMid_le n; have hle_m := le_twoLetterMid_add_one n
  cases c
  · simp only [twoLetterStep] at hu hv
    split_ifs at hu with hx; split_ifs at hv with hy
    injection hu with hu'; injection hv with hv'; subst hu' hv'
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h]
    by_cases hev : (y.1 - x.1) % 2 = 0
    · rw [twoLetterPairPot_even (by dsimp; omega), twoLetterPairPot_even hev]; dsimp; omega
    · rw [twoLetterPairPot_odd (by dsimp; omega), twoLetterPairPot_odd hev]
      have hc2 : Int.natAbs (2 * (((⟨y.1 + 1, hy⟩ : Fin n).1 : ℤ) -
          (⟨x.1 + 1, hx⟩ : Fin n).1) - (2 * ((n / 2 : ℕ) : ℤ) + 1)) =
          Int.natAbs (2 * ((y.1 : ℤ) - x.1) - (2 * ((n / 2 : ℕ) : ℤ) + 1)) := by
        congr 2; dsimp; omega
      dsimp at hc2 ⊢; rw [hc2]; omega
  · simp only [twoLetterStep] at hu hv
    split_ifs at hu with hx1 hx2 hx3 <;> split_ifs at hv with hy1 hy2 hy3
    all_goals try (exfalso; omega)
    all_goals injection hu with hu'; injection hv with hv'; subst hu' hv'
    all_goals try (exfalso; exact huv rfl)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h]
      by_cases hev : (y.1 - x.1) % 2 = 0
      · rw [twoLetterPairPot_even (by dsimp; omega), twoLetterPairPot_even hev]; dsimp; omega
      · exfalso; omega
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h]
      by_cases hev : (y.1 - x.1) % 2 = 0
      · rw [twoLetterPairPot_even (by dsimp; omega), twoLetterPairPot_even hev]; dsimp; omega
      · exfalso; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)]
      by_cases hev : (y.1 - x.1) % 2 = 0
      · exact lt_of_lt_of_le (twoLetterPairPot_odd_lt hn (by dsimp; omega) (by dsimp; omega))
          (by rw [twoLetterPairPot_even hev]; exact Nat.le_add_right _ _)
      · exact twoLetterPairPot_odd_b_drop ⟨x.1 + 3, by omega⟩ y x (by omega)
          ((odd_b_c2_drop hm_le hle_m hy3 y.isLt hev).1 hx1) (by dsimp; omega) hev
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h]
      by_cases hev : (y.1 - x.1) % 2 = 0
      · rw [twoLetterPairPot_even (by dsimp; omega), twoLetterPairPot_even hev]; dsimp; omega
      · exfalso; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)]
      by_cases hev : (y.1 - x.1) % 2 = 0
      · exact lt_of_lt_of_le (twoLetterPairPot_odd_lt hn (by dsimp; omega) (by dsimp; omega))
          (by rw [twoLetterPairPot_even hev]; exact Nat.le_add_right _ _)
      · exact twoLetterPairPot_odd_b_drop ⟨x.1 + 1, by omega⟩ y x (by omega)
          ((odd_b_c2_drop hm_le hle_m hy3 y.isLt hev).2 hx2) (by dsimp; omega) hev

private lemma twoLetterAut_pot_exec_bound {n : ℕ} (pot : Fin n × Fin n → ℕ)
    (hstep : ∀ {x y u v : Fin n} (c : Bool), x.1 < y.1 →
      twoLetterStep n c x = some u → twoLetterStep n c y = some v → u ≠ v →
      pot (if u.1 < v.1 then (u, v) else (v, u)) < pot (x, y))
    (w : List Bool) :
    ∀ (x₀ y₀ x₁ y₁ : Fin n), x₀ ≠ y₀ →
      twoLetterExec n x₀ w = some x₁ → twoLetterExec n y₀ w = some y₁ → x₁ ≠ y₁ →
      w.length ≤ pot (if x₀.1 < y₀.1 then (x₀, y₀) else (y₀, x₀)) := by
  induction w with
  | nil => intro _ _ _ _ _ _ _ _; simp
  | cons c w ih =>
    intro x₀ y₀ x₁ y₁ hxy hxw hyw h1
    simp only [twoLetterExec_cons] at hxw hyw
    cases hxc : twoLetterStep n c x₀ with
    | none => simp [hxc] at hxw
    | some u =>
      cases hyc : twoLetterStep n c y₀ with
      | none => simp [hyc] at hyw
      | some v =>
        rw [hxc] at hxw; rw [hyc] at hyw
        have huv : u ≠ v := fun heq ↦ by subst heq; rw [hxw] at hyw; exact h1 (Option.some.inj hyw)
        have hih := ih u v x₁ y₁ huv hxw hyw h1
        have hlt : pot (if u.1 < v.1 then (u, v) else (v, u)) <
            pot (if x₀.1 < y₀.1 then (x₀, y₀) else (y₀, x₀)) := by
          rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hxy) with hlt0 | hgt0
          · simpa [hlt0] using hstep c hlt0 hxc hyc huv
          · have hsw : (if v.1 < u.1 then (v, u) else (u, v)) =
                (if u.1 < v.1 then (u, v) else (v, u)) := by
              split_ifs <;> first | rfl | exact absurd (Fin.ext (by omega)) huv
            have hx_ite : (if x₀.1 < y₀.1 then (x₀, y₀) else (y₀, x₀)) = (y₀, x₀) :=
              ite_eq_right_iff.mpr (by omega)
            rw [hx_ite, ← hsw]; exact hstep c hgt0 hyc hxc huv.symm
        simp only [List.length_cons]; omega

theorem twoLetterAut_pot_no_long_path {n B : ℕ} (pot : Fin n × Fin n → ℕ)
    (hbd : ∀ {p : Fin n × Fin n}, p.1.1 < p.2.1 → pot p ≤ B)
    (hstep : ∀ {x y u v : Fin n} (c : Bool), x.1 < y.1 →
      twoLetterStep n c x = some u → twoLetterStep n c y = some v → u ≠ v →
      pot (if u.1 < v.1 then (u, v) else (v, u)) < pot (x, y))
    (w : List Bool) (hw : B + 1 ≤ w.length) :
    ((twoLetterAut n).evalFrom Set.univ w).Subsingleton := by
  intro x₁ hx₁ y₁ hy₁
  rw [mem_evalFrom_univ_twoLetterAut_iff] at hx₁ hy₁
  rcases hx₁ with ⟨x₀, hxw⟩; rcases hy₁ with ⟨y₀, hyw⟩
  by_contra h1
  have hxy : x₀ ≠ y₀ := fun heq ↦ by subst heq; rw [hxw] at hyw; exact h1 (Option.some.inj hyw)
  have hlen := twoLetterAut_pot_exec_bound pot hstep w x₀ y₀ x₁ y₁ hxy hxw hyw h1
  have hord : (if x₀.1 < y₀.1 then (x₀, y₀) else (y₀, x₀)).1.1 <
      (if x₀.1 < y₀.1 then (x₀, y₀) else (y₀, x₀)).2.1 := by
    have := Fin.val_ne_of_ne hxy; split_ifs <;> dsimp <;> omega
  have hp := hbd hord; omega

theorem twoLetterAut_pair_exec_bound {n : ℕ} (hn : 2 ≤ n) (w : List Bool) :
    ∀ (x₀ y₀ x₁ y₁ : Fin n), x₀ ≠ y₀ →
      twoLetterExec n x₀ w = some x₁ → twoLetterExec n y₀ w = some y₁ → x₁ ≠ y₁ →
      w.length ≤ twoLetterPairPot n (if x₀.1 < y₀.1 then (x₀, y₀) else (y₀, x₀)) :=
  twoLetterAut_pot_exec_bound (twoLetterPairPot n) (fun c hxy ↦ twoLetterPairPot_step_lt hn hxy c) w

/-- Any word of length at least `8 * n * n + n + 1` synchronizes `twoLetterAut n`. -/
theorem twoLetterAut_pair_no_long_path {n : ℕ} (hn : 2 ≤ n) (w : List Bool)
    (hw : 8 * n * n + n + 1 ≤ w.length) :
    ((twoLetterAut n).evalFrom Set.univ w).Subsingleton :=
  twoLetterAut_pot_no_long_path (twoLetterPairPot n) (twoLetterPairPot_le hn)
    (fun c hxy ↦ twoLetterPairPot_step_lt hn hxy c) w hw

/-- For every `n ≥ 2`, `twoLetterAut n` is definite. -/
theorem twoLetterAut_isDefinite {n : ℕ} (hn : 2 ≤ n) :
    ∃ ℓ : ℕ, ∀ w : List Bool, ℓ ≤ w.length →
      ((twoLetterAut n).evalFrom Set.univ w).Subsingleton :=
  ⟨8 * n * n + n + 1, twoLetterAut_pair_no_long_path hn⟩

end AcyclicityDefiniteness

/-! ### 3. Quadratic Lower Bound (`soficMeasures.tex:969-975`) -/

section QuadraticLowerBound

/-- Single `2k - 2` transition block joining `{1, 2k - ℓ}` to `{1, 2k - ℓ - 2}` in
`twoLetterAut n`. -/
@[expose] def twoLetterCycleBlock (n ℓ : ℕ) : List Bool :=
  List.replicate ℓ false ++ [true] ++ List.replicate (2 * (n / 2) - ℓ - 4) false ++ [true]

/-- Concatenation of `s` cycle blocks starting at `ℓ`. -/
@[expose] def twoLetterNonSyncChain (n : ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | ℓ, s + 1 => twoLetterCycleBlock n ℓ ++ twoLetterNonSyncChain n (ℓ + 2) s

/-- Explicit non-synchronizing word of length `(n / 2 - 1) * (twoLetterMid n - 5)` for
`twoLetterAut n`. -/
@[expose] def twoLetterNonSyncWord (n : ℕ) : List Bool :=
  let m := twoLetterMid n
  if 7 ≤ m then twoLetterNonSyncChain n 2 ((m - 5) / 2) else []

private lemma twoLetterExec_replicate_false {n : ℕ} (x : Fin n) (s : ℕ) (hs : x.1 + s < n) :
    twoLetterExec n x (List.replicate s false) = some ⟨x.1 + s, hs⟩ := by
  induction s generalizing x with
  | zero => simp [Fin.eta]
  | succ s ih =>
    simp only [List.replicate_succ, twoLetterExec_cons, twoLetterStep,
      show x.1 + 1 < n by omega, ↓reduceDIte, Option.bind_some]
    rw [ih ⟨x.1 + 1, by omega⟩ (by dsimp; omega)]
    exact congrArg some (Fin.ext (by dsimp; omega))

private lemma twoLetterCycleBlock_length {n ℓ : ℕ} (hℓ : ℓ + 4 ≤ 2 * (n / 2)) :
    (twoLetterCycleBlock n ℓ).length = 2 * (n / 2 - 1) := by
  simp only [twoLetterCycleBlock, List.length_append, List.length_replicate, List.length_singleton]
  omega

private lemma twoLetterCycleBlock_exec {n ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓ_even : ℓ % 2 = 0)
    (hℓ_hi : ℓ ≤ twoLetterMid n - 5) :
    let k := n / 2
    have h0 : 0 < n := by have := twoLetterMid_le n; omega
    have hy0 : 2 * k - ℓ - 1 < n := by have := twoLetterMid_le n; omega
    have hy1 : 2 * k - ℓ - 3 < n := by have := twoLetterMid_le n; omega
    twoLetterExec n ⟨0, h0⟩ (twoLetterCycleBlock n ℓ) = some ⟨0, h0⟩ ∧
      twoLetterExec n ⟨2 * k - ℓ - 1, hy0⟩ (twoLetterCycleBlock n ℓ) =
        some ⟨2 * k - ℓ - 3, hy1⟩ := by
  have hm_le := twoLetterMid_le n; have hle_m := le_twoLetterMid_add_one n
  dsimp only
  have h0 : 0 < n := by omega
  have hy0 : 2 * (n / 2) - ℓ - 1 < n := by omega
  have hy1 : 2 * (n / 2) - ℓ - 3 < n := by omega
  have h2k_lt : 2 * (n / 2) - 1 < n := by omega
  have hstep1 : twoLetterStep n true ⟨ℓ, by omega⟩ = some ⟨ℓ + 3, by omega⟩ := by
    simp only [twoLetterStep]; split_ifs <;> first | rfl | omega
  have hstep2 : twoLetterStep n true ⟨2 * (n / 2) - 1, h2k_lt⟩ = some ⟨0, h0⟩ := by
    simp only [twoLetterStep]; split_ifs <;> first | rfl | omega
  have hstep3 : twoLetterStep n true ⟨2 * (n / 2) - ℓ - 4, by omega⟩ =
      some ⟨2 * (n / 2) - ℓ - 3, hy1⟩ := by
    simp only [twoLetterStep]
    split_ifs <;> first | exact congrArg some (Fin.ext (by dsimp; omega)) | omega
  refine ⟨?_, ?_⟩
  · rw [twoLetterCycleBlock, twoLetterExec_append, twoLetterExec_append, twoLetterExec_append,
      twoLetterExec_replicate_false ⟨0, h0⟩ ℓ (by dsimp; omega), Option.bind_some]
    simp only [Nat.zero_add, twoLetterExec_cons, twoLetterExec_nil, hstep1, Option.bind_some]
    rw [twoLetterExec_replicate_false ⟨ℓ + 3, by omega⟩ (2 * (n / 2) - ℓ - 4) (by dsimp; omega),
      Option.bind_some, show (⟨ℓ + 3 + (2 * (n / 2) - ℓ - 4), by omega⟩ : Fin n) =
        ⟨2 * (n / 2) - 1, h2k_lt⟩ from Fin.ext (by dsimp; omega)]
    simp [hstep2]
  · rw [twoLetterCycleBlock, twoLetterExec_append, twoLetterExec_append, twoLetterExec_append,
      twoLetterExec_replicate_false ⟨2 * (n / 2) - ℓ - 1, hy0⟩ ℓ (by dsimp; omega),
      Option.bind_some, show (⟨2 * (n / 2) - ℓ - 1 + ℓ, by omega⟩ : Fin n) =
        ⟨2 * (n / 2) - 1, h2k_lt⟩ from Fin.ext (by dsimp; omega)]
    simp only [twoLetterExec_cons, twoLetterExec_nil, hstep2, Option.bind_some]
    rw [twoLetterExec_replicate_false ⟨0, h0⟩ (2 * (n / 2) - ℓ - 4) (by dsimp; omega),
      Option.bind_some, show (⟨0 + (2 * (n / 2) - ℓ - 4), by omega⟩ : Fin n) =
        ⟨2 * (n / 2) - ℓ - 4, by omega⟩ from Fin.ext (by dsimp; omega)]
    simp [hstep3]

private lemma twoLetterNonSyncChain_props (n s : ℕ) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ % 2 = 0 → ℓ + 2 * s ≤ twoLetterMid n - 3 →
      (twoLetterNonSyncChain n ℓ s).length = s * (2 * (n / 2 - 1)) ∧
      ∃ (h0 : 0 < n) (hy0 : 2 * (n / 2) - ℓ - 1 < n)
        (hy1 : 2 * (n / 2) - (ℓ + 2 * s) - 1 < n),
        twoLetterExec n ⟨0, h0⟩ (twoLetterNonSyncChain n ℓ s) = some ⟨0, h0⟩ ∧
        twoLetterExec n ⟨2 * (n / 2) - ℓ - 1, hy0⟩ (twoLetterNonSyncChain n ℓ s) =
          some ⟨2 * (n / 2) - (ℓ + 2 * s) - 1, hy1⟩ := by
  have hm_le := twoLetterMid_le n
  induction s with
  | zero =>
    intro ℓ _ _ _; exact ⟨by simp [twoLetterNonSyncChain], by omega, by omega, by omega, rfl, rfl⟩
  | succ s ih =>
    intro ℓ hℓ2 hℓ_even hbound
    have hlen_blk := twoLetterCycleBlock_length (n := n) (ℓ := ℓ) (by omega)
    have hblk := twoLetterCycleBlock_exec (n := n) (ℓ := ℓ) hℓ2 hℓ_even (by omega)
    obtain ⟨hlen_tail, h0, hy1_tail, hy2_tail, hex0_tail, hexy_tail⟩ :=
      ih (ℓ + 2) (by omega) (by omega) (by omega)
    refine ⟨?_, h0, by omega, by omega, ?_, ?_⟩
    · simp only [twoLetterNonSyncChain, List.length_append, hlen_blk, hlen_tail]; ring
    · simp only [twoLetterNonSyncChain, twoLetterExec_append, hblk.1, Option.bind_some, hex0_tail]
    · simp only [twoLetterNonSyncChain, twoLetterExec_append, hblk.2, Option.bind_some]
      rw [show (⟨2 * (n / 2) - ℓ - 3, by omega⟩ : Fin n) =
        ⟨2 * (n / 2) - (ℓ + 2) - 1, hy1_tail⟩ from Fin.ext (by dsimp; omega), hexy_tail]
      exact congrArg some (Fin.ext (by dsimp; omega))

theorem twoLetterNonSyncWord_length (n : ℕ) :
    (twoLetterNonSyncWord n).length = (n / 2 - 1) * (twoLetterMid n - 5) := by
  dsimp only [twoLetterNonSyncWord]
  split_ifs with hm
  · have hm_odd : twoLetterMid n % 2 = 1 := by
      apply twoLetterMid_odd; have := twoLetterMid_le n; omega
    have hprops := twoLetterNonSyncChain_props n ((twoLetterMid n - 5) / 2) 2 le_rfl rfl (by omega)
    rw [hprops.1]
    have hmul : (twoLetterMid n - 5) / 2 * 2 = twoLetterMid n - 5 := by omega
    calc ((twoLetterMid n - 5) / 2) * (2 * (n / 2 - 1))
      _ = ((twoLetterMid n - 5) / 2 * 2) * (n / 2 - 1) := by ring
      _ = (n / 2 - 1) * (twoLetterMid n - 5) := by rw [hmul, mul_comm]
  · simp only [List.length_nil]
    have h0 : twoLetterMid n - 5 = 0 := by
      by_cases hn2 : 2 ≤ n
      · have := twoLetterMid_odd hn2; omega
      · dsimp [twoLetterMid]; split_ifs <;> omega
    rw [h0, mul_zero]

/-- Explicit length-`(n/2 - 1) * (twoLetterMid n - 5)` non-synchronizing word witness. -/
theorem twoLetterAut_exists_nonSync_word {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : List Bool, w.length = (n / 2 - 1) * (twoLetterMid n - 5) ∧
      ¬ ((twoLetterAut n).evalFrom Set.univ w).Subsingleton := by
  refine ⟨twoLetterNonSyncWord n, twoLetterNonSyncWord_length n, ?_⟩
  by_cases hm : 7 ≤ twoLetterMid n
  · obtain ⟨_, h0, _, hy1, hex0, hexy⟩ :=
      twoLetterNonSyncChain_props n ((twoLetterMid n - 5) / 2) 2 le_rfl rfl (by omega)
    have hm_le := twoLetterMid_le n; have hm_odd := twoLetterMid_odd hn
    rw [show twoLetterNonSyncWord n = twoLetterNonSyncChain n 2 ((twoLetterMid n - 5) / 2) by
      simp [twoLetterNonSyncWord, hm]]
    intro hsub
    have heq := congrArg Fin.val (hsub
      (mem_evalFrom_univ_twoLetterAut_iff.mpr ⟨⟨0, h0⟩, hex0⟩)
      (mem_evalFrom_univ_twoLetterAut_iff.mpr ⟨⟨2 * (n / 2) - 2 - 1, by omega⟩, hexy⟩))
    dsimp at heq; omega
  · rw [show twoLetterNonSyncWord n = [] by simp [twoLetterNonSyncWord, hm]]
    intro hsub
    have heq := congrArg Fin.val (hsub
      (show (⟨0, by omega⟩ : Fin n) ∈ (twoLetterAut n).evalFrom Set.univ [] by simp)
      (show (⟨1, by omega⟩ : Fin n) ∈ (twoLetterAut n).evalFrom Set.univ [] by simp))
    dsimp at heq; omega

private lemma twoLetterAut_evalFrom_append_subsingleton {n : ℕ} {S : Set (Fin n)}
    (hS : S.Subsingleton) (v : List Bool) :
    ((twoLetterAut n).evalFrom S v).Subsingleton := by
  intro x hx y hy; rw [NFA.mem_evalFrom_iff_exists] at hx hy
  rcases hx with ⟨p, hp, hpx⟩; rcases hy with ⟨q, hq, hqy⟩
  obtain rfl := hS hp hq
  exact (twoLetterAut_isDeterministic n).evalFrom_singleton_subsingleton p v hpx hqy

/-- Synchronization lower bound: any synchronization length `ℓ` for `twoLetterAut n` (`n ≥ 3`)
satisfies `(n / 2 - 1) * (twoLetterMid n - 5) ≤ ℓ` and `((n : ℝ) - 3) * ((n : ℝ) - 13) / 4 ≤ ℓ`. -/
theorem twoLetterAut_nonSync_bound {n : ℕ} (hn : 3 ≤ n) (ℓ : ℕ)
    (hsync : ∀ w : List Bool, w.length = ℓ →
      ((twoLetterAut n).evalFrom Set.univ w).Subsingleton) :
    (n / 2 - 1) * (twoLetterMid n - 5) ≤ ℓ ∧
      ((n : ℝ) - 3) * ((n : ℝ) - 13) / 4 ≤ (ℓ : ℝ) := by
  obtain ⟨w, hw_len, hw_nonsync⟩ := twoLetterAut_exists_nonSync_word (by omega : 2 ≤ n)
  have hle : (n / 2 - 1) * (twoLetterMid n - 5) ≤ ℓ := by
    by_contra hlt; push Not at hlt
    have hsub := hsync (w.take ℓ) (by simp [hw_len]; omega)
    have hfull : ((twoLetterAut n).evalFrom Set.univ w).Subsingleton := by
      rw [← List.take_append_drop ℓ w, NFA.evalFrom_append]
      exact twoLetterAut_evalFrom_append_subsingleton hsub (w.drop ℓ)
    exact hw_nonsync hfull
  refine ⟨hle, ?_⟩
  by_cases hn14 : 14 ≤ n
  · have hm_le := twoLetterMid_le n; have hle_m := le_twoLetterMid_add_one n
    have h1n : ((n - 3 : ℕ) : ℝ) ≤ 2 * (((n / 2 - 1 : ℕ) : ℝ)) := by
      exact_mod_cast (show n - 3 ≤ 2 * (n / 2 - 1) by omega)
    have h2n : ((n - 13 : ℕ) : ℝ) ≤ 2 * (((twoLetterMid n - 5 : ℕ) : ℝ)) := by
      exact_mod_cast (show n - 13 ≤ 2 * (twoLetterMid n - 5) by omega)
    rw [Nat.cast_sub (by omega : 3 ≤ n)] at h1n
    rw [Nat.cast_sub (by omega : 13 ≤ n)] at h2n
    have h1' : (n : ℝ) - 3 ≤ 2 * (((n / 2 - 1 : ℕ) : ℝ)) := by norm_num at h1n ⊢; linarith
    have h2' : (n : ℝ) - 13 ≤ 2 * (((twoLetterMid n - 5 : ℕ) : ℝ)) := by
      norm_num at h2n ⊢; linarith
    have h3 : (((n / 2 - 1 : ℕ) : ℝ)) * (((twoLetterMid n - 5 : ℕ) : ℝ)) ≤ (ℓ : ℝ) := by
      exact_mod_cast hle
    have hnn : (0 : ℝ) ≤ (n : ℝ) - 13 := by
      have : (14 : ℝ) ≤ n := by exact_mod_cast hn14
      linarith
    have hmul := mul_le_mul h1' h2' hnn (by positivity); linarith
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h13 : (n : ℝ) ≤ 13 := by exact_mod_cast (by omega : n ≤ 13)
    have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ; nlinarith

end QuadraticLowerBound

/-! ### 4. Worked 17-State Pair DAG (`Figure~\ref{figureSharp2}`, `soficMeasures.tex:986-1017`) -/

section FigureSharp2Automaton

/-- Explicit `17 × 17` table of longest-path pair heights for `twoLetterAut 17`. -/
@[expose] def pairHeight17Rows : List (List ℕ) :=
  [ [0, 15, 14, 13, 12, 32, 32, 16, 30, 7, 6, 21, 21, 35, 35, 1, 0],
    [0, 0, 14, 13, 12, 11, 31, 31, 15, 29, 6, 5, 20, 20, 34, 34, 0],
    [0, 0, 0, 13, 12, 11, 10, 30, 30, 14, 28, 5, 4, 19, 19, 33, 33],
    [0, 0, 0, 0, 12, 11, 10, 9, 29, 29, 13, 13, 4, 3, 18, 18, 0],
    [0, 0, 0, 0, 0, 11, 10, 9, 8, 28, 28, 12, 12, 3, 2, 17, 17],
    [0, 0, 0, 0, 0, 0, 10, 9, 8, 7, 27, 27, 11, 11, 2, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 9, 8, 7, 6, 26, 26, 10, 10, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 8, 7, 6, 5, 25, 25, 9, 9, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 5, 4, 24, 24, 8, 8],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 4, 3, 23, 23, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 3, 2, 22, 22],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 2, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ]

/-- Exact pair-DAG longest-path height table for `twoLetterAut 17` (`0 ≤ height ≤ 35`). -/
@[expose] def pairHeight17 (i j : Fin 17) : ℕ :=
  (pairHeight17Rows.getD i.1 []).getD j.1 0

private def step17 : Bool → ℕ → Option ℕ
  | false, x => if x + 1 < 17 then some (x + 1) else none
  | true, 2 => some 5
  | true, 4 => some 7
  | true, 8 => some 9
  | true, 10 => some 11
  | true, 15 => some 0
  | true, 16 => some 0
  | true, _ => none

private def exec17 (q : ℕ) : List Bool → Option ℕ
  | [] => some q
  | c :: w => (step17 c q).bind fun q' ↦ exec17 q' w

private lemma twoLetterStep_17_eq (c : Bool) (i : Fin 17) :
    Option.map Fin.val (twoLetterStep 17 c i) = step17 c i.1 := by
  cases c <;> fin_cases i <;> rfl

private lemma twoLetterExec_17_eq (w : List Bool) (q : Fin 17) :
    Option.map Fin.val (twoLetterExec 17 q w) = exec17 q.1 w := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    simp only [twoLetterExec_cons, exec17]
    have hs : step17 c q.1 = Option.map Fin.val (twoLetterStep 17 c q) :=
      (twoLetterStep_17_eq c q).symm
    cases hc : twoLetterStep 17 c q with
    | none => rw [hc] at hs; rw [hs]; rfl
    | some q' => rw [hc] at hs; rw [hs]; simp [ih q']

private def pairHeight17At (i j : ℕ) : ℕ :=
  (pairHeight17Rows.getD i []).getD j 0

private def pairHeight17StepOkNat (i j : ℕ) (c : Bool) : Bool :=
  match step17 c i, step17 c j with
  | some u, some v =>
    (u == v) || decide (pairHeight17At (min u v) (max u v) < pairHeight17At i j)
  | _, _ => true

private def pairHeight17Ok : Bool :=
  (List.range 17).all fun i ↦ (List.range 17).all fun j ↦
    !decide (i < j) ||
      (decide (pairHeight17At i j ≤ 35) &&
        pairHeight17StepOkNat i j false && pairHeight17StepOkNat i j true)

private lemma pairHeight17Ok_eq_true : pairHeight17Ok = true := by decide

private lemma pairHeight17_spec :
    ∀ i j : Fin 17, i.1 < j.1 → pairHeight17 i j ≤ 35 ∧
      ∀ c : Bool, match twoLetterStep 17 c i, twoLetterStep 17 c j with
      | some u, some v =>
        u = v ∨ pairHeight17 (if u.1 < v.1 then u else v) (if u.1 < v.1 then v else u) <
          pairHeight17 i j
      | _, _ => True := by
  intro i j hij
  have h1 := List.all_eq_true.mp pairHeight17Ok_eq_true i.1 (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.1 (List.mem_range.mpr j.isLt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
    decide_eq_true_eq] at h2
  rcases h2 with hnot | ⟨⟨hbd, h0⟩, h1⟩
  · exact absurd hij hnot
  refine ⟨hbd, fun c ↦ ?_⟩
  have hc : pairHeight17StepOkNat i.1 j.1 c = true := by cases c <;> [exact h0; exact h1]
  dsimp only [pairHeight17StepOkNat] at hc
  cases hci : twoLetterStep 17 c i with
  | none => simp
  | some u =>
    cases hcj : twoLetterStep 17 c j with
    | none => simp
    | some v =>
      have hu : step17 c i.1 = some u.1 := by rw [← twoLetterStep_17_eq, hci]; rfl
      have hv : step17 c j.1 = some v.1 := by rw [← twoLetterStep_17_eq, hcj]; rfl
      rw [hu, hv] at hc
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with huv | hlt
      · left; exact Fin.ext huv
      · right; change pairHeight17At (if u.1 < v.1 then u else v).1
          (if u.1 < v.1 then v else u).1 < pairHeight17At i.1 j.1
        split_ifs with huv'
        · rwa [min_eq_left (Nat.le_of_lt huv'), max_eq_right (Nat.le_of_lt huv')] at hlt
        · rwa [min_eq_right (Nat.not_lt.mp huv'), max_eq_left (Nat.not_lt.mp huv')] at hlt

/-- Every word of length at least `36` synchronizes `twoLetterAut 17`. -/
theorem twoLetterAut_17_sync_36 (w : List Bool) (hw : 36 ≤ w.length) :
    ((twoLetterAut 17).evalFrom Set.univ w).Subsingleton := by
  refine twoLetterAut_pot_no_long_path (fun p ↦ pairHeight17 p.1 p.2)
    (fun hlt ↦ (pairHeight17_spec _ _ hlt).1) (fun c hxy hu hv huv ↦ ?_) w hw
  have hsp := (pairHeight17_spec _ _ hxy).2 c
  rw [hu, hv] at hsp
  rcases hsp with rfl | hlt
  · exact absurd rfl huv
  · split_ifs at hlt ⊢ <;> exact hlt

/-- Explicit length-`35` non-synchronizing word `a² b a¹⁰ b a⁴ b a⁸ b a⁷` starting from states
`0` and `14` (1-based `{1, 15}`) in `twoLetterAut 17` (`Figure~\ref{figureSharp2}`). -/
@[expose] def twoLetter17NonSyncWord : List Bool :=
  [false, false, true] ++ List.replicate 10 false ++ [true] ++
    List.replicate 4 false ++ [true] ++ List.replicate 8 false ++ [true] ++ List.replicate 7 false

theorem twoLetter17NonSyncWord_witness :
    twoLetter17NonSyncWord.length = 35 ∧
      twoLetterExec 17 ⟨0, by omega⟩ twoLetter17NonSyncWord = some ⟨7, by omega⟩ ∧
      twoLetterExec 17 ⟨14, by omega⟩ twoLetter17NonSyncWord = some ⟨16, by omega⟩ := by
  have hlen : twoLetter17NonSyncWord.length = 35 := by decide
  have hex0 : exec17 0 twoLetter17NonSyncWord = some 7 := by decide
  have hex14 : exec17 14 twoLetter17NonSyncWord = some 16 := by decide
  refine ⟨hlen, ?_, ?_⟩
  · have h := twoLetterExec_17_eq twoLetter17NonSyncWord ⟨0, by omega⟩
    rw [hex0, Option.map_eq_some_iff] at h
    rcases h with ⟨z, hz, hz7⟩; exact hz.trans (congrArg some (Fin.ext hz7))
  · have h := twoLetterExec_17_eq twoLetter17NonSyncWord ⟨14, by omega⟩
    rw [hex14, Option.map_eq_some_iff] at h
    rcases h with ⟨z, hz, hz16⟩; exact hz.trans (congrArg some (Fin.ext hz16))

end FigureSharp2Automaton

end Papers.arxiv_2604_11212
