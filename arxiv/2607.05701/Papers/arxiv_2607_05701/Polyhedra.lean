module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Finkel, Jérôme Leroux, "Extending the
   Ginsburg-Spanier Theorem to Functions and Mixed Arithmetic", arXiv:2607.05701,
   https://arxiv.org/abs/2607.05701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2607_05701.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyhedral Convex Sets, Fourier–Motzkin Elimination, and `FO(ℝ, +, ≤)` (Section 3.1)

This module develops `ℚ`-polyhedral convex sets, Fourier–Motzkin elimination for mixed
strict/non-strict rational linear constraints, density of rational points, and the
characterization of `FO(ℝ, +, ≤)`-definable sets from Section 3.1 of Finkel and Leroux,
*Extending the Ginsburg--Spanier Theorem to Functions and Mixed Arithmetic* (`arXiv:2607.05701`).

## Main results

- `IsPolyhedralConvex.removeCoord`: Fourier–Motzkin elimination (`∃_i C` is polyhedral convex).
- `IsPolyhedralConvex.projLeft`: projecting out the last `q` coordinates preserves polyhedral
  convexity.
- `lem_nonempty_rational` (Lemma `lem:nonempty-rational`, `main.tex:328-348`): every nonempty
  `ℚ`-polyhedral convex set in `ℝ^n` contains a rational vector.
- `prop_dense` (Proposition `prop:dense`, `main.tex:350-364`): `C ∩ ℚ^n` is dense in `C` for
  every `ℚ`-polyhedral convex set `C ⊆ ℝ^n`.
- `realAddDefinable_iff_finite_union_polyhedral`: a subset of `ℝ^n` is definable in
  `FO(ℝ, +, ≤)` if and only if it is a finite union of `ℚ`-polyhedral convex sets.
-/

public section

namespace Papers.arxiv_2607_05701

open FirstOrder FirstOrder.Language Matrix Set

/-! ### Canonical Linear Inequalities and Fourier–Motzkin Elimination -/

/-- A normalized upper-bound rational linear inequality `∑ i, α i * x i < β` (`strict = true`)
or `≤ β` (`strict = false`). -/
private structure LinIneq (n : ℕ) where
  coeffs : Fin n → ℚ
  strict : Bool
  rhs : ℚ

private def LinIneq.holdsOn {K : Type*} [Field K] [LinearOrder K]
    {n : ℕ} (li : LinIneq n) (x : Fin n → K) : Prop :=
  if li.strict then
    (∑ i : Fin n, (li.coeffs i : K) * x i) < (li.rhs : K)
  else
    (∑ i : Fin n, (li.coeffs i : K) * x i) ≤ (li.rhs : K)

private def LinIneq.toConstraint {n : ℕ} (li : LinIneq n) : LinConstraint n :=
  ⟨li.coeffs, if li.strict then .lt else .le, li.rhs⟩

private theorem LinIneq.toConstraint_holds_iff {n : ℕ} (li : LinIneq n) (x : Fin n → ℝ) :
    li.toConstraint.holds x ↔ li.holdsOn x := by
  cases h : li.strict <;> simp [LinIneq.toConstraint, LinConstraint.holds_iff, LinIneq.holdsOn, h]

private def LinConstraint.toIneqs {n : ℕ} (lc : LinConstraint n) : List (LinIneq n) :=
  match lc.op with
  | .lt => [⟨lc.coeffs, true, lc.rhs⟩]
  | .le => [⟨lc.coeffs, false, lc.rhs⟩]
  | .eq => [⟨lc.coeffs, false, lc.rhs⟩, ⟨-lc.coeffs, false, -lc.rhs⟩]
  | .ge => [⟨-lc.coeffs, false, -lc.rhs⟩]
  | .gt => [⟨-lc.coeffs, true, -lc.rhs⟩]

private theorem LinConstraint.toIneqs_holds_iff {n : ℕ} (lc : LinConstraint n) (x : Fin n → ℝ) :
    (∀ li ∈ lc.toIneqs, li.holdsOn x) ↔ lc.holds x := by
  cases h : lc.op with
  | lt => simp [LinConstraint.toIneqs, LinIneq.holdsOn, LinConstraint.holds_iff, h]
  | le => simp [LinConstraint.toIneqs, LinIneq.holdsOn, LinConstraint.holds_iff, h]
  | eq =>
    simp only [LinConstraint.toIneqs, h, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, LinIneq.holdsOn, Bool.false_eq_true, ↓reduceIte,
      Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff,
      LinConstraint.holds_iff, CmpOp.eval_eq]
    exact le_antisymm_iff.symm
  | ge =>
    simp [LinConstraint.toIneqs, LinIneq.holdsOn, LinConstraint.holds_iff, h,
      Finset.sum_neg_distrib]
  | gt =>
    simp [LinConstraint.toIneqs, LinIneq.holdsOn, LinConstraint.holds_iff, h,
      Finset.sum_neg_distrib]

private theorem isPolyhedralConvex_iff_linIneqs {n : ℕ} {C : Set (Fin n → ℝ)} :
    IsPolyhedralConvex C ↔
      ∃ cs : List (LinIneq n), C = { x | ∀ li ∈ cs, li.holdsOn x } := by
  rw [isPolyhedralConvex_iff]
  constructor
  · rintro ⟨cs, rfl⟩
    refine ⟨cs.flatMap LinConstraint.toIneqs, ?_⟩
    ext x
    simp only [mem_polyhedralSolutionSet_iff, Set.mem_ofPred_eq, List.mem_flatMap,
      forall_exists_index, and_imp]
    constructor
    · intro h li lc hlc hli
      exact (lc.toIneqs_holds_iff x).mpr (h lc hlc) li hli
    · intro h lc hlc
      exact (lc.toIneqs_holds_iff x).mp (fun li hli ↦ h li lc hlc hli)
  · rintro ⟨cs, rfl⟩
    refine ⟨cs.map LinIneq.toConstraint, ?_⟩
    ext x
    simp only [mem_polyhedralSolutionSet_iff, Set.mem_ofPred_eq, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, LinIneq.toConstraint_holds_iff]

/-- One step of Fourier–Motzkin elimination eliminating coordinate `i` from a list of mixed
strict/non-strict rational linear inequalities. -/
private def fmElim {n : ℕ} (i : Fin (n + 1)) (cs : List (LinIneq (n + 1))) : List (LinIneq n) :=
  let zeroCs := (cs.filter (fun c ↦ c.coeffs i == 0)).map fun c ↦
    ⟨Fin.removeNth i c.coeffs, c.strict, c.rhs⟩
  let posCs := cs.filter (fun c ↦ decide (0 < c.coeffs i))
  let negCs := cs.filter (fun c ↦ decide (c.coeffs i < 0))
  let pairCs := posCs.flatMap fun p ↦ negCs.map fun q ↦
    ⟨fun j ↦ (-q.coeffs i) * p.coeffs (i.succAbove j) + (p.coeffs i) * q.coeffs (i.succAbove j),
      p.strict || q.strict,
      (-q.coeffs i) * p.rhs + (p.coeffs i) * q.rhs⟩
  zeroCs ++ pairCs

private theorem sum_insertNth_split {K : Type*} [CommRing K] {n : ℕ} (i : Fin (n + 1))
    (a : Fin (n + 1) → K) (r : K) (x : Fin n → K) :
    ∑ k : Fin (n + 1), a k * (Fin.insertNth (α := fun _ ↦ K) i r x) k =
      a i * r + ∑ j : Fin n, a (i.succAbove j) * x j := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private theorem exists_between_strict_nonstrict {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]
    (L U : List (K × Bool))
    (hcompat : ∀ p ∈ L, ∀ q ∈ U, if p.2 || q.2 then p.1 < q.1 else p.1 ≤ q.1) :
    ∃ r : K, (∀ p ∈ L, if p.2 then p.1 < r else p.1 ≤ r) ∧
      (∀ q ∈ U, if q.2 then r < q.1 else r ≤ q.1) := by
  have hmax : ∀ (l : List (K × Bool)), l ≠ [] →
      ∃ p ∈ l, ∀ p' ∈ l, p'.1 < p.1 ∨ (p'.1 = p.1 ∧ (p'.2 = true → p.2 = true)) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil => exact ⟨a, List.mem_cons_self .., fun p' hp' ↦ by
          rw [List.mem_singleton.mp hp']; exact Or.inr ⟨rfl, id⟩⟩
      | cons b rest =>
        rcases ih (List.cons_ne_nil b rest) with ⟨m, hm, hmax_m⟩
        rcases lt_trichotomy a.1 m.1 with hlt | heq | hgt
        · refine ⟨m, List.mem_cons_of_mem a hm, fun p' hp' ↦ ?_⟩
          rcases List.mem_cons.mp hp' with rfl | hp'
          · exact Or.inl hlt
          · exact hmax_m p' hp'
        · by_cases ha : a.2 = true
          · refine ⟨a, List.mem_cons_self .., fun p' hp' ↦ ?_⟩
            rcases List.mem_cons.mp hp' with rfl | hp'
            · exact Or.inr ⟨rfl, id⟩
            · rcases hmax_m p' hp' with h1 | ⟨h1, _⟩
              · exact Or.inl (heq.symm ▸ h1)
              · exact Or.inr ⟨h1.trans heq.symm, fun _ ↦ ha⟩
          · refine ⟨m, List.mem_cons_of_mem a hm, fun p' hp' ↦ ?_⟩
            rcases List.mem_cons.mp hp' with rfl | hp'
            · exact Or.inr ⟨heq, fun h ↦ absurd h ha⟩
            · exact hmax_m p' hp'
        · refine ⟨a, List.mem_cons_self .., fun p' hp' ↦ ?_⟩
          rcases List.mem_cons.mp hp' with rfl | hp'
          · exact Or.inr ⟨rfl, id⟩
          · rcases hmax_m p' hp' with h1 | ⟨h1, _⟩
            · exact Or.inl (h1.trans hgt)
            · exact Or.inl (h1.symm ▸ hgt)
  have hmin : ∀ (u : List (K × Bool)), u ≠ [] →
      ∃ q ∈ u, ∀ q' ∈ u, q.1 < q'.1 ∨ (q.1 = q'.1 ∧ (q'.2 = true → q.2 = true)) := by
    intro u
    induction u with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil => exact ⟨a, List.mem_cons_self .., fun q' hq' ↦ by
          rw [List.mem_singleton.mp hq']; exact Or.inr ⟨rfl, id⟩⟩
      | cons b rest =>
        rcases ih (List.cons_ne_nil b rest) with ⟨m, hm, hmin_m⟩
        rcases lt_trichotomy a.1 m.1 with hlt | heq | hgt
        · refine ⟨a, List.mem_cons_self .., fun q' hq' ↦ ?_⟩
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact Or.inr ⟨rfl, id⟩
          · rcases hmin_m q' hq' with h1 | ⟨h1, _⟩
            · exact Or.inl (hlt.trans h1)
            · exact Or.inl (h1 ▸ hlt)
        · by_cases ha : a.2 = true
          · refine ⟨a, List.mem_cons_self .., fun q' hq' ↦ ?_⟩
            rcases List.mem_cons.mp hq' with rfl | hq'
            · exact Or.inr ⟨rfl, id⟩
            · rcases hmin_m q' hq' with h1 | ⟨h1, _⟩
              · exact Or.inl (heq.symm ▸ h1)
              · exact Or.inr ⟨heq.trans h1, fun _ ↦ ha⟩
          · refine ⟨m, List.mem_cons_of_mem a hm, fun q' hq' ↦ ?_⟩
            rcases List.mem_cons.mp hq' with rfl | hq'
            · exact Or.inr ⟨heq.symm, fun h ↦ absurd h ha⟩
            · exact hmin_m q' hq'
        · refine ⟨m, List.mem_cons_of_mem a hm, fun q' hq' ↦ ?_⟩
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact Or.inl hgt
          · exact hmin_m q' hq'
  cases L with
  | nil =>
    cases U with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons u us =>
      rcases hmin (u :: us) (List.cons_ne_nil _ _) with ⟨q, _, hqmin⟩
      refine ⟨q.1 - 1, by simp, fun q' hq' ↦ ?_⟩
      rcases hqmin q' hq' with hlt | ⟨heq, _⟩
      · cases q'.2 <;> simp <;> linarith
      · cases q'.2 <;> simp <;> linarith
  | cons l ls =>
    rcases hmax (l :: ls) (List.cons_ne_nil _ _) with ⟨p, hp, hpmax⟩
    cases U with
    | nil =>
      refine ⟨p.1 + 1, fun p' hp' ↦ ?_, by simp⟩
      rcases hpmax p' hp' with hlt | ⟨heq, _⟩
      · cases p'.2 <;> simp <;> linarith
      · cases p'.2 <;> simp <;> linarith
    | cons u us =>
      rcases hmin (u :: us) (List.cons_ne_nil _ _) with ⟨q, hq, hqmin⟩
      have hpq := hcompat p hp q hq
      by_cases hlt_pq : p.1 < q.1
      · refine ⟨(p.1 + q.1) / 2, fun p' hp' ↦ ?_, fun q' hq' ↦ ?_⟩
        · rcases hpmax p' hp' with h1 | ⟨h1, _⟩
          · cases p'.2 <;> simp <;> linarith
          · cases p'.2 <;> simp <;> linarith
        · rcases hqmin q' hq' with h1 | ⟨h1, _⟩
          · cases q'.2 <;> simp <;> linarith
          · cases q'.2 <;> simp <;> linarith
      · have heq_pq : p.1 = q.1 := by
          cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp [hp2, hq2] at hpq <;> linarith
        have hp_false : p.2 = false := by
          cases hp2 : p.2
          · rfl
          · simp [hp2] at hpq; linarith
        have hq_false : q.2 = false := by
          cases hq2 : q.2
          · rfl
          · simp [hq2] at hpq; linarith
        refine ⟨p.1, fun p' hp' ↦ ?_, fun q' hq' ↦ ?_⟩
        · rcases hpmax p' hp' with h1 | ⟨h1, h2⟩
          · cases p'.2 <;> simp <;> linarith
          · cases hp'2 : p'.2
            · simp [h1]
            · exact absurd (h2 hp'2) (by simp [hp_false])
        · rcases hqmin q' hq' with h1 | ⟨h1, h2⟩
          · cases q'.2 <;> simp <;> linarith
          · cases hq'2 : q'.2
            · simp [heq_pq, h1]
            · exact absurd (h2 hq'2) (by simp [hq_false])

private theorem fmElim_holdsOn_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (i : Fin (n + 1)) (cs : List (LinIneq (n + 1))) (x : Fin n → K) :
    (∃ r : K, ∀ c ∈ cs, c.holdsOn (Fin.insertNth (α := fun _ ↦ K) i r x)) ↔
      ∀ c ∈ fmElim i cs, c.holdsOn x := by
  constructor
  · rintro ⟨r, hr⟩ c hc
    simp only [fmElim, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq,
      List.mem_flatMap, decide_eq_true_eq] at hc
    rcases hc with ⟨c₀, ⟨hc₀, hzero⟩, rfl⟩ | ⟨p, ⟨hp, hpos⟩, q, ⟨hq, hneg⟩, rfl⟩
    · have h0 := hr c₀ hc₀
      simp only [LinIneq.holdsOn, sum_insertNth_split, hzero, Rat.cast_zero, zero_mul,
        zero_add] at h0
      simpa [LinIneq.holdsOn, Fin.removeNth] using h0
    · have hp_h := hr p hp
      have hq_h := hr q hq
      simp only [LinIneq.holdsOn, sum_insertNth_split] at hp_h hq_h
      have hposK : (0 : K) < (p.coeffs i : K) := by exact_mod_cast hpos
      have hnegK : (0 : K) < -(q.coeffs i : K) := by
        have : (0 : ℚ) < -q.coeffs i := by linarith
        have h' : (0 : K) < ((-q.coeffs i : ℚ) : K) := by exact_mod_cast this
        simpa using h'
      have hsum_eq :
          ∑ j : Fin n,
            ((((-q.coeffs i) * p.coeffs (i.succAbove j) +
              p.coeffs i * q.coeffs (i.succAbove j) : ℚ) : K) * x j) =
          -(q.coeffs i : K) * (∑ j : Fin n, (p.coeffs (i.succAbove j) : K) * x j) +
          (p.coeffs i : K) * (∑ j : Fin n, (q.coeffs (i.succAbove j) : K) * x j) := by
        simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_neg, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, neg_mul, mul_assoc]
      have hrhs_eq :
          (((-q.coeffs i) * p.rhs + p.coeffs i * q.rhs : ℚ) : K) =
          -(q.coeffs i : K) * (p.rhs : K) + (p.coeffs i : K) * (q.rhs : K) := by
        push_cast; ring
      simp only [LinIneq.holdsOn, hsum_eq, hrhs_eq]
      cases hps : p.strict <;> cases hqs : q.strict <;>
        simp only [hps, hqs, Bool.false_or, Bool.true_or, Bool.or_true,
          Bool.false_eq_true, ↓reduceIte] at hp_h hq_h ⊢
      · have h1 := mul_le_mul_of_nonneg_left hp_h hnegK.le
        have h2 := mul_le_mul_of_nonneg_left hq_h hposK.le
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hp_h hnegK.le
        have h2 := mul_lt_mul_of_pos_left hq_h hposK
        linarith
      · have h1 := mul_lt_mul_of_pos_left hp_h hnegK
        have h2 := mul_le_mul_of_nonneg_left hq_h hposK.le
        linarith
      · have h1 := mul_lt_mul_of_pos_left hp_h hnegK
        have h2 := mul_lt_mul_of_pos_left hq_h hposK
        linarith
  · intro hfm
    let posCs := cs.filter (fun c ↦ decide (0 < c.coeffs i))
    let negCs := cs.filter (fun c ↦ decide (c.coeffs i < 0))
    let evalRest (c : LinIneq (n + 1)) : K := ∑ j : Fin n, (c.coeffs (i.succAbove j) : K) * x j
    let L : List (K × Bool) := negCs.map fun q ↦
      (((q.rhs : K) - evalRest q) / (q.coeffs i : K), q.strict)
    let U : List (K × Bool) := posCs.map fun p ↦
      (((p.rhs : K) - evalRest p) / (p.coeffs i : K), p.strict)
    have hcompat : ∀ l ∈ L, ∀ u ∈ U, if l.2 || u.2 then l.1 < u.1 else l.1 ≤ u.1 := by
      intro l hl u hu
      rcases List.mem_map.mp hl with ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
      have hq' := List.mem_filter.mp hq
      have hp' := List.mem_filter.mp hp
      have hneg : q.coeffs i < 0 := decide_eq_true_eq.mp hq'.2
      have hpos : 0 < p.coeffs i := decide_eq_true_eq.mp hp'.2
      have hnegK : (q.coeffs i : K) < 0 := by exact_mod_cast hneg
      have hposK : (0 : K) < (p.coeffs i : K) := by exact_mod_cast hpos
      have hpq_mem :
          ⟨fun j ↦ (-q.coeffs i) * p.coeffs (i.succAbove j) +
              p.coeffs i * q.coeffs (i.succAbove j),
            p.strict || q.strict,
            (-q.coeffs i) * p.rhs + p.coeffs i * q.rhs⟩ ∈ fmElim i cs := by
        simp only [fmElim, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact Or.inr ⟨p, ⟨hp'.1, hpos⟩, q, ⟨hq'.1, hneg⟩, rfl⟩
      have hpq := hfm _ hpq_mem
      have hsum_eq :
          ∑ j : Fin n,
            ((((-q.coeffs i) * p.coeffs (i.succAbove j) +
              p.coeffs i * q.coeffs (i.succAbove j) : ℚ) : K) * x j) =
          -(q.coeffs i : K) * evalRest p + (p.coeffs i : K) * evalRest q := by
        simp only [evalRest, Rat.cast_add, Rat.cast_mul, Rat.cast_neg, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, neg_mul, mul_assoc]
      have hrhs_eq :
          (((-q.coeffs i) * p.rhs + p.coeffs i * q.rhs : ℚ) : K) =
          -(q.coeffs i : K) * (p.rhs : K) + (p.coeffs i : K) * (q.rhs : K) := by
        push_cast; ring
      simp only [LinIneq.holdsOn, hsum_eq, hrhs_eq] at hpq
      have hbool : (q.strict || p.strict) = (p.strict || q.strict) := Bool.or_comm _ _
      simp only [hbool]
      cases hb : (p.strict || q.strict) <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpq ⊢
      · rw [div_le_iff_of_neg hnegK, div_mul_eq_mul_div, div_le_iff₀ hposK]
        nlinarith
      · rw [div_lt_iff_of_neg hnegK, div_mul_eq_mul_div, div_lt_iff₀ hposK]
        nlinarith
    rcases exists_between_strict_nonstrict L U hcompat with ⟨r, hrL, hrU⟩
    refine ⟨r, fun c hc ↦ ?_⟩
    simp only [LinIneq.holdsOn, sum_insertNth_split]
    rcases lt_trichotomy (c.coeffs i) 0 with hneg | hzero | hpos
    · have hnegK : (c.coeffs i : K) < 0 := by exact_mod_cast hneg
      have hcL : (((c.rhs : K) - evalRest c) / (c.coeffs i : K), c.strict) ∈ L :=
        List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hneg⟩, rfl⟩
      have hbound := hrL _ hcL
      cases hcs : c.strict <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hbound ⊢
      · have := (div_le_iff_of_neg hnegK).mp hbound
        linarith
      · have := (div_lt_iff_of_neg hnegK).mp hbound
        linarith
    · have hcZ : ⟨Fin.removeNth i c.coeffs, c.strict, c.rhs⟩ ∈ fmElim i cs := by
        simp only [fmElim, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
        exact Or.inl ⟨c, ⟨hc, hzero⟩, rfl⟩
      have h0 := hfm _ hcZ
      simp only [LinIneq.holdsOn, Fin.removeNth] at h0
      simpa [hzero] using h0
    · have hposK : (0 : K) < (c.coeffs i : K) := by exact_mod_cast hpos
      have hcU : (((c.rhs : K) - evalRest c) / (c.coeffs i : K), c.strict) ∈ U :=
        List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩, rfl⟩
      have hbound := hrU _ hcU
      cases hcs : c.strict <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hbound ⊢
      · have := (le_div_iff₀ hposK).mp hbound
        linarith
      · have := (lt_div_iff₀ hposK).mp hbound
        linarith

/-- **Fourier–Motzkin elimination (Section 3.1, `main.tex:317-323`).**
Component removal `∃_i C` preserves `ℚ`-polyhedral convexity. -/
theorem IsPolyhedralConvex.removeCoord {n : ℕ} (i : Fin (n + 1)) {C : Set (Fin (n + 1) → ℝ)}
    (hC : IsPolyhedralConvex C) : IsPolyhedralConvex (removeCoord i C) := by
  rw [isPolyhedralConvex_iff_linIneqs] at hC ⊢
  rcases hC with ⟨cs, rfl⟩
  refine ⟨fmElim i cs, ?_⟩
  ext x
  simp only [mem_removeCoord_iff, Set.mem_ofPred_eq]
  exact fmElim_holdsOn_iff i cs x

/-! ### Closure Properties of Polyhedral Convex Sets -/

/-- `ℝ^n` is `ℚ`-polyhedral convex (empty constraint list). -/
theorem IsPolyhedralConvex.univ (n : ℕ) : IsPolyhedralConvex (Set.univ : Set (Fin n → ℝ)) := by
  rw [isPolyhedralConvex_iff]
  exact ⟨[], by ext x; simp [mem_polyhedralSolutionSet_iff]⟩

/-- The empty set `∅ ⊆ ℝ^n` is `ℚ`-polyhedral convex (`0 < 0`). -/
theorem IsPolyhedralConvex.empty (n : ℕ) : IsPolyhedralConvex (∅ : Set (Fin n → ℝ)) := by
  rw [isPolyhedralConvex_iff]
  refine ⟨[⟨0, .lt, 0⟩], ?_⟩
  ext x
  simp [mem_polyhedralSolutionSet_iff, LinConstraint.holds_iff]

/-- The intersection of two `ℚ`-polyhedral convex sets is `ℚ`-polyhedral convex. -/
theorem IsPolyhedralConvex.inter {n : ℕ} {C₁ C₂ : Set (Fin n → ℝ)}
    (h₁ : IsPolyhedralConvex C₁) (h₂ : IsPolyhedralConvex C₂) :
    IsPolyhedralConvex (C₁ ∩ C₂) := by
  rw [isPolyhedralConvex_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨cs₁, rfl⟩
  rcases h₂ with ⟨cs₂, rfl⟩
  refine ⟨cs₁ ++ cs₂, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, mem_polyhedralSolutionSet_iff, List.mem_append]
  exact ⟨fun ⟨h₁, h₂⟩ lc hlc ↦ hlc.elim (h₁ lc) (h₂ lc),
    fun h ↦ ⟨fun lc hlc ↦ h lc (Or.inl hlc), fun lc hlc ↦ h lc (Or.inr hlc)⟩⟩

/-- The unit cube `[0, 1)^n` is `ℚ`-polyhedral convex. -/
theorem IsPolyhedralConvex.unitCube (n : ℕ) : IsPolyhedralConvex (unitCube n) := by
  rw [isPolyhedralConvex_iff]
  let cs : List (LinConstraint n) :=
    (List.finRange n).flatMap fun i ↦
      [⟨Pi.single i 1, .ge, 0⟩, ⟨Pi.single i 1, .lt, 1⟩]
  refine ⟨cs, ?_⟩
  ext c
  simp only [mem_unitCube_iff, mem_polyhedralSolutionSet_iff, cs, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
  have hsum : ∀ i : Fin n,
      ∑ j : Fin n, (((Pi.single i (1 : ℚ) : Fin n → ℚ) j : ℚ) : ℝ) * c j = c i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  constructor
  · rintro hc lc ⟨i, rfl | rfl⟩
    · simp only [LinConstraint.holds_iff, CmpOp.eval_ge, Rat.cast_zero, hsum]
      exact (hc i).1
    · simp only [LinConstraint.holds_iff, CmpOp.eval_lt, Rat.cast_one, hsum]
      exact (hc i).2
  · intro h i
    have h1 := h ⟨Pi.single i 1, .ge, 0⟩ ⟨i, Or.inl rfl⟩
    have h2 := h ⟨Pi.single i 1, .lt, 1⟩ ⟨i, Or.inr rfl⟩
    simp only [LinConstraint.holds_iff, CmpOp.eval_ge, CmpOp.eval_lt, Rat.cast_zero, Rat.cast_one,
      hsum] at h1 h2
    exact ⟨h1, h2⟩

/-- Every `ℚ`-polyhedral convex set is convex in `ℝ^n`. -/
theorem IsPolyhedralConvex.convex {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsPolyhedralConvex C) :
    Convex ℝ C := by
  rw [isPolyhedralConvex_iff_linIneqs] at hC
  rcases hC with ⟨cs, rfl⟩
  intro x hx y hy a b ha hb hab li hli
  have h1 := hx li hli
  have h2 := hy li hli
  have hsum :
      ∑ i : Fin n, (li.coeffs i : ℝ) * (a • x + b • y) i =
        a * (∑ i : Fin n, (li.coeffs i : ℝ) * x i) +
        b * (∑ i : Fin n, (li.coeffs i : ℝ) * y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [LinIneq.holdsOn, hsum] at h1 h2 ⊢
  cases hst : li.strict <;> simp only [hst, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · have h1' := mul_le_mul_of_nonneg_left h1 ha
    have h2' := mul_le_mul_of_nonneg_left h2 hb
    have hrhs : a * (li.rhs : ℝ) + b * (li.rhs : ℝ) = (li.rhs : ℝ) := by
      rw [← add_mul, hab, one_mul]
    linarith
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using h2
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using h1
      · have h1' := mul_lt_mul_of_pos_left h1 ha'
        have h2' := mul_lt_mul_of_pos_left h2 hb'
        have hrhs : a * (li.rhs : ℝ) + b * (li.rhs : ℝ) = (li.rhs : ℝ) := by
          rw [← add_mul, hab, one_mul]
        linarith

/-- Preimage of a `ℚ`-polyhedral convex set under coordinate reindexing `x ↦ x ∘ σ` is
`ℚ`-polyhedral convex. -/
theorem IsPolyhedralConvex.preimage_comp {n m : ℕ} (σ : Fin n → Fin m)
    {C : Set (Fin n → ℝ)} (hC : IsPolyhedralConvex C) :
    IsPolyhedralConvex ((fun x : Fin m → ℝ ↦ x ∘ σ) ⁻¹' C) := by
  rw [isPolyhedralConvex_iff] at hC ⊢
  rcases hC with ⟨cs, rfl⟩
  refine ⟨cs.map fun lc ↦
    ⟨fun j ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = j), lc.coeffs i, lc.op, lc.rhs⟩, ?_⟩
  ext x
  simp only [Set.mem_preimage, mem_polyhedralSolutionSet_iff, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun lc _ ↦ ?_
  simp only [LinConstraint.holds_iff, Function.comp_apply]
  have hsum :
      ∑ j : Fin m, ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = j), lc.coeffs i : ℚ) : ℝ) *
          x j =
        ∑ i : Fin n, (lc.coeffs i : ℝ) * x (σ i) := by
    simp only [Rat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro j _ hj; simp [ne_comm.mp hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]

/-- Projecting out the last `q` coordinates of a `ℚ`-polyhedral convex set in `ℝ^(n + q)`
yields a `ℚ`-polyhedral convex set in `ℝ^n`. -/
theorem IsPolyhedralConvex.projLeft {n q : ℕ} {G : Set (Fin (n + q) → ℝ)}
    (hG : IsPolyhedralConvex G) :
    IsPolyhedralConvex { x : Fin n → ℝ | ∃ y : Fin q → ℝ, Fin.append x y ∈ G } := by
  induction q with
  | zero =>
    convert hG using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      convert hy using 1
      ext i
      simpa using (Fin.append_left x y i).symm
    · intro hx
      refine ⟨Fin.elim0, ?_⟩
      convert hx using 1
      ext i
      simp
  | succ q ih =>
    have hrem : IsPolyhedralConvex (arxiv_2607_05701.removeCoord (Fin.last (n + q)) G) :=
      hG.removeCoord (Fin.last (n + q))
    convert ih hrem using 1
    ext x
    simp only [Set.mem_ofPred_eq, mem_removeCoord_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, y (Fin.last q), ?_⟩
      convert hy using 1
      ext k
      refine Fin.addCases (m := n) (n := q + 1) (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hlt : Fin.castAdd (q + 1) i = (Fin.last (n + q)).succAbove (Fin.castAdd q i) := by
          ext; simp [Fin.succAbove_last]
        rw [Fin.append_left, hlt, Fin.insertNth_apply_succAbove, Fin.append_left]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have heql : Fin.natAdd n (Fin.last q) = Fin.last (n + q) := by ext; simp
          rw [Fin.append_right, heql, Fin.insertNth_apply_same]
        · have heqc : Fin.natAdd n j'.castSucc =
              (Fin.last (n + q)).succAbove (Fin.natAdd n j') := by
            ext; simp [Fin.succAbove_last]
          rw [Fin.append_right, heqc, Fin.insertNth_apply_succAbove, Fin.append_right]
          rfl
    · rintro ⟨y₀, r, hy⟩
      refine ⟨Fin.snoc y₀ r, ?_⟩
      convert hy using 1
      ext k
      refine Fin.addCases (m := n) (n := q + 1) (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hlt : Fin.castAdd (q + 1) i = (Fin.last (n + q)).succAbove (Fin.castAdd q i) := by
          ext; simp [Fin.succAbove_last]
        rw [Fin.append_left, hlt, Fin.insertNth_apply_succAbove, Fin.append_left]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have heql : Fin.natAdd n (Fin.last q) = Fin.last (n + q) := by ext; simp
          rw [Fin.append_right, heql, Fin.insertNth_apply_same, Fin.snoc_last]
        · have heqc : Fin.natAdd n j'.castSucc =
              (Fin.last (n + q)).succAbove (Fin.natAdd n j') := by
            ext; simp [Fin.succAbove_last]
          rw [Fin.append_right, heqc, Fin.insertNth_apply_succAbove, Fin.append_right,
            Fin.snoc_castSucc]

/-! ### Lemma `lem:nonempty-rational` and Proposition `prop:dense` -/

/-- **Lemma `lem:nonempty-rational` (Section 3.1, `main.tex:328-348`).**
Every nonempty `ℚ`-polyhedral convex set in `ℝ^n` contains a rational vector in `ℚ^n`. -/
theorem lem_nonempty_rational {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvex C) (hne : C.Nonempty) :
    (C ∩ rationalVecSet n).Nonempty := by
  rw [isPolyhedralConvex_iff_linIneqs] at hC
  rcases hC with ⟨cs, rfl⟩
  suffices h : ∀ (m : ℕ) (cs : List (LinIneq m)),
      (∃ x : Fin m → ℝ, ∀ li ∈ cs, li.holdsOn x) →
      ∃ q : Fin m → ℚ, ∀ li ∈ cs, li.holdsOn q by
    rcases h n cs hne with ⟨q, hq⟩
    refine ⟨ratVecToReal q, ?_, ratVecToReal_mem_rationalVecSet q⟩
    intro li hli
    have hq' := hq li hli
    simp only [LinIneq.holdsOn, ratVecToReal_apply] at hq' ⊢
    have hsum : ∑ i : Fin n, (li.coeffs i : ℝ) * (q i : ℝ) =
        ((∑ i : Fin n, li.coeffs i * q i : ℚ) : ℝ) := by push_cast; rfl
    rw [hsum]
    cases hst : li.strict <;> simp only [hst, Bool.false_eq_true, ↓reduceIte] at hq' ⊢
    · exact_mod_cast hq'
    · exact_mod_cast hq'
  intro m
  induction m with
  | zero =>
    intro cs ⟨x, hx⟩
    refine ⟨Fin.elim0, fun li hli ↦ ?_⟩
    have h0 := hx li hli
    simp only [LinIneq.holdsOn, Finset.univ_eq_empty, Finset.sum_empty] at h0 ⊢
    cases hst : li.strict <;> simp only [hst, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    · exact_mod_cast h0
    · exact_mod_cast h0
  | succ m ih =>
    intro cs ⟨x, hx⟩
    have hexR : ∀ li ∈ fmElim 0 cs, li.holdsOn (Fin.tail x) := by
      rw [← fmElim_holdsOn_iff 0 cs (Fin.tail x)]
      exact ⟨x 0, by simpa [Fin.insertNth_zero] using hx⟩
    rcases ih (fmElim 0 cs) ⟨Fin.tail x, hexR⟩ with ⟨q, hq⟩
    have hexQ : ∃ r : ℚ, ∀ li ∈ cs, li.holdsOn (Fin.insertNth (α := fun _ ↦ ℚ) 0 r q) :=
      (fmElim_holdsOn_iff 0 cs q).mpr hq
    rcases hexQ with ⟨r, hr⟩
    exact ⟨Fin.insertNth (α := fun _ ↦ ℚ) 0 r q, hr⟩

/-- **Proposition `prop:dense` (Section 3.1, `main.tex:350-364`).**
For any `ℚ`-polyhedral convex set `C ⊆ ℝ^n`, `C ∩ ℚ^n` is dense in `C`. -/
theorem prop_dense {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsPolyhedralConvex C) :
    C ⊆ closure (C ∩ rationalVecSet n) := by
  intro c hc
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hbounds : ∀ i : Fin n, ∃ l h : ℚ,
      c i - ε / 2 < (l : ℝ) ∧ (l : ℝ) < c i ∧ c i < (h : ℝ) ∧ (h : ℝ) < c i + ε / 2 := by
    intro i
    rcases exists_rat_btwn (show c i - ε / 2 < c i by linarith) with ⟨l, hl1, hl2⟩
    rcases exists_rat_btwn (show c i < c i + ε / 2 by linarith) with ⟨h, hh1, hh2⟩
    exact ⟨l, h, hl1, hl2, hh1, hh2⟩
  choose l h hl1 hl2 hh1 hh2 using hbounds
  let boxCs : List (LinConstraint n) :=
    (List.finRange n).flatMap fun i ↦
      [⟨Pi.single i 1, .ge, l i⟩, ⟨Pi.single i 1, .le, h i⟩]
  have hbox : IsPolyhedralConvex (polyhedralSolutionSet boxCs) :=
    isPolyhedralConvex_iff.mpr ⟨boxCs, rfl⟩
  have hsum_single : ∀ (i : Fin n) (x : Fin n → ℝ),
      ∑ j : Fin n, (((Pi.single i (1 : ℚ) : Fin n → ℚ) j : ℚ) : ℝ) * x j = x i := by
    intro i x
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hc_box : c ∈ polyhedralSolutionSet boxCs := by
    rw [mem_polyhedralSolutionSet_iff]
    intro lc hlc
    simp only [boxCs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hlc
    rcases hlc with ⟨i, rfl | rfl⟩
    · simp only [LinConstraint.holds_iff, CmpOp.eval_ge, hsum_single]
      exact (hl2 i).le
    · simp only [LinConstraint.holds_iff, CmpOp.eval_le, hsum_single]
      exact (hh1 i).le
  rcases lem_nonempty_rational (hC.inter hbox) ⟨c, hc, hc_box⟩ with ⟨q, ⟨hqC, hqbox⟩, hqrat⟩
  refine ⟨q, ⟨hqC, hqrat⟩, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [mem_polyhedralSolutionSet_iff] at hqbox
  have h1 := hqbox ⟨Pi.single i 1, .ge, l i⟩
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)
  have h2 := hqbox ⟨Pi.single i 1, .le, h i⟩
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)
  simp only [LinConstraint.holds_iff, CmpOp.eval_ge, CmpOp.eval_le, hsum_single] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hl1 i, hh2 i]

/-- Sequential form of Proposition `prop:dense`: every point of a `ℚ`-polyhedral convex set `C`
is the limit of a sequence in `C ∩ ℚ^n`. -/
theorem prop_dense_seq {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsPolyhedralConvex C)
    {c : Fin n → ℝ} (hc : c ∈ C) :
    ∃ a : ℕ → Fin n → ℝ, (∀ k, a k ∈ C ∩ rationalVecSet n) ∧
      Filter.Tendsto a Filter.atTop (nhds c) :=
  mem_closure_iff_seq_limit.mp (prop_dense hC hc)

/-! ### Finite Unions of Polyhedra and `FO(ℝ, +, ≤)` Definability -/

/-- A subset of `ℝ^n` is a finite union of `ℚ`-polyhedral convex sets. -/
def IsFinitePolyhedralUnion {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ Cs : Set (Set (Fin n → ℝ)), Cs.Finite ∧ (∀ C ∈ Cs, IsPolyhedralConvex C) ∧ S = ⋃₀ Cs

theorem isFinitePolyhedralUnion_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsFinitePolyhedralUnion S ↔
      ∃ Cs : Set (Set (Fin n → ℝ)), Cs.Finite ∧ (∀ C ∈ Cs, IsPolyhedralConvex C) ∧ S = ⋃₀ Cs := by
  rfl

theorem IsPolyhedralConvex.isFinitePolyhedralUnion {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvex C) : IsFinitePolyhedralUnion C :=
  ⟨{C}, Set.finite_singleton C, by simpa using hC, by simp⟩

theorem IsFinitePolyhedralUnion.empty (n : ℕ) :
    IsFinitePolyhedralUnion (∅ : Set (Fin n → ℝ)) :=
  ⟨∅, Set.finite_empty, by simp, by simp⟩

theorem IsFinitePolyhedralUnion.univ (n : ℕ) :
    IsFinitePolyhedralUnion (Set.univ : Set (Fin n → ℝ)) :=
  (IsPolyhedralConvex.univ n).isFinitePolyhedralUnion

theorem IsFinitePolyhedralUnion.union {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsFinitePolyhedralUnion S₁) (h₂ : IsFinitePolyhedralUnion S₂) :
    IsFinitePolyhedralUnion (S₁ ∪ S₂) := by
  rcases h₁ with ⟨Cs₁, hfin₁, hP₁, rfl⟩
  rcases h₂ with ⟨Cs₂, hfin₂, hP₂, rfl⟩
  refine ⟨Cs₁ ∪ Cs₂, hfin₁.union hfin₂, fun C hC ↦ hC.elim (hP₁ C) (hP₂ C), ?_⟩
  rw [Set.sUnion_union]

theorem IsFinitePolyhedralUnion.sUnion {n : ℕ} {F : Set (Set (Fin n → ℝ))} (hF : F.Finite)
    (hmem : ∀ S ∈ F, IsFinitePolyhedralUnion S) : IsFinitePolyhedralUnion (⋃₀ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using IsFinitePolyhedralUnion.empty n
  | insert S F' ih =>
    simp_rw [Set.mem_insert_iff, forall_eq_or_imp] at hmem
    rw [Set.sUnion_insert]
    exact hmem.1.union (ih hmem.2)

theorem IsFinitePolyhedralUnion.inter {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsFinitePolyhedralUnion S₁) (h₂ : IsFinitePolyhedralUnion S₂) :
    IsFinitePolyhedralUnion (S₁ ∩ S₂) := by
  rcases h₁ with ⟨Cs₁, hfin₁, hP₁, rfl⟩
  rcases h₂ with ⟨Cs₂, hfin₂, hP₂, rfl⟩
  rw [Set.sUnion_inter_sUnion]
  refine ⟨(fun p : Set (Fin n → ℝ) × Set (Fin n → ℝ) ↦ p.1 ∩ p.2) '' (Cs₁ ×ˢ Cs₂),
    (hfin₁.prod hfin₂).image _, ?_, ?_⟩
  · rintro _ ⟨⟨C₁, C₂⟩, ⟨hC₁, hC₂⟩, rfl⟩
    exact (hP₁ C₁ hC₁).inter (hP₂ C₂ hC₂)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_sUnion, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, hx⟩
      exact ⟨a ∩ b, ⟨a, b, ⟨ha, hb⟩, rfl⟩, hx⟩
    · rintro ⟨_, ⟨a, b, ⟨ha, hb⟩, rfl⟩, hx⟩
      exact ⟨a, b, ⟨ha, hb⟩, hx⟩

/-- Complement of a single `ℚ`-polyhedral convex set is a finite union of `ℚ`-polyhedral
convex sets. -/
theorem IsPolyhedralConvex.compl_isFinitePolyhedralUnion {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvex C) : IsFinitePolyhedralUnion Cᶜ := by
  rw [isPolyhedralConvex_iff_linIneqs] at hC
  rcases hC with ⟨cs, rfl⟩
  induction cs with
  | nil =>
    have : { x : Fin n → ℝ | ∀ li ∈ ([] : List (LinIneq n)), li.holdsOn x }ᶜ = ∅ := by
      ext x; simp
    rw [this]
    exact IsFinitePolyhedralUnion.empty n
  | cons li rest ih =>
    have hsplit :
        { x : Fin n → ℝ | ∀ c ∈ li :: rest, c.holdsOn x }ᶜ =
        { x | ¬ li.holdsOn x } ∪ { x | ∀ c ∈ rest, c.holdsOn x }ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp,
        Set.mem_union, not_and_or]
    rw [hsplit]
    have hneg : IsPolyhedralConvex { x : Fin n → ℝ | ¬ li.holdsOn x } := by
      rw [isPolyhedralConvex_iff_linIneqs]
      refine ⟨[⟨-li.coeffs, !li.strict, -li.rhs⟩], ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, List.mem_singleton, forall_eq, LinIneq.holdsOn,
        Pi.neg_apply, Rat.cast_neg]
      cases hst : li.strict <;> simp [Finset.sum_neg_distrib, neg_le_neg_iff, neg_lt_neg_iff]
    exact hneg.isFinitePolyhedralUnion.union ih

theorem IsFinitePolyhedralUnion.compl {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsFinitePolyhedralUnion S) : IsFinitePolyhedralUnion Sᶜ := by
  rcases hS with ⟨Cs, hfin, hP, rfl⟩
  induction Cs, hfin using Set.Finite.induction_on with
  | empty => simpa using IsFinitePolyhedralUnion.univ n
  | insert C Cs' ih =>
    simp_rw [Set.mem_insert_iff, forall_eq_or_imp] at hP
    rw [Set.sUnion_insert, Set.compl_union]
    exact hP.1.compl_isFinitePolyhedralUnion.inter (ih hP.2)

theorem IsFinitePolyhedralUnion.removeCoord {n : ℕ} (i : Fin (n + 1))
    {S : Set (Fin (n + 1) → ℝ)} (hS : IsFinitePolyhedralUnion S) :
    IsFinitePolyhedralUnion (arxiv_2607_05701.removeCoord i S) := by
  rcases hS with ⟨Cs, hfin, hP, rfl⟩
  refine ⟨arxiv_2607_05701.removeCoord i '' Cs, hfin.image _, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact (hP C hC).removeCoord i
  · ext x
    simp only [mem_removeCoord_iff, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨r, C, hC, hr⟩ ↦ ⟨C, hC, r, hr⟩, fun ⟨C, hC, r, hr⟩ ↦ ⟨r, C, hC, hr⟩⟩

/-! ### Term Builders for `addOrderLang` and `FO(ℝ, +, ≤)` Definability -/

private def addOrderNatTerm {α : Type*} : ℕ → addOrderLang.Term α
  | 0 => addOrderZero
  | k + 1 => addOrderAdd (addOrderNatTerm k) addOrderOne

private theorem realize_addOrderNatTerm_real {α : Type*} (v : α → ℝ) (k : ℕ) :
    Term.realize v (addOrderNatTerm k) = (k : ℝ) := by
  induction k with
  | zero => simp [addOrderNatTerm]
  | succ k ih =>
    simp [addOrderNatTerm, ih]

private def addOrderNsmulTerm {α : Type*} : ℕ → addOrderLang.Term α → addOrderLang.Term α
  | 0, _ => addOrderZero
  | k + 1, t => addOrderAdd (addOrderNsmulTerm k t) t

private theorem realize_addOrderNsmulTerm_real {α : Type*} (v : α → ℝ) (k : ℕ)
    (t : addOrderLang.Term α) :
    Term.realize v (addOrderNsmulTerm k t) = (k : ℝ) * Term.realize v t := by
  induction k with
  | zero => simp [addOrderNsmulTerm]
  | succ k ih =>
    simp only [addOrderNsmulTerm, realize_addOrderAdd_real, ih, Nat.cast_add, Nat.cast_one]
    ring

private def addOrderListSumTerm {α : Type*} : List (addOrderLang.Term α) → addOrderLang.Term α
  | [] => addOrderZero
  | t :: ts => addOrderAdd t (addOrderListSumTerm ts)

private theorem realize_addOrderListSumTerm_real {α : Type*} (v : α → ℝ)
    (ts : List (addOrderLang.Term α)) :
    Term.realize v (addOrderListSumTerm ts) = (ts.map (Term.realize v)).sum := by
  induction ts with
  | nil => simp [addOrderListSumTerm]
  | cons t ts ih =>
    simp [addOrderListSumTerm, ih]

private theorem addOrder_term_realize_real {α : Type*} [Fintype α] (t : addOrderLang.Term α) :
    ∃ (k : ℕ) (u : α → ℕ), ∀ v : α → ℝ,
      t.realize v = (k : ℝ) + ∑ i : α, (u i : ℝ) * v i := by
  classical
  induction t with
  | var a =>
    refine ⟨0, Pi.single a 1, fun v ↦ ?_⟩
    simp only [Term.realize_var, Nat.cast_zero, zero_add]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  | @func l f ts ih =>
    cases f with
    | zero =>
      exact ⟨0, 0, fun v ↦ by simp⟩
    | one =>
      exact ⟨1, 0, fun v ↦ by simp⟩
    | add =>
      rcases ih 0 with ⟨k₀, u₀, h₀⟩
      rcases ih 1 with ⟨k₁, u₁, h₁⟩
      refine ⟨k₀ + k₁, u₀ + u₁, fun v ↦ ?_⟩
      simp only [realize_addOrderFunc_add_real, h₀, h₁, Pi.add_apply, Nat.cast_add, add_mul,
        Finset.sum_add_distrib]
      ring

/-- Every `ℚ`-linear inequality is definable in `addOrderLang` over `ℝ`. -/
private theorem linIneq_realAddDefinable {n : ℕ} (li : LinIneq n) :
    IsRealAddDefinable { x : Fin n → ℝ | li.holdsOn x } := by
  rw [isRealAddDefinable_iff, Set.empty_definable_iff]
  let D : ℕ := li.rhs.den * ∏ i : Fin n, (li.coeffs i).den
  have hD_pos : 0 < D :=
    Nat.mul_pos li.rhs.pos (Finset.prod_pos fun i _ ↦ (li.coeffs i).pos)
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have ha_int : ∀ i : Fin n, ∃ a : ℤ, (a : ℚ) = (D : ℚ) * li.coeffs i := by
    intro i
    have hdvd : (li.coeffs i).den ∣ D :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j ↦ (li.coeffs j).den) (Finset.mem_univ i))
        li.rhs.den
    rcases hdvd with ⟨m, hm⟩
    refine ⟨(m : ℤ) * (li.coeffs i).num, ?_⟩
    calc
      (((m : ℤ) * (li.coeffs i).num : ℤ) : ℚ) = (m : ℚ) * ((li.coeffs i).num : ℚ) := by
        push_cast; ring
      _ = (m : ℚ) * (li.coeffs i * ((li.coeffs i).den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = ((li.coeffs i).den * m : ℕ) * li.coeffs i := by push_cast; ring
      _ = (D : ℚ) * li.coeffs i := by rw [← hm]
  have hb_int : ∃ b : ℤ, (b : ℚ) = (D : ℚ) * li.rhs := by
    refine ⟨((∏ i : Fin n, (li.coeffs i).den : ℕ) : ℤ) * li.rhs.num, ?_⟩
    calc
      ((((∏ i : Fin n, (li.coeffs i).den : ℕ) : ℤ) * li.rhs.num : ℤ) : ℚ)
          = ((∏ i : Fin n, (li.coeffs i).den : ℕ) : ℚ) * (li.rhs.num : ℚ) := by push_cast; ring
      _ = ((∏ i : Fin n, (li.coeffs i).den : ℕ) : ℚ) * (li.rhs * (li.rhs.den : ℚ)) := by
          rw [Rat.mul_den_eq_num]
      _ = (D : ℚ) * li.rhs := by
          change ((∏ i : Fin n, (li.coeffs i).den : ℕ) : ℚ) * (li.rhs * (li.rhs.den : ℚ)) =
            ((li.rhs.den * ∏ i : Fin n, (li.coeffs i).den : ℕ) : ℚ) * li.rhs
          push_cast; ring
  choose a ha using ha_int
  rcases hb_int with ⟨b, hb⟩
  let lhsTerm : addOrderLang.Term (Fin n ⊕ Fin 0) :=
    addOrderAdd (addOrderNatTerm (-b).toNat)
      (addOrderListSumTerm ((List.finRange n).map fun i ↦
        addOrderNsmulTerm (a i).toNat (Term.var (Sum.inl i))))
  let rhsTerm : addOrderLang.Term (Fin n ⊕ Fin 0) :=
    addOrderAdd (addOrderNatTerm b.toNat)
      (addOrderListSumTerm ((List.finRange n).map fun i ↦
        addOrderNsmulTerm (-a i).toNat (Term.var (Sum.inl i))))
  let leForm : addOrderLang.Formula (Fin n) := addOrderLe lhsTerm rhsTerm
  let ltForm : addOrderLang.Formula (Fin n) := leForm ⊓ ∼(addOrderLe rhsTerm lhsTerm)
  have hlhs_eval : ∀ (x : Fin n → ℝ) (xs : Fin 0 → ℝ),
      lhsTerm.realize (Sum.elim x xs) =
        ((-b).toNat : ℝ) + ∑ i : Fin n, ((a i).toNat : ℝ) * x i := by
    intro x xs
    simp only [lhsTerm, realize_addOrderAdd_real, realize_addOrderNatTerm_real,
      realize_addOrderListSumTerm_real, List.map_map]
    congr 1
    rw [← Fin.sum_univ_def]
    congr 1
    ext i
    simp [realize_addOrderNsmulTerm_real]
  have hrhs_eval : ∀ (x : Fin n → ℝ) (xs : Fin 0 → ℝ),
      rhsTerm.realize (Sum.elim x xs) =
        (b.toNat : ℝ) + ∑ i : Fin n, ((-a i).toNat : ℝ) * x i := by
    intro x xs
    simp only [rhsTerm, realize_addOrderAdd_real, realize_addOrderNatTerm_real,
      realize_addOrderListSumTerm_real, List.map_map]
    congr 1
    rw [← Fin.sum_univ_def]
    congr 1
    ext i
    simp [realize_addOrderNsmulTerm_real]
  have hdiff_eval : ∀ x : Fin n → ℝ,
      (∑ i : Fin n, ((a i).toNat : ℝ) * x i - ∑ i : Fin n, ((-a i).toNat : ℝ) * x i) =
        (D : ℝ) * ∑ i : Fin n, (li.coeffs i : ℝ) * x i := by
    intro x
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (((a i).toNat : ℤ) - ((-a i).toNat : ℤ) : ℝ) = (a i : ℝ) := by
      exact_mod_cast Int.toNat_sub_toNat_neg (a i)
    have h2 : (a i : ℝ) = (D : ℝ) * (li.coeffs i : ℝ) := by exact_mod_cast ha i
    push_cast at h1
    calc
      ((a i).toNat : ℝ) * x i - ((-a i).toNat : ℝ) * x i
          = (((a i).toNat : ℝ) - ((-a i).toNat : ℝ)) * x i := by ring
      _ = (a i : ℝ) * x i := by rw [h1]
      _ = (D : ℝ) * ((li.coeffs i : ℝ) * x i) := by rw [h2]; ring
  have hb_diff : (b.toNat : ℝ) - ((-b).toNat : ℝ) = (D : ℝ) * (li.rhs : ℝ) := by
    have h1 : ((b.toNat : ℤ) - ((-b).toNat : ℤ) : ℝ) = (b : ℝ) := by
      exact_mod_cast Int.toNat_sub_toNat_neg b
    have h2 : (b : ℝ) = (D : ℝ) * (li.rhs : ℝ) := by exact_mod_cast hb
    push_cast at h1
    linarith
  have hrealize_le : ∀ x : Fin n → ℝ,
      leForm.Realize x ↔ ∑ i : Fin n, (li.coeffs i : ℝ) * x i ≤ (li.rhs : ℝ) := by
    intro x
    simp only [Formula.Realize, leForm, realize_addOrderLe_real, hlhs_eval, hrhs_eval]
    have hdiff := hdiff_eval x
    constructor
    · intro hle
      have hmul : (D : ℝ) * ∑ i : Fin n, (li.coeffs i : ℝ) * x i ≤ (D : ℝ) * (li.rhs : ℝ) := by
        linarith
      exact le_of_mul_le_mul_left hmul hD_posR
    · intro hle
      have hmul : (D : ℝ) * ∑ i : Fin n, (li.coeffs i : ℝ) * x i ≤ (D : ℝ) * (li.rhs : ℝ) :=
        mul_le_mul_of_nonneg_left hle hD_posR.le
      linarith
  have hrealize_lt : ∀ x : Fin n → ℝ,
      ltForm.Realize x ↔ ∑ i : Fin n, (li.coeffs i : ℝ) * x i < (li.rhs : ℝ) := by
    intro x
    simp only [Formula.Realize, ltForm, leForm, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, realize_addOrderLe_real, hlhs_eval, hrhs_eval, not_le]
    have hdiff := hdiff_eval x
    constructor
    · rintro ⟨_, hlt⟩
      have hmul : (D : ℝ) * ∑ i : Fin n, (li.coeffs i : ℝ) * x i < (D : ℝ) * (li.rhs : ℝ) := by
        linarith
      exact lt_of_mul_lt_mul_left hmul hD_posR.le
    · intro hlt
      have hmul : (D : ℝ) * ∑ i : Fin n, (li.coeffs i : ℝ) * x i < (D : ℝ) * (li.rhs : ℝ) :=
        mul_lt_mul_of_pos_left hlt hD_posR
      exact ⟨by linarith, by linarith⟩
  cases hst : li.strict
  · refine ⟨leForm, ?_⟩
    ext x
    simp [LinIneq.holdsOn, hst, hrealize_le]
  · refine ⟨ltForm, ?_⟩
    ext x
    simp [LinIneq.holdsOn, hst, hrealize_lt]

/-- Every `ℚ`-polyhedral convex set is definable in `FO(ℝ, +, ≤)`. -/
theorem IsPolyhedralConvex.realAddDefinable {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvex C) : IsRealAddDefinable C := by
  rw [isPolyhedralConvex_iff_linIneqs] at hC
  rcases hC with ⟨cs, rfl⟩
  induction cs with
  | nil =>
    have : { x : Fin n → ℝ | ∀ li ∈ ([] : List (LinIneq n)), li.holdsOn x } = Set.univ := by
      ext x; simp
    rw [this]
    exact IsRealAddDefinable.univ n
  | cons li rest ih =>
    have : { x : Fin n → ℝ | ∀ c ∈ li :: rest, c.holdsOn x } =
        { x | li.holdsOn x } ∩ { x | ∀ c ∈ rest, c.holdsOn x } := by
      ext x; simp
    rw [this]
    exact (linIneq_realAddDefinable li).inter ih

private theorem boundedFormula_real_isFinitePolyhedralUnion {n m : ℕ}
    (φ : addOrderLang.BoundedFormula (Fin n) m) :
    IsFinitePolyhedralUnion
      { w : Fin (n + m) → ℝ |
        φ.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } := by
  induction φ with
  | @falsum m =>
    convert IsFinitePolyhedralUnion.empty (n + m) using 1
    ext w
    simp [BoundedFormula.Realize]
  | @equal m t₁ t₂ =>
    rcases addOrder_term_realize_real t₁ with ⟨k₁, u₁, h₁⟩
    rcases addOrder_term_realize_real t₂ with ⟨k₂, u₂, h₂⟩
    have hpoly : IsPolyhedralConvex
        { w : Fin (n + m) → ℝ |
          (t₁.bdEqual t₂).Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } := by
      rw [isPolyhedralConvex_iff]
      let α : Fin (n + m) → ℚ := Fin.addCases
        (fun i ↦ (u₁ (Sum.inl i) : ℚ) - (u₂ (Sum.inl i) : ℚ))
        (fun j ↦ (u₁ (Sum.inr j) : ℚ) - (u₂ (Sum.inr j) : ℚ))
      refine ⟨[⟨α, .eq, (k₂ : ℚ) - (k₁ : ℚ)⟩], ?_⟩
      ext w
      simp only [Set.mem_ofPred_eq, BoundedFormula.realize_bdEqual, h₁, h₂,
        mem_polyhedralSolutionSet_iff, List.mem_singleton, forall_eq,
        LinConstraint.holds_iff, CmpOp.eval_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      have hsum :
          ∑ p : Fin (n + m), (α p : ℝ) * w p =
            (∑ i : Fin n, (u₁ (Sum.inl i) : ℝ) * w (Fin.castAdd m i) +
             ∑ j : Fin m, (u₁ (Sum.inr j) : ℝ) * w (Fin.natAdd n j)) -
            (∑ i : Fin n, (u₂ (Sum.inl i) : ℝ) * w (Fin.castAdd m i) +
             ∑ j : Fin m, (u₂ (Sum.inr j) : ℝ) * w (Fin.natAdd n j)) := by
        rw [Fin.sum_univ_add]
        simp only [α, Fin.addCases_left, Fin.addCases_right, Rat.cast_sub, Rat.cast_natCast,
          sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hsum]
      push_cast
      constructor <;> intro h <;> linarith
    exact hpoly.isFinitePolyhedralUnion
  | @rel m l R ts =>
    cases R with
    | le =>
      rcases addOrder_term_realize_real (ts 0) with ⟨k₁, u₁, h₁⟩
      rcases addOrder_term_realize_real (ts 1) with ⟨k₂, u₂, h₂⟩
      have hpoly : IsPolyhedralConvex
          { w : Fin (n + m) → ℝ |
            (BoundedFormula.rel (L := addOrderLang) Language.orderRel.le ts).Realize
              (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } := by
        rw [isPolyhedralConvex_iff]
        let α : Fin (n + m) → ℚ := Fin.addCases
          (fun i ↦ (u₁ (Sum.inl i) : ℚ) - (u₂ (Sum.inl i) : ℚ))
          (fun j ↦ (u₁ (Sum.inr j) : ℚ) - (u₂ (Sum.inr j) : ℚ))
        refine ⟨[⟨α, .le, (k₂ : ℚ) - (k₁ : ℚ)⟩], ?_⟩
        ext w
        simp only [Set.mem_ofPred_eq, realize_addOrderRel_le_real, h₁, h₂,
          mem_polyhedralSolutionSet_iff, List.mem_singleton, forall_eq,
          LinConstraint.holds_iff, CmpOp.eval_le, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        have hsum :
            ∑ p : Fin (n + m), (α p : ℝ) * w p =
              (∑ i : Fin n, (u₁ (Sum.inl i) : ℝ) * w (Fin.castAdd m i) +
               ∑ j : Fin m, (u₁ (Sum.inr j) : ℝ) * w (Fin.natAdd n j)) -
              (∑ i : Fin n, (u₂ (Sum.inl i) : ℝ) * w (Fin.castAdd m i) +
               ∑ j : Fin m, (u₂ (Sum.inr j) : ℝ) * w (Fin.natAdd n j)) := by
          rw [Fin.sum_univ_add]
          simp only [α, Fin.addCases_left, Fin.addCases_right, Rat.cast_sub, Rat.cast_natCast,
            sub_mul, Finset.sum_sub_distrib]
          ring
        rw [hsum]
        push_cast
        constructor <;> intro h <;> linarith
      exact hpoly.isFinitePolyhedralUnion
  | @imp m φ₁ φ₂ ih₁ ih₂ =>
    have heq :
        { w : Fin (n + m) → ℝ |
          (φ₁.imp φ₂).Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } =
        { w : Fin (n + m) → ℝ |
          φ₁.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) }ᶜ ∪
        { w : Fin (n + m) → ℝ |
          φ₂.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } := by
      ext w
      simp [imp_iff_not_or]
    rw [heq]
    exact ih₁.compl.union ih₂
  | @all m φ ih =>
    have heq :
        { w : Fin (n + m) → ℝ |
          φ.all.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } =
        (removeCoord (Fin.last (n + m))
          { w : Fin (n + m + 1) → ℝ |
            φ.Realize (fun i ↦ w (Fin.castAdd (m + 1) i)) (fun j ↦ w (Fin.natAdd n j)) }ᶜ)ᶜ := by
      ext w
      simp only [Set.mem_ofPred_eq, BoundedFormula.realize_all, Set.mem_compl_iff,
        mem_removeCoord_iff, not_exists, not_not]
      refine forall_congr' fun r ↦ ?_
      have hleft :
          (fun i : Fin n ↦
            (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (n + m)) r w) (Fin.castAdd (m + 1) i)) =
          (fun i : Fin n ↦ w (Fin.castAdd m i)) := by
        ext i
        have hlt : (Fin.castAdd (m + 1) i : Fin (n + m + 1)) =
            (Fin.last (n + m)).succAbove (Fin.castAdd m i) := by
          ext; simp [Fin.succAbove_last]
        rw [hlt, Fin.insertNth_apply_succAbove]
      have hright :
          (fun j : Fin (m + 1) ↦
            (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (n + m)) r w) (Fin.natAdd n j)) =
          Fin.snoc (fun j : Fin m ↦ w (Fin.natAdd n j)) r := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have heql : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := by ext; simp
          rw [heql, Fin.insertNth_apply_same, Fin.snoc_last]
        · have heqc : Fin.natAdd n j'.castSucc =
              (Fin.last (n + m)).succAbove (Fin.natAdd n j') := by
            ext; simp [Fin.succAbove_last]
          rw [heqc, Fin.insertNth_apply_succAbove, Fin.snoc_castSucc]
      rw [hleft, hright]
    rw [heq]
    exact (ih.compl.removeCoord (Fin.last (n + m))).compl

/-- **Real additive definability theorem (Section 3.1, `main.tex:324-326`).**
A subset of `ℝ^n` is definable in `FO(ℝ, +, ≤)` if and only if it is a finite union of
`ℚ`-polyhedral convex sets. -/
theorem realAddDefinable_iff_finite_union_polyhedral {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsRealAddDefinable S ↔ IsFinitePolyhedralUnion S := by
  constructor
  · intro hS
    rw [isRealAddDefinable_iff, Set.empty_definable_iff] at hS
    rcases hS with ⟨φ, rfl⟩
    have h := boundedFormula_real_isFinitePolyhedralUnion φ
    have heq :
        Set.ofPred φ.Realize =
        { w : Fin n → ℝ | BoundedFormula.Realize φ
            (fun i ↦ w (Fin.castAdd 0 i)) (fun j ↦ w (Fin.natAdd n j)) } := by
      ext x
      simp only [Set.mem_ofPred_eq, Formula.Realize]
      have h1 : (fun i : Fin n ↦ x (Fin.castAdd 0 i)) = x := by ext i; rfl
      rw [h1]
      exact Iff.of_eq (congr_arg (BoundedFormula.Realize φ x) (Subsingleton.elim _ _))
    exact heq.symm ▸ h
  · rintro ⟨Cs, hfin, hP, rfl⟩
    induction Cs, hfin using Set.Finite.induction_on with
    | empty =>
      rw [Set.sUnion_empty]
      exact IsRealAddDefinable.empty n
    | insert C Cs' ih =>
      simp_rw [Set.mem_insert_iff, forall_eq_or_imp] at hP
      rw [Set.sUnion_insert]
      exact (hP.1.realAddDefinable).union (ih hP.2)

end Papers.arxiv_2607_05701
