module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmett Lennen, "Dimension bounds for
   relative character varieties on the projective line with three punctures $G=GL(r), O(r),
   Sp(r)$", arXiv:2602.16877, https://arxiv.org/abs/2602.16877. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2602_16877.QuadColumn
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_16877.GLBound

/-!
# Quadratic Bound Reductions (`sec/4_quadbound.tex`, Subsection 4.2)

Formalizes Subsection 4.2 of `sec/4_quadbound.tex`:
* The four extremal configurations achieving $\Delta = r/3 - 12$ (`exMinCase1`..`exMinCase4`,
  `exMinCases_dim`), together with `IsExMinCase`, verifying both membership and exact
  type-assignment characterization up to `elimM`/`swapEF`.
* Ordered-configuration negative-column corollaries (`ordered_col0_neg_colDim`,
  `ordered_col1_colDim_ge`, `ordered_col2_colDim_ge`).
* Near-quotient reductions for $r \ge 48$ and $\Delta \le r/3 - 12$ (`lem_q1c1res`,
  `lem_q2c2res`, `prop_nnpair`).
* Reusable partition-dominance and small-tail column-dimension frontier helpers for Section 5.

## Source correspondence

* `sec/4_quadbound.tex` (`lem_negcol` corollaries, `ex_mincases`, `lem_q1c1res`,
  `lem_q2c2res`, `prop_nnpair`).
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

* `sec/4_quadbound.tex` (`lem_q2c2res`): the proof writes $r \ge 2q_2 + 2$ from
  $q_1 \le r/2 + 1$ (a sign typo for $r \ge 2q_2 - 2$), which still contradicts $r \le 3q_2/2$
  for $q_2 > 4$ and leaves the statement intact.
-/

public section

namespace Papers.arxiv_2602_16877

/-! ### Extremal quadratic configurations (`ex_mincases`) -/

private def mkExMinConfig {t : ℕ} (ht : 2 ≤ t) (ε : ℤˣ)
    (e₂ f₂ : Multiset ℕ) (he : ∀ x ∈ e₂, 0 < x) (hf : ∀ x ∈ f₂, 0 < x)
    (hsum : e₂.sum + f₂.sum = 6 * t) (hle : ∀ x ∈ e₂ + f₂, x ≤ t) :
    QuadConfig (6 * t) where
  eps := ε
  q := ![3 * t, 2 * t, t]
  q_pos i := by fin_cases i <;> dsimp <;> omega
  q_sum := by dsimp; omega
  col := ![
    ⟨if ε = 1 then {3 * t, 3 * t} else {3 * t},
     if ε = 1 then 0 else {3 * t}, 0,
     fun x hx => by split_ifs at hx <;> simp at hx <;> omega,
     fun x hx => by split_ifs at hx <;> simp at hx; omega,
     by simp,
     by split_ifs <;> (simp; omega)⟩,
    ⟨{2 * t, 2 * t, 2 * t}, 0, 0,
     fun x hx => by simp at hx; omega, by simp, by simp,
     by simp [Multiset.insert_eq_cons]; omega⟩,
    ⟨e₂, f₂, 0, he, hf, by simp, by simpa using hsum⟩]
  part_le i x hx := by
    fin_cases i
    · simp only [QuadColumn.toPartition_parts] at hx
      split_ifs at hx <;> simp at hx <;> dsimp <;> omega
    · simp only [QuadColumn.toPartition_parts] at hx
      simp [Multiset.insert_eq_cons] at hx; dsimp; omega
    · simp only [QuadColumn.toPartition_parts] at hx
      simpa using hle x (by simpa using hx)

/-- First extremal configuration family from `ex_mincases` ($\varepsilon = -1$,
third column $(t^e, t^e, t^e, t^e, t^e, (t-2)^e, 2^e)$ where $r = 6t, t \ge 4$). -/
def exMinCase1 {t : ℕ} (ht : 4 ≤ t) : QuadConfig (6 * t) :=
  mkExMinConfig (by omega) (-1) {t, t, t, t, t, t - 2, 2} 0
    (fun x hx => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with h | h | h | h | h | h | h <;> omega)
    (by simp) (by simp [Multiset.insert_eq_cons]; omega)
    (fun x hx => by
      simp only [add_zero, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hx
      rcases hx with h | h | h | h | h | h | h <;> omega)

/-- Second extremal configuration family from `ex_mincases` ($\varepsilon = 1$,
third column $(t^e, t^e, t^e, t^e, t^e, (t-2)^f, 2^e)$ where $r = 6t, t \ge 4$). -/
def exMinCase2 {t : ℕ} (ht : 4 ≤ t) : QuadConfig (6 * t) :=
  mkExMinConfig (by omega) 1 {t, t, t, t, t, 2} {t - 2}
    (fun x hx => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with h | h | h | h | h | h <;> omega)
    (fun x hx => by simp at hx; omega) (by simp [Multiset.insert_eq_cons]; omega)
    (fun x hx => by
      simp only [Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hx
      rcases hx with (h | h | h | h | h | h) | h <;> omega)

/-- Third extremal configuration family from `ex_mincases` ($\varepsilon = -1$,
third column $(t^e, t^e, t^e, t^e, t^e, (t-3)^f, 3^e)$ where $r = 6t, t \ge 4$). -/
def exMinCase3 {t : ℕ} (ht : 4 ≤ t) : QuadConfig (6 * t) :=
  mkExMinConfig (by omega) (-1) {t, t, t, t, t, 3} {t - 3}
    (fun x hx => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with h | h | h | h | h | h <;> omega)
    (fun x hx => by simp at hx; omega) (by simp [Multiset.insert_eq_cons]; omega)
    (fun x hx => by
      simp only [Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hx
      rcases hx with (h | h | h | h | h | h) | h <;> omega)

/-- Fourth extremal configuration family from `ex_mincases` ($\varepsilon = 1$,
third column $(t^e, t^e, t^e, t^e, t^e, (t-3)^e, 3^e)$ where $r = 6t, t \ge 6$ so that
$t - 3 \ge 3$ and the alternating sum yields $l_3 = t - 6$). -/
def exMinCase4 {t : ℕ} (ht : 6 ≤ t) : QuadConfig (6 * t) :=
  mkExMinConfig (by omega) 1 {t, t, t, t, t, t - 3, 3} 0
    (fun x hx => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with h | h | h | h | h | h | h <;> omega)
    (by simp) (by simp [Multiset.insert_eq_cons]; omega)
    (fun x hx => by
      simp only [add_zero, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hx
      rcases hx with h | h | h | h | h | h | h <;> omega)

private theorem exMinConfig_box_col01 {t : ℕ} (ht : 2 ≤ t) (ε : ℤˣ) (e₂ f₂ : Multiset ℕ)
    (he : ∀ x ∈ e₂, 0 < x) (hf : ∀ x ∈ f₂, 0 < x)
    (hsum : e₂.sum + f₂.sum = 6 * t) (hle : ∀ x ∈ e₂ + f₂, x ≤ t) :
    let c := mkExMinConfig ht ε e₂ f₂ he hf hsum hle
    c.colDim 0 = -(3 * (t : ℤ)) ∧ c.colDim 1 = 0 ∧
      c.colBoxDim 2 = ((6 * t : ℕ) : ℤ) * (t : ℤ) -
        (((Multiset.map (fun x : ℕ => x ^ 2) (e₂ + f₂)).sum : ℕ) : ℤ) ∧
      c.colLinCorr 2 = (t : ℤ) - multisetAltSum e₂ - multisetAltSum f₂ := by
  intro c
  have hb0 : c.colBoxDim 0 = 0 := by
    simp only [c, mkExMinConfig, QuadConfig.colBoxDim_def, QuadColumn.boxDim_def,
      sumSqParts_def, QuadColumn.toPartition_parts, Matrix.cons_val_zero, add_zero]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp [Multiset.insert_eq_cons]; ring
    · simp [show (-1 : ℤˣ) ≠ 1 by decide]; ring
  have hb1 : c.colBoxDim 1 = 0 := by
    simp only [c, mkExMinConfig, QuadConfig.colBoxDim_def, QuadColumn.boxDim_def,
      sumSqParts_def, QuadColumn.toPartition_parts, Matrix.cons_val_one, Matrix.cons_val_zero,
      add_zero]
    simp [Multiset.insert_eq_cons]; ring
  have hl0 : c.colLinCorr 0 = (ε : ℤ) * (3 * (t : ℤ)) := by
    simp only [c, mkExMinConfig, QuadConfig.colLinCorr_def, QuadColumn.linCorr_def,
      Matrix.cons_val_zero]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [Units.val_one, one_mul, ↓reduceIte, multisetAltSum_zero, sub_zero]
      have hpair : ({3 * t, 3 * t} : Multiset ℕ) = 0 + {3 * t, 3 * t} := by simp
      rw [hpair, multisetAltSum_add_pair, multisetAltSum_zero]; push_cast; ring
    · simp only [Units.val_neg, Units.val_one, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte,
        multisetAltSum_singleton]
      push_cast; ring
  have hl1 : c.colLinCorr 1 = 0 := by
    simp only [c, mkExMinConfig, QuadConfig.colLinCorr_def, QuadColumn.linCorr_def,
      Matrix.cons_val_one, Matrix.cons_val_zero, multisetAltSum_zero, sub_zero]
    have hpair : ({2 * t, 2 * t, 2 * t} : Multiset ℕ) = {2 * t} + {2 * t, 2 * t} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    rw [hpair, multisetAltSum_add_pair, multisetAltSum_singleton]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [QuadConfig.colDim_def, QuadColumn.dim_def, ← QuadConfig.colBoxDim_def,
      ← QuadConfig.colLinCorr_def, hb0, hl0]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [c, mkExMinConfig]
  · rw [QuadConfig.colDim_def, QuadColumn.dim_def, ← QuadConfig.colBoxDim_def,
      ← QuadConfig.colLinCorr_def, hb1, hl1]; simp
  · simp only [c, mkExMinConfig, QuadConfig.colBoxDim_def, QuadColumn.boxDim_def,
      sumSqParts_def, QuadColumn.toPartition_parts, Matrix.cons_val, add_zero]
  · simp only [c, mkExMinConfig, QuadConfig.colLinCorr_def, QuadColumn.linCorr_def,
      Matrix.cons_val]

private theorem exMinCase_dim_of_col2 {t : ℕ} (ht : 2 ≤ t) (ε : ℤˣ) (e₂ f₂ : Multiset ℕ)
    (he : ∀ x ∈ e₂, 0 < x) (hf : ∀ x ∈ f₂, 0 < x)
    (hsum : e₂.sum + f₂.sum = 6 * t) (hle : ∀ x ∈ e₂ + f₂, x ≤ t)
    (hcol2 : (((6 * t : ℕ) : ℤ) * (t : ℤ) -
        (((Multiset.map (fun x : ℕ => x ^ 2) (e₂ + f₂)).sum : ℕ) : ℤ)) -
      (ε : ℤ) * ((t : ℤ) - multisetAltSum e₂ - multisetAltSum f₂) = 5 * (t : ℤ) - 12) :
    let c := mkExMinConfig ht ε e₂ f₂ he hf hsum hle
    c.colDim 0 = -(3 * (t : ℤ)) ∧ c.colDim 1 = 0 ∧
      c.colDim 2 = 5 * (t : ℤ) - 12 ∧ c.dim = 2 * (t : ℤ) - 12 := by
  intro c
  obtain ⟨hd0, hd1, hb2, hl2⟩ := exMinConfig_box_col01 ht ε e₂ f₂ he hf hsum hle
  have hd2 : c.colDim 2 = 5 * (t : ℤ) - 12 := by
    rw [QuadConfig.colDim_def, QuadColumn.dim_def, ← QuadConfig.colBoxDim_def,
      ← QuadConfig.colLinCorr_def, hb2, hl2]; exact hcol2
  exact ⟨hd0, hd1, hd2, by rw [QuadConfig.dim_eq_sum_colDim, hd0, hd1, hd2]; ring⟩

private theorem exMinCase_col2_alt5 {t : ℕ} (s : Multiset ℕ) (hs : ∀ x ∈ s, x ≤ t) :
    multisetAltSum ({t, t, t, t, t} + s) = (t : ℤ) - multisetAltSum s := by
  have hsplit : ({t, t, t, t, t} + s : Multiset ℕ) = (t ::ₘ s) + {t, t} + {t, t} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  rw [hsplit, multisetAltSum_add_dup, multisetAltSum_cons_of_ge hs]

private theorem exMinCase1_col2_eq {t : ℕ} (ht : 4 ≤ t) :
    (((6 * t : ℕ) : ℤ) * (t : ℤ) -
      (((Multiset.map (fun x : ℕ => x ^ 2) ({t, t, t, t, t, t - 2, 2} + 0)).sum : ℕ) : ℤ)) -
    ((-1 : ℤˣ) : ℤ) * ((t : ℤ) - multisetAltSum {t, t, t, t, t, t - 2, 2} - multisetAltSum 0) =
      5 * (t : ℤ) - 12 := by
  have hsp : ({t, t, t, t, t, t - 2, 2} : Multiset ℕ) = {t, t, t, t, t} + {t - 2, 2} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have ha : multisetAltSum ({t, t, t, t, t, t - 2, 2} : Multiset ℕ) = 4 := by
    rw [hsp, exMinCase_col2_alt5 _ (fun x hx => by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega),
      show ({t - 2, 2} : Multiset ℕ) = (t - 2) ::ₘ {2} by simp,
      multisetAltSum_cons_of_ge (fun x hx => by simp at hx; omega),
      multisetAltSum_singleton, Nat.cast_sub (by omega : 2 ≤ t)]; ring
  rw [ha, multisetAltSum_zero]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Multiset.insert_eq_cons, Multiset.add_zero,
    Multiset.map_cons, Multiset.map_singleton, Nat.reducePow, Multiset.sum_cons,
    Multiset.sum_singleton, Nat.cast_add, Nat.cast_pow, Units.val_neg, Units.val_one,
    Int.reduceNeg, sub_zero, neg_mul, one_mul, neg_sub, Nat.cast_sub (by omega : 2 ≤ t)]
  ring

private theorem exMinCase2_col2_eq {t : ℕ} (ht : 4 ≤ t) :
    (((6 * t : ℕ) : ℤ) * (t : ℤ) -
      (((Multiset.map (fun x : ℕ => x ^ 2) ({t, t, t, t, t, 2} + {t - 2})).sum : ℕ) : ℤ)) -
    ((1 : ℤˣ) : ℤ) * ((t : ℤ) - multisetAltSum {t, t, t, t, t, 2} - multisetAltSum {t - 2}) =
      5 * (t : ℤ) - 12 := by
  have hsp : ({t, t, t, t, t, 2} : Multiset ℕ) = {t, t, t, t, t} + {2} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have ha : multisetAltSum ({t, t, t, t, t, 2} : Multiset ℕ) = (t : ℤ) - 2 := by
    rw [hsp, exMinCase_col2_alt5 _ (fun x hx => by simp at hx; omega), multisetAltSum_singleton]
    ring
  rw [ha, multisetAltSum_singleton]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Multiset.insert_eq_cons, Multiset.cons_add,
    Multiset.singleton_add, Multiset.map_cons, Nat.reducePow, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_add, Nat.cast_pow, Units.val_one,
    sub_sub_cancel, one_mul, Nat.cast_sub (by omega : 2 ≤ t)]
  ring

private theorem exMinCase3_col2_eq {t : ℕ} (ht : 4 ≤ t) :
    (((6 * t : ℕ) : ℤ) * (t : ℤ) -
      (((Multiset.map (fun x : ℕ => x ^ 2) ({t, t, t, t, t, 3} + {t - 3})).sum : ℕ) : ℤ)) -
    ((-1 : ℤˣ) : ℤ) * ((t : ℤ) - multisetAltSum {t, t, t, t, t, 3} - multisetAltSum {t - 3}) =
      5 * (t : ℤ) - 12 := by
  have hsp : ({t, t, t, t, t, 3} : Multiset ℕ) = {t, t, t, t, t} + {3} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have ha : multisetAltSum ({t, t, t, t, t, 3} : Multiset ℕ) = (t : ℤ) - 3 := by
    rw [hsp, exMinCase_col2_alt5 _ (fun x hx => by simp at hx; omega), multisetAltSum_singleton]
    ring
  rw [ha, multisetAltSum_singleton]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Multiset.insert_eq_cons, Multiset.cons_add,
    Multiset.singleton_add, Multiset.map_cons, Nat.reducePow, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_add, Nat.cast_pow, Units.val_neg,
    Units.val_one, Int.reduceNeg, sub_sub_cancel, neg_mul, one_mul, neg_sub,
    Nat.cast_sub (by omega : 3 ≤ t)]
  ring

private theorem exMinCase4_col2_eq {t : ℕ} (ht : 6 ≤ t) :
    (((6 * t : ℕ) : ℤ) * (t : ℤ) -
      (((Multiset.map (fun x : ℕ => x ^ 2) ({t, t, t, t, t, t - 3, 3} + 0)).sum : ℕ) : ℤ)) -
    ((1 : ℤˣ) : ℤ) * ((t : ℤ) - multisetAltSum {t, t, t, t, t, t - 3, 3} - multisetAltSum 0) =
      5 * (t : ℤ) - 12 := by
  have hsp : ({t, t, t, t, t, t - 3, 3} : Multiset ℕ) = {t, t, t, t, t} + {t - 3, 3} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have ha : multisetAltSum ({t, t, t, t, t, t - 3, 3} : Multiset ℕ) = 6 := by
    rw [hsp, exMinCase_col2_alt5 _ (fun x hx => by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega),
      show ({t - 3, 3} : Multiset ℕ) = (t - 3) ::ₘ {3} by simp,
      multisetAltSum_cons_of_ge (fun x hx => by simp at hx; omega),
      multisetAltSum_singleton, Nat.cast_sub (by omega : 3 ≤ t)]; ring
  rw [ha, multisetAltSum_zero]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Multiset.insert_eq_cons, Multiset.add_zero,
    Multiset.map_cons, Multiset.map_singleton, Nat.reducePow, Multiset.sum_cons,
    Multiset.sum_singleton, Nat.cast_add, Nat.cast_pow, Units.val_one, sub_zero, one_mul,
    Nat.cast_sub (by omega : 3 ≤ t)]
  ring

/-- Exact column and total dimensions of `exMinCase1`..`exMinCase4` (`ex_mincases`, $r = 6t$,
$t \ge 6$ so all four families have $q_3 - 3 \ge 3$ and achieve $\Delta_3 = 5r/6 - 12$):
$\Delta_1 = -r/2$, $\Delta_2 = 0$, $\Delta_3 = 5r/6 - 12$, and $\Delta = r/3 - 12$. -/
theorem exMinCases_dim {t : ℕ} (ht : 6 ≤ t) :
    (exMinCase1 (by omega : 4 ≤ t)).colDim 0 = -(3 * (t : ℤ)) ∧
      (exMinCase1 (by omega : 4 ≤ t)).colDim 1 = 0 ∧
      (exMinCase1 (by omega : 4 ≤ t)).colDim 2 = 5 * (t : ℤ) - 12 ∧
      (exMinCase1 (by omega : 4 ≤ t)).dim = 2 * (t : ℤ) - 12 ∧
    (exMinCase2 (by omega : 4 ≤ t)).colDim 0 = -(3 * (t : ℤ)) ∧
      (exMinCase2 (by omega : 4 ≤ t)).colDim 1 = 0 ∧
      (exMinCase2 (by omega : 4 ≤ t)).colDim 2 = 5 * (t : ℤ) - 12 ∧
      (exMinCase2 (by omega : 4 ≤ t)).dim = 2 * (t : ℤ) - 12 ∧
    (exMinCase3 (by omega : 4 ≤ t)).colDim 0 = -(3 * (t : ℤ)) ∧
      (exMinCase3 (by omega : 4 ≤ t)).colDim 1 = 0 ∧
      (exMinCase3 (by omega : 4 ≤ t)).colDim 2 = 5 * (t : ℤ) - 12 ∧
      (exMinCase3 (by omega : 4 ≤ t)).dim = 2 * (t : ℤ) - 12 ∧
    (exMinCase4 ht).colDim 0 = -(3 * (t : ℤ)) ∧ (exMinCase4 ht).colDim 1 = 0 ∧
      (exMinCase4 ht).colDim 2 = 5 * (t : ℤ) - 12 ∧ (exMinCase4 ht).dim = 2 * (t : ℤ) - 12 := by
  have h1 : (exMinCase1 (by omega : 4 ≤ t)).colDim 0 = -(3 * (t : ℤ)) ∧
      (exMinCase1 (by omega : 4 ≤ t)).colDim 1 = 0 ∧
      (exMinCase1 (by omega : 4 ≤ t)).colDim 2 = 5 * (t : ℤ) - 12 ∧
      (exMinCase1 (by omega : 4 ≤ t)).dim = 2 * (t : ℤ) - 12 :=
    exMinCase_dim_of_col2 _ _ _ _ _ _ _ _ (exMinCase1_col2_eq (by omega : 4 ≤ t))
  have h2 : (exMinCase2 (by omega : 4 ≤ t)).colDim 0 = -(3 * (t : ℤ)) ∧
      (exMinCase2 (by omega : 4 ≤ t)).colDim 1 = 0 ∧
      (exMinCase2 (by omega : 4 ≤ t)).colDim 2 = 5 * (t : ℤ) - 12 ∧
      (exMinCase2 (by omega : 4 ≤ t)).dim = 2 * (t : ℤ) - 12 :=
    exMinCase_dim_of_col2 _ _ _ _ _ _ _ _ (exMinCase2_col2_eq (by omega : 4 ≤ t))
  have h3 : (exMinCase3 (by omega : 4 ≤ t)).colDim 0 = -(3 * (t : ℤ)) ∧
      (exMinCase3 (by omega : 4 ≤ t)).colDim 1 = 0 ∧
      (exMinCase3 (by omega : 4 ≤ t)).colDim 2 = 5 * (t : ℤ) - 12 ∧
      (exMinCase3 (by omega : 4 ≤ t)).dim = 2 * (t : ℤ) - 12 :=
    exMinCase_dim_of_col2 _ _ _ _ _ _ _ _ (exMinCase3_col2_eq (by omega : 4 ≤ t))
  have h4 : (exMinCase4 ht).colDim 0 = -(3 * (t : ℤ)) ∧ (exMinCase4 ht).colDim 1 = 0 ∧
      (exMinCase4 ht).colDim 2 = 5 * (t : ℤ) - 12 ∧ (exMinCase4 ht).dim = 2 * (t : ℤ) - 12 :=
    exMinCase_dim_of_col2 _ _ _ _ _ _ _ _ (exMinCase4_col2_eq ht)
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩

/-- Predicate characterizing the extremal family `ex_mincases` of ordered `QuadConfig r`:
$6 \mid r$ with $r \ge 24$, column widths $(r/2, r/3, r/6)$, column partitions
$(r/2, r/2)$, $(r/3, r/3, r/3)$, and either $(r/6, \dots, r/6, r/6 - 2, 2)$ or
$(r/6, \dots, r/6, r/6 - 3, 3)$, and column dimensions $(-r/2, 0, 5r/6 - 12)$. -/
def IsExMinCase {r : ℕ} (c : QuadConfig r) : Prop :=
  6 ∣ r ∧ 24 ≤ r ∧ c.IsOrdered ∧
    c.q 0 = r / 2 ∧ c.q 1 = r / 3 ∧ c.q 2 = r / 6 ∧
    (c.col 0).toPartition.parts = {r / 2, r / 2} ∧
    (c.col 1).toPartition.parts = Multiset.replicate 3 (r / 3) ∧
    ((c.col 2).toPartition.parts = Multiset.replicate 5 (r / 6) + {r / 6 - 2, 2} ∨
     (c.col 2).toPartition.parts = Multiset.replicate 5 (r / 6) + {r / 6 - 3, 3}) ∧
    c.colDim 0 = -((r / 2 : ℕ) : ℤ) ∧ c.colDim 1 = 0 ∧
    c.colDim 2 = 5 * ((r / 6 : ℕ) : ℤ) - 12

@[simp]
theorem isExMinCase_iff {r : ℕ} (c : QuadConfig r) :
    IsExMinCase c ↔ 6 ∣ r ∧ 24 ≤ r ∧ c.IsOrdered ∧
      c.q 0 = r / 2 ∧ c.q 1 = r / 3 ∧ c.q 2 = r / 6 ∧
      (c.col 0).toPartition.parts = {r / 2, r / 2} ∧
      (c.col 1).toPartition.parts = Multiset.replicate 3 (r / 3) ∧
      ((c.col 2).toPartition.parts = Multiset.replicate 5 (r / 6) + {r / 6 - 2, 2} ∨
       (c.col 2).toPartition.parts = Multiset.replicate 5 (r / 6) + {r / 6 - 3, 3}) ∧
      c.colDim 0 = -((r / 2 : ℕ) : ℤ) ∧ c.colDim 1 = 0 ∧
      c.colDim 2 = 5 * ((r / 6 : ℕ) : ℤ) - 12 :=
  Iff.rfl

/-- Any configuration satisfying `IsExMinCase` has total dimension $r/3 - 12$
(specifically $3 \Delta = r - 36$). -/
theorem IsExMinCase.dim_eq {r : ℕ} {c : QuadConfig r} (hc : IsExMinCase c) :
    3 * c.dim = (r : ℤ) - 36 ∧ c.dim = 2 * ((r / 6 : ℕ) : ℤ) - 12 := by
  rcases hc with ⟨⟨t, rfl⟩, _, _, _, _, _, _, _, _, hd0, hd1, hd2⟩
  have hsum : c.dim = c.colDim 0 + c.colDim 1 + c.colDim 2 := c.dim_eq_sum_colDim
  rw [hd0, hd1, hd2] at hsum
  have h6 : 6 * t / 6 = t := by omega
  have h2 : 6 * t / 2 = 3 * t := by omega
  rw [h6, h2] at hsum
  push_cast at hsum ⊢
  exact ⟨by linarith, by linarith⟩

private theorem mkExMinConfig_isExMinCase {t : ℕ} (ht : 4 ≤ t) (ε : ℤˣ) (e₂ f₂ : Multiset ℕ)
    (he : ∀ x ∈ e₂, 0 < x) (hf : ∀ x ∈ f₂, 0 < x)
    (hsum : e₂.sum + f₂.sum = 6 * t) (hle : ∀ x ∈ e₂ + f₂, x ≤ t)
    (hp2 : e₂ + f₂ = Multiset.replicate 5 t + {t - 2, 2} ∨
           e₂ + f₂ = Multiset.replicate 5 t + {t - 3, 3})
    (hcol2 : (((6 * t : ℕ) : ℤ) * (t : ℤ) -
        (((Multiset.map (fun x : ℕ => x ^ 2) (e₂ + f₂)).sum : ℕ) : ℤ)) -
      (ε : ℤ) * ((t : ℤ) - multisetAltSum e₂ - multisetAltSum f₂) = 5 * (t : ℤ) - 12) :
    IsExMinCase (mkExMinConfig (by omega) ε e₂ f₂ he hf hsum hle) := by
  obtain ⟨hd0, hd1, hd2, _⟩ := exMinCase_dim_of_col2 (by omega) ε e₂ f₂ he hf hsum hle hcol2
  refine ⟨⟨t, rfl⟩, by omega,
    (QuadConfig.isOrdered_iff _).mpr ⟨by dsimp [mkExMinConfig]; omega,
      by dsimp [mkExMinConfig]; omega⟩,
    by dsimp [mkExMinConfig]; omega, by dsimp [mkExMinConfig]; omega,
    by dsimp [mkExMinConfig]; omega, ?_, ?_, ?_, ?_, hd1, ?_⟩
  · simp only [mkExMinConfig, QuadColumn.toPartition_parts, Matrix.cons_val_zero, add_zero,
      show 6 * t / 2 = 3 * t by omega]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · simp [show (-1 : ℤˣ) ≠ 1 by decide]
  · simp only [mkExMinConfig, QuadColumn.toPartition_parts, Matrix.cons_val_one,
      show 6 * t / 3 = 2 * t by omega, Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.insert_eq_cons]
    abel
  · simp only [mkExMinConfig, QuadColumn.toPartition_parts, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, show 6 * t / 6 = t by omega]
    exact hp2
  · rw [hd0, show 6 * t / 2 = 3 * t by omega]; push_cast; ring
  · rw [hd2, show 6 * t / 6 = t by omega]

theorem exMinCase1_isExMinCase {t : ℕ} (ht : 4 ≤ t) : IsExMinCase (exMinCase1 ht) :=
  mkExMinConfig_isExMinCase ht _ _ _ _ _ _ _
    (Or.inl (by
      simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.insert_eq_cons,
        ← Multiset.singleton_add]; abel))
    (exMinCase1_col2_eq ht)

theorem exMinCase2_isExMinCase {t : ℕ} (ht : 4 ≤ t) : IsExMinCase (exMinCase2 ht) :=
  mkExMinConfig_isExMinCase ht _ _ _ _ _ _ _
    (Or.inl (by
      simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.insert_eq_cons,
        ← Multiset.singleton_add]; abel))
    (exMinCase2_col2_eq ht)

theorem exMinCase3_isExMinCase {t : ℕ} (ht : 4 ≤ t) : IsExMinCase (exMinCase3 ht) :=
  mkExMinConfig_isExMinCase ht _ _ _ _ _ _ _
    (Or.inr (by
      simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.insert_eq_cons,
        ← Multiset.singleton_add]; abel))
    (exMinCase3_col2_eq ht)

theorem exMinCase4_isExMinCase {t : ℕ} (ht : 6 ≤ t) : IsExMinCase (exMinCase4 ht) :=
  mkExMinConfig_isExMinCase (by omega) _ _ _ _ _ _ _
    (Or.inr (by
      simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.insert_eq_cons,
        ← Multiset.singleton_add]; abel))
    (exMinCase4_col2_eq ht)

private theorem multiset_pair_split_elimM {a b : ℕ} {e f : Multiset ℕ} (hef : e + f = {a, b}) :
    (e = {a, b} ∧ f = 0) ∨ (e = 0 ∧ f = {a, b}) ∨
      (e = {a} ∧ f = {b}) ∨ (e = {b} ∧ f = {a}) := by
  have hma : a ∈ e + f := by rw [hef]; simp
  rcases Multiset.mem_add.mp hma with ha | ha
  · obtain ⟨e', rfl⟩ := Multiset.exists_cons_of_mem ha
    have hef' : e' + f = {b} := (Multiset.cons_inj_right a).mp (by
      simpa only [Multiset.cons_add, Multiset.insert_eq_cons] using hef)
    have hmb : b ∈ e' + f := by rw [hef']; simp
    rcases Multiset.mem_add.mp hmb with hb | hb
    · obtain ⟨e'', rfl⟩ := Multiset.exists_cons_of_mem hb
      have h0 : e'' + f = 0 := (Multiset.cons_inj_right b).mp (by
        rw [← Multiset.cons_add]; exact hef')
      rcases add_eq_zero.mp h0 with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨f', rfl⟩ := Multiset.exists_cons_of_mem hb
      have h0 : e' + f' = 0 := (Multiset.cons_inj_right b).mp (by
        rw [← Multiset.add_cons]; exact hef')
      rcases add_eq_zero.mp h0 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · obtain ⟨f', rfl⟩ := Multiset.exists_cons_of_mem ha
    have hef' : e + f' = {b} := (Multiset.cons_inj_right a).mp (by
      simpa only [Multiset.add_cons, Multiset.insert_eq_cons] using hef)
    have hmb : b ∈ e + f' := by rw [hef']; simp
    rcases Multiset.mem_add.mp hmb with hb | hb
    · obtain ⟨e', rfl⟩ := Multiset.exists_cons_of_mem hb
      have h0 : e' + f' = 0 := (Multiset.cons_inj_right b).mp (by
        rw [← Multiset.cons_add]; exact hef')
      rcases add_eq_zero.mp h0 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · obtain ⟨f'', rfl⟩ := Multiset.exists_cons_of_mem hb
      have h0 : e + f'' = 0 := (Multiset.cons_inj_right b).mp (by
        rw [← Multiset.add_cons]; exact hef')
      rcases add_eq_zero.mp h0 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Exact type-assignment characterization of `IsExMinCase`: up to eliminating type-$m$ pairs
(`elimM`) and swapping types $e \leftrightarrow f$ (`swapEF`) on columns, every configuration
satisfying `IsExMinCase` has the exact linear corrections and type-assignment patterns of
`exMinCase1`..`exMinCase4`. -/
theorem isExMinCase_type_characterization {r : ℕ} {c : QuadConfig r} (hc : IsExMinCase c) :
    ∃ t : ℕ, 4 ≤ t ∧ r = 6 * t ∧
      (c.eps = 1 ∨ c.eps = -1) ∧
      ((c.elimM.col 0).eParts = {3 * t, 3 * t} ∧ (c.elimM.col 0).fParts = 0 ∧ c.eps = 1 ∨
       (c.elimM.col 0).swapEF.eParts = {3 * t, 3 * t} ∧
         (c.elimM.col 0).swapEF.fParts = 0 ∧ c.eps = 1 ∨
       (c.elimM.col 0).eParts = {3 * t} ∧ (c.elimM.col 0).fParts = {3 * t} ∧ c.eps = -1) ∧
      c.colLinCorr 0 = (c.eps : ℤ) * (3 * (t : ℤ)) ∧
      c.colLinCorr 1 = 0 ∧
      ((c.eps = -1 ∧ (c.col 2).toPartition.parts = Multiset.replicate 5 t + {t - 2, 2} ∧
          c.colLinCorr 2 = (t : ℤ) - 4) ∨
       (c.eps = 1 ∧ (c.col 2).toPartition.parts = Multiset.replicate 5 t + {t - 2, 2} ∧
          c.colLinCorr 2 = -(t : ℤ) + 4) ∨
       (c.eps = -1 ∧ (c.col 2).toPartition.parts = Multiset.replicate 5 t + {t - 3, 3} ∧
          c.colLinCorr 2 = -(t : ℤ) + 6) ∨
       (c.eps = 1 ∧ (c.col 2).toPartition.parts = Multiset.replicate 5 t + {t - 3, 3} ∧
          c.colLinCorr 2 = (t : ℤ) - 6)) := by
  rcases hc with ⟨⟨t, rfl⟩, h24, _, hq0, hq1, hq2, hp0, hp1, hp2, hd0, hd1, hd2⟩
  have ht : 4 ≤ t := by omega
  have h6 : 6 * t / 6 = t := by omega
  have h2 : 6 * t / 2 = 3 * t := by omega
  have h3 : 6 * t / 3 = 2 * t := by omega
  rw [h2] at hq0 hp0 hd0; rw [h3] at hq1 hp1; rw [h6] at hq2 hp2 hd2
  have hb0 : c.colBoxDim 0 = 0 := by
    rw [QuadConfig.colBoxDim_def, hq0,
      QuadColumn.boxDim_eq_columnBoxDim _ (by simpa [hq0] using c.part_le 0),
      columnBoxDim_eq_sum_mul_sub _ (by intro x hx; rw [hp0] at hx; simp at hx; omega), hp0]
    simp
  have hl0 : c.colLinCorr 0 = (c.eps : ℤ) * (3 * (t : ℤ)) := by
    rw [QuadConfig.colDim_def, QuadColumn.dim_def, ← QuadConfig.colBoxDim_def,
      ← QuadConfig.colLinCorr_def, hb0] at hd0
    rcases Int.units_eq_one_or c.eps with hε | hε <;> rw [hε] at hd0 ⊢ <;> simp at hd0 ⊢ <;> omega
  have h0ef : (c.elimM.col 0).eParts + (c.elimM.col 0).fParts = {3 * t, 3 * t} := by
    have h := congrArg Nat.Partition.parts (c.elimM_col_toPartition 0)
    rw [QuadColumn.toPartition_parts, c.elimM_col_mParts, add_zero, add_zero, hp0] at h
    exact h
  have hcol0_cases :
      ((c.elimM.col 0).eParts = {3 * t, 3 * t} ∧ (c.elimM.col 0).fParts = 0 ∧ c.eps = 1) ∨
      ((c.elimM.col 0).swapEF.eParts = {3 * t, 3 * t} ∧
        (c.elimM.col 0).swapEF.fParts = 0 ∧ c.eps = 1) ∨
      ((c.elimM.col 0).eParts = {3 * t} ∧ (c.elimM.col 0).fParts = {3 * t} ∧ c.eps = -1) := by
    have hl0' : (3 * (t : ℤ)) - multisetAltSum (c.elimM.col 0).eParts -
        multisetAltSum (c.elimM.col 0).fParts = (c.eps : ℤ) * (3 * (t : ℤ)) := by
      have hlin : (c.elimM.col 0).linCorr (3 * t) = (c.eps : ℤ) * (3 * (t : ℤ)) := by
        rw [QuadConfig.elimM_col, QuadColumn.elimM_linCorr, ← hq0, ← QuadConfig.colLinCorr_def,
          hl0]
      rw [← hlin, QuadColumn.linCorr_def]; push_cast; rfl
    rcases multiset_pair_split_elimM h0ef with ⟨he, hf⟩ | ⟨he, hf⟩ | ⟨he, hf⟩ | ⟨he, hf⟩
    · rw [he, hf] at hl0'
      have hpair : ({3 * t, 3 * t} : Multiset ℕ) = 0 + {3 * t, 3 * t} := by simp
      rw [hpair, multisetAltSum_add_pair, multisetAltSum_zero] at hl0'
      rcases Int.units_eq_one_or c.eps with hε | hε
      · exact Or.inl ⟨he, hf, hε⟩
      · rw [hε] at hl0'; exfalso; simp at hl0'; omega
    · rw [he, hf] at hl0'
      have hpair : ({3 * t, 3 * t} : Multiset ℕ) = 0 + {3 * t, 3 * t} := by simp
      rw [hpair, multisetAltSum_add_pair, multisetAltSum_zero] at hl0'
      rcases Int.units_eq_one_or c.eps with hε | hε
      · exact Or.inr (Or.inl ⟨by rw [QuadColumn.swapEF_eParts, hf],
          by rw [QuadColumn.swapEF_fParts, he], hε⟩)
      · rw [hε] at hl0'; exfalso; simp at hl0'; omega
    · rw [he, hf, multisetAltSum_singleton] at hl0'
      rcases Int.units_eq_one_or c.eps with hε | hε
      · rw [hε] at hl0'; exfalso; simp at hl0'; omega
      · exact Or.inr (Or.inr ⟨he, hf, hε⟩)
    · rw [he, hf, multisetAltSum_singleton] at hl0'
      rcases Int.units_eq_one_or c.eps with hε | hε
      · rw [hε] at hl0'; exfalso; simp at hl0'; omega
      · exact Or.inr (Or.inr ⟨he, hf, hε⟩)
  have hb1 : c.colBoxDim 1 = 0 := by
    rw [QuadConfig.colBoxDim_def, hq1,
      QuadColumn.boxDim_eq_columnBoxDim _ (by simpa [hq1] using c.part_le 1),
      columnBoxDim_eq_sum_mul_sub _ (by
        intro x hx; rw [hp1] at hx; exact (Multiset.eq_of_mem_replicate hx).le), hp1]
    simp
  have hl1 : c.colLinCorr 1 = 0 := by
    rw [QuadConfig.colDim_def, QuadColumn.dim_def, ← QuadConfig.colBoxDim_def,
      ← QuadConfig.colLinCorr_def, hb1] at hd1
    rcases Int.units_eq_one_or c.eps with hε | hε <;> rw [hε] at hd1 <;> simp at hd1 <;> omega
  refine ⟨t, ht, rfl, Int.units_eq_one_or c.eps, hcol0_cases, hl0, hl1, ?_⟩
  rcases hp2 with hp2a | hp2b
  · have hb2 : c.colBoxDim 2 = 4 * (t : ℤ) - 8 := by
      rw [QuadConfig.colBoxDim_def, hq2,
        QuadColumn.boxDim_eq_columnBoxDim _ (by simpa [hq2] using c.part_le 2),
        columnBoxDim_eq_sum_mul_sub _ (by
          intro x hx; rw [hp2a] at hx; rcases Multiset.mem_add.mp hx with h | h
          · exact (Multiset.eq_of_mem_replicate h).le
          · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
            rcases h with rfl | rfl <;> omega), hp2a]
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
        Nat.sub_self, mul_zero, smul_eq_mul, zero_add, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_add,
        Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat]
      rw [Nat.cast_sub (by omega : t - 2 ≤ t), Nat.cast_sub (by omega : 2 ≤ t)]
      ring
    rw [QuadConfig.colDim_def, QuadColumn.dim_def, ← QuadConfig.colBoxDim_def,
      ← QuadConfig.colLinCorr_def, hb2] at hd2
    rcases Int.units_eq_one_or c.eps with hε | hε
    · rw [hε] at hd2; simp at hd2; exact Or.inr (Or.inl ⟨hε, hp2a, by linarith⟩)
    · rw [hε] at hd2; simp at hd2; exact Or.inl ⟨hε, hp2a, by linarith⟩
  · have hb2 : c.colBoxDim 2 = 6 * (t : ℤ) - 18 := by
      rw [QuadConfig.colBoxDim_def, hq2,
        QuadColumn.boxDim_eq_columnBoxDim _ (by simpa [hq2] using c.part_le 2),
        columnBoxDim_eq_sum_mul_sub _ (by
          intro x hx; rw [hp2b] at hx; rcases Multiset.mem_add.mp hx with h | h
          · exact (Multiset.eq_of_mem_replicate h).le
          · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
            rcases h with rfl | rfl <;> omega), hp2b]
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
        Nat.sub_self, mul_zero, smul_eq_mul, zero_add, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_add,
        Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ t), Nat.cast_ofNat]
      rw [Nat.cast_sub (by omega : t - 3 ≤ t), Nat.cast_sub (by omega : 3 ≤ t)]
      ring
    rw [QuadConfig.colDim_def, QuadColumn.dim_def, ← QuadConfig.colBoxDim_def,
      ← QuadConfig.colLinCorr_def, hb2] at hd2
    rcases Int.units_eq_one_or c.eps with hε | hε
    · rw [hε] at hd2; simp at hd2; exact Or.inr (Or.inr (Or.inr ⟨hε, hp2b, by linarith⟩))
    · rw [hε] at hd2; simp at hd2; exact Or.inr (Or.inr (Or.inl ⟨hε, hp2b, by linarith⟩))

/-! ### Negative-column corollaries for ordered configurations -/

/-- For an ordered `QuadConfig r`, a negative first column dimension forces $q_1 = r / 2$
(in particular $2 \mid r$) and $\Delta_1 = -r/2$. -/
theorem ordered_col0_neg_colDim {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hneg : c.colDim 0 < 0) :
    2 * c.q 0 = r ∧ c.colDim 0 = -((r / 2 : ℕ) : ℤ) := by
  rw [QuadConfig.isOrdered_iff] at hord
  rw [QuadConfig.colDim_def] at hneg ⊢
  obtain ⟨hdvd, heven, _, hdim⟩ := neg_colDim_imp (c.q_pos 0) c.eps (c.col 0) (c.part_le 0) hneg
  obtain ⟨u, hu⟩ := heven
  have hm_eq : r / c.q 0 = 2 * u := by omega
  have hmul : 2 * u * c.q 0 = r := by rw [← hm_eq]; exact Nat.div_mul_cancel hdvd
  have hq0_pos := c.q_pos 0; have hq1_pos := c.q_pos 1; have hq2_pos := c.q_pos 2
  have hsum := c.q_sum; have h01 : c.q 1 ≤ c.q 0 := hord.1; have h12 : c.q 2 ≤ c.q 1 := hord.2
  have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hmul; omega
  have hu1 : u = 1 := by
    by_contra hne
    have : 2 * 2 * c.q 0 ≤ 2 * u * c.q 0 := Nat.mul_le_mul_right _ (by omega); omega
  subst hu1
  have hq0_eq : 2 * c.q 0 = r := by linarith
  exact ⟨hq0_eq, hdim.trans (by rw [show c.q 0 = r / 2 by omega])⟩

/-- For an ordered `QuadConfig r`, $\Delta_2 \ge -r/4$ (equivalently $-r \le 4 \Delta_2$). -/
theorem ordered_col1_colDim_ge {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered) :
    -(r : ℤ) ≤ 4 * c.colDim 1 := by
  rw [QuadConfig.isOrdered_iff] at hord
  by_cases hneg : c.colDim 1 < 0
  · rw [QuadConfig.colDim_def] at hneg ⊢
    obtain ⟨hdvd, heven, _, hdim⟩ := neg_colDim_imp (c.q_pos 1) c.eps (c.col 1) (c.part_le 1) hneg
    obtain ⟨u, hu⟩ := heven
    have hm_eq : r / c.q 1 = 2 * u := by omega
    have hmul : 2 * u * c.q 1 = r := by rw [← hm_eq]; exact Nat.div_mul_cancel hdvd
    have hq1_pos := c.q_pos 1; have hq2_pos := c.q_pos 2
    have hsum := c.q_sum; have h01 : c.q 1 ≤ c.q 0 := hord.1
    have hu_ge2 : 2 ≤ u := by
      by_contra hlt; have hu1 : u = 0 ∨ u = 1 := by omega
      rcases hu1 with rfl | rfl <;> [simp at hmul; nlinarith]; omega
    have h4q1 : 4 * c.q 1 ≤ r := by
      have : 4 * c.q 1 ≤ 2 * u * c.q 1 := Nat.mul_le_mul_right _ (by omega); omega
    rw [hdim]; omega
  · omega

/-- For an ordered `QuadConfig r`, $\Delta_3 \ge -r/4$ (equivalently $-r \le 4 \Delta_3$). -/
theorem ordered_col2_colDim_ge {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered) :
    -(r : ℤ) ≤ 4 * c.colDim 2 := by
  rw [QuadConfig.isOrdered_iff] at hord
  by_cases hneg : c.colDim 2 < 0
  · rw [QuadConfig.colDim_def] at hneg ⊢
    obtain ⟨hdvd, heven, _, hdim⟩ := neg_colDim_imp (c.q_pos 2) c.eps (c.col 2) (c.part_le 2) hneg
    obtain ⟨u, hu⟩ := heven
    have hm_eq : r / c.q 2 = 2 * u := by omega
    have hmul : 2 * u * c.q 2 = r := by rw [← hm_eq]; exact Nat.div_mul_cancel hdvd
    have hq2_pos := c.q_pos 2
    have hsum := c.q_sum; have h01 : c.q 1 ≤ c.q 0 := hord.1; have h12 : c.q 2 ≤ c.q 1 := hord.2
    have hu_ge2 : 2 ≤ u := by
      by_contra hlt; have hu1 : u = 0 ∨ u = 1 := by omega
      rcases hu1 with rfl | rfl <;> [simp at hmul; nlinarith]; omega
    have h4q2 : 4 * c.q 2 ≤ r := by
      have : 4 * c.q 2 ≤ 2 * u * c.q 2 := Nat.mul_le_mul_right _ (by omega); omega
    rw [hdim]; omega
  · omega

/-! ### Reduction lemmas (`lem_q1c1res`, `lem_q2c2res`, `prop_nnpair`) -/

private theorem colBoxDim_le_total {r : ℕ} (c : QuadConfig r) (i : Fin 3) :
    c.colBoxDim i ≤ c.boxDim := by
  have hnn (j : Fin 3) : (0 : ℤ) ≤ c.colBoxDim j := by
    rw [QuadConfig.colBoxDim_def, (c.col j).boxDim_eq_columnBoxDim (c.part_le j)]
    exact Int.natCast_nonneg _
  have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
  rw [QuadConfig.boxDim_def]
  fin_cases i <;> dsimp <;> omega

private theorem abs_nearRem_mul_sub_le_colBoxDim {r : ℕ} (c : QuadConfig r) (i : Fin 3) :
    |nearRem r (c.q i)| * ((c.q i : ℤ) - |nearRem r (c.q i)|) ≤ c.colBoxDim i := by
  rw [QuadConfig.colBoxDim_def, (c.col i).boxDim_eq_columnBoxDim (c.part_le i)]
  exact abs_nearRem_mul_sub_le_columnBoxDim (c.q_pos i) (c.col i).toPartition (c.part_le i)

/-- Near-quotient restriction for the first column: for any ordered `QuadConfig r` with $r \ge 48$
and $\Delta \le r/3 - 12$ ($3\Delta \le r - 36$), we have $n_1 \in \{2, 3\}$ and
$|c_1| \le n_1$. -/
theorem lem_q1c1res {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered) (hr : 48 ≤ r)
    (hdim : 3 * c.dim ≤ (r : ℤ) - 36) :
    (nearQuot r (c.q 0) = 2 ∨ nearQuot r (c.q 0) = 3) ∧
      |nearRem r (c.q 0)| ≤ (nearQuot r (c.q 0) : ℤ) := by
  have hord' := hord
  rw [QuadConfig.isOrdered_iff] at hord
  set q₁ := c.q 0; set n₁ := nearQuot r q₁; set c₁ := nearRem r q₁
  have hq₁_pos : 0 < q₁ := c.q_pos 0
  have hq₂_pos : 0 < c.q 1 := c.q_pos 1
  have hq₃_pos : 0 < c.q 2 := c.q_pos 2
  have hsum : q₁ + c.q 1 + c.q 2 = r := c.q_sum
  have h3q₁ : r ≤ 3 * q₁ := by have := hord.1; have := hord.2; omega
  have hfund : (n₁ : ℤ) * (q₁ : ℤ) + c₁ = (r : ℤ) := nearQuot_mul_add_nearRem r q₁
  have hcb := nearRem_bounds (r := r) hq₁_pos
  have habs : 2 * |c₁| ≤ (q₁ : ℤ) := two_mul_abs_nearRem_le (r := r) hq₁_pos
  have hcol0_ge : quadMinColDim r q₁ ≤ c.colDim 0 := by
    rw [QuadConfig.colDim_def]
    exact quadMinColDim_le_colDim hq₁_pos c.eps (c.col 0) (c.part_le 0)
  have hcol1_ge := ordered_col1_colDim_ge c hord'
  have hcol2_ge := ordered_col2_colDim_ge c hord'
  have hsum_dim := c.dim_eq_sum_colDim
  have h3box : 3 * c.boxDim ≤ 4 * (r : ℤ) - 36 := by linarith [c.boxDim_sub_le_dim]
  have hnot_ge4 : n₁ < 4 := by
    by_contra hge
    have h4 : (4 : ℤ) ≤ n₁ := by exact_mod_cast Nat.le_of_not_lt hge
    have h1' : 4 * (q₁ : ℤ) ≤ (n₁ : ℤ) * (q₁ : ℤ) := by nlinarith
    omega
  have hnot_0 : n₁ ≠ 0 := by
    intro h0; rw [h0, Nat.cast_zero, zero_mul, zero_add] at hfund; omega
  have hnot_1 : n₁ ≠ 1 := by
    intro h1
    rw [h1, Nat.cast_one, one_mul] at hfund
    have hc₁_ge2 : (2 : ℤ) ≤ c₁ := by omega
    have hβ₁ : c₁ * ((q₁ : ℤ) - c₁) ≤ c.boxDim := by
      have := (abs_nearRem_mul_sub_le_colBoxDim c 0).trans (colBoxDim_le_total c 0)
      rwa [abs_of_nonneg (by omega : 0 ≤ c₁)] at this
    have h3r : 2 * (r : ℤ) ≤ 3 * (q₁ : ℤ) := by omega
    rcases (by omega : c₁ = 2 ∨ c₁ = 3 ∨ 4 ≤ c₁) with h2 | h3 | h4
    · rw [h2] at hfund hβ₁; omega
    · rw [h3] at hfund hβ₁; omega
    · have hq₁_sub : (r : ℤ) ≤ 3 * ((q₁ : ℤ) - c₁) := by omega
      have hprod : 4 * ((q₁ : ℤ) - c₁) ≤ c₁ * ((q₁ : ℤ) - c₁) :=
        mul_le_mul_of_nonneg_right h4 (by omega)
      omega
  have hn₁ : n₁ = 2 ∨ n₁ = 3 := by omega
  refine ⟨hn₁, ?_⟩
  have hdel1_lt : 6 * c.colDim 0 ≤ 5 * (r : ℤ) - 72 := by linarith
  have habs_le8 : |c₁| ≤ 8 := by
    by_contra h9
    have h9' : (9 : ℤ) ≤ |c₁| := by omega
    have hβ₁ : |c₁| * ((q₁ : ℤ) - |c₁|) ≤ c.boxDim :=
      (abs_nearRem_mul_sub_le_colBoxDim c 0).trans (colBoxDim_le_total c 0)
    have h6_sub : (r : ℤ) ≤ 6 * ((q₁ : ℤ) - |c₁|) := by omega
    have hprod : 9 * ((q₁ : ℤ) - |c₁|) ≤ |c₁| * ((q₁ : ℤ) - |c₁|) :=
      mul_le_mul_of_nonneg_right h9' (by omega)
    have h6r : 9 * (r : ℤ) ≤ 6 * c.boxDim := by linarith
    omega
  rcases hn₁ with hn2 | hn3
  · have hq₁_eq : 2 * (q₁ : ℤ) = (r : ℤ) - c₁ := by
      have hf2 := hfund; rw [hn2] at hf2; push_cast at hf2; linarith
    have hev : Even n₁ := hn2 ▸ ⟨1, rfl⟩
    have hqm : quadMinColDim r q₁ = |c₁| * ((q₁ : ℤ) - |c₁|) - (q₁ : ℤ) + |c₁| := by
      rw [quadMinColDim_eq_nearRem hq₁_pos, ite_eq_left_iff.mpr (fun h => (h hev).elim)]
    have hmul2 : (|c₁| - 1) * ((r : ℤ) - c₁ - 2 * |c₁|) ≤ 2 * c.colDim 0 := by
      have hmin' : (|c₁| - 1) * ((q₁ : ℤ) - |c₁|) ≤ c.colDim 0 := by linarith
      have : (|c₁| - 1) * ((r : ℤ) - c₁ - 2 * |c₁|) = 2 * ((|c₁| - 1) * ((q₁ : ℤ) - |c₁|)) := by
        rw [← hq₁_eq]; ring
      linarith
    by_contra hgt
    have hc1_le : c₁ ≤ |c₁| := le_abs_self c₁
    rcases (by omega : |c₁| = 3 ∨ |c₁| = 4 ∨ |c₁| = 5 ∨ |c₁| = 6 ∨ |c₁| = 7 ∨ |c₁| = 8) with
      ha | ha | ha | ha | ha | ha <;> rw [ha] at hmul2 hc1_le <;> omega
  · have hq₁_eq : 3 * (q₁ : ℤ) = (r : ℤ) - c₁ := by
      have hf3 := hfund; rw [hn3] at hf3; push_cast at hf3; linarith
    have hod : Odd n₁ := hn3 ▸ ⟨1, rfl⟩
    have hqm : quadMinColDim r q₁ = |c₁| * ((q₁ : ℤ) - |c₁|) - |c₁| := by
      rw [quadMinColDim_eq_nearRem hq₁_pos,
        ite_eq_right_iff.mpr (fun h => (Nat.not_even_iff_odd.mpr hod h).elim)]
    have hmul3 : |c₁| * ((r : ℤ) - c₁ - 3 * |c₁|) - 3 * |c₁| ≤ 3 * c.colDim 0 := by
      have : |c₁| * ((r : ℤ) - c₁ - 3 * |c₁|) - 3 * |c₁| =
          3 * (|c₁| * ((q₁ : ℤ) - |c₁|) - |c₁|) := by rw [← hq₁_eq]; ring
      linarith
    by_contra hgt
    have hc1_le : c₁ ≤ |c₁| := le_abs_self c₁
    rcases (by omega : |c₁| = 4 ∨ |c₁| = 5 ∨ |c₁| = 6 ∨ |c₁| = 7 ∨ |c₁| = 8) with
      ha | ha | ha | ha | ha <;> rw [ha] at hmul3 hc1_le <;> omega

/-- Near-quotient restriction for the second column: for any ordered `QuadConfig r` with $r \ge 48$
and $3\Delta \le r - 36$, we have $2r < 9q_2$ (hence $2r \le 9q_2$), $n_2 \in \{2, 3, 4\}$, and
$|c_2| \le n_2$. -/
theorem lem_q2c2res {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered) (hr : 48 ≤ r)
    (hdim : 3 * c.dim ≤ (r : ℤ) - 36) :
    2 * r < 9 * c.q 1 ∧
      (nearQuot r (c.q 1) = 2 ∨ nearQuot r (c.q 1) = 3 ∨ nearQuot r (c.q 1) = 4) ∧
      |nearRem r (c.q 1)| ≤ (nearQuot r (c.q 1) : ℤ) := by
  have h1 := lem_q1c1res c hord hr hdim
  have hord' := hord
  rw [QuadConfig.isOrdered_iff] at hord
  set q₁ := c.q 0; set q₂ := c.q 1; set q₃ := c.q 2
  set n₂ := nearQuot r q₂; set c₂ := nearRem r q₂
  have hq₁_pos := c.q_pos 0; have hq₂_pos := c.q_pos 1; have hq₃_pos := c.q_pos 2
  have hsum := c.q_sum; have h01 := hord.1; have h12 := hord.2
  have hq₁_ub : 2 * (q₁ : ℤ) ≤ (r : ℤ) + 2 := by
    have hf1 := nearQuot_mul_add_nearRem r q₁
    rcases h1.1 with hn | hn
    · have hf := hf1; rw [hn] at hf; push_cast at hf
      have hc := h1.2; rw [hn] at hc
      have := abs_le.mp (by exact_mod_cast hc : |nearRem r q₁| ≤ 2); linarith
    · have hf := hf1; rw [hn] at hf; push_cast at hf
      have hc := h1.2; rw [hn] at hc
      have := abs_le.mp (by exact_mod_cast hc : |nearRem r q₁| ≤ 3); omega
  have h2r_9q2 : 2 * r < 9 * q₂ := by omega
  have hfund : (n₂ : ℤ) * (q₂ : ℤ) + c₂ = (r : ℤ) := nearQuot_mul_add_nearRem r q₂
  have hcb : -(q₂ : ℤ) < 2 * c₂ ∧ 2 * c₂ ≤ (q₂ : ℤ) := nearRem_bounds (r := r) hq₂_pos
  have hq2_c2 : 2 * |c₂| ≤ (q₂ : ℤ) := two_mul_abs_nearRem_le (r := r) hq₂_pos
  have hnot_ge5 : n₂ < 5 := by
    by_contra hge
    have h5 : (5 : ℤ) ≤ n₂ := by exact_mod_cast Nat.le_of_not_lt hge
    have hmul : 5 * (q₂ : ℤ) ≤ (n₂ : ℤ) * (q₂ : ℤ) := by nlinarith
    have h9 : 9 * (q₂ : ℤ) ≤ 2 * (n₂ : ℤ) * (q₂ : ℤ) + 2 * c₂ := by linarith
    have h9r : 9 * (q₂ : ℤ) ≤ 2 * (r : ℤ) := by linarith
    omega
  have hnot_0 : n₂ ≠ 0 := by
    intro h0; rw [h0, Nat.cast_zero, zero_mul, zero_add] at hfund
    have : (r : ℤ) ≤ 0 := by linarith [hcb.1, hcb.2]
    omega
  have hnot_1 : n₂ ≠ 1 := by
    intro h1'
    rw [h1', Nat.cast_one, one_mul] at hfund
    have h2r : 2 * (r : ℤ) ≤ 3 * (q₂ : ℤ) := by linarith [hcb.2]
    omega
  have hn₂ : n₂ = 2 ∨ n₂ = 3 ∨ n₂ = 4 := by omega
  refine ⟨h2r_9q2, hn₂, ?_⟩
  have hcol1_ge : quadMinColDim r q₂ ≤ c.colDim 1 := by
    rw [QuadConfig.colDim_def]
    exact quadMinColDim_le_colDim hq₂_pos c.eps (c.col 1) (c.part_le 1)
  have hsum_dim := c.dim_eq_sum_colDim
  have h3box : 3 * c.boxDim ≤ 4 * (r : ℤ) - 36 := by linarith [c.boxDim_sub_le_dim]
  have habs_le12 : |c₂| ≤ 12 := by
    by_contra h13
    have h13' : (13 : ℤ) ≤ |c₂| := by omega
    have hβ₂ : |c₂| * ((q₂ : ℤ) - |c₂|) ≤ c.boxDim :=
      (abs_nearRem_mul_sub_le_colBoxDim c 1).trans (colBoxDim_le_total c 1)
    have h9_sub : 2 * (r : ℤ) < 18 * ((q₂ : ℤ) - |c₂|) := by omega
    have hprod : 13 * ((q₂ : ℤ) - |c₂|) ≤ |c₂| * ((q₂ : ℤ) - |c₂|) :=
      mul_le_mul_of_nonneg_right h13' (by omega)
    have h26r : 26 * (r : ℤ) < 18 * c.boxDim := by linarith
    omega
  have hcol02_general : -(5 * (r : ℤ)) ≤ 8 * (c.colDim 0 + c.colDim 2) ∨ c₂ = 0 := by
    by_cases hneg0 : c.colDim 0 < 0
    · obtain ⟨hq0_eq, hcd0⟩ := ordered_col0_neg_colDim c hord' hneg0
      by_cases hneg2 : c.colDim 2 < 0
      · have hneg2' : (c.col 2).dim c.eps q₃ < 0 := by rwa [← QuadConfig.colDim_def]
        obtain ⟨hdvd2, hev2, _, hcd2⟩ := neg_colDim_imp hq₃_pos c.eps (c.col 2) (c.part_le 2) hneg2'
        obtain ⟨u, hu⟩ := hev2
        have hm2 : r / q₃ = 2 * u := by dsimp only [q₃]; omega
        have hmul2 : 2 * u * q₃ = r := by rw [← hm2]; exact Nat.div_mul_cancel hdvd2
        by_cases hu4 : 4 ≤ u
        · left
          have h8q3 : 8 * q₃ ≤ r := by
            have : 8 * q₃ ≤ 2 * u * q₃ := Nat.mul_le_mul_right _ (by omega); omega
          have hcd2' : c.colDim 2 = -((q₃ : ℤ)) := by rw [QuadConfig.colDim_def]; exact hcd2
          rw [hcd0, hcd2']; omega
        · right
          rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl | rfl
          · simp at hmul2; omega
          · exfalso; nlinarith
          · have hq3_4 : 4 * q₃ = r := by linarith
            have hq2_eq : q₂ = q₃ := by omega
            have h4q2 : (4 : ℤ) * (q₂ : ℤ) + 0 = (r : ℤ) := by
              exact_mod_cast (by omega : 4 * q₂ + 0 = r)
            exact (eq_nearQuot_nearRem hq₂_pos h4q2 (by omega) (by omega)).2.symm
          · have hq3_6 : 6 * q₃ = r := by linarith
            have hq2_eq : 3 * q₂ = r := by omega
            have h3q2 : (3 : ℤ) * (q₂ : ℤ) + 0 = (r : ℤ) := by
              exact_mod_cast (by omega : 3 * q₂ + 0 = r)
            exact (eq_nearQuot_nearRem hq₂_pos h3q2 (by omega) (by omega)).2.symm
      · left; rw [hcd0]; omega
    · left; have h2 := ordered_col2_colDim_ge c hord'; omega
  rcases hcol02_general with hcol02_general | hc2_zero
  · have hbound24 : 24 * c.colDim 1 ≤ 23 * (r : ℤ) - 288 := by linarith
    have hc2_abs : -|c₂| ≤ c₂ ∧ c₂ ≤ |c₂| := ⟨neg_abs_le c₂, le_abs_self c₂⟩
    rcases hn₂ with hn2 | hn3 | hn4
    · by_contra hgt
      have hq₂_eq : 2 * (q₂ : ℤ) = (r : ℤ) - c₂ := by
        have hf2 := hfund; rw [hn2] at hf2; push_cast at hf2; linarith
      have hev : Even n₂ := hn2 ▸ ⟨1, rfl⟩
      have hqm : quadMinColDim r q₂ = |c₂| * ((q₂ : ℤ) - |c₂|) - (q₂ : ℤ) + |c₂| := by
        rw [quadMinColDim_eq_nearRem hq₂_pos, ite_eq_left_iff.mpr (fun h => (h hev).elim)]
      have hmul2 : (|c₂| - 1) * ((r : ℤ) - c₂ - 2 * |c₂|) ≤ 2 * c.colDim 1 := by
        have : (|c₂| - 1) * ((r : ℤ) - c₂ - 2 * |c₂|) = 2 * ((|c₂| - 1) * ((q₂ : ℤ) - |c₂|)) := by
          rw [← hq₂_eq]; ring
        linarith
      rcases (by omega : |c₂| = 3 ∨ |c₂| = 4 ∨ |c₂| = 5 ∨ |c₂| = 6 ∨ |c₂| = 7 ∨
          |c₂| = 8 ∨ |c₂| = 9 ∨ |c₂| = 10 ∨ |c₂| = 11 ∨ |c₂| = 12) with
        ha | ha | ha | ha | ha | ha | ha | ha | ha | ha <;> rw [ha] at hmul2 hc2_abs <;> omega
    · by_contra hgt
      have hq₂_eq : 3 * (q₂ : ℤ) = (r : ℤ) - c₂ := by
        have hf3 := hfund; rw [hn3] at hf3; push_cast at hf3; linarith
      have hod : Odd n₂ := hn3 ▸ ⟨1, rfl⟩
      have hqm : quadMinColDim r q₂ = |c₂| * ((q₂ : ℤ) - |c₂|) - |c₂| := by
        rw [quadMinColDim_eq_nearRem hq₂_pos,
          ite_eq_right_iff.mpr (fun h => (Nat.not_even_iff_odd.mpr hod h).elim)]
      have hmul3 : |c₂| * ((r : ℤ) - c₂ - 3 * |c₂|) - 3 * |c₂| ≤ 3 * c.colDim 1 := by
        have : |c₂| * ((r : ℤ) - c₂ - 3 * |c₂|) - 3 * |c₂| =
            3 * (|c₂| * ((q₂ : ℤ) - |c₂|) - |c₂|) := by rw [← hq₂_eq]; ring
        linarith
      have hr_c2 : 6 * |c₂| + c₂ ≤ (r : ℤ) := by linarith
      rcases (by omega : |c₂| = 4 ∨ |c₂| = 5 ∨ |c₂| = 6 ∨ |c₂| = 7 ∨
          |c₂| = 8 ∨ |c₂| = 9 ∨ |c₂| = 10 ∨ |c₂| = 11 ∨ |c₂| = 12) with
        ha | ha | ha | ha | ha | ha | ha | ha | ha <;> rw [ha] at hmul3 hr_c2 hc2_abs <;> omega
    · by_contra hgt
      have hq₂_eq : 4 * (q₂ : ℤ) = (r : ℤ) - c₂ := by
        have hf4 := hfund; rw [hn4] at hf4; push_cast at hf4; linarith
      have hev : Even n₂ := hn4 ▸ ⟨2, rfl⟩
      have hqm : quadMinColDim r q₂ = |c₂| * ((q₂ : ℤ) - |c₂|) - (q₂ : ℤ) + |c₂| := by
        rw [quadMinColDim_eq_nearRem hq₂_pos, ite_eq_left_iff.mpr (fun h => (h hev).elim)]
      have hmul4 : (|c₂| - 1) * ((r : ℤ) - c₂ - 4 * |c₂|) ≤ 4 * c.colDim 1 := by
        have : (|c₂| - 1) * ((r : ℤ) - c₂ - 4 * |c₂|) = 4 * ((|c₂| - 1) * ((q₂ : ℤ) - |c₂|)) := by
          rw [← hq₂_eq]; ring
        linarith
      have hr_c2 : 8 * |c₂| + c₂ ≤ (r : ℤ) := by linarith
      rcases le_or_gt 0 c₂ with hc2_nn | hc2_neg
      · rw [abs_of_nonneg hc2_nn] at hmul4 hr_c2 hgt habs_le12
        have hq1_ne : 2 * q₁ ≠ r := by
          intro hq1_eq
          have hq3_le : (q₃ : ℤ) ≤ (q₂ : ℤ) := Nat.cast_le.mpr h12
          have hsumZ : (q₁ : ℤ) + (q₂ : ℤ) + (q₃ : ℤ) = (r : ℤ) := by exact_mod_cast hsum
          omega
        have hcd0_nn : 0 ≤ c.colDim 0 := by
          by_contra hneg0; exact hq1_ne (ordered_col0_neg_colDim c hord' (lt_of_not_ge hneg0)).1
        have hcd2_ge := ordered_col2_colDim_ge c hord'
        have hbound : 12 * c.colDim 1 ≤ 7 * (r : ℤ) - 144 := by linarith
        rcases (by omega : c₂ = 5 ∨ c₂ = 6 ∨ c₂ = 7 ∨ c₂ = 8 ∨ c₂ = 9 ∨ c₂ = 10 ∨
            c₂ = 11 ∨ c₂ = 12) with ha | ha | ha | ha | ha | ha | ha | ha <;>
          rw [ha] at hmul4 hr_c2 <;> omega
      · have h02_ge : -(r : ℤ) ≤ 2 * (c.colDim 0 + c.colDim 2) := by
          by_cases hneg0 : c.colDim 0 < 0
          · obtain ⟨_, hcd0⟩ := ordered_col0_neg_colDim c hord' hneg0
            have hcd2_nn : 0 ≤ c.colDim 2 := by
              by_contra hneg2
              have hneg2' : (c.col 2).dim c.eps q₃ < 0 := by
                rw [← QuadConfig.colDim_def]; exact lt_of_not_ge hneg2
              obtain ⟨hdvd2, hev2, _, _⟩ :=
                neg_colDim_imp hq₃_pos c.eps (c.col 2) (c.part_le 2) hneg2'
              obtain ⟨u, hu⟩ := hev2
              have hmul2 : 2 * u * q₃ = r := by
                rw [show 2 * u = r / q₃ by dsimp only [q₃]; omega]; exact Nat.div_mul_cancel hdvd2
              have : (r : ℤ) < 6 * (q₃ : ℤ) := by omega
              have hu2 : u = 0 ∨ u = 1 ∨ u = 2 := by
                by_contra h3
                have : 6 * q₃ ≤ 2 * u * q₃ := Nat.mul_le_mul_right _ (by omega); omega
              rcases hu2 with rfl | rfl | rfl
              · simp at hmul2; omega
              · have : 2 * q₃ = r := by linarith
                omega
              · have : 4 * q₃ = r := by linarith
                omega
            rw [hcd0]; omega
          · have hcd2 := ordered_col2_colDim_ge c hord'; omega
        have hbound : 6 * c.colDim 1 ≤ 5 * (r : ℤ) - 72 := by linarith
        rw [abs_of_neg hc2_neg] at hmul4 hr_c2 hgt habs_le12
        rcases (by omega : c₂ = -5 ∨ c₂ = -6 ∨ c₂ = -7 ∨ c₂ = -8 ∨ c₂ = -9 ∨ c₂ = -10 ∨
            c₂ = -11 ∨ c₂ = -12) with ha | ha | ha | ha | ha | ha | ha | ha <;>
          rw [ha] at hmul4 hr_c2 <;> omega
  · rw [hc2_zero, abs_zero]; exact Nat.cast_nonneg _

/-- Near-quotient pair classification: for any ordered `QuadConfig r` with $r \ge 48$ and
$3\Delta \le r - 36$, we have $(n_1, n_2) \in \{(2, 2), (3, 3), (2, 4), (2, 3)\}$ and
$|c_i| \le n_i$ for $i = 1, 2$. -/
theorem prop_nnpair {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered) (hr : 48 ≤ r)
    (hdim : 3 * c.dim ≤ (r : ℤ) - 36) :
    ((nearQuot r (c.q 0), nearQuot r (c.q 1)) = (2, 2) ∨
     (nearQuot r (c.q 0), nearQuot r (c.q 1)) = (3, 3) ∨
     (nearQuot r (c.q 0), nearQuot r (c.q 1)) = (2, 4) ∨
     (nearQuot r (c.q 0), nearQuot r (c.q 1)) = (2, 3)) ∧
    |nearRem r (c.q 0)| ≤ (nearQuot r (c.q 0) : ℤ) ∧
    |nearRem r (c.q 1)| ≤ (nearQuot r (c.q 1) : ℤ) := by
  obtain ⟨hn1, hc1⟩ := lem_q1c1res c hord hr hdim
  obtain ⟨_, hn2, hc2⟩ := lem_q2c2res c hord hr hdim
  rw [QuadConfig.isOrdered_iff] at hord
  have hf1 := nearQuot_mul_add_nearRem r (c.q 0)
  have hf2 := nearQuot_mul_add_nearRem r (c.q 1)
  have hsum := c.q_sum; have h01 := hord.1; have h12 := hord.2; have hq3 := c.q_pos 2
  refine ⟨?_, hc1, hc2⟩
  rcases hn1 with hn1_2 | hn1_3
  · rcases hn2 with hn2_2 | hn2_3 | hn2_4
    · exact Or.inl (by simp [hn1_2, hn2_2])
    · exact Or.inr (Or.inr (Or.inr (by simp [hn1_2, hn2_3])))
    · exact Or.inr (Or.inr (Or.inl (by simp [hn1_2, hn2_4])))
  · rcases hn2 with hn2_2 | hn2_3 | hn2_4
    · rw [hn1_3] at hf1 hc1; rw [hn2_2] at hf2 hc2
      have := abs_le.mp hc1; have := abs_le.mp hc2; exfalso; omega
    · exact Or.inr (Or.inl (by simp [hn1_3, hn2_3]))
    · rw [hn1_3] at hf1 hc1; rw [hn2_4] at hf2 hc2
      have := abs_le.mp hc1; have := abs_le.mp hc2; exfalso; omega

/-! ### Partition-dominance and small-tail column-dimension helpers for Section 5 -/

/-- If `col` has all parts at most `q` and its underlying partition is dominated by one of a
finite list `F` of frontier partitions whose column dimensions are all at least `D`, then
`D ≤ col.dim ε q`. -/
theorem colDim_ge_of_mem_frontier {r q : ℕ} {ε : ℤˣ} {D : ℤ} (col : QuadColumn r)
    (F : List (Nat.Partition r))
    (hcov : ∃ p ∈ F, p.Dominates col.toPartition)
    (hbd : ∀ p ∈ F, ∀ col' : QuadColumn r, col'.toPartition = p → D ≤ col'.dim ε q) :
    D ≤ col.dim ε q := by
  obtain ⟨p, hpF, hdom⟩ := hcov
  obtain ⟨col', hcol', hle⟩ := exists_quadColumn_le_of_dominates (q := q) (ε := ε) hdom col rfl
  exact le_trans (hbd p hpF col' hcol') hle

private theorem filter_replicate_append {k q : ℕ} (hq : 0 < q) (l : List ℕ)
    {s : Multiset ℕ} (hs : (l.filter (· ≠ 0) : Multiset ℕ) = s) :
    ((List.replicate k q ++ l).filter (· ≠ 0) : Multiset ℕ) = Multiset.replicate k q + s := by
  rw [List.filter_append, ← Multiset.coe_add,
    List.filter_eq_self.mpr fun x hx => by simpa [List.eq_of_mem_replicate hx] using hq.ne',
    Multiset.coe_replicate, hs]

/-- Achieving a column dimension for a partition with `2 * n` copies of `q` and tail `[k]`
(`0 < k ≤ q`): the achievable dimensions are precisely `k * (q - k) ± (q - k)`. -/
theorem achievableColDim_even_q_singleton {r q n k : ℕ} (hn : 1 ≤ n) (hk0 : 0 < k) (hkq : k ≤ q)
    {p : Nat.Partition r}
    (hparts : p.parts = Multiset.replicate (2 * n) q + {k}) (ε : ℤˣ) (d : ℤ) :
    AchievableColDim ε q p d ↔
      d = ((k * (q - k) : ℕ) : ℤ) + ((q : ℤ) - (k : ℤ)) ∨
      d = ((k * (q - k) : ℕ) : ℤ) - ((q : ℤ) - (k : ℤ)) := by
  have hfl : ((List.replicate (2 * n) q ++ [k]).filter (· ≠ 0) : Multiset ℕ) = p.parts :=
    hparts ▸ filter_replicate_append (hk0.trans_le hkq) [k] (by simp [hk0.ne'])
  have hale : ∀ x ∈ ([k] : List ℕ), x ≤ q := by simp [hkq]
  have hbox := columnBoxDim_replicate_append (p := p) hale hfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbox
  rw [achievableColDim_even_q (m := 0) hn (by simp) hale rfl hfl, hbox]
  simp only [Fin.sum_univ_zero, add_zero, List.getElem_cons_zero]
  exact ⟨fun ⟨s0, _, hs0, _, hd⟩ => hs0.elim (fun h => Or.inl (by rw [h] at hd; linarith))
      (fun h => Or.inr (by rw [h] at hd; linarith)),
    fun hd => hd.elim (fun h => ⟨1, Fin.elim0, Or.inl rfl, fun j => j.elim0, by linarith⟩)
      (fun h => ⟨-1, Fin.elim0, Or.inr rfl, fun j => j.elim0, by linarith⟩)⟩

/-- Achieving a column dimension for a partition with `2 * n` copies of `q` and two-element tail
`[a, b]` (`0 < b ≤ a ≤ q`): the achievable dimensions are `a*(q-a) + b*(q-b) + s₀*(q-a) + s₁*(b-0)`
i.e. `β ± (q - a) ± b`. -/
theorem achievableColDim_even_q_pair_zero {r q n a b : ℕ} (hn : 1 ≤ n) (hb0 : 0 < b)
    (hba : b ≤ a) (haq : a ≤ q) {p : Nat.Partition r}
    (hparts : p.parts = Multiset.replicate (2 * n) q + {a, b}) (ε : ℤˣ) (d : ℤ) :
    AchievableColDim ε q p d ↔
      ∃ s0 s1 : ℤ, (s0 = 1 ∨ s0 = -1) ∧ (s1 = 1 ∨ s1 = -1) ∧
        d = ((a * (q - a) + b * (q - b) : ℕ) : ℤ) +
          s0 * ((q : ℤ) - (a : ℤ)) + s1 * (b : ℤ) := by
  have hfl : ((List.replicate (2 * n) q ++ [a, b, 0]).filter (· ≠ 0) : Multiset ℕ) = p.parts :=
    hparts ▸ filter_replicate_append (hb0.trans_le (hba.trans haq)) [a, b, 0]
      (by simp [(hb0.trans_le hba).ne', hb0.ne']; rfl)
  have hale : ∀ x ∈ ([a, b, 0] : List ℕ), x ≤ q := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hbox := columnBoxDim_replicate_append (p := p) hale hfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_mul, add_zero] at hbox
  rw [achievableColDim_even_q (m := 1) hn (by simp [hba, hb0.le]) hale rfl hfl, hbox]
  simp only [Fin.sum_univ_one, Fin.val_zero, mul_zero, List.getElem_cons_zero,
    List.getElem_cons_succ, Nat.cast_zero, sub_zero]
  exact ⟨fun ⟨s0, s, hs0, hs, hd⟩ => ⟨s0, s 0, hs0, hs 0, hd⟩,
    fun ⟨s0, s1, hs0, hs1, hd⟩ => ⟨s0, fun _ => s1, hs0, fun _ => hs1, hd⟩⟩

/-- Achieving a column dimension for a partition with `2 * n + 1` copies of `q` and two-element
tail `[a, b]` (`0 < b ≤ a ≤ q`): the achievable dimensions are `a*(q-a) + b*(q-b) ± (a - b)`. -/
theorem achievableColDim_odd_q_pair {r q n a b : ℕ} (hb0 : 0 < b) (hba : b ≤ a) (haq : a ≤ q)
    {p : Nat.Partition r}
    (hparts : p.parts = Multiset.replicate (2 * n + 1) q + {a, b}) (ε : ℤˣ) (d : ℤ) :
    AchievableColDim ε q p d ↔
      d = ((a * (q - a) + b * (q - b) : ℕ) : ℤ) + ((a : ℤ) - (b : ℤ)) ∨
      d = ((a * (q - a) + b * (q - b) : ℕ) : ℤ) - ((a : ℤ) - (b : ℤ)) := by
  have hfl : ((List.replicate (2 * n + 1) q ++ [a, b]).filter (· ≠ 0) : Multiset ℕ) = p.parts :=
    hparts ▸ filter_replicate_append (hb0.trans_le (hba.trans haq)) [a, b]
      (by simp [(hb0.trans_le hba).ne', hb0.ne']; rfl)
  have hale : ∀ x ∈ ([a, b] : List ℕ), x ≤ q := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have hbox := columnBoxDim_replicate_append (p := p) hale hfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbox
  rw [achievableColDim_odd_q (m := 1) (by simp [hba]) hale rfl hfl, hbox]
  simp only [Fin.sum_univ_one, Fin.val_zero, mul_zero, List.getElem_cons_zero,
    List.getElem_cons_succ]
  exact ⟨fun ⟨s, hs, hd⟩ => (hs 0).elim (fun h => Or.inl (by rw [h] at hd; linarith))
      (fun h => Or.inr (by rw [h] at hd; linarith)),
    fun hd => hd.elim (fun h => ⟨fun _ => 1, fun _ => Or.inl rfl, by linarith⟩)
      (fun h => ⟨fun _ => -1, fun _ => Or.inr rfl, by linarith⟩)⟩

/-- Achieving a column dimension for a partition with `2 * n + 1` copies of `q` and three-element
tail `[a, b, c]` (`0 < c ≤ b ≤ a ≤ q`): the achievable dimensions are
`a*(q-a) + b*(q-b) + c*(q-c) + s₀*(a - b) + s₁*c`. -/
theorem achievableColDim_odd_q_triple {r q n a b c : ℕ} (hc0 : 0 < c) (hcb : c ≤ b)
    (hba : b ≤ a) (haq : a ≤ q) {p : Nat.Partition r}
    (hparts : p.parts = Multiset.replicate (2 * n + 1) q + {a, b, c}) (ε : ℤˣ) (d : ℤ) :
    AchievableColDim ε q p d ↔
      ∃ s0 s1 : ℤ, (s0 = 1 ∨ s0 = -1) ∧ (s1 = 1 ∨ s1 = -1) ∧
        d = ((a * (q - a) + b * (q - b) + c * (q - c) : ℕ) : ℤ) +
          s0 * ((a : ℤ) - (b : ℤ)) + s1 * (c : ℤ) := by
  have hfl :
      ((List.replicate (2 * n + 1) q ++ [a, b, c, 0]).filter (· ≠ 0) : Multiset ℕ) = p.parts :=
    hparts ▸ filter_replicate_append (hc0.trans_le (hcb.trans (hba.trans haq))) [a, b, c, 0]
      (by simp [(hc0.trans_le (hcb.trans hba)).ne', (hc0.trans_le hcb).ne', hc0.ne']; rfl)
  have hale : ∀ x ∈ ([a, b, c, 0] : List ℕ), x ≤ q := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hbox := columnBoxDim_replicate_append (p := p) hale hfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_mul, add_zero] at hbox
  rw [achievableColDim_odd_q (m := 2) (by simp [hba, hcb, hcb.trans hba, hc0.le]) hale rfl hfl,
    hbox]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, mul_zero, mul_one,
    List.getElem_cons_zero, List.getElem_cons_succ, Nat.cast_zero, sub_zero, Nat.cast_add]
  exact ⟨fun ⟨s, hs, hd⟩ => ⟨s 0, s 1, hs 0, hs 1, by linarith⟩,
    fun ⟨s0, s1, hs0, hs1, hd⟩ => ⟨![s0, s1], fun j => by fin_cases j <;> assumption,
      by simp [hd]; ring⟩⟩

/-- Achieving a column dimension for a partition with `2 * n` copies of `q` and three-element tail
`[a, b, c]` (`0 < c ≤ b ≤ a ≤ q`): the achievable dimensions are
`a*(q-a) + b*(q-b) + c*(q-c) + s₀*(q - a) + s₁*(b - c)`. -/
theorem achievableColDim_even_q_triple {r q n a b c : ℕ} (hn : 1 ≤ n) (hc0 : 0 < c)
    (hcb : c ≤ b) (hba : b ≤ a) (haq : a ≤ q) {p : Nat.Partition r}
    (hparts : p.parts = Multiset.replicate (2 * n) q + {a, b, c}) (ε : ℤˣ) (d : ℤ) :
    AchievableColDim ε q p d ↔
      ∃ s0 s1 : ℤ, (s0 = 1 ∨ s0 = -1) ∧ (s1 = 1 ∨ s1 = -1) ∧
        d = ((a * (q - a) + b * (q - b) + c * (q - c) : ℕ) : ℤ) +
          s0 * ((q : ℤ) - (a : ℤ)) + s1 * ((b : ℤ) - (c : ℤ)) := by
  have hfl :
      ((List.replicate (2 * n) q ++ [a, b, c]).filter (· ≠ 0) : Multiset ℕ) = p.parts :=
    hparts ▸ filter_replicate_append (hc0.trans_le (hcb.trans (hba.trans haq))) [a, b, c]
      (by simp [(hc0.trans_le (hcb.trans hba)).ne', (hc0.trans_le hcb).ne', hc0.ne']; rfl)
  have hale : ∀ x ∈ ([a, b, c] : List ℕ), x ≤ q := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hbox := columnBoxDim_replicate_append (p := p) hale hfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbox
  rw [achievableColDim_even_q (m := 1) hn (by simp [hba, hcb, hcb.trans hba]) hale rfl hfl, hbox]
  simp only [Fin.sum_univ_one, Fin.val_zero, mul_zero, List.getElem_cons_zero,
    List.getElem_cons_succ, Nat.cast_add]
  exact ⟨fun ⟨s0, s, hs0, hs, hd⟩ => ⟨s0, s 0, hs0, hs 0, by linarith⟩,
    fun ⟨s0, s1, hs0, hs1, hd⟩ => ⟨s0, fun _ => s1, hs0, fun _ => hs1, by linarith⟩⟩

end Papers.arxiv_2602_16877
