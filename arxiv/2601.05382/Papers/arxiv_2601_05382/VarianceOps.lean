module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05382.MouldAction

import Mathlib.Tactic.Ring

/-!
# Mould Variance Operators `Var_c` and `∇` as Derivations

Formalizes the forward and backward word contractions `conf_i`, `conb_i`, the pointwise mould
variance operator `Var_c(M)^n = ∑_i Var_{c,i}(M)^n`, the Leibniz derivation property of `Var_c`
(Theorem 2), and the sum identity `∇ = ∑_{a ∈ A} Var_a` (Theorem 3) from Section 4 of Jacky
Cresson and Jordy Palafox, "Variance of vector fields
-- Definition and properties" (`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.Mould.conf?`, `Papers.arxiv_2601_05382.Mould.conb?`,
  `Papers.arxiv_2601_05382.Mould.evalOpt`: forward and backward letter contractions on words.
- `Papers.arxiv_2601_05382.Mould.varAt`, `Papers.arxiv_2601_05382.Mould.varMould`,
  `Papers.arxiv_2601_05382.Mould.nablaMould`: variance operators `Var_{c,i}`, `Var_c`, and `∇`.
- `Papers.arxiv_2601_05382.Mould.varMould_mul`,
  `Papers.arxiv_2601_05382.Mould.varMouldLinearMap`: Theorem 2 (`Var_c` is a derivation on the
  associative mould algebra `Mould α`).
- `Papers.arxiv_2601_05382.Mould.sum_varMould_eq_nablaMould`,
  `Papers.arxiv_2601_05382.Mould.nablaMould_mul`,
  `Papers.arxiv_2601_05382.Mould.nablaMouldLinearMap`: Theorem 3 (`∑_{a ∈ S} Var_a = ∇` and
  derivation property of `∇`).
- `Papers.arxiv_2601_05382.Mould.exists_counterexample_varAt_notMem_alphabet`: explicit witness
  showing `Var_{c,i}(M)^n` need not vanish when `c ∉ A(X)` and `c` occurs at least twice in `n`.

## Source correspondence

- `main.tex` (`\label{secvariance}`, lines 293–323;
  `\label{derivvar}`, lines 440–608; `\label{varnilpo}`, lines 742–780).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- Theorem 1 (`\label{secvariance}`, lines 317–319) states `Var_{c,i}(M)^n = 0` when `c ∉ A(X)`
  and `c` occurs at least twice in `n`; `exists_counterexample_varAt_notMem_alphabet` exhibits a
  length-3 universal alternal counterexample on `w = [c, a, c]`.
- Line 530 of `main.tex` has typographical indices `n^{<j}` instead of `n^{≥j}` in the proof of
  Theorem 2; the formula `(534)` and theorem statement `(455)` are exact and hold unconditionally.
- Line 771 of `main.tex` states that `ω(c) = 0` implies `Var_c(I^•) = 0`; in fact
  `Var_c(I)^{[c,m]} = 1` and `Var_c(I)^{[m,c]} = -1` for `m ≠ c` (`varMould_unitMould`,
  witnessed by `exists_counterexample_varMould_unitMould_ne_zero`), while the deduced formula
  `(773)` `Var_c(I) - I_c * I + I * I_c = 0` (`varMould_unitMould_of_weight_zero`) is exact.
-/

@[expose] public section

namespace Papers.arxiv_2601_05382

namespace Mould

/-! ### 1. Forward and backward word contractions `conf_i` and `conb_i` -/

section Contractions

variable {α : Type*} [Add α]

/-- Forward contraction `conf_i(w) = w^{<i} (w_i + w_{i+1}) w^{>i+1}` at 0-indexed position `i`,
returning `none` when `i + 1 ≥ w.length`. -/
def conf? (w : List α) (i : ℕ) : Option (List α) :=
  if h : i + 1 < w.length then
    some (w.take i ++ (w[i] + w[i + 1]) :: w.drop (i + 2))
  else
    none

/-- Backward contraction `conb_i(w) = w^{<i-1} (w_{i-1} + w_i) w^{>i}` at 0-indexed position `i`,
returning `none` when `i = 0` or `i ≥ w.length`. -/
def conb? (w : List α) (i : ℕ) : Option (List α) :=
  if h : 0 < i ∧ i < w.length then
    some (w.take (i - 1) ++ (w[i - 1] + w[i]) :: w.drop (i + 1))
  else
    none

/-- Evaluate a mould on an optional contracted word (`none ↦ 0`). -/
def evalOpt {β : Type*} (M : Mould β) : Option (List β) → ℂ
  | none => 0
  | some u => M u

@[simp] theorem evalOpt_none {β : Type*} (M : Mould β) : evalOpt M none = 0 := rfl

@[simp] theorem evalOpt_some {β : Type*} (M : Mould β) (u : List β) :
    evalOpt M (some u) = M u := rfl

theorem conf?_eq_none {w : List α} {i : ℕ} (hi : w.length ≤ i + 1) : conf? w i = none :=
  dite_eq_right (by omega)

theorem conb?_zero (w : List α) : conb? w 0 = none :=
  dite_eq_right (by omega)

theorem conb?_eq_none {w : List α} {i : ℕ} (hi : i = 0 ∨ w.length ≤ i) : conb? w i = none :=
  dite_eq_right (by omega)

theorem conf?_eq_conb?_succ {w : List α} {i : ℕ} (hi : i + 1 < w.length) :
    conf? w i = conb? w (i + 1) := by
  rw [conf?, dite_eq_left hi, conb?, dite_eq_left ⟨by omega, hi⟩]
  simp

theorem length_eq_of_mem_conf? {w u : List α} {i : ℕ} (h : conf? w i = some u) :
    u.length + 1 = w.length ∧ 1 ≤ u.length := by
  unfold conf? at h
  split_ifs at h with hi
  injection h with hu
  subst hu
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

theorem length_eq_of_mem_conb? {w u : List α} {i : ℕ} (h : conb? w i = some u) :
    u.length + 1 = w.length ∧ 1 ≤ u.length := by
  unfold conb? at h
  split_ifs at h with hi
  injection h with hu
  subst hu
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

theorem conf?_take_of_lt {w : List α} {i k : ℕ} (hik : i + 1 < k) (hk : k ≤ w.length) :
    conf? (w.take k) i = (conf? w i).map (List.take (k - 1)) := by
  have hiw : i + 1 < w.length := by omega
  have hit : i + 1 < (w.take k).length := by simp only [List.length_take]; omega
  rw [conf?, dite_eq_left hit, conf?, dite_eq_left hiw, Option.map_some]
  congr 1
  have htake_i : (w.take k).take i = w.take i :=
    List.take_take.trans (by simp [Nat.min_eq_left (by omega : i ≤ k)])
  have hget0 : (w.take k)[i] = w[i] := List.getElem_take
  have hget1 : (w.take k)[i + 1] = w[i + 1] := List.getElem_take
  have hdrop : (w.take k).drop (i + 2) = (w.drop (i + 2)).take (k - (i + 2)) := List.drop_take
  rw [htake_i, hget0, hget1, hdrop, List.take_append, List.length_take,
    Nat.min_eq_left (by omega : i ≤ w.length), List.take_take,
    Nat.min_eq_right (by omega : i ≤ k - 1)]
  have hsub : k - 1 - i = (k - (i + 2)) + 1 := by omega
  rw [hsub, List.take_succ_cons]

theorem conf?_drop_of_le {w : List α} {i k : ℕ} (hki : k ≤ i) (hiw : i + 1 < w.length) :
    conf? (w.drop k) (i - k) = (conf? w i).map (List.drop k) := by
  have hid : (i - k) + 1 < (w.drop k).length := by simp only [List.length_drop]; omega
  rw [conf?, dite_eq_left hid, conf?, dite_eq_left hiw, Option.map_some]
  congr 1
  have htake : (w.drop k).take (i - k) = (w.take i).drop k := by
    rw [List.take_drop, Nat.add_sub_of_le hki]
  have hget0 : (w.drop k)[i - k] = w[i] := by
    rw [List.getElem_drop]; congr 1; omega
  have hget1 : (w.drop k)[(i - k) + 1] = w[i + 1] := by
    rw [List.getElem_drop]; congr 1; omega
  have hdrop : (w.drop k).drop ((i - k) + 2) = w.drop (i + 2) := by
    rw [List.drop_drop]; congr 1; omega
  rw [htake, hget0, hget1, hdrop, List.drop_append_of_le_length]
  simp only [List.length_take]; omega

theorem conb?_take_of_lt {w : List α} {i k : ℕ} (hi0 : 0 < i) (hik : i < k)
    (hk : k ≤ w.length) :
    conb? (w.take k) i = (conb? w i).map (List.take (k - 1)) := by
  have hiw : i < w.length := by omega
  have hit : i < (w.take k).length := by simp only [List.length_take]; omega
  rw [conb?, dite_eq_left ⟨hi0, hit⟩, conb?, dite_eq_left ⟨hi0, hiw⟩, Option.map_some]
  congr 1
  have htake_i : (w.take k).take (i - 1) = w.take (i - 1) :=
    List.take_take.trans (by simp [Nat.min_eq_left (by omega : i - 1 ≤ k)])
  have hget0 : (w.take k)[i - 1] = w[i - 1] := List.getElem_take
  have hget1 : (w.take k)[i] = w[i] := List.getElem_take
  have hdrop : (w.take k).drop (i + 1) = (w.drop (i + 1)).take (k - (i + 1)) := List.drop_take
  rw [htake_i, hget0, hget1, hdrop, List.take_append, List.length_take,
    Nat.min_eq_left (by omega : i - 1 ≤ w.length), List.take_take,
    Nat.min_eq_right (by omega : i - 1 ≤ k - 1)]
  have hsub : k - 1 - (i - 1) = (k - (i + 1)) + 1 := by omega
  rw [hsub, List.take_succ_cons]

theorem conb?_drop_of_lt {w : List α} {i k : ℕ} (hki : k < i) (hiw : i < w.length) :
    conb? (w.drop k) (i - k) = (conb? w i).map (List.drop k) := by
  have hid : 0 < i - k ∧ i - k < (w.drop k).length := by
    simp only [List.length_drop]; omega
  rw [conb?, dite_eq_left hid, conb?, dite_eq_left ⟨by omega, hiw⟩, Option.map_some]
  congr 1
  have htake : (w.drop k).take (i - k - 1) = (w.take (i - 1)).drop k := by
    rw [List.take_drop]
    have : k + (i - k - 1) = i - 1 := by omega
    rw [this]
  have hget0 : (w.drop k)[i - k - 1] = w[i - 1] := by
    rw [List.getElem_drop]; congr 1; omega
  have hget1 : (w.drop k)[i - k] = w[i] := by
    rw [List.getElem_drop]; congr 1; omega
  have hdrop : (w.drop k).drop (i - k + 1) = w.drop (i + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [htake, hget0, hget1, hdrop, List.drop_append_of_le_length]
  simp only [List.length_take]; omega

end Contractions

/-! ### 2. Mould variance operators `Var_c` and `∇` -/

section NablaDef

variable {α : Type*}

/-- Classical diagonal derivation `∇(M)^w = ω(w) M^w` from Equation `(565)`. -/
def nablaMould (ω : α → ℂ) (M : Mould α) : Mould α :=
  ⟨fun w ↦ (w.map ω).sum * M w⟩

@[simp] theorem nablaMould_apply (ω : α → ℂ) (M : Mould α) (w : List α) :
    nablaMould ω M w = (w.map ω).sum * M w := rfl

theorem nablaMould_nil (ω : α → ℂ) (M : Mould α) :
    nablaMould ω M [] = 0 := by
  simp [nablaMould]

/-- `∇` as a `ℂ`-linear endomorphism of the associative mould algebra `Mould α` (line 580). -/
def nablaMouldLinearMap (ω : α → ℂ) : Module.End ℂ (Mould α) where
  toFun := nablaMould ω
  map_add' := fun M N ↦ by ext w; simp [nablaMould, mul_add]
  map_smul' := fun a M ↦ by ext w; simp [nablaMould]; ring

@[simp] theorem nablaMouldLinearMap_apply (ω : α → ℂ) (M : Mould α) :
    nablaMouldLinearMap ω M = nablaMould ω M := rfl

end NablaDef

section VarianceDefinitions

variable {α : Type*} [Add α] [DecidableEq α]

/-- Position-`i` variance `Var_{c,i}(M)^w` from Equation `(298)` of the source paper. -/
def varAt (ω : α → ℂ) (c : α) (M : Mould α) (w : List α) (i : Fin w.length) : ℂ :=
  if w[i] = c then
    ω c * M w + evalOpt M (conf? w i.val) - evalOpt M (conb? w i.val)
  else
    0

/-- Mould variance `Var_c(M)^w = ∑_{i=1}^{l(w)} Var_{c,i}(M)^w` from Equations `(294)` and
`(445)`. -/
def varMould (ω : α → ℂ) (c : α) (M : Mould α) : Mould α :=
  ⟨fun w ↦ ∑ i : Fin w.length, varAt ω c M w i⟩

@[simp] theorem varMould_apply (ω : α → ℂ) (c : α) (M : Mould α) (w : List α) :
    varMould ω c M w = ∑ i : Fin w.length, varAt ω c M w i := rfl

theorem varMould_nil (ω : α → ℂ) (c : α) (M : Mould α) :
    varMould ω c M [] = 0 := by
  simp [varMould]

@[simp] theorem varMould_zero (ω : α → ℂ) (c : α) :
    varMould ω c (0 : Mould α) = 0 := by
  ext w
  rw [varMould_apply, zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [varAt, zero_apply, mul_zero, zero_add]
  split_ifs
  · cases conf? w i.val <;> cases conb? w i.val <;> simp
  · rfl

@[simp] theorem varMould_one (ω : α → ℂ) (c : α) :
    varMould ω c (1 : Mould α) = 0 := by
  ext w
  rw [varMould_apply, zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hiw := i.isLt
  simp only [varAt]
  split_ifs with hwc
  · have hw0 : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hconf : evalOpt (1 : Mould α) (conf? w i.val) = 0 := by
      cases hc : conf? w i.val with
      | none => rfl
      | some u =>
        have hlen := (length_eq_of_mem_conf? hc).2
        have hu0 : u ≠ [] := List.ne_nil_of_length_pos (by omega)
        simp [hu0]
    have hconb : evalOpt (1 : Mould α) (conb? w i.val) = 0 := by
      cases hc : conb? w i.val with
      | none => rfl
      | some u =>
        have hlen := (length_eq_of_mem_conb? hc).2
        have hu0 : u ≠ [] := List.ne_nil_of_length_pos (by omega)
        simp [hu0]
    simp [hw0, hconf, hconb]
  · rfl

@[simp] theorem varMould_add (ω : α → ℂ) (c : α) (M N : Mould α) :
    varMould ω c (M + N) = varMould ω c M + varMould ω c N := by
  ext w
  simp only [varMould_apply, add_apply, ← Finset.sum_add_distrib, varAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · cases conf? w i.val <;> cases conb? w i.val <;> simp <;> ring
  · ring

@[simp] theorem varMould_neg (ω : α → ℂ) (c : α) (M : Mould α) :
    varMould ω c (-M) = -varMould ω c M := by
  ext w
  simp only [varMould_apply, neg_apply, ← Finset.sum_neg_distrib, varAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · cases conf? w i.val <;> cases conb? w i.val <;> simp <;> ring
  · ring

@[simp] theorem varMould_sub (ω : α → ℂ) (c : α) (M N : Mould α) :
    varMould ω c (M - N) = varMould ω c M - varMould ω c N := by
  rw [sub_eq_add_neg, varMould_add, varMould_neg, ← sub_eq_add_neg]

@[simp] theorem varMould_smul (ω : α → ℂ) (c : α) (a : ℂ) (M : Mould α) :
    varMould ω c (a • M) = a • varMould ω c M := by
  ext w
  simp only [varMould_apply, smul_apply, Finset.mul_sum, varAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · cases conf? w i.val <;> cases conb? w i.val <;> simp <;> ring
  · ring

/-- Explicit formula `(744)` for `Var_c(I)` where `I = unitMould α`. -/
theorem varMould_unitMould (ω : α → ℂ) (c : α) (w : List α) :
    varMould ω c (unitMould α) w =
      match w with
      | [a] => if a = c then ω c else 0
      | [a, b] => (if a = c then (1 : ℂ) else 0) - (if b = c then 1 else 0)
      | _ => 0 := by
  match w with
  | [] => simp
  | [a] =>
    rw [varMould_apply]
    change ∑ i : Fin 1, varAt ω c (unitMould α) [a] i = _
    rw [Fin.sum_univ_one]
    simp only [varAt, Fin.val_zero]
    by_cases hac : a = c
    · subst hac
      simp [conf?, conb?]
    · simp [hac]
  | [a, b] =>
    rw [varMould_apply]
    change ∑ i : Fin 2, varAt ω c (unitMould α) [a, b] i = _
    rw [Fin.sum_univ_two]
    simp only [varAt, Fin.val_zero, Fin.val_one]
    by_cases hac : a = c <;> by_cases hbc : b = c <;> simp [hac, hbc, conf?, conb?]
  | a :: b :: d :: u =>
    rw [varMould_apply]
    have hzero : ∀ i : Fin (a :: b :: d :: u).length,
        varAt ω c (unitMould α) (a :: b :: d :: u) i = 0 := by
      intro i
      simp only [varAt]
      split_ifs with hwc
      · have hwlen : (unitMould α) (a :: b :: d :: u) = 0 := by simp
        have hconf : evalOpt (unitMould α) (conf? (a :: b :: d :: u) i.val) = 0 := by
          cases hc : conf? (a :: b :: d :: u) i.val with
          | none => rfl
          | some z =>
            have hlen := (length_eq_of_mem_conf? hc).1
            simp only [List.length_cons] at hlen
            have hz : z.length ≠ 1 := by omega
            simp [hz]
        have hconb : evalOpt (unitMould α) (conb? (a :: b :: d :: u) i.val) = 0 := by
          cases hc : conb? (a :: b :: d :: u) i.val with
          | none => rfl
          | some z =>
            have hlen := (length_eq_of_mem_conb? hc).1
            simp only [List.length_cons] at hlen
            have hz : z.length ≠ 1 := by omega
            simp [hz]
        simp [hwlen, hconf, hconb]
      · rfl
    rw [Finset.sum_eq_zero fun i _ ↦ hzero i]

/-- Equation `(773)`: when `ω(c) = 0`, `Var_c(I) = I_c × I - I × I_c`. -/
theorem varMould_unitMould_of_weight_zero {ω : α → ℂ} {c : α} (hc : ω c = 0) :
    varMould ω c (unitMould α) =
      letterMould c * unitMould α - unitMould α * letterMould c := by
  ext w
  rw [varMould_unitMould, hc, sub_apply]
  match w with
  | [] => simp [letterMould_mul, mul_letterMould]
  | [a] =>
    rw [letterMould_mul, mul_letterMould]
    by_cases hac : a = c <;> simp [hac]
  | [a, b] =>
    rw [letterMould_mul, mul_letterMould]
    by_cases hac : a = c <;> by_cases hbc : b = c <;> simp [hac, hbc]
  | a :: b :: d :: u =>
    rw [letterMould_mul, mul_letterMould]
    simp

end VarianceDefinitions

/-! ### 3. Theorem 2: `Var_c` is a derivation on `Mould α` -/

section VarianceDerivation

variable {α : Type*} [Add α]

private lemma mul_evalOpt_conf? (M N : Mould α) (w : List α) (i : ℕ) :
    evalOpt (M * N) (conf? w i) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i < j.val),
        evalOpt M (conf? (w.take j.val) i) * N (w.drop j.val)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val ≤ i),
        M (w.take j.val) * evalOpt N (conf? (w.drop j.val) (i - j.val))) := by
  by_cases hi : i + 1 < w.length
  · have hconf : conf? w i = some (w.take i ++ (w[i] + w[i + 1]) :: w.drop (i + 2)) :=
      dite_eq_left hi
    set u := w.take i ++ (w[i] + w[i + 1]) :: w.drop (i + 2)
    have hulen : u.length + 1 = w.length := (length_eq_of_mem_conf? hconf).1
    rw [hconf, evalOpt_some, mul_apply_fin]
    have hsplit : (Finset.univ : Finset (Fin (u.length + 1))) =
        (Finset.univ.filter fun k : Fin (u.length + 1) ↦ i < k.val) ∪
        (Finset.univ.filter fun k : Fin (u.length + 1) ↦ k.val ≤ i) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true trivial (Nat.lt_or_ge i k.val)
    have hdisj : Disjoint
        (Finset.univ.filter fun k : Fin (u.length + 1) ↦ i < k.val)
        (Finset.univ.filter fun k : Fin (u.length + 1) ↦ k.val ≤ i) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · have hzero_end :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i < j.val),
            evalOpt M (conf? (w.take j.val) i) * N (w.drop j.val) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i + 1 < j.val),
            evalOpt M (conf? (w.take j.val) i) * N (w.drop j.val) := by
        refine (Finset.sum_subset ?_ fun j hj hnot ↦ ?_).symm
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hnot
          have hjw : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
          have hlen : (w.take j.val).length ≤ i + 1 := by simp only [List.length_take]; omega
          rw [conf?_eq_none hlen, evalOpt_none, zero_mul]
      rw [hzero_end]
      refine Finset.sum_nbij'
        (fun k ↦ ⟨k.val + 1, by have hk := k.isLt; omega⟩)
        (fun j ↦ ⟨j.val - 1, by have hj := j.isLt; omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · intro k _; ext; simp
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        ext; simp; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hku : k.val < u.length + 1 := k.isLt
        have hct := conf?_take_of_lt (w := w) (i := i) (k := k.val + 1) (by omega) (by omega)
        have hsub : k.val + 1 - 1 = k.val := by omega
        rw [hconf, Option.map_some, hsub] at hct
        have hdrop : w.drop (k.val + 1) = u.drop k.val := by
          have hlen_ti : (w.take i).length = i := List.length_take_of_le (by omega)
          have hnil : (w.take i).drop k.val = [] :=
            List.drop_eq_nil_of_le (by rw [hlen_ti]; omega)
          dsimp [u]
          rw [List.drop_append, hlen_ti, hnil, List.nil_append]
          have hsub2 : k.val - i = (k.val - i - 1) + 1 := by omega
          rw [hsub2, List.drop_succ_cons, List.drop_drop]
          congr 1; omega
        rw [hct, evalOpt_some, hdrop]
    · refine Finset.sum_nbij'
        (fun k ↦ ⟨k.val, by have hk := k.isLt; omega⟩)
        (fun j ↦ ⟨min j.val u.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact le_trans (Nat.min_le_left _ _) hj
      · intro k _
        have hk : k.val ≤ u.length := Nat.lt_succ_iff.mp k.isLt
        ext; simp [Nat.min_eq_left hk]
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        ext; simp [Nat.min_eq_left (by omega : j.val ≤ u.length)]
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hcd := conf?_drop_of_le (w := w) (i := i) (k := k.val) hk hi
        rw [hconf, Option.map_some] at hcd
        have htake : u.take k.val = w.take k.val := by
          dsimp [u]
          rw [List.take_append_of_le_length (by simp only [List.length_take]; omega),
            List.take_take, Nat.min_eq_left (by omega : k.val ≤ i)]
        rw [hcd, evalOpt_some, htake]
  · have hnone : conf? w i = none := conf?_eq_none (by omega)
    rw [hnone, evalOpt_none, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hlen : (w.drop j.val).length ≤ (i - j.val) + 1 := by
        simp only [List.length_drop]; omega
      rw [conf?_eq_none hlen, evalOpt_none, mul_zero]
    · intro j _
      have hlen : (w.take j.val).length ≤ i + 1 := by simp only [List.length_take]; omega
      rw [conf?_eq_none hlen, evalOpt_none, zero_mul]

private lemma mul_evalOpt_conb? (M N : Mould α) (w : List α) (i : ℕ) :
    evalOpt (M * N) (conb? w i) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i < j.val),
        evalOpt M (conb? (w.take j.val) i) * N (w.drop j.val)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val ≤ i),
        M (w.take j.val) * evalOpt N (conb? (w.drop j.val) (i - j.val))) := by
  by_cases hi : 0 < i ∧ i < w.length
  · have hconb : conb? w i = some (w.take (i - 1) ++ (w[i - 1] + w[i]) :: w.drop (i + 1)) :=
      dite_eq_left hi
    set u := w.take (i - 1) ++ (w[i - 1] + w[i]) :: w.drop (i + 1)
    have hulen : u.length + 1 = w.length := (length_eq_of_mem_conb? hconb).1
    rw [hconb, evalOpt_some, mul_apply_fin]
    have hsplit : (Finset.univ : Finset (Fin (u.length + 1))) =
        (Finset.univ.filter fun k : Fin (u.length + 1) ↦ i ≤ k.val) ∪
        (Finset.univ.filter fun k : Fin (u.length + 1) ↦ k.val < i) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true trivial (Nat.lt_or_ge k.val i).symm
    have hdisj : Disjoint
        (Finset.univ.filter fun k : Fin (u.length + 1) ↦ i ≤ k.val)
        (Finset.univ.filter fun k : Fin (u.length + 1) ↦ k.val < i) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_nbij'
        (fun k ↦ ⟨k.val + 1, by have hk := k.isLt; omega⟩)
        (fun j ↦ ⟨j.val - 1, by have hj := j.isLt; omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · intro k _; ext; simp
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        ext; simp; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hku : k.val < u.length + 1 := k.isLt
        have hct := conb?_take_of_lt (w := w) (i := i) (k := k.val + 1) hi.1 (by omega) (by omega)
        have hsub : k.val + 1 - 1 = k.val := by omega
        rw [hconb, Option.map_some, hsub] at hct
        have hdrop : w.drop (k.val + 1) = u.drop k.val := by
          have hlen_ti1 : (w.take (i - 1)).length = i - 1 := List.length_take_of_le (by omega)
          have hnil : (w.take (i - 1)).drop k.val = [] :=
            List.drop_eq_nil_of_le (by rw [hlen_ti1]; omega)
          dsimp [u]
          rw [List.drop_append, hlen_ti1, hnil, List.nil_append]
          have hsub2 : k.val - (i - 1) = (k.val - i) + 1 := by omega
          rw [hsub2, List.drop_succ_cons, List.drop_drop]
          congr 1; omega
        rw [hct, evalOpt_some, hdrop]
    · have hzero_end :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val ≤ i),
            M (w.take j.val) * evalOpt N (conb? (w.drop j.val) (i - j.val)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val < i),
            M (w.take j.val) * evalOpt N (conb? (w.drop j.val) (i - j.val)) := by
        refine (Finset.sum_subset ?_ fun j hj hnot ↦ ?_).symm
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hnot
          have hsub : i - j.val = 0 := by omega
          rw [hsub, conb?_zero, evalOpt_none, mul_zero]
      rw [hzero_end]
      refine Finset.sum_nbij'
        (fun k ↦ ⟨k.val, by have hk := k.isLt; omega⟩)
        (fun j ↦ ⟨min j.val u.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_le_of_lt (Nat.min_le_left _ _) hj
      · intro k _
        have hk : k.val ≤ u.length := Nat.lt_succ_iff.mp k.isLt
        ext; simp [Nat.min_eq_left hk]
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        ext; simp [Nat.min_eq_left (by omega : j.val ≤ u.length)]
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hcd := conb?_drop_of_lt (w := w) (i := i) (k := k.val) hk hi.2
        rw [hconb, Option.map_some] at hcd
        have htake : u.take k.val = w.take k.val := by
          dsimp [u]
          rw [List.take_append_of_le_length (by simp only [List.length_take]; omega),
            List.take_take, Nat.min_eq_left (by omega : k.val ≤ i - 1)]
        rw [hcd, evalOpt_some, htake]
  · have hnone : conb? w i = none := conb?_eq_none (by omega)
    rw [hnone, evalOpt_none, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hlen : i - j.val = 0 ∨ (w.drop j.val).length ≤ i - j.val := by
        simp only [List.length_drop]; omega
      rw [conb?_eq_none hlen, evalOpt_none, mul_zero]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjle : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
      have hlen : i = 0 ∨ (w.take j.val).length ≤ i := by
        simp only [List.length_take]; omega
      rw [conb?_eq_none hlen, evalOpt_none, zero_mul]

section Decidable

variable [DecidableEq α]

private def varAtNat (ω : α → ℂ) (c : α) (M : Mould α) (w : List α) (i : ℕ) : ℂ :=
  if h : i < w.length then varAt ω c M w ⟨i, h⟩ else 0

private lemma varMould_eq_sum_range (ω : α → ℂ) (c : α) (M : Mould α) (w : List α) :
    varMould ω c M w = ∑ i ∈ Finset.range w.length, varAtNat ω c M w i := by
  cases w with
  | nil => simp [varMould_apply]
  | cons a l =>
    rw [varMould_apply]
    refine Finset.sum_nbij' (fun i ↦ i.val)
      (fun i ↦ ⟨min i l.length, by simp only [List.length_cons]; omega⟩)
      (fun i _ ↦ Finset.mem_range.mpr i.isLt)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ by
        have hi : i.val ≤ l.length := Nat.lt_succ_iff.mp i.isLt
        ext; simp [Nat.min_eq_left hi])
      (fun i hi ↦ by
        have hi' := Finset.mem_range.mp hi
        simp only [List.length_cons] at hi'
        simp [Nat.min_eq_left (Nat.lt_succ_iff.mp hi')])
      (fun i _ ↦ by
        rw [varAtNat, dite_eq_left i.isLt])

private lemma varAtNat_take (ω : α → ℂ) (c : α) (M : Mould α) (w : List α) {i k : ℕ}
    (hik : i < k) (hk : k ≤ w.length) :
    varAtNat ω c M (w.take k) i =
      if w[i]'(by omega) = c then
        ω c * M (w.take k) + evalOpt M (conf? (w.take k) i) - evalOpt M (conb? (w.take k) i)
      else 0 := by
  have hi : i < (w.take k).length := by simp only [List.length_take]; omega
  rw [varAtNat, dite_eq_left hi, varAt]
  have hget : (w.take k)[i]'hi = w[i]'(by omega) := List.getElem_take
  simp [hget]

private lemma varAtNat_drop (ω : α → ℂ) (c : α) (N : Mould α) (w : List α) {i k : ℕ}
    (hki : k ≤ i) (hiw : i < w.length) :
    varAtNat ω c N (w.drop k) (i - k) =
      if w[i]'hiw = c then
        ω c * N (w.drop k) + evalOpt N (conf? (w.drop k) (i - k)) -
          evalOpt N (conb? (w.drop k) (i - k))
      else 0 := by
  have hi : i - k < (w.drop k).length := by simp only [List.length_drop]; omega
  rw [varAtNat, dite_eq_left hi, varAt]
  have hget : (w.drop k)[i - k]'hi = w[i]'hiw := by
    rw [List.getElem_drop]; congr 1; omega
  simp [hget]

private lemma varAtNat_mul_split (ω : α → ℂ) (c : α) (M N : Mould α) (w : List α) {i : ℕ}
    (hiw : i < w.length) :
    varAtNat ω c (M * N) w i =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i < j.val),
        varAtNat ω c M (w.take j.val) i * N (w.drop j.val)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val ≤ i),
        M (w.take j.val) * varAtNat ω c N (w.drop j.val) (i - j.val)) := by
  rw [varAtNat, dite_eq_left hiw, varAt]
  change (if w[i]'hiw = c then _ else _) = _
  by_cases hwc : w[i]'hiw = c
  · rw [ite_eq_left hwc]
    have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i < j.val),
        varAtNat ω c M (w.take j.val) i * N (w.drop j.val)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i < j.val),
        ω c * M (w.take j.val) * N (w.drop j.val)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i < j.val),
        evalOpt M (conf? (w.take j.val) i) * N (w.drop j.val)) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i < j.val),
        evalOpt M (conb? (w.take j.val) i) * N (w.drop j.val)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j.val := (Finset.mem_filter.mp hj).2
      have hjw : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
      rw [varAtNat_take ω c M w hij hjw, ite_eq_left hwc]
      ring
    have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val ≤ i),
        M (w.take j.val) * varAtNat ω c N (w.drop j.val) (i - j.val)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val ≤ i),
        ω c * M (w.take j.val) * N (w.drop j.val)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val ≤ i),
        M (w.take j.val) * evalOpt N (conf? (w.drop j.val) (i - j.val))) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val ≤ i),
        M (w.take j.val) * evalOpt N (conb? (w.drop j.val) (i - j.val))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j.val ≤ i := (Finset.mem_filter.mp hj).2
      rw [varAtNat_drop ω c N w hji hiw, ite_eq_left hwc]
      ring
    rw [h1, h2]
    have hsplit : (Finset.univ : Finset (Fin (w.length + 1))) =
        (Finset.univ.filter fun j : Fin (w.length + 1) ↦ i < j.val) ∪
        (Finset.univ.filter fun j : Fin (w.length + 1) ↦ j.val ≤ i) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true trivial (Nat.lt_or_ge i j.val)
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin (w.length + 1) ↦ i < j.val)
        (Finset.univ.filter fun j : Fin (w.length + 1) ↦ j.val ≤ i) := by
      rw [Finset.disjoint_filter]; intro _ _ h1' h2'; omega
    have hom : ω c * (M * N) w =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i < j.val),
          ω c * M (w.take j.val) * N (w.drop j.val)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val ≤ i),
          ω c * M (w.take j.val) * N (w.drop j.val)) := by
      rw [← Finset.sum_union hdisj, ← hsplit, mul_apply_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hom, mul_evalOpt_conf?, mul_evalOpt_conb?]
    ring
  · rw [ite_eq_right hwc, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j hj
      have hji : j.val ≤ i := (Finset.mem_filter.mp hj).2
      rw [varAtNat_drop ω c N w hji hiw, ite_eq_right hwc, mul_zero]
    · intro j hj
      have hij : i < j.val := (Finset.mem_filter.mp hj).2
      have hjw : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
      rw [varAtNat_take ω c M w hij hjw, ite_eq_right hwc, zero_mul]

/-- **Theorem 2**: For every letter `c`, `Var_c` is a derivation on `Mould α`,
satisfying `Var_c(M × N) = Var_c(M) × N + M × Var_c(N)` for all moulds `M, N`. -/
theorem varMould_mul (ω : α → ℂ) (c : α) (M N : Mould α) :
    varMould ω c (M * N) = varMould ω c M * N + M * varMould ω c N := by
  ext w
  rw [varMould_eq_sum_range, add_apply, mul_apply_fin, mul_apply_fin]
  have hsplit : ∑ i ∈ Finset.range w.length, varAtNat ω c (M * N) w i =
      (∑ i ∈ Finset.range w.length,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ i < j.val),
          varAtNat ω c M (w.take j.val) i * N (w.drop j.val)) +
      (∑ i ∈ Finset.range w.length,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j.val ≤ i),
          M (w.take j.val) * varAtNat ω c N (w.drop j.val) (i - j.val)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact varAtNat_mul_split ω c M N w (Finset.mem_range.mp hi)
  rw [hsplit]
  congr 1
  · simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    have hjw : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
    have hfilt : (Finset.range w.length).filter (fun i ↦ i < j.val) =
        Finset.range (w.take j.val).length := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, List.length_take]
      omega
    rw [hfilt, ← Finset.sum_mul, varMould_eq_sum_range]
  · simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum, varMould_eq_sum_range]
    congr 1
    refine Finset.sum_nbij' (fun i ↦ i - j.val) (fun k ↦ j.val + k)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, List.length_drop] at hi ⊢; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, List.length_drop] at hk ⊢; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi; omega
    · intro k _; omega

/-- `Var_c` as a `ℂ`-linear endomorphism of the associative mould algebra `Mould α`. -/
def varMouldLinearMap (ω : α → ℂ) (c : α) : Module.End ℂ (Mould α) where
  toFun := varMould ω c
  map_add' := varMould_add ω c
  map_smul' := fun a M ↦ varMould_smul ω c a M

@[simp] theorem varMouldLinearMap_apply (ω : α → ℂ) (c : α) (M : Mould α) :
    varMouldLinearMap ω c M = varMould ω c M := rfl

end Decidable

end VarianceDerivation

/-! ### 4. Theorem 3: `∑_{a ∈ A} Var_a = ∇` -/

section NablaIdentity

variable {α : Type*} [Add α]

/-- **Theorem 3**: On any finite alphabet `S` containing all letters of `w`,
`∑_{a ∈ S} Var_a(M)^w = ∇(M)^w`. -/
theorem sum_varMould_eq_nablaMould [DecidableEq α] (ω : α → ℂ) (S : Finset α) (M : Mould α)
    (w : List α) (hw : ∀ x ∈ w, x ∈ S) :
    ∑ a ∈ S, varMould ω a M w = nablaMould ω M w := by
  simp_rw [varMould_apply]
  rw [Finset.sum_comm]
  have hpos : ∀ i : Fin w.length,
      (∑ a ∈ S, varAt ω a M w i) =
        ω (w[i]) * M w + evalOpt M (conf? w i.val) - evalOpt M (conb? w i.val) := by
    intro i
    simp only [varAt]
    rw [Finset.sum_ite_eq]
    exact ite_eq_left (hw (w[i]) (List.getElem_mem i.isLt))
  simp_rw [hpos]
  have hsplit : (∑ i : Fin w.length,
        (ω (w[i]) * M w + evalOpt M (conf? w i.val) - evalOpt M (conb? w i.val))) =
      (∑ i : Fin w.length, ω (w[i])) * M w +
        ((∑ i : Fin w.length, evalOpt M (conf? w i.val)) -
         (∑ i : Fin w.length, evalOpt M (conb? w i.val))) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  have htele : (∑ i : Fin w.length, evalOpt M (conf? w i.val)) =
      ∑ i : Fin w.length, evalOpt M (conb? w i.val) := by
    cases hlen : w.length with
    | zero => simp
    | succ r =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      have hlast : evalOpt M (conf? w (Fin.last r).val) = 0 := by
        rw [conf?_eq_none (by simp [hlen]), evalOpt_none]
      have hfirst : evalOpt M (conb? w (0 : Fin (r + 1)).val) = 0 := by
        rw [Fin.val_zero, conb?_zero, evalOpt_none]
      rw [hlast, hfirst, add_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_castSucc, Fin.val_succ, conf?_eq_conb?_succ (by omega)]
  rw [htele, sub_self, add_zero, nablaMould_apply]
  congr 1
  have hmap : (w.map ω).sum = ∑ i : Fin (w.map ω).length, (w.map ω)[i] :=
    (Fin.sum_univ_getElem (w.map ω)).symm
  rw [hmap]
  refine Finset.sum_nbij' (fun i ↦ ⟨i.val, by simp [i.isLt]⟩)
    (fun j ↦ ⟨j.val, by have hj := j.isLt; simp only [List.length_map] at hj; exact hj⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)

/-- Derivation property of `∇` on the associative mould algebra `Mould α` (line 580). -/
theorem nablaMould_mul (ω : α → ℂ) (M N : Mould α) :
    nablaMould ω (M * N) = nablaMould ω M * N + M * nablaMould ω N := by
  classical
  ext w
  let S : Finset α := w.toFinset
  have hw : ∀ x ∈ w, x ∈ S := fun x hx ↦ List.mem_toFinset.mpr hx
  have htake : ∀ j : Fin (w.length + 1), ∀ x ∈ w.take j.val, x ∈ S :=
    fun j x hx ↦ hw x (List.mem_of_mem_take hx)
  have hdrop : ∀ j : Fin (w.length + 1), ∀ x ∈ w.drop j.val, x ∈ S :=
    fun j x hx ↦ hw x (List.mem_of_mem_drop hx)
  rw [← sum_varMould_eq_nablaMould ω S (M * N) w hw, add_apply, mul_apply_fin, mul_apply_fin]
  simp_rw [varMould_mul, add_apply, mul_apply_fin]
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := S)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_varMould_eq_nablaMould ω S M (w.take j.val) (htake j)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, sum_varMould_eq_nablaMould ω S N (w.drop j.val) (hdrop j)]

end NablaIdentity

/-! ### 5. Counterexample to Theorem 1 (`lines 317–319`) for `c ∉ A(X)` with multiplicity `≥ 2` -/

section Counterexample

/-- Explicit counterexample to the auxiliary claim at lines 317–319 of `main.tex`: for a
universal alternal mould `M` (here `evalUniversal F ω` with `F 2 x = x 0 - x 1` and
`F 3 x = x 0 - 2 * x 1 + x 2`), on the word `w = [c, a, c]` containing `c` twice with `c ≠ a`,
`ω c = 1`, `ω a = 0`, we have `varAt ω c M [c, a, c] ⟨0, ...⟩ = 2 ≠ 0` and
`varMould ω c M [c, a, c] = 4 ≠ 0`. -/
theorem exists_counterexample_varAt_notMem_alphabet :
    ∃ (ω : ℤ → ℂ) (c a : ℤ) (M : Mould ℤ),
      c ≠ a ∧ IsUniversal ω M ∧ IsAlternal M ∧
      varAt ω c M [c, a, c] ⟨0, by simp⟩ ≠ 0 ∧
      varMould ω c M [c, a, c] ≠ 0 := by
  let ω : ℤ → ℂ := fun n ↦ if n = 1 then 1 else 0
  let F : (r : ℕ) → (Fin r → ℂ) → ℂ := fun r x ↦
    if h2 : r = 2 then x ⟨0, by omega⟩ - x ⟨1, by omega⟩
    else if h3 : r = 3 then x ⟨0, by omega⟩ - 2 * x ⟨1, by omega⟩ + x ⟨2, by omega⟩
    else 0
  let M : Mould ℤ := evalUniversal F ω
  refine ⟨ω, 1, 0, M, by decide, isUniversal_evalUniversal F ω, ?_, ?_, ?_⟩
  · rw [isAlternal_iff]
    refine ⟨by simp [M, F], fun u v hu hv ↦ ?_⟩
    cases u with
    | nil => exact absurd rfl hu
    | cons x1 u1 =>
      cases u1 with
      | nil =>
        cases v with
        | nil => exact absurd rfl hv
        | cons y1 v1 =>
          cases v1 with
          | nil =>
            simp [M, F, List.shufSum_def, List.shuffleWords_cons_cons]
          | cons y2 v2 =>
            cases v2 with
            | nil =>
              simp [M, F, List.shufSum_def, List.shuffleWords_cons_cons]
              ring
            | cons y3 v3 =>
              rw [List.shufSum_def]
              refine List.sum_eq_zero fun z hz ↦ ?_
              simp only [List.mem_map] at hz
              rcases hz with ⟨w, hw, rfl⟩
              have hlen := List.length_mem_shuffleWords hw
              simp at hlen
              simp [M, F, show w.length ≠ 2 by omega, show w.length ≠ 3 by omega]
      | cons x2 u2 =>
        cases u2 with
        | nil =>
          cases v with
          | nil => exact absurd rfl hv
          | cons y1 v1 =>
            cases v1 with
            | nil =>
              simp [M, F, List.shufSum_def, List.shuffleWords_cons_cons]
              ring
            | cons y2 v2 =>
              rw [List.shufSum_def]
              refine List.sum_eq_zero fun z hz ↦ ?_
              simp only [List.mem_map] at hz
              rcases hz with ⟨w, hw, rfl⟩
              have hlen := List.length_mem_shuffleWords hw
              simp at hlen
              simp [M, F, show w.length ≠ 2 by omega, show w.length ≠ 3 by omega]
        | cons x3 u3 =>
          cases v with
          | nil => exact absurd rfl hv
          | cons y1 v1 =>
            rw [List.shufSum_def]
            refine List.sum_eq_zero fun z hz ↦ ?_
            simp only [List.mem_map] at hz
            rcases hz with ⟨w, hw, rfl⟩
            have hlen := List.length_mem_shuffleWords hw
            simp at hlen
            simp [M, F, show w.length ≠ 2 by omega, show w.length ≠ 3 by omega]
  · simp [varAt, conf?, conb?, M, F, ω]
  · rw [varMould_apply]
    change ∑ i : Fin 3, varAt ω 1 M [1, 0, 1] i ≠ 0
    rw [Fin.sum_univ_three]
    simp [varAt, conf?, conb?, M, F, ω]

/-- Counterexample falsifying the intermediate remark at `main.tex:771` (`ω(c) = 0 → Var_c(I) = 0`):
on `ℤ` with `ω = 0` and `c = 0`, `m = 1`, `Var_0(I)^{[0, 1]} = 1 ≠ 0` and
`Var_0(I)^{[1, 0]} = -1 ≠ 0`. -/
theorem exists_counterexample_varMould_unitMould_ne_zero :
    ∃ (ω : ℤ → ℂ) (c m : ℤ), (∀ a b, ω (a + b) = ω a + ω b) ∧ ω c = 0 ∧ c ≠ m ∧
      varMould ω c (unitMould ℤ) [c, m] = 1 ∧
      varMould ω c (unitMould ℤ) [m, c] = -1 ∧
      varMould ω c (unitMould ℤ) ≠ 0 := by
  refine ⟨fun _ ↦ 0, 0, 1, fun _ _ ↦ by simp, rfl, by decide, ?_, ?_, ?_⟩
  · rw [varMould_unitMould]; simp
  · rw [varMould_unitMould]; simp
  · intro h
    have hcm := congrArg (fun M : Mould ℤ ↦ M [0, 1]) h
    rw [varMould_unitMould, zero_apply] at hcm
    simp at hcm

end Counterexample

end Mould

end Papers.arxiv_2601_05382
