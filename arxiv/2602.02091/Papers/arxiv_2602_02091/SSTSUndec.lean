module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Papers.arxiv_2602_02091.SSTS
import Mathlib.Computability.RE

/-!
# Undecidability of Problem $\mathbf{0}^+ \Rightarrow^* \mathbf{1}^+$

This module proves Theorem `thm:ssts_undec` from `arXiv:2602.02091` unconditionally under standard
Lean axioms: the halting problem for partial recursive codes many-one reduces to Problem
$\mathbf{0}^+ \Rightarrow^* \mathbf{1}^+$ (`SSTS01`), so `SSTS01` is undecidable
(`¬ ComputablePred SSTS01`).

We construct a primitive recursive reduction from the universal finite-state `Turing.TM0` machine
`Turing.TM0.Universal.M₀'` (`CslibFrontier`) to simple semi-Thue systems following the proof sketch
of Theorem `thm:ssts_undec` (Dudenhefner–Rehof 2019, Lemma 3.3).

## Main definitions

* `Papers.arxiv_2602_02091.tm0ToSSTS`: simple semi-Thue system simulating a finite `TM0` machine
  on a given input tape.
* `Papers.arxiv_2602_02091.haltingToSSTS`: primitive recursive many-one reduction from
  `Nat.Partrec.Code` halting on `0` to `SSTS01`.

## Main results

* `Papers.arxiv_2602_02091.eval_dom_iff_ssts01`: `(TM0.eval M w).Dom ↔ SSTS01 (tm0ToSSTS M w)`.
* `Papers.arxiv_2602_02091.halting_manyOneReducible_ssts01`:
  `(fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom) ≤₀ SSTS01`.
* `Papers.arxiv_2602_02091.not_computablePred_ssts01`: `¬ ComputablePred SSTS01`
  (Theorem `thm:ssts_undec`).
-/

public section

namespace Papers.arxiv_2602_02091

open Relation Turing StateTransition

/-! ### Generic list-flattening split lemma -/

private theorem flatten_split_pair {α : Type*} {Bs : List (List α)}
    (hne : ∀ B ∈ Bs, B ≠ []) {p s : List α} {x y : α}
    (h : p ++ [x, y] ++ s = Bs.flatten) :
    (∃ Bs₁ B Bs₂ p' s', Bs = Bs₁ ++ B :: Bs₂ ∧ B = p' ++ [x, y] ++ s' ∧
        p = Bs₁.flatten ++ p' ∧ s = s' ++ Bs₂.flatten) ∨
    (∃ Bs₁ B₁ B₂ Bs₂ p' s', Bs = Bs₁ ++ B₁ :: B₂ :: Bs₂ ∧ B₁ = p' ++ [x] ∧ B₂ = y :: s' ∧
        p = Bs₁.flatten ++ p' ∧ s = s' ++ Bs₂.flatten) := by
  induction Bs generalizing p with
  | nil => simp at h
  | cons B Bs ih =>
    simp only [List.flatten_cons] at h
    by_cases hlt : p.length < B.length
    · have htake : p = B.take p.length := by
        have := congrArg (List.take p.length) h
        rw [List.append_assoc, List.take_left, List.take_append_of_le_length (le_of_lt hlt)]
          at this
        exact this
      have hB_eq : B = p ++ B.drop p.length := by
        have htd := (List.take_append_drop p.length B).symm
        rwa [← htake] at htd
      have hdrop_ne : B.drop p.length ≠ [] := by
        intro hemp
        have := congrArg List.length hemp
        simp at this
        omega
      cases hdrop : B.drop p.length with
      | nil => exact absurd hdrop hdrop_ne
      | cons z zs =>
        rw [hdrop] at hB_eq
        rw [hB_eq, List.append_assoc, List.append_assoc] at h
        have htail := List.append_cancel_left h
        simp only [List.cons_append, List.nil_append] at htail
        obtain ⟨hxz, htail2⟩ := List.cons.inj htail
        subst hxz
        cases zs with
        | nil =>
          simp only [List.nil_append] at htail2
          cases Bs with
          | nil => simp at htail2
          | cons B₂ Bs₂ =>
            have hB₂_ne := hne B₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            cases B₂ with
            | nil => exact absurd rfl hB₂_ne
            | cons w ws =>
              simp only [List.flatten_cons, List.cons_append] at htail2
              obtain ⟨hyw, hsw⟩ := List.cons.inj htail2
              subst hyw; subst hsw
              right
              exact ⟨[], p ++ [x], y :: ws, Bs₂, p, ws, by simp [hB_eq], rfl, rfl, by simp, rfl⟩
        | cons w ws =>
          simp only [List.cons_append] at htail2
          obtain ⟨hyw, hsw⟩ := List.cons.inj htail2
          subst hyw; subst hsw
          left
          exact ⟨[], p ++ [x, y] ++ ws, Bs, p, ws, by simp [hB_eq], rfl, by simp, rfl⟩
    · have hle : B.length ≤ p.length := Nat.le_of_not_lt hlt
      have htake : B = p.take B.length := by
        have := congrArg (List.take B.length) h
        rw [List.append_assoc, List.take_append_of_le_length hle, List.take_left] at this
        exact this.symm
      have hp_eq : p = B ++ p.drop B.length := by
        have htd := (List.take_append_drop B.length p).symm
        rwa [← htake] at htd
      rw [hp_eq, List.append_assoc, List.append_assoc] at h
      have htail := List.append_cancel_left h
      rw [← List.append_assoc] at htail
      have hne' : ∀ B' ∈ Bs, B' ≠ [] := fun B' hB' ↦ hne B' (List.mem_cons_of_mem _ hB')
      rcases ih hne' htail with
        ⟨Bs₁, B', Bs₂, p', s', rfl, hB', hp', hs'⟩ |
        ⟨Bs₁, B₁, B₂, Bs₂, p', s', rfl, hB₁, hB₂, hp', hs'⟩
      · left
        exact ⟨B :: Bs₁, B', Bs₂, p', s', rfl, hB', by rw [hp_eq, hp']; simp, hs'⟩
      · right
        exact ⟨B :: Bs₁, B₁, B₂, Bs₂, p', s', rfl, hB₁, hB₂, by rw [hp_eq, hp']; simp, hs'⟩

/-! ### `ListBlank` helper -/

private theorem listBlank_mk_append_default {Γ : Type*} [Inhabited Γ] (t : List Γ) :
    ListBlank.mk (t ++ [default]) = ListBlank.mk t := by
  ext i
  simp only [ListBlank.nth_mk]
  by_cases hi : i < t.length
  · rw [List.getI_eq_getElem _ (by simp; omega), List.getI_eq_getElem _ hi,
      List.getElem_append_left hi]
  · rw [List.getI_eq_default _ (Nat.le_of_not_lt hi)]
    by_cases heq : i = t.length
    · subst heq
      rw [List.getI_eq_getElem _ (by simp), List.getElem_append_right le_rfl]
      simp
    · rw [List.getI_eq_default _ (by simp; omega)]

/-! ### `TM0` to `SSTS` encoding -/

section TM0Symbols

variable {Γ Λ : Type} [Finite Γ] [Finite Λ]

private noncomputable def finCard (α : Type) [Finite α] : ℕ :=
  @Fintype.card α (Fintype.ofFinite α)

private noncomputable def finEquiv (α : Type) [Finite α] : α ≃ Fin (finCard α) :=
  @Fintype.equivFin α (Fintype.ofFinite α)

private noncomputable def finList (α : Type) [Finite α] : List α :=
  (@Finset.univ α (Fintype.ofFinite α)).toList

private theorem mem_finList {α : Type} [Finite α] (x : α) : x ∈ finList α := by
  let _ := Fintype.ofFinite α
  unfold finList
  exact Finset.mem_toList.mpr (Finset.mem_univ x)

private noncomputable def symL (a : Γ) : ℕ := 3 + 2 * (finEquiv Γ a).val
private noncomputable def symR (a : Γ) : ℕ := 4 + 2 * (finEquiv Γ a).val

private noncomputable def symHead (q : Λ) (a : Γ) : ℕ :=
  3 + 2 * finCard Γ + (finEquiv Λ q).val * finCard Γ + (finEquiv Γ a).val

private noncomputable def symBuild (Γ' Λ' : Type) [Finite Γ'] [Finite Λ'] (j : ℕ) : ℕ :=
  3 + 2 * finCard Γ' + finCard Λ' * finCard Γ' + j

private theorem symL_lt (a : Γ) : symL a < 3 + 2 * finCard Γ := by
  unfold symL; omega

private theorem symR_lt (a : Γ) : symR a < 3 + 2 * finCard Γ := by
  unfold symR; omega

private theorem symL_ge_three (a : Γ) : 3 ≤ symL a := by unfold symL; omega
private theorem symR_ge_four (a : Γ) : 4 ≤ symR a := by unfold symR; omega

private theorem symHead_ge (q : Λ) (a : Γ) : 3 + 2 * finCard Γ ≤ symHead q a := by
  unfold symHead; omega

private theorem symHead_lt (q : Λ) (a : Γ) :
    symHead q a < 3 + 2 * finCard Γ + finCard Λ * finCard Γ := by
  unfold symHead
  have hq : (finEquiv Λ q).val + 1 ≤ finCard Λ := (finEquiv Λ q).isLt
  have ha : (finEquiv Γ a).val < finCard Γ := (finEquiv Γ a).isLt
  have hmul : (finEquiv Λ q).val * finCard Γ + finCard Γ ≤ finCard Λ * finCard Γ := by
    calc (finEquiv Λ q).val * finCard Γ + finCard Γ
        = ((finEquiv Λ q).val + 1) * finCard Γ := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ finCard Λ * finCard Γ := Nat.mul_le_mul_right _ hq
  omega

private theorem symBuild_ge (j : ℕ) :
    3 + 2 * finCard Γ + finCard Λ * finCard Γ ≤ symBuild Γ Λ j := by
  unfold symBuild; omega

private theorem symL_inj {a b : Γ} (h : symL a = symL b) : a = b := by
  unfold symL at h
  exact (finEquiv Γ).injective (Fin.ext (by omega))

private theorem symR_inj {a b : Γ} (h : symR a = symR b) : a = b := by
  unfold symR at h
  exact (finEquiv Γ).injective (Fin.ext (by omega))

private theorem symL_ne_symR (a b : Γ) : symL a ≠ symR b := by
  unfold symL symR; omega

private theorem symHead_inj {q₁ q₂ : Λ} {a₁ a₂ : Γ}
    (h : symHead q₁ a₁ = symHead q₂ a₂) : q₁ = q₂ ∧ a₁ = a₂ := by
  unfold symHead at h
  have h1 : (finEquiv Λ q₁).val * finCard Γ + (finEquiv Γ a₁).val =
      (finEquiv Λ q₂).val * finCard Γ + (finEquiv Γ a₂).val := by omega
  have ha1 : (finEquiv Γ a₁).val < finCard Γ := (finEquiv Γ a₁).isLt
  have ha2 : (finEquiv Γ a₂).val < finCard Γ := (finEquiv Γ a₂).isLt
  have hpos : 0 < finCard Γ := Nat.lt_of_le_of_lt (Nat.zero_le _) ha1
  have hqeq : (finEquiv Λ q₁).val = (finEquiv Λ q₂).val := by
    have hd1 : ((finEquiv Λ q₁).val * finCard Γ + (finEquiv Γ a₁).val) / finCard Γ =
        (finEquiv Λ q₁).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt ha1, Nat.add_zero]
    have hd2 : ((finEquiv Λ q₂).val * finCard Γ + (finEquiv Γ a₂).val) / finCard Γ =
        (finEquiv Λ q₂).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt ha2, Nat.add_zero]
    rw [← hd1, ← hd2, h1]
  have haeq : (finEquiv Γ a₁).val = (finEquiv Γ a₂).val := by
    rw [hqeq] at h1; omega
  exact ⟨(finEquiv Λ).injective (Fin.ext hqeq), (finEquiv Γ).injective (Fin.ext haeq)⟩

private theorem symBuild_inj {i j : ℕ} (h : symBuild Γ Λ i = symBuild Γ Λ j) : i = j := by
  unfold symBuild at h; omega

end TM0Symbols

section TM0BuildSym

variable {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Λ]

private noncomputable def buildSym (a₀ : Γ) : ℕ → ℕ
  | 0 => symHead (default : Λ) a₀
  | j + 1 => symBuild Γ Λ j

private theorem buildSym_eq_symBuild_iff {a₀ : Γ} {j k : ℕ} :
    buildSym (Λ := Λ) a₀ j = symBuild Γ Λ k ↔ j = k + 1 := by
  cases j with
  | zero =>
    simp only [buildSym, Nat.zero_ne_add_one, iff_false]
    have h1 := symHead_lt (default : Λ) a₀
    have h2 := symBuild_ge (Γ := Γ) (Λ := Λ) k
    omega
  | succ j' =>
    simp only [buildSym, Nat.add_right_cancel_iff]
    exact ⟨symBuild_inj, fun h ↦ by subst h; rfl⟩

private theorem buildSym_ne_zero (a₀ : Γ) (j : ℕ) : buildSym (Λ := Λ) a₀ j ≠ 0 := by
  cases j with
  | zero =>
    simp only [buildSym]
    have := symHead_ge (default : Λ) a₀
    omega
  | succ j' =>
    simp only [buildSym]
    have := symBuild_ge (Γ := Γ) (Λ := Λ) j'
    omega

private noncomputable def buildRulesAux (a₀ : Γ) : ℕ → List Γ → SSTS
  | _, [] => []
  | k, x :: xs =>
      ⟨0, buildSym (Λ := Λ) a₀ (k + 1), buildSym (Λ := Λ) a₀ k, symR x⟩ ::
        buildRulesAux a₀ (k + 1) xs

private theorem mem_buildRulesAux {a₀ : Γ} {k : ℕ} {xs : List Γ} {r : SSTSRule} :
    r ∈ buildRulesAux (Λ := Λ) a₀ k xs ↔
      ∃ (i : ℕ) (hi : i < xs.length),
        r = ⟨0, buildSym (Λ := Λ) a₀ (k + i + 1), buildSym (Λ := Λ) a₀ (k + i), symR xs[i]⟩ := by
  induction xs generalizing k with
  | nil => simp [buildRulesAux]
  | cons x xs ih =>
    simp only [buildRulesAux, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · refine ⟨i + 1, by simp; omega, ?_⟩
        simp only [List.getElem_cons_succ]
        congr 2 <;> omega
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => left; rfl
      | succ j =>
        right
        refine ⟨j, by simp at hi; omega, ?_⟩
        simp only [List.getElem_cons_succ]
        congr 2 <;> omega

end TM0BuildSym

section TM0Encoding

variable {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]

/-- The static simulation and finalization rules for a finite `TM0` machine `M`. -/
private noncomputable def machineRules (M : TM0.Machine Γ Λ) : SSTS :=
  let gammas := finList Γ
  let lambdas := finList Λ
  let stepRules : SSTS :=
    lambdas.flatMap fun q ↦
      gammas.flatMap fun a ↦
        match M q a with
        | none =>
            gammas.flatMap fun c ↦
              [⟨symL c, symHead q a, symL c, 2⟩,
               ⟨symHead q a, symR c, 2, symR c⟩]
        | some (q', .write b) =>
            gammas.flatMap fun c ↦
              [⟨symL c, symHead q a, symL c, symHead q' b⟩,
               ⟨symHead q a, symR c, symHead q' b, symR c⟩]
        | some (q', .move .right) =>
            ⟨symHead q a, 0, symL a, symHead q' (default : Γ)⟩ ::
              gammas.map fun c ↦ ⟨symHead q a, symR c, symL a, symHead q' c⟩
        | some (q', .move .left) =>
            ⟨0, symHead q a, symHead q' (default : Γ), symR a⟩ ::
              gammas.map fun c ↦ ⟨symL c, symHead q a, symHead q' c, symR a⟩
  let tapeSyms : List ℕ := 0 :: gammas.map symL ++ gammas.map symR
  let spreadRules : SSTS :=
    tapeSyms.flatMap fun x ↦ [⟨x, 2, 2, 2⟩, ⟨2, x, 2, 2⟩]
  let finRules : SSTS := [⟨2, 2, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 1, 1, 1⟩]
  stepRules ++ spreadRules ++ finRules

/-- The input-dependent initialization rules for tape `w`. -/
private noncomputable def initRules (Λ' : Type) [Finite Λ'] [Inhabited Λ'] (w : List Γ) : SSTS :=
  ⟨0, 0, buildSym (Λ := Λ') w.headI w.tail.length, symR (default : Γ)⟩ ::
    buildRulesAux (Λ := Λ') w.headI 0 w.tail

/-- Simple semi-Thue system encoding whether the finite `TM0` machine `M` halts on input `w`. -/
noncomputable def tm0ToSSTS (M : TM0.Machine Γ Λ) (w : List Γ) : SSTS :=
  initRules Λ w ++ machineRules M

/-! ### Membership lemmas for `tm0ToSSTS` -/

private theorem mem_machineRules_of_step {M : TM0.Machine Γ Λ} {q : Λ} {a : Γ} {r : SSTSRule}
    (hr : r ∈ (match M q a with
      | none => (finList Γ).flatMap fun c ↦
          [⟨symL c, symHead q a, symL c, 2⟩, ⟨symHead q a, symR c, 2, symR c⟩]
      | some (q', .write b) => (finList Γ).flatMap fun c ↦
          [⟨symL c, symHead q a, symL c, symHead q' b⟩,
           ⟨symHead q a, symR c, symHead q' b, symR c⟩]
      | some (q', .move .right) =>
          ⟨symHead q a, 0, symL a, symHead q' (default : Γ)⟩ ::
            (finList Γ).map fun c ↦ ⟨symHead q a, symR c, symL a, symHead q' c⟩
      | some (q', .move .left) =>
          ⟨0, symHead q a, symHead q' (default : Γ), symR a⟩ ::
            (finList Γ).map fun c ↦ ⟨symL c, symHead q a, symHead q' c, symR a⟩ : SSTS)) :
    r ∈ machineRules M := by
  unfold machineRules
  apply List.mem_append_left
  apply List.mem_append_left
  rw [List.mem_flatMap]
  refine ⟨q, mem_finList q, ?_⟩
  rw [List.mem_flatMap]
  exact ⟨a, mem_finList a, hr⟩

private theorem mem_machineRules_stop {M : TM0.Machine Γ Λ} {q : Λ} {a : Γ}
    (hM : M q a = none) (c : Γ) :
    ⟨symL c, symHead q a, symL c, 2⟩ ∈ machineRules M ∧
    ⟨symHead q a, symR c, 2, symR c⟩ ∈ machineRules M := by
  have hmem : ∀ r ∈ [⟨symL c, symHead q a, symL c, 2⟩, ⟨symHead q a, symR c, 2, symR c⟩],
      r ∈ machineRules M := fun r hr ↦
    mem_machineRules_of_step (q := q) (a := a)
      (by rw [hM, List.mem_flatMap]; exact ⟨c, mem_finList c, hr⟩)
  exact ⟨hmem _ (by simp), hmem _ (by simp)⟩

private theorem mem_machineRules_write {M : TM0.Machine Γ Λ} {q q' : Λ} {a b : Γ}
    (hM : M q a = some (q', .write b)) (c : Γ) :
    ⟨symL c, symHead q a, symL c, symHead q' b⟩ ∈ machineRules M ∧
    ⟨symHead q a, symR c, symHead q' b, symR c⟩ ∈ machineRules M := by
  have hmem : ∀ r ∈ [⟨symL c, symHead q a, symL c, symHead q' b⟩,
      ⟨symHead q a, symR c, symHead q' b, symR c⟩], r ∈ machineRules M := fun r hr ↦
    mem_machineRules_of_step (q := q) (a := a)
      (by rw [hM, List.mem_flatMap]; exact ⟨c, mem_finList c, hr⟩)
  exact ⟨hmem _ (by simp), hmem _ (by simp)⟩

private theorem mem_machineRules_right {M : TM0.Machine Γ Λ} {q q' : Λ} {a : Γ}
    (hM : M q a = some (q', .move .right)) :
    ⟨symHead q a, 0, symL a, symHead q' (default : Γ)⟩ ∈ machineRules M ∧
    ∀ c : Γ, ⟨symHead q a, symR c, symL a, symHead q' c⟩ ∈ machineRules M := by
  have hbase : ∀ r ∈ (⟨symHead q a, 0, symL a, symHead q' (default : Γ)⟩ ::
      (finList Γ).map fun c ↦ ⟨symHead q a, symR c, symL a, symHead q' c⟩),
      r ∈ machineRules M := fun r hr ↦
    mem_machineRules_of_step (q := q) (a := a) (by rw [hM]; exact hr)
  refine ⟨hbase _ List.mem_cons_self, fun c ↦ hbase _ (List.mem_cons_of_mem _ ?_)⟩
  exact List.mem_map.mpr ⟨c, mem_finList c, rfl⟩

private theorem mem_machineRules_left {M : TM0.Machine Γ Λ} {q q' : Λ} {a : Γ}
    (hM : M q a = some (q', .move .left)) :
    ⟨0, symHead q a, symHead q' (default : Γ), symR a⟩ ∈ machineRules M ∧
    ∀ c : Γ, ⟨symL c, symHead q a, symHead q' c, symR a⟩ ∈ machineRules M := by
  have hbase : ∀ r ∈ (⟨0, symHead q a, symHead q' (default : Γ), symR a⟩ ::
      (finList Γ).map fun c ↦ ⟨symL c, symHead q a, symHead q' c, symR a⟩),
      r ∈ machineRules M := fun r hr ↦
    mem_machineRules_of_step (q := q) (a := a) (by rw [hM]; exact hr)
  refine ⟨hbase _ List.mem_cons_self, fun c ↦ hbase _ (List.mem_cons_of_mem _ ?_)⟩
  exact List.mem_map.mpr ⟨c, mem_finList c, rfl⟩

private theorem mem_machineRules_spread {M : TM0.Machine Γ Λ} {x : ℕ}
    (hx : x = 0 ∨ (∃ c : Γ, x = symL c) ∨ (∃ c : Γ, x = symR c)) :
    ⟨x, 2, 2, 2⟩ ∈ machineRules M ∧ ⟨2, x, 2, 2⟩ ∈ machineRules M := by
  have hmem : ∀ r ∈ [⟨x, 2, 2, 2⟩, ⟨2, x, 2, 2⟩], r ∈ machineRules M := by
    intro r hr
    unfold machineRules
    apply List.mem_append_left
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨x, ?_, hr⟩
    rcases hx with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · simp
    · exact List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, mem_finList c, rfl⟩))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, mem_finList c, rfl⟩)
  exact ⟨hmem _ (by simp), hmem _ (by simp)⟩

private theorem mem_machineRules_fin (M : TM0.Machine Γ Λ) :
    ⟨2, 2, 1, 1⟩ ∈ machineRules M ∧ ⟨1, 2, 1, 1⟩ ∈ machineRules M ∧
    ⟨2, 1, 1, 1⟩ ∈ machineRules M := by
  have hmem : ∀ r ∈ [⟨2, 2, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 1, 1, 1⟩], r ∈ machineRules M := by
    intro r hr
    unfold machineRules
    exact List.mem_append_right _ hr
  exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩

/-! ### Soundness: block-decomposition invariant -/

private inductive IsBlock (M : TM0.Machine Γ Λ) (w : List Γ) : List ℕ → Prop
  | zero : IsBlock M w [0]
  | build (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ w.tail.length) :
      IsBlock M w
        (buildSym (Λ := Λ) w.headI j :: (w.tail.drop j).map symR ++ [symR (default : Γ)])
  | cfg (q : Λ) (a : Γ) (L R : List Γ) :
      StateTransition.Reaches (TM0.step M) (TM0.init w) (TM0.cfgOf q a L R) →
      IsBlock M w (L.reverse.map symL ++ [symHead q a] ++ R.map symR)

private def GoodWord (M : TM0.Machine Γ Λ) (w : List Γ) (u : List ℕ) : Prop :=
  ∃ Bs : List (List ℕ), (∀ B ∈ Bs, IsBlock M w B) ∧ u = Bs.flatten

private theorem isBlock_ne_nil {M : TM0.Machine Γ Λ} {w : List Γ} {B : List ℕ}
    (hB : IsBlock M w B) : B ≠ [] := by
  cases hB with
  | zero => simp
  | build => simp
  | cfg q a L R _ => simp

private theorem mem_isBlock_ne_one_two {M : TM0.Machine Γ Λ} {w : List Γ} {B : List ℕ}
    (hB : IsBlock M w B) {z : ℕ} (hz : z ∈ B) : z ≠ 1 ∧ z ≠ 2 := by
  cases hB with
  | zero =>
    simp only [List.mem_singleton] at hz; subst hz; omega
  | build j hj1 _ =>
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | ⟨c, _, rfl⟩ | rfl
    · cases j with
      | zero => omega
      | succ j' => have := symBuild_ge (Γ := Γ) (Λ := Λ) j'; simp only [buildSym]; omega
    · have := symR_ge_four c; omega
    · have := symR_ge_four (default : Γ); omega
  | cfg q a L R _ =>
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hz
    rcases hz with (⟨c, _, rfl⟩ | rfl) | ⟨c, _, rfl⟩
    · have := symL_ge_three c; omega
    · have := symHead_ge q a; omega
    · have := symR_ge_four c; omega

private theorem zero_mem_isBlock {M : TM0.Machine Γ Λ} {w : List Γ} {B : List ℕ}
    (hB : IsBlock M w B) (h0 : 0 ∈ B) : B = [0] := by
  cases hB with
  | zero => rfl
  | build j hj1 _ =>
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at h0
    rcases h0 with h | ⟨c, _, h⟩ | h
    · exact absurd h.symm (buildSym_ne_zero (Λ := Λ) w.headI j)
    · have := symR_ge_four c; omega
    · have := symR_ge_four (default : Γ); omega
  | cfg q a L R _ =>
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at h0
    rcases h0 with (⟨c, _, h⟩ | h) | ⟨c, _, h⟩
    · have := symL_ge_three c; omega
    · have := symHead_ge q a; omega
    · have := symR_ge_four c; omega

private theorem isBlock_not_head_symR {M : TM0.Machine Γ Λ} {w : List Γ} {B : List ℕ}
    (hB : IsBlock M w B) {c : Γ} {s' : List ℕ} (h : B = symR c :: s') : False := by
  cases hB with
  | zero =>
    have := (List.cons.inj h).1
    have := symR_ge_four c; omega
  | build j hj1 _ =>
    have h1 := (List.cons.inj h).1
    cases j with
    | zero => omega
    | succ j' =>
      simp only [buildSym] at h1
      have := symBuild_ge (Γ := Γ) (Λ := Λ) j'
      have := symR_lt c
      omega
  | cfg q a L R _ =>
    cases hrev : L.reverse with
    | nil =>
      rw [hrev] at h
      simp only [List.map_nil, List.nil_append, List.cons_append] at h
      have h1 := (List.cons.inj h).1
      have := symHead_ge q a
      have := symR_lt c
      omega
    | cons d ds =>
      rw [hrev] at h
      simp only [List.map_cons, List.cons_append] at h
      exact symL_ne_symR d c (List.cons.inj h).1

private theorem isBlock_not_last_symL {M : TM0.Machine Γ Λ} {w : List Γ} {B : List ℕ}
    (hB : IsBlock M w B) {c : Γ} {p' : List ℕ} (h : B = p' ++ [symL c]) : False := by
  have hlast := congrArg List.getLast? h
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
  simp only [List.getLast?_singleton] at hlast
  cases hB with
  | zero =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    have := symL_ge_three c; omega
  | build j hj1 _ =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact symL_ne_symR c (default : Γ) hlast.symm
  | cfg q a L R _ =>
    cases hR : R.reverse with
    | nil =>
      have hRnil : R = [] := List.reverse_eq_nil_iff.mp hR
      subst hRnil
      simp only [List.map_nil, List.append_nil,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast
      have := symHead_ge q a; have := symL_lt c; omega
    | cons d ds =>
      have hReq : R = ds.reverse ++ [d] := by
        rw [← List.reverse_reverse R, hR, List.reverse_cons]
      rw [hReq, List.map_append, List.map_singleton, ← List.append_assoc,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact symL_ne_symR c d hlast.symm

private theorem isBlock_split_head {M : TM0.Machine Γ Λ} {w : List Γ} {B : List ℕ}
    (hB : IsBlock M w B) {q : Λ} {a : Γ} {p' s' : List ℕ}
    (h : B = p' ++ symHead q a :: s') :
    ∃ L R : List Γ,
      StateTransition.Reaches (TM0.step M) (TM0.init w) (TM0.cfgOf q a L R) ∧
      p' = L.reverse.map symL ∧ s' = R.map symR := by
  have hmem : symHead q a ∈ B := by rw [h]; simp
  cases hB with
  | zero =>
    simp only [List.mem_singleton] at hmem
    have := symHead_ge q a; omega
  | build j hj1 _ =>
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | ⟨c, _, h1⟩ | h1
    · cases j with
      | zero => omega
      | succ j' =>
        simp only [buildSym] at h1
        have := symHead_lt q a; have := symBuild_ge (Γ := Γ) (Λ := Λ) j'; omega
    · have := symHead_ge q a; have := symR_lt c; omega
    · have := symHead_ge q a; have := symR_lt (default : Γ); omega
  | cfg q' a' L R hreach =>
    have hnotL : ∀ z ∈ L.reverse.map symL, z ≠ symHead q a := by
      intro z hz hEq
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hz
      have := symL_lt c; have := symHead_ge q a; omega
    have hnotR : ∀ z ∈ R.map symR, z ≠ symHead q a := by
      intro z hz hEq
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hz
      have := symR_lt c; have := symHead_ge q a; omega
    have hsplit : ∀ {u₁ u₂ v₁ v₂ : List ℕ} {x y : ℕ},
        (∀ z ∈ u₁, z ≠ x) → (∀ z ∈ u₂, z ≠ x) →
        u₁ ++ y :: u₂ = v₁ ++ x :: v₂ → u₁ = v₁ ∧ y = x ∧ u₂ = v₂ := by
      intro u₁
      induction u₁ with
      | nil =>
        intro u₂ v₁ v₂ x y _ hu2 heq
        cases v₁ with
        | nil =>
          simp only [List.nil_append] at heq
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          exact ⟨rfl, rfl, rfl⟩
        | cons v vs =>
          simp only [List.nil_append, List.cons_append] at heq
          obtain ⟨rfl, htail⟩ := List.cons.inj heq
          exact absurd rfl (hu2 x (by rw [htail]; simp))
      | cons u us ih =>
        intro u₂ v₁ v₂ x y hu1 hu2 heq
        cases v₁ with
        | nil =>
          simp only [List.cons_append, List.nil_append] at heq
          obtain ⟨rfl, _⟩ := List.cons.inj heq
          exact absurd rfl (hu1 u List.mem_cons_self)
        | cons v vs =>
          simp only [List.cons_append] at heq
          obtain ⟨rfl, htail⟩ := List.cons.inj heq
          obtain ⟨h1, h2, h3⟩ :=
            ih (fun z hz ↦ hu1 z (List.mem_cons_of_mem _ hz)) hu2 htail
          exact ⟨congrArg _ h1, h2, h3⟩
    have heq : L.reverse.map symL ++ symHead q' a' :: R.map symR = p' ++ symHead q a :: s' := by
      simpa [List.append_assoc] using h
    obtain ⟨hp', hhead, hs'⟩ := hsplit hnotL hnotR heq
    obtain ⟨rfl, rfl⟩ := symHead_inj hhead
    exact ⟨L, R, hreach, hp'.symm, hs'.symm⟩

private theorem isBlock_split_build {M : TM0.Machine Γ Λ} {w : List Γ} {B : List ℕ}
    (hB : IsBlock M w B) {j : ℕ} {s' : List ℕ}
    (h : B = symBuild Γ Λ j :: s') :
    j + 1 ≤ w.tail.length ∧ s' = (w.tail.drop (j + 1)).map symR ++ [symR (default : Γ)] := by
  cases hB with
  | zero =>
    have h1 := (List.cons.inj h).1
    have := symBuild_ge (Γ := Γ) (Λ := Λ) j; omega
  | build k hk1 hk2 =>
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have hk : k = j + 1 := buildSym_eq_symBuild_iff.mp h1
    subst hk
    exact ⟨hk2, h2.symm⟩
  | cfg q a L R _ =>
    have hmem : symBuild Γ Λ j ∈ L.reverse.map symL ++ [symHead q a] ++ R.map symR := by
      rw [h]; simp
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
    have hge := symBuild_ge (Γ := Γ) (Λ := Λ) j
    rcases hmem with (⟨c, _, hc⟩ | hc) | ⟨c, _, hc⟩
    · have := symL_lt c; omega
    · have := symHead_lt q a; omega
    · have := symR_lt c; omega

omit [Inhabited Γ] in
private theorem peel_left_symL {L : List Γ} {p' : List ℕ} {c : Γ}
    (h : p' ++ [symL c] = L.reverse.map symL) :
    ∃ L' : List Γ, L = c :: L' ∧ p' = L'.reverse.map symL := by
  cases L with
  | nil => simp at h
  | cons d L' =>
    rw [List.reverse_cons, List.map_append, List.map_singleton] at h
    have hp' := List.append_inj_left' h rfl
    have hcd : c = d := symL_inj (List.cons.inj (List.append_inj_right' h rfl)).1
    subst hcd
    exact ⟨L', rfl, hp'⟩

omit [Inhabited Γ] in
private theorem peel_right_symR {R : List Γ} {s' : List ℕ} {c : Γ}
    (h : symR c :: s' = R.map symR) :
    ∃ R' : List Γ, R = c :: R' ∧ s' = R'.map symR := by
  cases R with
  | nil => simp at h
  | cons d R' =>
    simp only [List.map_cons] at h
    obtain ⟨hcd, hs'⟩ := List.cons.inj h
    have := symR_inj hcd
    subst this
    exact ⟨R', rfl, hs'⟩

/-- If `M` does not halt on `w`, every single step of `tm0ToSSTS M w` preserves `GoodWord M w`. -/
private theorem goodWord_of_step {M : TM0.Machine Γ Λ} {w : List Γ}
    (hnh : ¬ TM0.Halts M w) {u v : List ℕ}
    (hu : GoodWord M w u) (hstep : SSTSStep (tm0ToSSTS M w) u v) : GoodWord M w v := by
  obtain ⟨Bs, hBs, rfl⟩ := hu
  obtain ⟨r, hr, p, s, heq, rfl⟩ := hstep
  replace heq : p ++ [r.a, r.b] ++ s = Bs.flatten := heq.symm
  have hne : ∀ B ∈ Bs, B ≠ [] := fun B hB ↦ isBlock_ne_nil (hBs B hB)
  have hmem_pair : ∀ x ∈ p ++ [r.a, r.b] ++ s, x ≠ 1 ∧ x ≠ 2 := by
    intro x hx
    rw [heq, List.mem_flatten] at hx
    obtain ⟨B, hB, hxB⟩ := hx
    exact mem_isBlock_ne_one_two (hBs B hB) hxB
  have ha12 : r.a ≠ 1 ∧ r.a ≠ 2 := hmem_pair r.a (by simp)
  have hb12 : r.b ≠ 1 ∧ r.b ≠ 2 := hmem_pair r.b (by simp)
  have replace1 : ∀ {Bs₁ B Bs₂ p' s'} (B_new : List ℕ),
      Bs = Bs₁ ++ B :: Bs₂ → p = Bs₁.flatten ++ p' → s = s' ++ Bs₂.flatten →
      IsBlock M w B_new → B_new = p' ++ [r.c, r.d] ++ s' →
      GoodWord M w (p ++ [r.c, r.d] ++ s) := by
    intro Bs₁ B Bs₂ p' s' B_new hBs_eq hp hs hBnew hBnew_eq
    refine ⟨Bs₁ ++ B_new :: Bs₂, ?_, ?_⟩
    · intro X hX
      simp only [List.mem_append, List.mem_cons] at hX
      rcases hX with h1 | rfl | h2
      · exact hBs X (by rw [hBs_eq]; simp [h1])
      · exact hBnew
      · exact hBs X (by rw [hBs_eq]; simp [h2])
    · rw [hp, hs, List.flatten_append, List.flatten_cons, hBnew_eq]
      simp [List.append_assoc]
  have replace2 : ∀ {Bs₁ B₁ B₂ Bs₂ p' s'} (B_new : List ℕ),
      Bs = Bs₁ ++ B₁ :: B₂ :: Bs₂ → p = Bs₁.flatten ++ p' → s = s' ++ Bs₂.flatten →
      IsBlock M w B_new → B_new = p' ++ [r.c, r.d] ++ s' →
      GoodWord M w (p ++ [r.c, r.d] ++ s) := by
    intro Bs₁ B₁ B₂ Bs₂ p' s' B_new hBs_eq hp hs hBnew hBnew_eq
    refine ⟨Bs₁ ++ B_new :: Bs₂, ?_, ?_⟩
    · intro X hX
      simp only [List.mem_append, List.mem_cons] at hX
      rcases hX with h1 | rfl | h2
      · exact hBs X (by rw [hBs_eq]; simp [h1])
      · exact hBnew
      · exact hBs X (by rw [hBs_eq]; simp [h2])
    · rw [hp, hs, List.flatten_append, List.flatten_cons, hBnew_eq]
      simp [List.append_assoc]
  unfold tm0ToSSTS at hr
  rw [List.mem_append] at hr
  rcases hr with hinit | hmach
  · unfold initRules at hinit
    rw [List.mem_cons] at hinit
    rcases hinit with rfl | hbuild
    · rcases flatten_split_pair hne heq with
        ⟨Bs₁, B, Bs₂, p', s', hBs_eq, hB_eq, hp, hs⟩ |
        ⟨Bs₁, B₁, B₂, Bs₂, p', s', hBs_eq, hB₁_eq, hB₂_eq, hp, hs⟩
      · have hB := hBs B (by rw [hBs_eq]; simp)
        have hB0 := zero_mem_isBlock hB (by rw [hB_eq]; simp)
        have hlen := congrArg List.length (hB0.symm.trans hB_eq)
        simp at hlen; omega
      · have hB₁ := zero_mem_isBlock (hBs B₁ (by rw [hBs_eq]; simp)) (by rw [hB₁_eq]; simp)
        have hB₂ := zero_mem_isBlock (hBs B₂ (by rw [hBs_eq]; simp)) (by rw [hB₂_eq]; simp)
        have hp' : p' = [] := by
          simpa using congrArg List.length (hB₁.symm.trans hB₁_eq)
        have hs' : s' = [] := by
          simpa using congrArg List.length (hB₂.symm.trans hB₂_eq)
        subst hp'; subst hs'
        cases hlen : w.tail.length with
        | zero =>
          have htnil : w.tail = [] := List.eq_nil_of_length_eq_zero hlen
          have hinit_eq : TM0.cfgOf (default : Λ) w.headI [] [(default : Γ)] = TM0.init w := by
            rw [TM0.init_eq, htnil, TM0.cfgOf, TM0.cfgOf]
            congr 2
            simpa using listBlank_mk_append_default ([] : List Γ)
          rw [← hlen]
          exact replace2 [symHead (default : Λ) w.headI, symR (default : Γ)] hBs_eq hp hs
            (by
              have hc := IsBlock.cfg (M := M) (w := w) (default : Λ) w.headI [] [(default : Γ)]
                (hinit_eq ▸ Relation.ReflTransGen.refl)
              simpa using hc)
            (by simp [hlen, buildSym])
        | succ k =>
          have hblk := IsBlock.build (M := M) (w := w) (k + 1) (Nat.succ_pos k) (by omega)
          rw [← hlen, List.drop_length, List.map_nil] at hblk
          rw [← hlen]
          refine replace2 [buildSym (Λ := Λ) w.headI w.tail.length, symR (default : Γ)]
            hBs_eq hp hs ?_ ?_
          · simpa using hblk
          · simp [hlen]
    · obtain ⟨i, hi, rfl⟩ := (mem_buildRulesAux (Λ := Λ)).mp hbuild
      have heq' : p ++ [0, buildSym (Λ := Λ) w.headI (i + 1)] ++ s = Bs.flatten := by
        simpa only [Nat.zero_add] using heq
      rcases flatten_split_pair hne heq' with
        ⟨Bs₁, B, Bs₂, p', s', hBs_eq, hB_eq, hp, hs⟩ |
        ⟨Bs₁, B₁, B₂, Bs₂, p', s', hBs_eq, hB₁_eq, hB₂_eq, hp, hs⟩
      · have hB := zero_mem_isBlock (hBs B (by rw [hBs_eq]; simp)) (by rw [hB_eq]; simp)
        have hlen := congrArg List.length (hB.symm.trans hB_eq); simp at hlen; omega
      · have hB₁ := zero_mem_isBlock (hBs B₁ (by rw [hBs_eq]; simp)) (by rw [hB₁_eq]; simp)
        have hp' : p' = [] := by
          simpa using congrArg List.length (hB₁.symm.trans hB₁_eq)
        subst hp'
        have hB₂ := hBs B₂ (by rw [hBs_eq]; simp)
        simp only [buildSym] at hB₂_eq
        obtain ⟨hi1, hs'⟩ := isBlock_split_build hB₂ hB₂_eq
        have hdrop : w.tail.drop i = w.tail[i] :: w.tail.drop (i + 1) :=
          List.drop_eq_getElem_cons hi
        cases i with
        | zero =>
          have htail_eq : w.tail = w.tail[0] :: w.tail.drop 1 := by
            simpa only [List.drop_zero] using hdrop
          have hinit_eq : TM0.cfgOf (default : Λ) w.headI [] (w.tail ++ [(default : Γ)]) =
              TM0.init w := by
            rw [TM0.init_eq, TM0.cfgOf, TM0.cfgOf]
            congr 2
            exact listBlank_mk_append_default w.tail
          have hblk := IsBlock.cfg (M := M) (w := w) (default : Λ) w.headI []
            (w.tail ++ [(default : Γ)]) (hinit_eq ▸ Relation.ReflTransGen.refl)
          refine replace2 _ hBs_eq hp hs hblk ?_
          rw [hs']
          conv_lhs => rw [htail_eq]
          simp only [List.reverse_nil, List.map_nil, List.nil_append, List.cons_append,
            Nat.zero_add, buildSym, List.map_append, List.map_cons]
        | succ j =>
          have hblk := IsBlock.build (M := M) (w := w) (j + 1) (Nat.succ_pos j) (by omega)
          refine replace2 _ hBs_eq hp hs hblk ?_
          rw [hs', hdrop]
          simp only [List.nil_append, List.cons_append, Nat.zero_add, List.map_cons]
  · unfold machineRules at hmach
    rw [List.mem_append] at hmach
    rcases hmach with hmach | hfin
    · rw [List.mem_append] at hmach
      rcases hmach with hsteps | hspread
      · rw [List.mem_flatMap] at hsteps
        obtain ⟨q, _, hsteps⟩ := hsteps
        rw [List.mem_flatMap] at hsteps
        obtain ⟨a, _, hsteps⟩ := hsteps
        cases hM : M q a with
        | none =>
          rw [hM, List.mem_flatMap] at hsteps
          obtain ⟨c, _, hr'⟩ := hsteps
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl
          · rcases flatten_split_pair hne heq with
              ⟨Bs₁, B, Bs₂, p', s', hBs_eq, hB_eq, _, _⟩ |
              ⟨Bs₁, B₁, B₂, Bs₂, p', _, hBs_eq, hB₁_eq, _, _, _⟩
            · obtain ⟨L, R, hreach, _, _⟩ :=
                isBlock_split_head (hBs B (by rw [hBs_eq]; simp))
                  (by simpa [List.append_assoc] using hB_eq :
                    B = (p' ++ [symL c]) ++ symHead q a :: s')
              exact absurd ⟨_, hreach, TM0.step_of_eq_none hM L R⟩ hnh
            · exact absurd hB₁_eq (isBlock_not_last_symL (hBs B₁ (by rw [hBs_eq]; simp)))
          · rcases flatten_split_pair hne heq with
              ⟨Bs₁, B, Bs₂, p', s', hBs_eq, hB_eq, _, _⟩ |
              ⟨Bs₁, B₁, B₂, Bs₂, _, s', hBs_eq, _, hB₂_eq, _, _⟩
            · obtain ⟨L, R, hreach, _, _⟩ :=
                isBlock_split_head (hBs B (by rw [hBs_eq]; simp))
                  (by simpa [List.append_assoc] using hB_eq :
                    B = p' ++ symHead q a :: (symR c :: s'))
              exact absurd ⟨_, hreach, TM0.step_of_eq_none hM L R⟩ hnh
            · exact absurd hB₂_eq (isBlock_not_head_symR (hBs B₂ (by rw [hBs_eq]; simp)))
        | some act =>
          rcases act with ⟨q', stmt⟩
          cases stmt with
          | write b =>
            rw [hM, List.mem_flatMap] at hsteps
            obtain ⟨c, _, hr'⟩ := hsteps
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl
            · rcases flatten_split_pair hne heq with
                ⟨Bs₁, B, Bs₂, p', s', hBs_eq, hB_eq, hp, hs⟩ |
                ⟨Bs₁, B₁, B₂, Bs₂, p', _, hBs_eq, hB₁_eq, _, _, _⟩
              · obtain ⟨L, R, hreach, hL, hR⟩ :=
                  isBlock_split_head (hBs B (by rw [hBs_eq]; simp))
                    (by simpa [List.append_assoc] using hB_eq :
                      B = (p' ++ [symL c]) ++ symHead q a :: s')
                have hblk := IsBlock.cfg (M := M) (w := w) q' b L R
                  (hreach.tail (TM0.step_of_eq_write hM L R))
                refine replace1 _ hBs_eq hp hs hblk ?_
                rw [← hL, ← hR]; simp [List.append_assoc]
              · exact absurd hB₁_eq (isBlock_not_last_symL (hBs B₁ (by rw [hBs_eq]; simp)))
            · rcases flatten_split_pair hne heq with
                ⟨Bs₁, B, Bs₂, p', s', hBs_eq, hB_eq, hp, hs⟩ |
                ⟨Bs₁, B₁, B₂, Bs₂, _, s', hBs_eq, _, hB₂_eq, _, _⟩
              · obtain ⟨L, R, hreach, hL, hR⟩ :=
                  isBlock_split_head (hBs B (by rw [hBs_eq]; simp))
                    (by simpa [List.append_assoc] using hB_eq :
                      B = p' ++ symHead q a :: (symR c :: s'))
                have hblk := IsBlock.cfg (M := M) (w := w) q' b L R
                  (hreach.tail (TM0.step_of_eq_write hM L R))
                refine replace1 _ hBs_eq hp hs hblk ?_
                rw [← hL, ← hR]; simp [List.append_assoc]
              · exact absurd hB₂_eq (isBlock_not_head_symR (hBs B₂ (by rw [hBs_eq]; simp)))
          | move dir =>
            cases dir with
            | right =>
              rw [hM, List.mem_cons] at hsteps
              rcases hsteps with rfl | hmap
              · rcases flatten_split_pair hne heq with
                  ⟨Bs₁, B, Bs₂, p', s', hBs_eq, hB_eq, hp, hs⟩ |
                  ⟨Bs₁, B₁, B₂, Bs₂, p', s', hBs_eq, hB₁_eq, hB₂_eq, hp, hs⟩
                · have hB0 := zero_mem_isBlock (hBs B (by rw [hBs_eq]; simp)) (by rw [hB_eq]; simp)
                  have hlen := congrArg List.length (hB0.symm.trans hB_eq); simp at hlen; omega
                · have hB₂ :=
                    zero_mem_isBlock (hBs B₂ (by rw [hBs_eq]; simp)) (by rw [hB₂_eq]; simp)
                  have hs' : s' = [] := by
                    simpa using congrArg List.length (hB₂.symm.trans hB₂_eq)
                  subst hs'
                  obtain ⟨L, R, hreach, hL, hR⟩ :=
                    isBlock_split_head (hBs B₁ (by rw [hBs_eq]; simp)) hB₁_eq
                  have hRnil : R = [] := List.map_eq_nil_iff.mp hR.symm
                  subst hRnil
                  have hstep' := TM0.step_of_eq_right hM L []
                  simp only [List.headI_nil, List.tail_nil] at hstep'
                  have hblk := IsBlock.cfg (M := M) (w := w) q' (default : Γ) (a :: L) []
                    (hreach.tail hstep')
                  refine replace2 _ hBs_eq hp hs hblk ?_
                  simp only [List.reverse_cons, List.map_append, List.map_singleton, List.map_nil,
                    List.append_nil, ← hL, List.append_assoc, List.cons_append, List.nil_append]
              · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmap
                rcases flatten_split_pair hne heq with
                  ⟨Bs₁, B, Bs₂, p', s', hBs_eq, hB_eq, hp, hs⟩ |
                  ⟨Bs₁, B₁, B₂, Bs₂, _, s', hBs_eq, _, hB₂_eq, _, _⟩
                · obtain ⟨L, R, hreach, hL, hR⟩ :=
                    isBlock_split_head (hBs B (by rw [hBs_eq]; simp))
                      (by simpa [List.append_assoc] using hB_eq :
                        B = p' ++ symHead q a :: (symR c :: s'))
                  obtain ⟨R', rfl, hs'⟩ := peel_right_symR hR
                  have hstep' := TM0.step_of_eq_right hM L (c :: R')
                  simp only [List.headI_cons, List.tail_cons] at hstep'
                  have hblk := IsBlock.cfg (M := M) (w := w) q' c (a :: L) R'
                    (hreach.tail hstep')
                  refine replace1 _ hBs_eq hp hs hblk ?_
                  simp only [List.reverse_cons, List.map_append, List.map_singleton, ← hL, hs',
                    List.append_assoc, List.cons_append, List.nil_append]
                · exact absurd hB₂_eq (isBlock_not_head_symR (hBs B₂ (by rw [hBs_eq]; simp)))
            | left =>
              rw [hM, List.mem_cons] at hsteps
              rcases hsteps with rfl | hmap
              · rcases flatten_split_pair hne heq with
                  ⟨Bs₁, B, Bs₂, p', s', hBs_eq, hB_eq, hp, hs⟩ |
                  ⟨Bs₁, B₁, B₂, Bs₂, p', s', hBs_eq, hB₁_eq, hB₂_eq, hp, hs⟩
                · have hB0 := zero_mem_isBlock (hBs B (by rw [hBs_eq]; simp)) (by rw [hB_eq]; simp)
                  have hlen := congrArg List.length (hB0.symm.trans hB_eq); simp at hlen; omega
                · have hB₁ :=
                    zero_mem_isBlock (hBs B₁ (by rw [hBs_eq]; simp)) (by rw [hB₁_eq]; simp)
                  have hp' : p' = [] := by
                    simpa using congrArg List.length (hB₁.symm.trans hB₁_eq)
                  subst hp'
                  obtain ⟨L, R, hreach, hL, hR⟩ :=
                    isBlock_split_head (hBs B₂ (by rw [hBs_eq]; simp))
                      (by simpa using hB₂_eq : B₂ = [] ++ symHead q a :: s')
                  have hLnil : L = [] := List.reverse_eq_nil_iff.mp (List.map_eq_nil_iff.mp hL.symm)
                  subst hLnil
                  have hstep' := TM0.step_of_eq_left hM [] R
                  simp only [List.headI_nil, List.tail_nil] at hstep'
                  have hblk := IsBlock.cfg (M := M) (w := w) q' (default : Γ) [] (a :: R)
                    (hreach.tail hstep')
                  refine replace2 _ hBs_eq hp hs hblk ?_
                  simp only [List.reverse_nil, List.map_nil, List.nil_append, List.map_cons,
                    ← hR, List.cons_append]
              · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmap
                rcases flatten_split_pair hne heq with
                  ⟨Bs₁, B, Bs₂, p', s', hBs_eq, hB_eq, hp, hs⟩ |
                  ⟨Bs₁, B₁, B₂, Bs₂, p', _, hBs_eq, hB₁_eq, _, _, _⟩
                · obtain ⟨L, R, hreach, hL, hR⟩ :=
                    isBlock_split_head (hBs B (by rw [hBs_eq]; simp))
                      (by simpa [List.append_assoc] using hB_eq :
                        B = (p' ++ [symL c]) ++ symHead q a :: s')
                  obtain ⟨L', rfl, hp'⟩ := peel_left_symL hL
                  have hstep' := TM0.step_of_eq_left hM (c :: L') R
                  simp only [List.headI_cons, List.tail_cons] at hstep'
                  have hblk := IsBlock.cfg (M := M) (w := w) q' c L' (a :: R)
                    (hreach.tail hstep')
                  refine replace1 _ hBs_eq hp hs hblk ?_
                  simp only [← hp', ← hR, List.map_cons, List.append_assoc, List.cons_append,
                    List.nil_append]
                · exact absurd hB₁_eq (isBlock_not_last_symL (hBs B₁ (by rw [hBs_eq]; simp)))
      · rw [List.mem_flatMap] at hspread
        obtain ⟨x, _, hr'⟩ := hspread
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact absurd rfl hb12.2
        · exact absurd rfl ha12.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
      rcases hfin with rfl | rfl | rfl
      · exact absurd rfl ha12.2
      · exact absurd rfl ha12.1
      · exact absurd rfl ha12.2

private theorem soundness {M : TM0.Machine Γ Λ} {w : List Γ}
    (h : SSTS01 (tm0ToSSTS M w)) : TM0.Halts M w := by
  by_contra hnh
  obtain ⟨n, hn, hrew⟩ := h
  have hgood0 : GoodWord M w (List.replicate n 0) := by
    refine ⟨List.replicate n [0], ?_, ?_⟩
    · intro B hB
      rw [List.mem_replicate] at hB
      exact hB.2 ▸ IsBlock.zero
    · induction n with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ]
  have hgood1 : GoodWord M w (List.replicate n 1) := by
    have haux : ∀ v, SSTSRewrites (tm0ToSSTS M w) (List.replicate n 0) v → GoodWord M w v := by
      intro v hv
      induction hv with
      | refl => exact hgood0
      | tail _ step ih => exact goodWord_of_step hnh ih step
    exact haux _ hrew
  obtain ⟨Bs, hBs, heq⟩ := hgood1
  have h1mem : 1 ∈ Bs.flatten := by
    rw [← heq, List.mem_replicate]
    exact ⟨by omega, rfl⟩
  obtain ⟨B, hB, h1B⟩ := List.mem_flatten.mp h1mem
  exact (mem_isBlock_ne_one_two (hBs B hB) h1B).1 rfl

/-! ### Completeness -/

private theorem spread_halt_left {M : TM0.Machine Γ Λ} {w : List Γ} :
    ∀ u : List ℕ, (∀ x ∈ u, x = 0 ∨ (∃ c : Γ, x = symL c) ∨ (∃ c : Γ, x = symR c)) →
      SSTSRewrites (tm0ToSSTS M w) (u ++ [2]) (List.replicate (u.length + 1) 2) := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro _; exact .refl
  | append_singleton u x ih =>
    intro hx
    have hxmem : x = 0 ∨ (∃ c : Γ, x = symL c) ∨ (∃ c : Γ, x = symR c) :=
      hx x (by simp)
    have hstep : SSTSStep (tm0ToSSTS M w) (u ++ [x] ++ [2]) ((u ++ [2]) ++ [2]) := by
      refine ⟨⟨x, 2, 2, 2⟩, List.mem_append_right _ (mem_machineRules_spread hxmem).1,
        u, [], by simp [List.append_assoc], by simp [List.append_assoc]⟩
    have ih' := (ih fun y hy ↦ hx y (by simp [hy])).append_right [2]
    refine Relation.ReflTransGen.head hstep ?_
    simpa [List.replicate_succ', List.length_append, Nat.add_assoc] using ih'

private theorem spread_halt_right {M : TM0.Machine Γ Λ} {w : List Γ} :
    ∀ (k : ℕ) (v : List ℕ),
      (∀ x ∈ v, x = 0 ∨ (∃ c : Γ, x = symL c) ∨ (∃ c : Γ, x = symR c)) →
      SSTSRewrites (tm0ToSSTS M w) (List.replicate (k + 1) 2 ++ v)
        (List.replicate (k + 1 + v.length) 2) := by
  intro k v
  induction v generalizing k with
  | nil =>
    intro _
    simp only [List.append_nil, List.length_nil, Nat.add_zero]
    exact .refl
  | cons x xs ih =>
    intro hx
    have hxmem : x = 0 ∨ (∃ c : Γ, x = symL c) ∨ (∃ c : Γ, x = symR c) :=
      hx x List.mem_cons_self
    have hstep : SSTSStep (tm0ToSSTS M w) (List.replicate (k + 1) 2 ++ x :: xs)
        (List.replicate (k + 2) 2 ++ xs) := by
      refine ⟨⟨2, x, 2, 2⟩, List.mem_append_right _ (mem_machineRules_spread hxmem).2,
        List.replicate k 2, xs, ?_, ?_⟩
      · rw [List.replicate_succ', List.append_assoc]; simp
      · rw [List.replicate_succ', List.replicate_succ', List.append_assoc, List.append_assoc]
        simp
    have ih' := ih (k + 1) (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy))
    refine Relation.ReflTransGen.head hstep ?_
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih'

private theorem finalize_halted {M : TM0.Machine Γ Λ} {w : List Γ} :
    ∀ k : ℕ,
      SSTSRewrites (tm0ToSSTS M w) (List.replicate (k + 2) 2) (List.replicate (k + 2) 1) := by
  intro k
  induction k with
  | zero =>
    exact Relation.ReflTransGen.single
      ⟨⟨2, 2, 1, 1⟩, List.mem_append_right _ (mem_machineRules_fin M).1, [], [], rfl, rfl⟩
  | succ k ih =>
    have h1 : SSTSRewrites (tm0ToSSTS M w)
        (List.replicate (k + 2) 2 ++ [2]) (List.replicate (k + 2) 1 ++ [2]) :=
      ih.append_right [2]
    have h2 : SSTSStep (tm0ToSSTS M w)
        (List.replicate (k + 2) 1 ++ [2]) (List.replicate (k + 3) 1) := by
      refine ⟨⟨1, 2, 1, 1⟩, List.mem_append_right _ (mem_machineRules_fin M).2.1,
        List.replicate (k + 1) 1, [], ?_, ?_⟩
      · rw [List.replicate_succ', List.append_assoc]; simp
      · rw [List.replicate_succ', List.replicate_succ', List.append_assoc, List.append_assoc]; simp
    rw [List.replicate_succ']
    exact h1.tail h2

private theorem halt_word_to_ones {M : TM0.Machine Γ Λ} {w : List Γ}
    (u v : List ℕ) (hlen : 2 ≤ u.length + 1 + v.length)
    (hu : ∀ x ∈ u, x = 0 ∨ (∃ c : Γ, x = symL c) ∨ (∃ c : Γ, x = symR c))
    (hv : ∀ x ∈ v, x = 0 ∨ (∃ c : Γ, x = symL c) ∨ (∃ c : Γ, x = symR c)) :
    SSTSRewrites (tm0ToSSTS M w) (u ++ [2] ++ v)
      (List.replicate (u.length + 1 + v.length) 1) := by
  have h1 := (spread_halt_left (M := M) (w := w) u hu).append_right v
  have h2 := spread_halt_right (M := M) (w := w) u.length v hv
  have h3 := finalize_halted (M := M) (w := w) (u.length + 1 + v.length - 2)
  have hlen_eq : u.length + 1 + v.length - 2 + 2 = u.length + 1 + v.length := by omega
  rw [hlen_eq] at h3
  exact (h1.trans h2).trans h3

private theorem sim_reaches {M : TM0.Machine Γ Λ} {w : List Γ} {c c' : TM0.Cfg Γ Λ}
    (hreach : StateTransition.Reaches (TM0.step M) c c') (hhalt : TM0.step M c' = none) :
    ∀ q a L R, c = TM0.cfgOf q a L R → 1 ≤ L.length + R.length →
      ∃ nL nR : ℕ,
        SSTSRewrites (tm0ToSSTS M w)
          (List.replicate nL 0 ++ L.reverse.map symL ++ [symHead q a] ++
            R.map symR ++ List.replicate nR 0)
          (List.replicate (nL + L.length + 1 + R.length + nR) 1) := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q a L R hc hlen
    subst hc
    have hM : M q a = none := Option.map_eq_none_iff.mp hhalt
    refine ⟨0, 0, ?_⟩
    simp only [List.replicate_zero, List.nil_append, List.append_nil, Nat.zero_add, Nat.add_zero]
    have hstep : SSTSStep (tm0ToSSTS M w)
        (L.reverse.map symL ++ [symHead q a] ++ R.map symR)
        (L.reverse.map symL ++ [2] ++ R.map symR) := by
      cases L with
      | cons c L' =>
        refine ⟨⟨symL c, symHead q a, symL c, 2⟩,
          List.mem_append_right _ (mem_machineRules_stop hM c).1,
          L'.reverse.map symL, R.map symR, ?_, ?_⟩
        · simp [List.reverse_cons, List.append_assoc]
        · simp [List.reverse_cons, List.append_assoc]
      | nil =>
        cases R with
        | nil => simp at hlen
        | cons c R' =>
          refine ⟨⟨symHead q a, symR c, 2, symR c⟩,
            List.mem_append_right _ (mem_machineRules_stop hM c).2,
            [], R'.map symR, by simp, by simp⟩
    have hfin := halt_word_to_ones (M := M) (w := w)
      (L.reverse.map symL) (R.map symR)
      (by simp; omega)
      (fun x hx ↦ by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        exact Or.inr (Or.inl ⟨c, rfl⟩))
      (fun x hx ↦ by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        exact Or.inr (Or.inr ⟨c, rfl⟩))
    refine Relation.ReflTransGen.head hstep ?_
    simpa [List.length_map, List.length_reverse] using hfin
  | @head c₀ c₁ hstep _ ih =>
    intro q a L R hc hlen
    subst hc
    cases hM : M q a with
    | none =>
      simp [Option.mem_def, TM0.step_of_eq_none hM] at hstep
    | some act =>
      rcases act with ⟨q', stmt⟩
      cases stmt with
      | write b =>
        rw [Option.mem_def, TM0.step_of_eq_write hM, Option.some.injEq] at hstep
        obtain ⟨nL, nR, hrew⟩ := ih q' b L R hstep.symm hlen
        refine ⟨nL, nR, ?_⟩
        have hs : SSTSStep (tm0ToSSTS M w)
            (List.replicate nL 0 ++ L.reverse.map symL ++ [symHead q a] ++
              R.map symR ++ List.replicate nR 0)
            (List.replicate nL 0 ++ L.reverse.map symL ++ [symHead q' b] ++
              R.map symR ++ List.replicate nR 0) := by
          cases L with
          | cons c L' =>
            refine ⟨⟨symL c, symHead q a, symL c, symHead q' b⟩,
              List.mem_append_right _ (mem_machineRules_write hM c).1,
              List.replicate nL 0 ++ L'.reverse.map symL,
              R.map symR ++ List.replicate nR 0, ?_, ?_⟩
            · simp [List.reverse_cons, List.append_assoc]
            · simp [List.reverse_cons, List.append_assoc]
          | nil =>
            cases R with
            | nil => simp at hlen
            | cons c R' =>
              refine ⟨⟨symHead q a, symR c, symHead q' b, symR c⟩,
                List.mem_append_right _ (mem_machineRules_write hM c).2,
                List.replicate nL 0, R'.map symR ++ List.replicate nR 0, ?_, ?_⟩
              · simp [List.append_assoc]
              · simp [List.append_assoc]
        exact Relation.ReflTransGen.head hs hrew
      | move dir =>
        cases dir with
        | right =>
          rw [Option.mem_def, TM0.step_of_eq_right hM, Option.some.injEq] at hstep
          cases R with
          | nil =>
            simp only [List.headI_nil, List.tail_nil] at hstep
            obtain ⟨nL, nR, hrew⟩ := ih q' (default : Γ) (a :: L) [] hstep.symm (by simp)
            refine ⟨nL, nR + 1, ?_⟩
            have hs : SSTSStep (tm0ToSSTS M w)
                (List.replicate nL 0 ++ L.reverse.map symL ++ [symHead q a] ++
                  ([] : List Γ).map symR ++ List.replicate (nR + 1) 0)
                (List.replicate nL 0 ++ (a :: L).reverse.map symL ++ [symHead q' (default : Γ)] ++
                  ([] : List Γ).map symR ++ List.replicate nR 0) := by
              refine ⟨⟨symHead q a, 0, symL a, symHead q' (default : Γ)⟩,
                List.mem_append_right _ (mem_machineRules_right hM).1,
                List.replicate nL 0 ++ L.reverse.map symL, List.replicate nR 0, ?_, ?_⟩
              · simp [List.replicate_succ, List.append_assoc]
              · simp [List.reverse_cons, List.append_assoc]
            refine Relation.ReflTransGen.head hs ?_
            have heqlen : nL + (a :: L).length + 1 + ([] : List Γ).length + nR =
                nL + L.length + 1 + ([] : List Γ).length + (nR + 1) := by simp; omega
            rw [heqlen] at hrew
            exact hrew
          | cons c R' =>
            simp only [List.headI_cons, List.tail_cons] at hstep
            obtain ⟨nL, nR, hrew⟩ := ih q' c (a :: L) R' hstep.symm (by simp; omega)
            refine ⟨nL, nR, ?_⟩
            have hs : SSTSStep (tm0ToSSTS M w)
                (List.replicate nL 0 ++ L.reverse.map symL ++ [symHead q a] ++
                  (c :: R').map symR ++ List.replicate nR 0)
                (List.replicate nL 0 ++ (a :: L).reverse.map symL ++ [symHead q' c] ++
                  R'.map symR ++ List.replicate nR 0) := by
              refine ⟨⟨symHead q a, symR c, symL a, symHead q' c⟩,
                List.mem_append_right _ ((mem_machineRules_right hM).2 c),
                List.replicate nL 0 ++ L.reverse.map symL,
                R'.map symR ++ List.replicate nR 0, ?_, ?_⟩
              · simp [List.append_assoc]
              · simp [List.reverse_cons, List.append_assoc]
            refine Relation.ReflTransGen.head hs ?_
            have heqlen : nL + (a :: L).length + 1 + R'.length + nR =
                nL + L.length + 1 + (c :: R').length + nR := by simp; omega
            rw [heqlen] at hrew
            exact hrew
        | left =>
          rw [Option.mem_def, TM0.step_of_eq_left hM, Option.some.injEq] at hstep
          cases L with
          | nil =>
            simp only [List.headI_nil, List.tail_nil] at hstep
            obtain ⟨nL, nR, hrew⟩ := ih q' (default : Γ) [] (a :: R) hstep.symm (by simp)
            refine ⟨nL + 1, nR, ?_⟩
            have hs : SSTSStep (tm0ToSSTS M w)
                (List.replicate (nL + 1) 0 ++ ([] : List Γ).reverse.map symL ++ [symHead q a] ++
                  R.map symR ++ List.replicate nR 0)
                (List.replicate nL 0 ++ ([] : List Γ).reverse.map symL ++
                  [symHead q' (default : Γ)] ++ (a :: R).map symR ++ List.replicate nR 0) := by
              refine ⟨⟨0, symHead q a, symHead q' (default : Γ), symR a⟩,
                List.mem_append_right _ (mem_machineRules_left hM).1,
                List.replicate nL 0, R.map symR ++ List.replicate nR 0, ?_, ?_⟩
              · rw [List.replicate_succ']; simp [List.append_assoc]
              · simp [List.append_assoc]
            refine Relation.ReflTransGen.head hs ?_
            have heqlen : nL + ([] : List Γ).length + 1 + (a :: R).length + nR =
                (nL + 1) + ([] : List Γ).length + 1 + R.length + nR := by simp; omega
            rw [heqlen] at hrew
            exact hrew
          | cons c L' =>
            simp only [List.headI_cons, List.tail_cons] at hstep
            obtain ⟨nL, nR, hrew⟩ := ih q' c L' (a :: R) hstep.symm (by simp; omega)
            refine ⟨nL, nR, ?_⟩
            have hs : SSTSStep (tm0ToSSTS M w)
                (List.replicate nL 0 ++ (c :: L').reverse.map symL ++ [symHead q a] ++
                  R.map symR ++ List.replicate nR 0)
                (List.replicate nL 0 ++ L'.reverse.map symL ++ [symHead q' c] ++
                  (a :: R).map symR ++ List.replicate nR 0) := by
              refine ⟨⟨symL c, symHead q a, symHead q' c, symR a⟩,
                List.mem_append_right _ ((mem_machineRules_left hM).2 c),
                List.replicate nL 0 ++ L'.reverse.map symL,
                R.map symR ++ List.replicate nR 0, ?_, ?_⟩
              · simp [List.reverse_cons, List.append_assoc]
              · simp [List.append_assoc]
            refine Relation.ReflTransGen.head hs ?_
            have heqlen : nL + L'.length + 1 + (a :: R).length + nR =
                nL + (c :: L').length + 1 + R.length + nR := by simp; omega
            rw [heqlen] at hrew
            exact hrew

private theorem build_prefix {M : TM0.Machine Γ Λ} (w : List Γ) :
    ∀ k : ℕ, k ≤ w.tail.length →
      SSTSRewrites (tm0ToSSTS M w)
        (List.replicate k 0 ++ [buildSym (Λ := Λ) w.headI k] ++
          (w.tail.drop k).map symR ++ [symR (default : Γ)])
        ([symHead (default : Λ) w.headI] ++ (w.tail ++ [(default : Γ)]).map symR) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.replicate_zero, List.nil_append, List.drop_zero, buildSym,
      List.map_append, List.map_singleton]
    exact .refl
  | succ k ih =>
    intro hk
    have hlt : k < w.tail.length := Nat.lt_of_succ_le hk
    have hr : ⟨0, buildSym (Λ := Λ) w.headI (k + 1), buildSym (Λ := Λ) w.headI k,
        symR w.tail[k]⟩ ∈ tm0ToSSTS M w := by
      apply List.mem_append_left
      apply List.mem_cons_of_mem
      rw [mem_buildRulesAux]
      exact ⟨k, hlt, by simp⟩
    have hstep : SSTSStep (tm0ToSSTS M w)
        (List.replicate (k + 1) 0 ++ [buildSym (Λ := Λ) w.headI (k + 1)] ++
          (w.tail.drop (k + 1)).map symR ++ [symR (default : Γ)])
        (List.replicate k 0 ++ [buildSym (Λ := Λ) w.headI k] ++
          (w.tail.drop k).map symR ++ [symR (default : Γ)]) := by
      refine ⟨_, hr, List.replicate k 0,
        (w.tail.drop (k + 1)).map symR ++ [symR (default : Γ)], ?_, ?_⟩
      · rw [List.replicate_succ']; simp [List.append_assoc]
      · have hdrop : w.tail.drop k = w.tail[k] :: w.tail.drop (k + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hdrop]
        simp only [List.map_cons, List.cons_append, List.nil_append, List.append_assoc]
    exact Relation.ReflTransGen.head hstep (ih (Nat.le_of_lt hlt))

private theorem completeness {M : TM0.Machine Γ Λ} {w : List Γ}
    (hh : TM0.Halts M w) : SSTS01 (tm0ToSSTS M w) := by
  obtain ⟨c', hreach, hhalt⟩ := hh
  have hinit_eq : TM0.init w = TM0.cfgOf (default : Λ) w.headI [] (w.tail ++ [(default : Γ)]) := by
    rw [TM0.init_eq, TM0.cfgOf, TM0.cfgOf]
    congr 2
    exact (listBlank_mk_append_default w.tail).symm
  obtain ⟨nL, nR, hsim⟩ := sim_reaches (M := M) (w := w) hreach hhalt
    default w.headI [] (w.tail ++ [(default : Γ)]) hinit_eq (by simp)
  have hseed : SSTSStep (tm0ToSSTS M w)
      (List.replicate (w.tail.length + 2) 0)
      (List.replicate w.tail.length 0 ++ [buildSym (Λ := Λ) w.headI w.tail.length] ++
        (w.tail.drop w.tail.length).map symR ++ [symR (default : Γ)]) := by
    refine ⟨⟨0, 0, buildSym (Λ := Λ) w.headI w.tail.length, symR (default : Γ)⟩,
      List.mem_append_left _ List.mem_cons_self, List.replicate w.tail.length 0, [], ?_, ?_⟩
    · rw [List.replicate_succ', List.replicate_succ']; simp [List.append_assoc]
    · rw [List.drop_length]; simp [List.append_assoc]
  have hbuild : SSTSRewrites (tm0ToSSTS M w)
      (List.replicate (w.tail.length + 2) 0)
      ([symHead (default : Λ) w.headI] ++ (w.tail ++ [(default : Γ)]).map symR) :=
    Relation.ReflTransGen.head hseed (build_prefix (M := M) w w.tail.length le_rfl)
  have hbuild_ctx : SSTSRewrites (tm0ToSSTS M w)
      (List.replicate nL 0 ++ List.replicate (w.tail.length + 2) 0 ++ List.replicate nR 0)
      (List.replicate nL 0 ++ ([] : List Γ).reverse.map symL ++
        [symHead (default : Λ) w.headI] ++ (w.tail ++ [(default : Γ)]).map symR ++
        List.replicate nR 0) := by
    have h1 := SSTSRewrites.append_right (List.replicate nR 0)
      (SSTSRewrites.append_left (List.replicate nL 0) hbuild)
    simpa [List.append_assoc] using h1
  have htotal := hbuild_ctx.trans hsim
  refine ⟨nL + (w.tail.length + 2) + nR, by omega, ?_⟩
  have h0eq : List.replicate (nL + (w.tail.length + 2) + nR) 0 =
      List.replicate nL 0 ++ List.replicate (w.tail.length + 2) 0 ++ List.replicate nR 0 := by
    rw [List.replicate_add, List.replicate_add]
  have h1eq : nL + ([] : List Γ).length + 1 + (w.tail ++ [(default : Γ)]).length + nR =
      nL + (w.tail.length + 2) + nR := by
    simp; omega
  rw [h0eq, ← h1eq]
  exact htotal

/-- A finite `TM0` machine halts on input `w` iff `SSTS01 (tm0ToSSTS M w)` holds. -/
theorem eval_dom_iff_ssts01 (M : TM0.Machine Γ Λ) (w : List Γ) :
    (TM0.eval M w).Dom ↔ SSTS01 (tm0ToSSTS M w) := by
  rw [TM0.eval_dom_iff]
  exact ⟨completeness, soundness⟩

/-! ### Primitive recursiveness of `tm0ToSSTS` -/

omit [Inhabited Γ] in
private theorem primrec_buildSym [Primcodable Γ] :
    Primrec₂ (buildSym (Γ := Γ) (Λ := Λ)) := by
  have h0 : Primrec (fun a : Γ ↦ symHead (default : Λ) a) := Primrec.dom_finite _
  have hsucc : Primrec (fun j : ℕ ↦ symBuild Γ Λ j) :=
    Primrec.nat_add.comp (Primrec.const _) Primrec.id
  have hrec := Primrec.nat_casesOn (Primrec.snd (α := Γ) (β := ℕ))
    (h0.comp Primrec.fst) (hsucc.comp Primrec.snd).to₂
  exact hrec.of_eq fun ⟨a, j⟩ ↦ by cases j <;> rfl

private theorem primrec_buildRulesAux [Primcodable Γ] :
    Primrec (fun p : Γ × ℕ × List Γ ↦ buildRulesAux (Λ := Λ) p.1 p.2.1 p.2.2) := by
  have hsymR : Primrec (symR (Γ := Γ)) := Primrec.dom_finite _
  have hlen : Primrec (fun p : Γ × ℕ × List Γ ↦ p.2.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  have hmap : Primrec (fun p : Γ × ℕ × List Γ ↦
      (List.range p.2.2.length).map fun i ↦
        SSTSRule.mk 0 (buildSym (Λ := Λ) p.1 (p.2.1 + i + 1))
          (buildSym (Λ := Λ) p.1 (p.2.1 + i)) (symR (p.2.2.getI i))) := by
    refine Primrec.list_map (Primrec.list_range.comp hlen) ?_
    have ha0 : Primrec (fun q : (Γ × ℕ × List Γ) × ℕ ↦ q.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hk : Primrec (fun q : (Γ × ℕ × List Γ) × ℕ ↦ q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hxs : Primrec (fun q : (Γ × ℕ × List Γ) × ℕ ↦ q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hi : Primrec (fun q : (Γ × ℕ × List Γ) × ℕ ↦ q.2) := Primrec.snd
    have hki : Primrec (fun q : (Γ × ℕ × List Γ) × ℕ ↦ q.1.2.1 + q.2) :=
      Primrec.nat_add.comp hk hi
    have hki1 : Primrec (fun q : (Γ × ℕ × List Γ) × ℕ ↦ q.1.2.1 + q.2 + 1) :=
      Primrec.succ.comp hki
    have hget : Primrec (fun q : (Γ × ℕ × List Γ) × ℕ ↦ q.1.2.2.getI q.2) := by
      have hgetOpt : Primrec (fun q : (Γ × ℕ × List Γ) × ℕ ↦ q.1.2.2[q.2]?) :=
        Primrec.list_getElem?.comp hxs hi
      exact (Primrec.option_getD.comp hgetOpt (Primrec.const (default : Γ))).of_eq fun q ↦ by
        simp [List.getI_eq_getElem?_getD]
    exact primrec_sstsRule_mk.comp
      ((Primrec.const 0).pair (primrec_buildSym.comp ha0 hki1) |>.pair
        ((primrec_buildSym.comp ha0 hki).pair (hsymR.comp hget)))
  refine hmap.of_eq fun ⟨a₀, k, xs⟩ ↦ ?_
  dsimp only
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [buildRulesAux, Nat.add_zero, List.getI_cons_zero]
    congr 1
    rw [← ih (k + 1)]
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, List.getI_cons_succ]
    congr 2 <;> omega

/-- `tm0ToSSTS M` is primitive recursive in the input tape `w`. -/
theorem primrec_tm0ToSSTS [Primcodable Γ] (M : TM0.Machine Γ Λ) :
    Primrec (tm0ToSSTS M) := by
  have hhead : Primrec (fun w : List Γ ↦ w.headI) := Primrec.list_headI
  have htail : Primrec (fun w : List Γ ↦ w.tail) := Primrec.list_tail
  have hseed : Primrec (fun w : List Γ ↦
      SSTSRule.mk 0 0 (buildSym (Λ := Λ) w.headI w.tail.length) (symR (default : Γ))) :=
    primrec_sstsRule_mk.comp
      (((Primrec.const 0).pair (Primrec.const 0)).pair
        ((primrec_buildSym.comp hhead (Primrec.list_length.comp htail)).pair
          (Primrec.const (symR (default : Γ)))))
  have hbuild : Primrec (fun w : List Γ ↦ buildRulesAux (Λ := Λ) w.headI 0 w.tail) :=
    primrec_buildRulesAux.comp (hhead.pair ((Primrec.const 0).pair htail))
  have hinit : Primrec (initRules (Γ := Γ) Λ) :=
    Primrec.list_cons.comp hseed hbuild
  exact (Primrec.list_append.comp hinit (Primrec.const (machineRules M))).of_eq fun _ ↦ rfl

end TM0Encoding

/-! ### Undecidability of Problem `0^+ ⇒^* 1^+` (Theorem `thm:ssts_undec`) -/

/-- Many-one reduction from the halting problem for `Nat.Partrec.Code` on `0` to `SSTS01`. -/
noncomputable def haltingToSSTS (c : Nat.Partrec.Code) : SSTS :=
  tm0ToSSTS TM0.Universal.M₀' (TM0.Universal.input (Encodable.encode c))

/-- `c` halts on `0` iff `SSTS01 (haltingToSSTS c)` holds. -/
theorem eval_dom_iff_haltingToSSTS (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ SSTS01 (haltingToSSTS c) := by
  rw [haltingToSSTS, ← eval_dom_iff_ssts01, TM0.Universal.eval_dom_iff, Denumerable.ofNat_encode]

/-- `haltingToSSTS` is primitive recursive. -/
theorem primrec_haltingToSSTS : Primrec haltingToSSTS :=
  ((primrec_tm0ToSSTS TM0.Universal.M₀').comp
    (TM0.Universal.primrec_input.comp Primrec.encode)).of_eq fun _ ↦ rfl

/-- The halting problem many-one reduces to Problem `0^+ ⇒^* 1^+`. -/
theorem halting_manyOneReducible_ssts01 :
    (fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom) ≤₀ SSTS01 :=
  ⟨haltingToSSTS, primrec_haltingToSSTS.to_comp, eval_dom_iff_haltingToSSTS⟩

/-- **Theorem `thm:ssts_undec` (`arXiv:2602.02091`, Section 2)**: Problem `0^+ ⇒^* 1^+` is
undecidable. -/
theorem not_computablePred_ssts01 : ¬ ComputablePred SSTS01 := fun h ↦
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_ssts01 h)

end Papers.arxiv_2602_02091
