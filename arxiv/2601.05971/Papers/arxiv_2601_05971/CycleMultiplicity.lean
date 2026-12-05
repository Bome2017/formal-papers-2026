module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley, "Repetition in Permutation
   Wordle", arXiv:2601.05971, https://arxiv.org/abs/2601.05971, DOI:
   https://doi.org/10.47443/dml.2026.112. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05971.Defs

import Mathlib.Tactic
import TauCeti.GroupTheory.Perm.Cycle.Notation

/-!
# Cycle Multiplicity and `{1, -1}` Displacement Loops

This module formalizes the cycle-multiplicity infinite-loop theorem and the classification and
infinite-loop constructions for derangements with `{1, -1}` displacement vectors in *Repetition in
Permutation Wordle* (`arXiv:2601.05971`):

* **Cycle multiplicity infinite-loop theorem** (`entersInfiniteLoop_of_two_le_count_cycleType`,
  `isOffending_of_two_le_count_cycleType`): when every cycle length of `S.component n le_rfl`
  appears with multiplicity at least `2`, rotating each equal-length cycle bucket produces a
  secret permutation `ω` for which `S` remains in an infinite loop with `guessSeq S ω s = δ⁻¹ ^ s`.
* **Concrete length-`10` example** (`exCycleMultPerm`, `exCycleMultWitness`,
  `exCycleMultLiteralWitness`): verifies the cycle type multiplicities and infinite loops for
  `[1, 2, 0, 4, 3, 6, 7, 5, 9, 8]`.
* **`{1, -1}` displacement classification** (`evenAdjSwap₁`, `evenAdjSwap₂`,
  `evenAdjSwap₂_def`, `evenAdjSwap₂_sq`, `disp_mem_one_neg_one_classification`): for `3 ≤ n`,
  any derangement whose right displacement entries all lie in `{1, -1}` is `finRotate n`,
  `(finRotate n)⁻¹`, or (for even `n ≥ 4`) one of the two adjacent-transposition involutions
  `evenAdjSwap₁ n`, `evenAdjSwap₂ n`.
* **Infinite loops for adjacent-transposition components and the `n = 4` square**
  (`alg1AndNm1_entersInfiniteLoop`, `alg1AndNm1_isOffending`, `exAlg1AndNm1_entersInfiniteLoop`,
  `fin4Sq_disp_eq_two`, `fin4Sq_entersInfiniteLoop`, `fin4Sq_isOffending`).
-/

@[expose] public section

namespace Papers.arxiv_2601_05971

open Equiv Equiv.Perm Finset

section LoopCriteria

private theorem subsetPermLift_component_univ {n : ℕ} {s : Finset (Fin n)} (h : s = Finset.univ)
    (hs : s.card ≤ n) (S : Strategy n) :
    subsetPermLift s (S.component s.card hs) = S.component n le_rfl := by
  subst h
  rw [subsetPermLift_univ]
  exact S.component_cast _ le_rfl (Finset.card_univ.trans (Fintype.card_fin n))

/-- When every position of `γ` disagrees with `ω`, `stepPerm S ω γ` equals `S.component n`. -/
theorem stepPerm_of_incorrectPositions_eq_univ {n : ℕ} (S : Strategy n)
    {ω γ : Equiv.Perm (Fin n)} (h : incorrectPositions γ ω = Finset.univ) :
    stepPerm S ω γ = S.component n le_rfl := by
  rw [stepPerm_def]
  exact subsetPermLift_component_univ h (card_incorrectPositions_le γ ω) S

/-- When every position of `γ` disagrees with `ω`, `stepGuess S ω γ = γ * (S.component n)⁻¹`. -/
theorem stepGuess_of_incorrectPositions_eq_univ {n : ℕ} (S : Strategy n)
    {ω γ : Equiv.Perm (Fin n)} (h : incorrectPositions γ ω = Finset.univ) :
    stepGuess S ω γ = γ * (S.component n le_rfl)⁻¹ := by
  rw [stepGuess_def, stepPerm_of_incorrectPositions_eq_univ S h]

/-- If every power `(S.component n)⁻¹ ^ s` disagrees pointwise with `ω`, then `guessSeq S ω`
equals `(S.component n)⁻¹ ^ s` for all `s` and `S` enters an infinite loop on `ω`. -/
theorem entersInfiniteLoop_of_forall_pow_inv_ne {n : ℕ} (hn : 1 ≤ n) (S : Strategy n)
    {ω : Equiv.Perm (Fin n)}
    (h : ∀ (s : ℕ) (i : Fin n), ((S.component n le_rfl)⁻¹ ^ s) i ≠ ω i) :
    EntersInfiniteLoop S ω := by
  set δ := S.component n le_rfl
  have hseq : ∀ s : ℕ, guessSeq S ω s = δ⁻¹ ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have huniv : incorrectPositions (guessSeq S ω s) ω = Finset.univ := by
        apply Finset.ext; intro i
        rw [mem_incorrectPositions, ih]
        exact ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ h s i⟩
      rw [guessSeq_succ, stepGuess_of_incorrectPositions_eq_univ S huniv, ih, pow_succ]
  rw [entersInfiniteLoop_def]
  intro t hω
  have h0 := h t ⟨0, hn⟩
  rw [← hseq t, hω] at h0
  exact h0 rfl

private theorem inv_pow_of_sq_eq_one {G : Type*} [Group G] {δ : G} (hsq : δ ^ 2 = 1) (s : ℕ) :
    δ⁻¹ ^ s = if Even s then 1 else δ := by
  have hinv : δ⁻¹ = δ := (mul_eq_one_iff_eq_inv.mp (by simpa [sq] using hsq)).symm
  rw [hinv]
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    simp [← two_mul, pow_mul, hsq]
  · have hodd : ¬ Even (2 * k + 1) := by rw [Nat.even_iff]; omega
    simp [hodd, pow_add, pow_mul, hsq]

/-- If `δ := S.component n` is an involution (`δ ^ 2 = 1`) and `disp ω i` never equals `0` or
`disp δ i`, then `S` enters an infinite loop on `ω`. -/
theorem entersInfiniteLoop_of_sq_eq_one {n : ℕ} [NeZero n] (S : Strategy n)
    {ω : Equiv.Perm (Fin n)} (hsq : S.component n le_rfl ^ 2 = 1)
    (h0 : ∀ i : Fin n, disp ω i ≠ 0)
    (hdiff : ∀ i : Fin n, disp ω i ≠ disp (S.component n le_rfl) i) :
    EntersInfiniteLoop S ω := by
  refine entersInfiniteLoop_of_forall_pow_inv_ne (NeZero.pos n) S fun s i hpow ↦ ?_
  rw [inv_pow_of_sq_eq_one hsq s] at hpow
  have hsub := congrArg (· - i) hpow
  rw [← disp_def ω i] at hsub
  split_ifs at hsub
  · simp only [Perm.coe_one, id_eq] at hsub
    rw [sub_self] at hsub
    exact h0 i hsub.symm
  · rw [← disp_def] at hsub
    exact hdiff i hsub.symm

end LoopCriteria

section CycleMultiplicity

private theorem nodup_of_isCycleNotation {α : Type*} [DecidableEq α] {δ : Equiv.Perm α}
    {p : List (List α)} (hp : δ.IsCycleNotation p) : p.Nodup := by
  have hdisj := (List.nodup_flatten.mp hp.nodup_flatten).2
  have hne := hp.two_le_length
  clear hp
  induction p with
  | nil => exact List.nodup_nil
  | cons l q ih =>
    obtain ⟨hl, hq⟩ := List.pairwise_cons.mp hdisj
    refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_,
      ih hq fun l' hl' ↦ hne l' (List.mem_cons_of_mem _ hl')⟩
    have hlen : 2 ≤ l.length := hne l List.mem_cons_self
    have hlne : l ≠ [] := fun hnil ↦ by simp [hnil] at hlen
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hlne
    exact hl l hmem hx hx

private theorem eq_of_mem_of_isCycleNotation {α : Type*} [DecidableEq α] {δ : Equiv.Perm α}
    {p : List (List α)} (hp : δ.IsCycleNotation p) {l₁ l₂ : List α} (h₁ : l₁ ∈ p) (h₂ : l₂ ∈ p)
    {x : α} (hx₁ : x ∈ l₁) (hx₂ : x ∈ l₂) : l₁ = l₂ := by
  have hdisj := (List.nodup_flatten.mp hp.nodup_flatten).2
  clear hp
  revert h₁ h₂
  induction p with
  | nil => intro h₁; simp at h₁
  | cons a q ih =>
    intro h₁ h₂
    obtain ⟨ha, hq⟩ := List.pairwise_cons.mp hdisj
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd hx₁ ((ha l₂ h₂').symm hx₂)
    · exact absurd hx₂ ((ha l₁ h₁').symm hx₁)
    · exact ih hq h₁' h₂'

private theorem prod_map_formPerm_mem_of_mem {α : Type*} [DecidableEq α] {δ : Equiv.Perm α}
    {p : List (List α)} (hp : δ.IsCycleNotation p) {l : List α} (hl : l ∈ p)
    {y : α} (hy : y ∈ l) : δ y ∈ l := by
  have hstep : ∀ q : List (List α), (∀ l' ∈ q, l' ∈ p) →
      ∀ z ∈ l, (q.map List.formPerm).prod z ∈ l := by
    intro q hqp
    induction q with
    | nil => intro z hz; simpa using hz
    | cons a q ih =>
      intro z hz
      rw [List.map_cons, List.prod_cons, Perm.mul_apply]
      let z' := (q.map List.formPerm).prod z
      have hz' : z' ∈ l := ih (fun l' hl' ↦ hqp l' (List.mem_cons_of_mem _ hl')) z hz
      have ha : a ∈ p := hqp a List.mem_cons_self
      by_cases hza : z' ∈ a
      · have heq : l = a := eq_of_mem_of_isCycleNotation hp hl ha hz' hza
        subst heq
        exact List.formPerm_apply_mem_of_mem hz'
      · change a.formPerm z' ∈ l
        rwa [List.formPerm_apply_of_notMem hza]
  rw [← hp.prod_map_formPerm]
  exact hstep p (fun _ h ↦ h) y hy

private theorem sameCycle_mem_of_isCycleNotation {α : Type*} [Finite α] [DecidableEq α]
    {δ : Equiv.Perm α} {p : List (List α)} (hp : δ.IsCycleNotation p) {l : List α} (hl : l ∈ p)
    {x z : α} (hx : x ∈ l) (hcyc : δ.SameCycle x z) : z ∈ l := by
  obtain ⟨m, rfl⟩ := hcyc.exists_nat_pow_eq
  have hpow : ∀ k : ℕ, (δ ^ k) x ∈ l := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact prod_map_formPerm_mem_of_mem hp hl ih
  exact hpow m

private theorem length_filter_length_eq_count {α : Type*} (p : List (List α)) (t : ℕ) :
    (p.filter fun l ↦ l.length == t).length = (p.map List.length).count t := by
  induction p with
  | nil => rfl
  | cons l q ih =>
    simp only [List.filter_cons, List.map_cons, List.count_cons]
    by_cases h : l.length = t
    · have hb : (l.length == t) = true := beq_iff_eq.mpr h
      simp only [hb, ↓reduceIte, List.length_cons, ih]
    · have hb : (l.length == t) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ih, Nat.add_zero]

private theorem getElem_congr_list {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂) {i j : ℕ}
    (hi : i < l₁.length) (hj : j < l₂.length) (hij : i = j) : l₁[i] = l₂[j] := by
  subst hl hij; rfl

private noncomputable def cycleOfElem {n : ℕ} (p : List (List (Fin n)))
    (hcov : ∀ x : Fin n, x ∈ p.flatten) (x : Fin n) : List (Fin n) :=
  Classical.choose (List.mem_flatten.mp (hcov x))

private theorem cycleOfElem_mem {n : ℕ} (p : List (List (Fin n)))
    (hcov : ∀ x : Fin n, x ∈ p.flatten) (x : Fin n) : cycleOfElem p hcov x ∈ p :=
  (Classical.choose_spec (List.mem_flatten.mp (hcov x))).1

private theorem mem_cycleOfElem {n : ℕ} (p : List (List (Fin n)))
    (hcov : ∀ x : Fin n, x ∈ p.flatten) (x : Fin n) : x ∈ cycleOfElem p hcov x :=
  (Classical.choose_spec (List.mem_flatten.mp (hcov x))).2

private theorem cycleOfElem_eq_of_mem {n : ℕ} {δ : Equiv.Perm (Fin n)} {p : List (List (Fin n))}
    (hp : δ.IsCycleNotation p) (hcov : ∀ x : Fin n, x ∈ p.flatten)
    {l : List (Fin n)} (hl : l ∈ p) {x : Fin n} (hx : x ∈ l) :
    cycleOfElem p hcov x = l :=
  eq_of_mem_of_isCycleNotation hp (cycleOfElem_mem p hcov x) hl (mem_cycleOfElem p hcov x) hx

private noncomputable def cycleShiftFun {n : ℕ} (p : List (List (Fin n)))
    (hcov : ∀ x : Fin n, x ∈ p.flatten) (x : Fin n) : Fin n :=
  let l := cycleOfElem p hcov x
  let B := p.filter fun c ↦ c.length == l.length
  let j := B.idxOf l
  let a := l.idxOf x
  let j' := (j + 1) % B.length
  have hBpos : 0 < B.length := List.length_pos_of_mem <|
    List.mem_filter.mpr ⟨cycleOfElem_mem p hcov x, beq_iff_eq.mpr rfl⟩
  let l' := B[j']'(Nat.mod_lt _ hBpos)
  have hl'len : l'.length = l.length :=
    beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem (Nat.mod_lt _ hBpos))).2
  have ha : a < l'.length := by
    rw [hl'len]
    exact List.idxOf_lt_length_of_mem (mem_cycleOfElem p hcov x)
  l'[a]

private theorem cycleShiftFun_mem_next {n : ℕ} {δ : Equiv.Perm (Fin n)} {p : List (List (Fin n))}
    (hp : δ.IsCycleNotation p) (hcov : ∀ x : Fin n, x ∈ p.flatten) (x : Fin n) :
    let l := cycleOfElem p hcov x
    let B := p.filter fun c ↦ c.length == l.length
    let hBpos : 0 < B.length := List.length_pos_of_mem <|
      List.mem_filter.mpr ⟨cycleOfElem_mem p hcov x, beq_iff_eq.mpr rfl⟩
    let j' := (B.idxOf l + 1) % B.length
    cycleShiftFun p hcov x ∈ B[j']'(Nat.mod_lt _ hBpos) ∧
      cycleOfElem p hcov (cycleShiftFun p hcov x) = B[j']'(Nat.mod_lt _ hBpos) := by
  intro l B hBpos j'
  have hmem : cycleShiftFun p hcov x ∈ B[j']'(Nat.mod_lt _ hBpos) := List.getElem_mem _
  have hBp : B[j']'(Nat.mod_lt _ hBpos) ∈ p :=
    (List.mem_filter.mp (List.getElem_mem (Nat.mod_lt _ hBpos))).1
  exact ⟨hmem, cycleOfElem_eq_of_mem hp hcov hBp hmem⟩

private theorem cycleShiftFun_injective {n : ℕ} {δ : Equiv.Perm (Fin n)} {p : List (List (Fin n))}
    (hp : δ.IsCycleNotation p) (hcov : ∀ x : Fin n, x ∈ p.flatten) :
    Function.Injective (cycleShiftFun p hcov) := by
  intro x y hxy
  have hnodup_p : p.Nodup := nodup_of_isCycleNotation hp
  have h1 := (cycleShiftFun_mem_next hp hcov x).2
  have h2 := (cycleShiftFun_mem_next hp hcov y).2
  set lx := cycleOfElem p hcov x
  set ly := cycleOfElem p hcov y
  set Bx := p.filter fun c ↦ c.length == lx.length
  set By := p.filter fun c ↦ c.length == ly.length
  have hxpos : 0 < Bx.length := List.length_pos_of_mem <|
    List.mem_filter.mpr ⟨cycleOfElem_mem p hcov x, beq_iff_eq.mpr rfl⟩
  have hypos : 0 < By.length := List.length_pos_of_mem <|
    List.mem_filter.mpr ⟨cycleOfElem_mem p hcov y, beq_iff_eq.mpr rfl⟩
  set lx' := Bx[(Bx.idxOf lx + 1) % Bx.length]'(Nat.mod_lt _ hxpos)
  set ly' := By[(By.idxOf ly + 1) % By.length]'(Nat.mod_lt _ hypos)
  have hl'eq : lx' = ly' := by rw [← h1, ← h2, hxy]
  have hlx'len : lx'.length = lx.length :=
    beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem (Nat.mod_lt _ hxpos))).2
  have hly'len : ly'.length = ly.length :=
    beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem (Nat.mod_lt _ hypos))).2
  have hlen : lx.length = ly.length := by rw [← hlx'len, ← hly'len, hl'eq]
  have hBeq : Bx = By := by simp [Bx, By, hlen]
  have hBnodup : Bx.Nodup := hnodup_p.filter _
  have hidx_eq : Bx.idxOf lx' = Bx.idxOf ly' := by rw [hl'eq]
  have hmod : (Bx.idxOf lx + 1) % Bx.length = (Bx.idxOf ly + 1) % Bx.length := by
    have hidx1 : Bx.idxOf lx' = (Bx.idxOf lx + 1) % Bx.length :=
      hBnodup.idxOf_getElem ((Bx.idxOf lx + 1) % Bx.length) (Nat.mod_lt _ hxpos)
    have hidx2 : By.idxOf ly' = (By.idxOf ly + 1) % By.length :=
      (hnodup_p.filter (fun c ↦ c.length == ly.length)).idxOf_getElem
        ((By.idxOf ly + 1) % By.length) (Nat.mod_lt _ hypos)
    rw [← hBeq] at hidx2
    rw [← hidx1, ← hidx2, hidx_eq]
  have hjx : Bx.idxOf lx < Bx.length := List.idxOf_lt_length_of_mem <|
    List.mem_filter.mpr ⟨cycleOfElem_mem p hcov x, beq_iff_eq.mpr rfl⟩
  have hjy : By.idxOf ly < By.length := List.idxOf_lt_length_of_mem <|
    List.mem_filter.mpr ⟨cycleOfElem_mem p hcov y, beq_iff_eq.mpr rfl⟩
  have hjy' : Bx.idxOf ly < Bx.length := by rw [hBeq]; exact hjy
  have hj : Bx.idxOf lx = Bx.idxOf ly := by
    by_cases hx1 : Bx.idxOf lx + 1 < Bx.length <;> by_cases hy1 : Bx.idxOf ly + 1 < Bx.length
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hmod; omega
    · have hytop : Bx.idxOf ly + 1 = Bx.length := by omega
      rw [Nat.mod_eq_of_lt hx1, hytop, Nat.mod_self] at hmod; omega
    · have hxtop : Bx.idxOf lx + 1 = Bx.length := by omega
      rw [hxtop, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hmod; omega
    · omega
  have hleq : lx = ly := by
    calc lx = Bx[Bx.idxOf lx] := (List.getElem_idxOf hjx).symm
      _ = By[By.idxOf ly] := getElem_congr_list hBeq hjx hjy (by rw [← hBeq, hj])
      _ = ly := List.getElem_idxOf hjy
  have hnodup_lx' : lx'.Nodup :=
    (List.nodup_flatten.mp hp.nodup_flatten).1 lx'
      (List.mem_filter.mp (List.getElem_mem (Nat.mod_lt _ hxpos))).1
  have ha_eq : lx.idxOf x = ly.idxOf y := by
    have hax : lx'.idxOf (cycleShiftFun p hcov x) = lx.idxOf x := by
      dsimp only [cycleShiftFun]
      exact hnodup_lx'.idxOf_getElem (lx.idxOf x) _
    have hay : ly'.idxOf (cycleShiftFun p hcov y) = ly.idxOf y := by
      dsimp only [cycleShiftFun]
      have hnodup_ly' : ly'.Nodup :=
        (List.nodup_flatten.mp hp.nodup_flatten).1 ly'
          (List.mem_filter.mp (List.getElem_mem (Nat.mod_lt _ hypos))).1
      exact hnodup_ly'.idxOf_getElem (ly.idxOf y) _
    rw [← hax, ← hay, hl'eq, hxy]
  have hax_lt : lx.idxOf x < lx.length := List.idxOf_lt_length_of_mem (mem_cycleOfElem p hcov x)
  have hay_lt : ly.idxOf y < ly.length := List.idxOf_lt_length_of_mem (mem_cycleOfElem p hcov y)
  calc x = lx[lx.idxOf x] := (List.getElem_idxOf hax_lt).symm
    _ = ly[ly.idxOf y] := getElem_congr_list hleq hax_lt hay_lt ha_eq
    _ = y := List.getElem_idxOf hay_lt

private theorem cycleShiftFun_notMem_cycleOfElem {n : ℕ} {δ : Equiv.Perm (Fin n)}
    {p : List (List (Fin n))} (hp : δ.IsCycleNotation p) (hcov : ∀ x : Fin n, x ∈ p.flatten)
    (hmult : ∀ t ∈ δ.cycleType, 2 ≤ δ.cycleType.count t) (x : Fin n) :
    cycleShiftFun p hcov x ∉ cycleOfElem p hcov x := by
  intro hmem
  set l := cycleOfElem p hcov x
  set B := p.filter fun c ↦ c.length == l.length
  have hnodup_p : p.Nodup := nodup_of_isCycleNotation hp
  have hBnodup : B.Nodup := hnodup_p.filter _
  have hl_mem_p : l ∈ p := cycleOfElem_mem p hcov x
  have hl_mem_B : l ∈ B := List.mem_filter.mpr ⟨hl_mem_p, beq_iff_eq.mpr rfl⟩
  have hBpos : 0 < B.length := List.length_pos_of_mem hl_mem_B
  have hlen_mem : l.length ∈ δ.cycleType := by
    rw [hp.cycleType_eq, Multiset.mem_coe]
    exact List.mem_map_of_mem hl_mem_p
  have hBge2 : 2 ≤ B.length := by
    have hc := hmult l.length hlen_mem
    rwa [hp.cycleType_eq, Multiset.coe_count, ← length_filter_length_eq_count] at hc
  have hjlt : B.idxOf l < B.length := List.idxOf_lt_length_of_mem hl_mem_B
  have hjne : (B.idxOf l + 1) % B.length ≠ B.idxOf l := by
    by_cases h1 : B.idxOf l + 1 < B.length
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have htop : B.idxOf l + 1 = B.length := by omega
      rw [htop, Nat.mod_self]; omega
  have hne_list : B[(B.idxOf l + 1) % B.length]'(Nat.mod_lt _ hBpos) ≠ l := by
    have hidx : B.idxOf (B[(B.idxOf l + 1) % B.length]'(Nat.mod_lt _ hBpos)) =
        (B.idxOf l + 1) % B.length :=
      hBnodup.idxOf_getElem ((B.idxOf l + 1) % B.length) (Nat.mod_lt _ hBpos)
    intro heq
    rw [heq] at hidx
    exact hjne hidx.symm
  have hnext := (cycleShiftFun_mem_next hp hcov x).2
  rw [cycleOfElem_eq_of_mem hp hcov hl_mem_p hmem] at hnext
  exact hne_list hnext.symm

/-- **Cycle Multiplicity Infinite-Loop Theorem:** if every cycle length occurring in the cycle type
of `S.component n le_rfl` has multiplicity at least `2`, then there exists a secret permutation `ω`
on which strategy `S` enters an infinite loop. -/
theorem entersInfiniteLoop_of_two_le_count_cycleType {n : ℕ} (hn : 2 ≤ n) (S : Strategy n)
    (hmult : ∀ t ∈ (S.component n le_rfl).cycleType,
      2 ≤ (S.component n le_rfl).cycleType.count t) :
    ∃ ω : Equiv.Perm (Fin n), EntersInfiniteLoop S ω := by
  classical
  set δ := S.component n le_rfl
  have hder : δ ∈ derangements (Fin n) := S.component_mem_derangements n hn le_rfl
  obtain ⟨p, hp⟩ := δ.exists_isCycleNotation
  have hcov : ∀ x : Fin n, x ∈ p.flatten := fun x ↦ hp.apply_ne_self_iff.mp (hder x)
  let ω : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (cycleShiftFun p hcov)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨cycleShiftFun_injective hp hcov, rfl⟩)
  refine ⟨ω, entersInfiniteLoop_of_forall_pow_inv_ne (by omega) S fun s i hpow ↦ ?_⟩
  have hnot_cyc : ¬ δ.SameCycle i (ω i) := fun hcyc ↦
    cycleShiftFun_notMem_cycleOfElem hp hcov hmult i
      (sameCycle_mem_of_isCycleNotation hp (cycleOfElem_mem p hcov i)
        (mem_cycleOfElem p hcov i) hcyc)
  have hcyc : δ.SameCycle i ((δ⁻¹ ^ s) i) :=
    sameCycle_inv.mp (SameCycle.pow_right SameCycle.rfl)
  rw [hpow] at hcyc
  exact hnot_cyc hcyc

/-- If every cycle length occurring in the cycle type of `S.component n le_rfl` has multiplicity at
least `2`, then `S` has an offending permutation. -/
theorem isOffending_of_two_le_count_cycleType {n : ℕ} (hn : 2 ≤ n) (S : Strategy n)
    (hmult : ∀ t ∈ (S.component n le_rfl).cycleType,
      2 ≤ (S.component n le_rfl).cycleType.count t) :
    ∃ ω : Equiv.Perm (Fin n), IsOffending S ω :=
  let ⟨ω, hω⟩ := entersInfiniteLoop_of_two_le_count_cycleType hn S hmult
  ⟨ω, hω.isOffending⟩

/-- The concrete length-`10` derangement `[1, 2, 0, 4, 3, 6, 7, 5, 9, 8]` with two `2`-cycles
and two `3`-cycles. -/
def exCycleMultPerm : Equiv.Perm (Fin 10) :=
  ⟨![1, 2, 0, 4, 3, 6, 7, 5, 9, 8], ![2, 0, 1, 4, 3, 7, 5, 6, 9, 8],
    fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

/-- `exCycleMultPerm` is a derangement of `Fin 10`. -/
theorem exCycleMultPerm_mem_derangements : exCycleMultPerm ∈ derangements (Fin 10) := by
  intro x; fin_cases x <;> decide

/-- The cycle type of `exCycleMultPerm` is `{3, 2, 3, 2}`. -/
theorem exCycleMultPerm_cycleType :
    exCycleMultPerm.cycleType = ({3, 2, 3, 2} : Multiset ℕ) := by
  let p : List (List (Fin 10)) := [[0, 1, 2], [3, 4], [5, 6, 7], [8, 9]]
  have hp : exCycleMultPerm.IsCycleNotation p :=
    ⟨by decide, by decide, Equiv.Perm.ext fun x ↦ by fin_cases x <;> decide⟩
  rw [hp.cycleType_eq]
  rfl

/-- Every cycle length in `exCycleMultPerm.cycleType` has multiplicity at least `2`. -/
theorem exCycleMultPerm_count_cycleType :
    ∀ t ∈ exCycleMultPerm.cycleType, 2 ≤ exCycleMultPerm.cycleType.count t := by
  rw [exCycleMultPerm_cycleType]
  decide

/-- Concrete secret permutation `[5, 6, 7, 8, 9, 0, 1, 2, 3, 4]` (1-based
`[6, 7, 8, 9, 10, 1, 2, 3, 4, 5]`) obtained by swapping the two `3`-cycles `(0, 1, 2)` and
`(5, 6, 7)` and the two `2`-cycles `(3, 4)` and `(8, 9)` of `exCycleMultPerm` (note that the
preprint's proof prose lists `(1, 2, 3)(4, 5)(6, 7)(8, 9, 10)` and
`[8, 9, 10, 6, 7, 4, 5, 1, 2, 3]`, which also induces an infinite loop; see
`exCycleMultLiteralWitness`). -/
def exCycleMultWitness : Equiv.Perm (Fin 10) :=
  ⟨![5, 6, 7, 8, 9, 0, 1, 2, 3, 4], ![5, 6, 7, 8, 9, 0, 1, 2, 3, 4],
    fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

private theorem exCycleMultPerm_entersInfiniteLoop_of_lt_six (S : Strategy 10)
    (hS : S.component 10 le_rfl = exCycleMultPerm) {ω : Equiv.Perm (Fin 10)}
    (hfin : ∀ r < 6, ∀ i : Fin 10, (exCycleMultPerm⁻¹ ^ r) i ≠ ω i) :
    EntersInfiniteLoop S ω := by
  have hord : exCycleMultPerm⁻¹ ^ 6 = 1 :=
    Equiv.Perm.ext fun x ↦ by fin_cases x <;> decide
  refine entersInfiniteLoop_of_forall_pow_inv_ne (by decide) S fun s i ↦ ?_
  rw [hS, ← Nat.div_add_mod s 6, pow_add, pow_mul, hord, one_pow, one_mul]
  exact hfin (s % 6) (Nat.mod_lt s (by decide)) i

/-- Any length-`10` strategy with top component `exCycleMultPerm` enters an infinite loop on
`exCycleMultWitness`. -/
theorem exCycleMultPerm_entersInfiniteLoop (S : Strategy 10)
    (hS : S.component 10 le_rfl = exCycleMultPerm) :
    EntersInfiniteLoop S exCycleMultWitness :=
  exCycleMultPerm_entersInfiniteLoop_of_lt_six S hS fun r _ i ↦ by
    interval_cases r <;> fin_cases i <;> decide

/-- Any length-`10` strategy with top component `exCycleMultPerm` has `exCycleMultWitness` as an
offending permutation. -/
theorem exCycleMultPerm_isOffending (S : Strategy 10)
    (hS : S.component 10 le_rfl = exCycleMultPerm) :
    IsOffending S exCycleMultWitness :=
  (exCycleMultPerm_entersInfiniteLoop S hS).isOffending

/-- The literal length-`10` secret permutation `[7, 8, 9, 5, 6, 3, 4, 0, 1, 2]` (1-based
`[8, 9, 10, 6, 7, 4, 5, 1, 2, 3]`) printed in the Section 2.4 proof example. -/
def exCycleMultLiteralWitness : Equiv.Perm (Fin 10) :=
  ⟨![7, 8, 9, 5, 6, 3, 4, 0, 1, 2], ![7, 8, 9, 5, 6, 3, 4, 0, 1, 2],
    fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

/-- Any length-`10` strategy with top component `exCycleMultPerm` also enters an infinite loop on
`exCycleMultLiteralWitness`. -/
theorem exCycleMultPerm_literal_entersInfiniteLoop (S : Strategy 10)
    (hS : S.component 10 le_rfl = exCycleMultPerm) :
    EntersInfiniteLoop S exCycleMultLiteralWitness :=
  exCycleMultPerm_entersInfiniteLoop_of_lt_six S hS fun r _ i ↦ by
    interval_cases r <;> fin_cases i <;> decide

/-- Any length-`10` strategy with top component `exCycleMultPerm` has `exCycleMultLiteralWitness`
as an offending permutation. -/
theorem exCycleMultPerm_literal_isOffending (S : Strategy 10)
    (hS : S.component 10 le_rfl = exCycleMultPerm) :
    IsOffending S exCycleMultLiteralWitness :=
  (exCycleMultPerm_literal_entersInfiniteLoop S hS).isOffending

end CycleMultiplicity

section DispOneNegOne

/-- When `n` is even, the adjacent-transposition involution swapping `2k` and `2k + 1` on `Fin n`
(and `1` when `n` is odd). -/
def evenAdjSwap₁ (n : ℕ) : Equiv.Perm (Fin n) :=
  if h : n % 2 = 0 then
    let f : Fin n → Fin n := fun i ↦
      if hi : i.val % 2 = 0 then ⟨i.val + 1, have := i.isLt; by omega⟩
      else ⟨i.val - 1, have := i.isLt; by omega⟩
    have hf : Function.Involutive f := fun i ↦ by
      dsimp only [f]
      by_cases hi : i.val % 2 = 0
      · rw [dite_eq_left hi]
        have h1 : ¬ ((⟨i.val + 1, have := i.isLt; by omega⟩ : Fin n).val % 2 = 0) := by
          dsimp; omega
        rw [dite_eq_right h1]
        ext; dsimp
      · rw [dite_eq_right hi]
        have h1 : (⟨i.val - 1, have := i.isLt; by omega⟩ : Fin n).val % 2 = 0 := by
          dsimp; omega
        rw [dite_eq_left h1]
        ext; dsimp; omega
    ⟨f, f, hf, hf⟩
  else 1

/-- The conjugate `finRotate n * evenAdjSwap₁ n * (finRotate n)⁻¹`, swapping `0` with `n - 1` and
`2k + 1` with `2k + 2` when `n` is even. -/
def evenAdjSwap₂ (n : ℕ) : Equiv.Perm (Fin n) :=
  finRotate n * evenAdjSwap₁ n * (finRotate n)⁻¹

/-- Definitional formula for `evenAdjSwap₂`. -/
theorem evenAdjSwap₂_def (n : ℕ) :
    evenAdjSwap₂ n = finRotate n * evenAdjSwap₁ n * (finRotate n)⁻¹ := rfl

/-- For odd `n`, `evenAdjSwap₁ n = 1`. -/
theorem evenAdjSwap₁_of_odd {n : ℕ} (hodd : ¬ Even n) : evenAdjSwap₁ n = 1 := by
  rw [Nat.even_iff] at hodd
  unfold evenAdjSwap₁
  rw [dite_eq_right hodd]

/-- For even `n` and even index `i.val`, `evenAdjSwap₁ n i = i + 1`. -/
theorem evenAdjSwap₁_apply_even {n : ℕ} [NeZero n] (heven : Even n) {i : Fin n}
    (hi : i.val % 2 = 0) : evenAdjSwap₁ n i = i + 1 := by
  have hm : n % 2 = 0 := Nat.even_iff.mp heven
  unfold evenAdjSwap₁
  rw [dite_eq_left hm]
  dsimp only [Equiv.coe_fn_mk]
  rw [dite_eq_left hi]
  ext
  have hlt : i.val + 1 < n := by have := i.isLt; omega
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt]

/-- For even `n` and odd index `i.val`, `evenAdjSwap₁ n i = i - 1`. -/
theorem evenAdjSwap₁_apply_odd {n : ℕ} [NeZero n] (heven : Even n) {i : Fin n}
    (hi : i.val % 2 = 1) : evenAdjSwap₁ n i = i - 1 := by
  have hm : n % 2 = 0 := Nat.even_iff.mp heven
  unfold evenAdjSwap₁
  rw [dite_eq_left hm]
  dsimp only [Equiv.coe_fn_mk]
  rw [dite_eq_right (by omega : ¬ i.val % 2 = 0)]
  ext
  have hpos : i ≠ 0 := fun hz ↦ by simp [hz] at hi
  rw [Fin.val_sub_one_of_ne_zero hpos]

/-- `evenAdjSwap₁ n` is an involution (`evenAdjSwap₁ n ^ 2 = 1`). -/
theorem evenAdjSwap₁_sq (n : ℕ) : evenAdjSwap₁ n ^ 2 = 1 := by
  rw [sq]
  apply Equiv.Perm.ext; intro i
  rw [Perm.mul_apply, Perm.coe_one, id_eq]
  by_cases hm : n % 2 = 0
  · have : NeZero n := ⟨Nat.ne_zero_of_lt i.pos⟩
    have heven : Even n := Nat.even_iff.mpr hm
    rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
    · rw [evenAdjSwap₁_apply_even heven hi]
      have hlt : i.val + 1 < n := by have := i.isLt; omega
      have hodd : (i + 1).val % 2 = 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt hlt]; omega
      rw [evenAdjSwap₁_apply_odd heven hodd, add_sub_cancel_right]
    · rw [evenAdjSwap₁_apply_odd heven hi]
      have hpos : i ≠ 0 := fun hz ↦ by simp [hz] at hi
      have hev : (i - 1).val % 2 = 0 := by
        rw [Fin.val_sub_one_of_ne_zero hpos]; omega
      rw [evenAdjSwap₁_apply_even heven hev, sub_add_cancel]
  · rw [evenAdjSwap₁_of_odd (fun hev ↦ hm (Nat.even_iff.mp hev)), Perm.coe_one, id_eq]; rfl

/-- `evenAdjSwap₁ n` equals its own inverse. -/
@[simp]
theorem evenAdjSwap₁_inv (n : ℕ) : (evenAdjSwap₁ n)⁻¹ = evenAdjSwap₁ n :=
  (mul_eq_one_iff_eq_inv.mp (by simpa [sq] using evenAdjSwap₁_sq n)).symm

/-- `evenAdjSwap₂ n` is an involution (`evenAdjSwap₂ n ^ 2 = 1`). -/
theorem evenAdjSwap₂_sq (n : ℕ) : evenAdjSwap₂ n ^ 2 = 1 := by
  rw [evenAdjSwap₂_def, conj_pow, evenAdjSwap₁_sq, mul_one, mul_inv_cancel]

/-- `evenAdjSwap₂ n` equals its own inverse. -/
@[simp]
theorem evenAdjSwap₂_inv (n : ℕ) : (evenAdjSwap₂ n)⁻¹ = evenAdjSwap₂ n :=
  (mul_eq_one_iff_eq_inv.mp (by simpa [sq] using evenAdjSwap₂_sq n)).symm

/-- Natural-number value form of `disp (evenAdjSwap₁ n) i` for even `n ≥ 2`. -/
theorem disp_evenAdjSwap₁_val {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (i : Fin n) :
    (disp (evenAdjSwap₁ n) i).val = if i.val % 2 = 0 then 1 else n - 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [disp_def]
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
  · rw [ite_eq_left hi, evenAdjSwap₁_apply_even heven hi, add_sub_cancel_left,
      Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  · have hne0 : ¬ i.val % 2 = 0 := by omega
    rw [ite_eq_right hne0, evenAdjSwap₁_apply_odd heven hi, sub_sub_cancel_left,
      ← disp_finRotate_inv (n := n) i, disp_finRotate_inv_val (by omega)]

/-- For even `n ≥ 2`, the right displacement of `evenAdjSwap₁ n` alternates between `1` and `-1`. -/
theorem disp_evenAdjSwap₁ {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n) (i : Fin n) :
    disp (evenAdjSwap₁ n) i = if i.val % 2 = 0 then 1 else -1 := by
  apply Fin.ext
  rw [disp_evenAdjSwap₁_val hn heven i]
  split_ifs
  · rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  · rw [← disp_finRotate_inv (n := n) i, disp_finRotate_inv_val (by omega)]

/-- For even `n ≥ 2`, every entry of `disp (evenAdjSwap₁ n)` lies in `{1, -1}`. -/
theorem disp_evenAdjSwap₁_mem {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n) (i : Fin n) :
    disp (evenAdjSwap₁ n) i = 1 ∨ disp (evenAdjSwap₁ n) i = -1 := by
  rw [disp_evenAdjSwap₁ hn heven i]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- For even `n ≥ 2`, `evenAdjSwap₁ n` is a derangement of `Fin n`. -/
theorem evenAdjSwap₁_mem_derangements {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    evenAdjSwap₁ n ∈ derangements (Fin n) := by
  have : NeZero n := ⟨by omega⟩
  have h10 : (1 : Fin n) ≠ 0 := fun h1 ↦ by
    have hv := congrArg Fin.val h1
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv
    omega
  rw [mem_derangements_iff_disp_ne_zero]
  intro i
  rcases disp_evenAdjSwap₁_mem hn heven i with h | h <;> rw [h]
  · exact h10
  · exact neg_ne_zero.mpr h10

/-- For even `n ≥ 2`, `evenAdjSwap₂ n` is a derangement of `Fin n`. -/
theorem evenAdjSwap₂_mem_derangements {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    evenAdjSwap₂ n ∈ derangements (Fin n) := by
  intro x hx
  rw [evenAdjSwap₂_def, Perm.mul_apply, Perm.mul_apply] at hx
  have hx' := congrArg (finRotate n).symm hx
  rw [Perm.inv_def, Equiv.symm_apply_apply] at hx'
  exact evenAdjSwap₁_mem_derangements hn heven ((finRotate n)⁻¹ x) hx'

/-- For even `n ≥ 2`, the right displacement of `evenAdjSwap₂ n` alternates between `-1` and `1`. -/
theorem disp_evenAdjSwap₂ {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n) (i : Fin n) :
    disp (evenAdjSwap₂ n) i = if i.val % 2 = 0 then -1 else 1 := by
  have hm : n % 2 = 0 := Nat.even_iff.mp heven
  have hjval : (((finRotate n)⁻¹ i : Fin n) : ℕ) % 2 = if i.val % 2 = 0 then 1 else 0 := by
    by_cases hi0 : i = 0
    · subst hi0
      have h0val : ((finRotate n)⁻¹ (0 : Fin n)).val = n - 1 := by
        have hdv := disp_finRotate_inv_val (by omega : 1 ≤ n) (0 : Fin n)
        rwa [disp_def, sub_zero] at hdv
      rw [h0val, Fin.val_zero]
      simp; omega
    · rw [Perm.inv_def, finRotate_symm_apply, Fin.val_sub_one_of_ne_zero hi0]
      have hipos : 0 < i.val := Nat.pos_of_ne_zero fun hz ↦ hi0 (Fin.ext hz)
      split_ifs <;> omega
  rw [disp_def, evenAdjSwap₂_def, Perm.mul_apply, Perm.mul_apply, finRotate_apply]
  have hsub : evenAdjSwap₁ n ((finRotate n)⁻¹ i) + 1 - i =
      disp (evenAdjSwap₁ n) ((finRotate n)⁻¹ i) := by
    rw [disp_def, Perm.inv_def, finRotate_symm_apply]
    abel
  rw [hsub, disp_evenAdjSwap₁ hn heven ((finRotate n)⁻¹ i), hjval]
  by_cases hi : i.val % 2 = 0
  · simp [hi]
  · simp [hi]

/-- Natural-number value form of `disp (evenAdjSwap₂ n) i` for even `n ≥ 2`. -/
theorem disp_evenAdjSwap₂_val {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (i : Fin n) :
    (disp (evenAdjSwap₂ n) i).val = if i.val % 2 = 0 then n - 1 else 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [disp_evenAdjSwap₂ hn heven i]
  split_ifs
  · rw [← disp_finRotate_inv (n := n) i, disp_finRotate_inv_val (by omega)]
  · rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- For even `n ≥ 2`, every entry of `disp (evenAdjSwap₂ n)` lies in `{1, -1}`. -/
theorem disp_evenAdjSwap₂_mem {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n) (i : Fin n) :
    disp (evenAdjSwap₂ n) i = 1 ∨ disp (evenAdjSwap₂ n) i = -1 := by
  rw [disp_evenAdjSwap₂ hn heven i]
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem two_ne_zero_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (1 : Fin n) + 1 ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_zero, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv
  omega

private theorem one_ne_neg_one_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ -1 := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    calc (1 : Fin n) + 1 = -1 + 1 := by rw [← h]
      _ = 0 := neg_add_cancel 1
  exact two_ne_zero_of_three_le hn h2

private theorem classification_of_disp_zero_eq_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hdisp : ∀ i : Fin n, disp σ i = 1 ∨ disp σ i = -1)
    (h0 : disp σ 0 = 1) :
    σ = finRotate n ∨ (Even n ∧ 4 ≤ n ∧ σ = evenAdjSwap₁ n) := by
  have h2 : (1 : Fin n) + 1 ≠ 0 := two_ne_zero_of_three_le hn
  let c : ℕ → Fin n := fun k ↦ ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩
  have hc0 : c 0 = 0 := Fin.ext (Nat.zero_mod n)
  have hc1 : c 1 = 1 := Fin.ext (by simp [c])
  have hcsucc : ∀ k : ℕ, c (k + 1) = c k + 1 := fun k ↦ Fin.ext <| by
    simp [c, Fin.val_add, Nat.add_mod]
  have hcn : c n = 0 := Fin.ext (Nat.mod_self n)
  have hcval : ∀ i : Fin n, c i.val = i := fun i ↦ Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hval : ∀ i : Fin n, σ i = i + 1 ∨ σ i = i - 1 := fun i ↦ by
    rcases hdisp i with h | h <;> rw [disp_def] at h
    · exact Or.inl (by rw [eq_add_of_sub_eq h, add_comm])
    · exact Or.inr ((eq_add_of_sub_eq h).trans (sub_eq_neg_add i 1).symm)
  have hs0 : σ 0 = 1 := by
    rw [disp_def, sub_zero] at h0; exact h0
  rcases hval 1 with hs1 | hs1
  · left
    have hstep : ∀ x : Fin n, σ x = x + 1 → σ (x + 1) = x + 1 + 1 →
        σ (x + 1 + 1) = x + 1 + 1 + 1 := by
      intro x hx _
      rcases hval (x + 1 + 1) with h | h
      · exact h
      · have heq : σ (x + 1 + 1) = σ x := by rw [h, hx]; abel
        have hxi := σ.injective heq
        exfalso; apply h2
        calc (1 : Fin n) + 1 = (x + 1 + 1) - x := by abel
          _ = 0 := by rw [hxi, sub_self]
    have hpow : ∀ k : ℕ, σ (c k) = c k + 1 ∧ σ (c (k + 1)) = c (k + 1) + 1 := by
      intro k
      induction k with
      | zero => exact ⟨by simpa [hc0] using hs0, by simpa [hcsucc, hc0] using hs1⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [hcsucc (k + 1), hcsucc k]
        exact hstep (c k) ih.1 (by rw [← hcsucc k]; exact ih.2)
    apply Equiv.Perm.ext; intro i
    rw [finRotate_apply]
    have hi := (hpow i.val).1
    rwa [hcval i] at hi
  · right
    have hs1' : σ 1 = 0 := by simpa [sub_self] using hs1
    have hpair : ∀ x : Fin n, σ x = x + 1 → σ (x + 1) = x →
        σ (x + 1 + 1) = x + 1 + 1 + 1 ∧ σ (x + 1 + 1 + 1) = x + 1 + 1 := by
      intro x hx1 hx2
      have hx2' : σ (x + 1 + 1) = x + 1 + 1 + 1 := by
        rcases hval (x + 1 + 1) with h | h
        · exact h
        · have heq : σ (x + 1 + 1) = σ x := by rw [h, hx1]; abel
          have hxi := σ.injective heq
          exfalso; apply h2
          calc (1 : Fin n) + 1 = (x + 1 + 1) - x := by abel
            _ = 0 := by rw [hxi, sub_self]
      have hx3' : σ (x + 1 + 1 + 1) = x + 1 + 1 := by
        obtain ⟨j, hj⟩ := σ.surjective (x + 1 + 1)
        rcases hval j with h | h
        · have hj1 : j = x + 1 := by
            calc j = (j + 1) - 1 := by abel
              _ = σ j - 1 := by rw [h]
              _ = (x + 1 + 1) - 1 := by rw [hj]
              _ = x + 1 := by abel
          rw [hj1, hx2] at hj
          exfalso; apply h2
          calc (1 : Fin n) + 1 = (x + 1 + 1) - x := by abel
            _ = 0 := by rw [← hj, sub_self]
        · have hj3 : j = x + 1 + 1 + 1 := by
            calc j = (j - 1) + 1 := by abel
              _ = σ j + 1 := by rw [h]
              _ = (x + 1 + 1) + 1 := by rw [hj]
          rwa [← hj3]
      exact ⟨hx2', hx3'⟩
    have hmul : ∀ m : ℕ, σ (c (2 * m)) = c (2 * m) + 1 ∧ σ (c (2 * m + 1)) = c (2 * m) := by
      intro m
      induction m with
      | zero => exact ⟨by simpa [hc0] using hs0, by simpa [hc0, hc1] using hs1'⟩
      | succ m ih =>
        have hp := hpair (c (2 * m)) ih.1 (by rw [← hcsucc (2 * m)]; exact ih.2)
        have hcast2 : c (2 * (m + 1)) = c (2 * m) + 1 + 1 := by
          have hnat : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
          rw [hnat, hcsucc, hcsucc]
        have hcast3 : c (2 * (m + 1) + 1) = c (2 * m) + 1 + 1 + 1 := by
          have hnat : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by omega
          rw [hnat, hcsucc, hcsucc, hcsucc]
        rw [hcast2, hcast3]
        exact hp
    have heven : Even n := by
      rw [Nat.even_iff]
      by_contra hodd
      have hn1 : n % 2 = 1 := by omega
      let m := n / 2
      have h2m1 : 2 * m + 1 = n := by omega
      have h0cast : c (2 * m + 1) = 0 := by rw [h2m1, hcn]
      have hneg1 : c (2 * m) = -1 := by
        calc c (2 * m) = c (2 * m + 1) - 1 := by rw [hcsucc, add_sub_cancel_right]
          _ = -1 := by rw [h0cast, zero_sub]
      have hcontra := (hmul m).2
      rw [h0cast, hneg1, hs0] at hcontra
      exact one_ne_neg_one_of_three_le hn hcontra
    have h4 : 4 ≤ n := by rw [Nat.even_iff] at heven; omega
    refine ⟨heven, h4, Equiv.Perm.ext fun i ↦ ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
    · have h2m : 2 * (i.val / 2) = i.val := by omega
      have hcast : c (2 * (i.val / 2)) = i := by rw [h2m, hcval]
      rw [evenAdjSwap₁_apply_even heven hi]
      have hgoal := (hmul (i.val / 2)).1
      rwa [hcast] at hgoal
    · have h2m : 2 * (i.val / 2) + 1 = i.val := by omega
      have hcast1 : c (2 * (i.val / 2) + 1) = i := by rw [h2m, hcval]
      have hcast0 : c (2 * (i.val / 2)) = i - 1 := by
        calc c (2 * (i.val / 2)) = c (2 * (i.val / 2) + 1) - 1 := by
              rw [hcsucc, add_sub_cancel_right]
          _ = i - 1 := by rw [hcast1]
      rw [evenAdjSwap₁_apply_odd heven hi]
      have hgoal := (hmul (i.val / 2)).2
      rwa [hcast1, hcast0] at hgoal

private theorem disp_inv_mem_one_neg_one {n : ℕ} [NeZero n] {π : Equiv.Perm (Fin n)}
    (hdisp : ∀ i : Fin n, disp π i = 1 ∨ disp π i = -1) (i : Fin n) :
    disp π⁻¹ i = 1 ∨ disp π⁻¹ i = -1 := by
  rcases hdisp (π⁻¹ i) with h | h <;> rw [disp_def, Perm.inv_def, π.apply_symm_apply] at h
  · right; rw [disp_def, Perm.inv_def]
    calc π.symm i - i = -(i - π.symm i) := by abel
      _ = -1 := by rw [h]
  · left; rw [disp_def, Perm.inv_def]
    calc π.symm i - i = -(i - π.symm i) := by abel
      _ = -(-1) := by rw [h]
      _ = 1 := neg_neg 1

private theorem disp_conj_finRotate {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (i : Fin n) :
    disp ((finRotate n)⁻¹ * π * finRotate n) i = disp π (i + 1) := by
  rw [disp_def, disp_def, Perm.mul_apply, Perm.mul_apply, finRotate_apply,
    Perm.inv_def, finRotate_symm_apply]
  abel

/-- Classification of derangements whose right displacement vector entries all lie in `{1, -1}`:
for `3 ≤ n`, `π` must be `finRotate n`, `(finRotate n)⁻¹`, or (when `n` is even and `4 ≤ n`)
one of `evenAdjSwap₁ n` or `evenAdjSwap₂ n`. -/
theorem disp_mem_one_neg_one_classification {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (hder : π ∈ derangements (Fin n))
    (hdisp : ∀ i : Fin n, disp π i = 1 ∨ disp π i = -1) :
    π = finRotate n ∨ π = (finRotate n)⁻¹ ∨
      (Even n ∧ 4 ≤ n ∧ (π = evenAdjSwap₁ n ∨ π = evenAdjSwap₂ n)) := by
  rcases hdisp 0 with h0 | h0
  · rcases classification_of_disp_zero_eq_one hn hdisp h0 with rfl | ⟨heven, h4, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨heven, h4, Or.inl rfl⟩)
  · rcases disp_inv_mem_one_neg_one hdisp 0 with hinv0 | hinv0
    · rcases classification_of_disp_zero_eq_one hn (disp_inv_mem_one_neg_one hdisp) hinv0 with
        hrot | ⟨heven, h4, hadj⟩
      · exact Or.inr (Or.inl (by rw [← inv_inv π, hrot]))
      · exact Or.inr (Or.inr ⟨heven, h4, Or.inl (by rw [← inv_inv π, hadj, evenAdjSwap₁_inv])⟩)
    · have hpim1 : π (-1 : Fin n) = 0 := by
        rw [disp_def, Perm.inv_def] at hinv0
        have heq := congrArg π (eq_add_of_sub_eq hinv0)
        simpa [π.apply_symm_apply, zero_add] using heq.symm
      have hp1 : disp π 1 = 1 := by
        rcases hdisp 1 with h1 | h1
        · exact h1
        · have hpi1 : π 1 = 0 := by
            rw [disp_def] at h1
            calc π 1 = (π 1 - 1) + 1 := by abel
              _ = -1 + 1 := by rw [h1]
              _ = 0 := neg_add_cancel 1
          have h1m1 : (1 : Fin n) = -1 := π.injective (hpi1.trans hpim1.symm)
          exact absurd h1m1 (one_ne_neg_one_of_three_le hn)
      let τ := (finRotate n)⁻¹ * π * finRotate n
      have hτdisp : ∀ i : Fin n, disp τ i = 1 ∨ disp τ i = -1 := fun i ↦ by
        rw [disp_conj_finRotate]; exact hdisp (i + 1)
      have hτ0 : disp τ 0 = 1 := by
        rw [disp_conj_finRotate, zero_add]; exact hp1
      have hπ_eq : π = finRotate n * τ * (finRotate n)⁻¹ := by
        dsimp only [τ]
        group
      rcases classification_of_disp_zero_eq_one hn hτdisp hτ0 with hrot | ⟨heven, h4, hadj⟩
      · left; rw [hπ_eq, hrot]; group
      · exact Or.inr (Or.inr ⟨heven, h4, Or.inr (by rw [hπ_eq, hadj, evenAdjSwap₂_def])⟩)

/-- Natural-number value form of `disp_mem_one_neg_one_classification` without `[NeZero n]`. -/
theorem disp_mem_one_neg_one_classification_of_val {n : ℕ} (hn : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (hder : π ∈ derangements (Fin n))
    (hdisp : ∀ i : Fin n, (disp π i).val = 1 ∨ (disp π i).val = n - 1) :
    π = finRotate n ∨ π = (finRotate n)⁻¹ ∨
      (Even n ∧ 4 ≤ n ∧ (π = evenAdjSwap₁ n ∨ π = evenAdjSwap₂ n)) := by
  have : NeZero n := ⟨by omega⟩
  refine disp_mem_one_neg_one_classification hn hder fun i ↦ ?_
  rcases hdisp i with h | h
  · left; apply Fin.ext; rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  · right; apply Fin.ext; rw [h, ← disp_finRotate_inv (n := n) i, disp_finRotate_inv_val (by omega)]

/-- For even `n ≥ 4`, any strategy `S` whose `n`-th component is `evenAdjSwap₁ n` or
`evenAdjSwap₂ n` enters an infinite loop on `finRotate n ^ 2`. -/
theorem alg1AndNm1_entersInfiniteLoop {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (S : Strategy n)
    (hS : S.component n le_rfl = evenAdjSwap₁ n ∨ S.component n le_rfl = evenAdjSwap₂ n) :
    EntersInfiniteLoop S (finRotate n ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  have h2_eq : (1 : Fin n) + 1 = 2 := by
    ext
    have h2v : ((2 : Fin n) : ℕ) = 2 % n := rfl
    rw [Fin.val_add, Fin.val_one', h2v, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 2 < n)]
  have hdisp2 : ∀ i : Fin n, disp (finRotate n ^ 2) i = 2 := fun i ↦ by
    rw [disp_def, sq, Perm.mul_apply, finRotate_apply, finRotate_apply, ← h2_eq]
    abel
  have h2ne0 : (2 : Fin n) ≠ 0 := by rw [← h2_eq]; exact two_ne_zero_of_three_le (by omega)
  have h2ne1 : (2 : Fin n) ≠ 1 := by
    intro h
    rw [← h2_eq] at h
    have h10 : (1 : Fin n) = 0 := by
      calc (1 : Fin n) = (1 + 1) - 1 := by abel
        _ = 1 - 1 := by rw [h]
        _ = 0 := sub_self 1
    have hv := congrArg Fin.val h10
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have h2nem1 : (2 : Fin n) ≠ -1 := by
    intro h
    have h30 : (1 : Fin n) + 1 + 1 = 0 := by rw [h2_eq, h, neg_add_cancel]
    have hv := congrArg Fin.val h30
    have h11v : ((1 : Fin n) + 1).val = 2 := by
      rw [h2_eq]; exact Nat.mod_eq_of_lt (by omega : 2 < n)
    rw [Fin.val_zero, Fin.val_add, h11v, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 3 < n)] at hv
    omega
  rcases hS with h1 | h2
  · refine entersInfiniteLoop_of_sq_eq_one S (by rw [h1, evenAdjSwap₁_sq])
      (fun i ↦ by rw [hdisp2 i]; exact h2ne0) fun i ↦ ?_
    rw [hdisp2 i, h1]
    rcases disp_evenAdjSwap₁_mem (by omega) heven i with h | h <;> rw [h]
    · exact h2ne1
    · exact h2nem1
  · refine entersInfiniteLoop_of_sq_eq_one S (by rw [h2, evenAdjSwap₂_sq])
      (fun i ↦ by rw [hdisp2 i]; exact h2ne0) fun i ↦ ?_
    rw [hdisp2 i, h2]
    rcases disp_evenAdjSwap₂_mem (by omega) heven i with h | h <;> rw [h]
    · exact h2ne1
    · exact h2nem1

/-- For even `n ≥ 4`, `finRotate n ^ 2` is an offending permutation for any strategy whose `n`-th
component is `evenAdjSwap₁ n` or `evenAdjSwap₂ n`. -/
theorem alg1AndNm1_isOffending {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (S : Strategy n)
    (hS : S.component n le_rfl = evenAdjSwap₁ n ∨ S.component n le_rfl = evenAdjSwap₂ n) :
    IsOffending S (finRotate n ^ 2) :=
  (alg1AndNm1_entersInfiniteLoop hn heven S hS).isOffending

/-- Concrete `n = 4` example: a strategy with `S.component 4 le_rfl = evenAdjSwap₁ 4` enters an
infinite loop on `finRotate 4 ^ 2`. -/
theorem exAlg1AndNm1_entersInfiniteLoop (S : Strategy 4)
    (hS : S.component 4 le_rfl = evenAdjSwap₁ 4) :
    EntersInfiniteLoop S (finRotate 4 ^ 2) :=
  alg1AndNm1_entersInfiniteLoop (by decide) ⟨2, rfl⟩ S (Or.inl hS)

/-- Concrete `n = 4` example: `finRotate 4 ^ 2` is offending when
`S.component 4 le_rfl = evenAdjSwap₁ 4`. -/
theorem exAlg1AndNm1_isOffending (S : Strategy 4)
    (hS : S.component 4 le_rfl = evenAdjSwap₁ 4) :
    IsOffending S (finRotate 4 ^ 2) :=
  (exAlg1AndNm1_entersInfiniteLoop S hS).isOffending

end DispOneNegOne

section Fin4Square

/-- Every entry of the right displacement vector of `finRotate 4 ^ 2` is `2`. -/
theorem fin4Sq_disp_eq_two : ∀ i : Fin 4, disp (finRotate 4 ^ 2) i = 2 := fun i ↦ by
  rw [disp_def, sq, Perm.mul_apply, finRotate_apply, finRotate_apply]
  fin_cases i <;> rfl

/-- When `S.component 4 le_rfl = finRotate 4 ^ 2`, strategy `S` enters an infinite loop on
`evenAdjSwap₁ 4`. -/
theorem fin4Sq_entersInfiniteLoop (S : Strategy 4)
    (hS : S.component 4 le_rfl = finRotate 4 ^ 2) :
    EntersInfiniteLoop S (evenAdjSwap₁ 4) := by
  have hsq : (finRotate 4 ^ 2) ^ 2 = 1 :=
    Equiv.Perm.ext fun x ↦ by fin_cases x <;> decide
  refine entersInfiniteLoop_of_sq_eq_one S (by rw [hS, hsq])
    (fun i ↦ ?_) (fun i ↦ ?_)
  · rcases disp_evenAdjSwap₁_mem (by decide) ⟨2, rfl⟩ i with h | h <;> rw [h] <;> decide
  · rw [hS, fin4Sq_disp_eq_two i]
    rcases disp_evenAdjSwap₁_mem (by decide) ⟨2, rfl⟩ i with h | h <;> rw [h] <;> decide

/-- When `S.component 4 le_rfl = finRotate 4 ^ 2`, `evenAdjSwap₁ 4` is an offending permutation
for `S`. -/
theorem fin4Sq_isOffending (S : Strategy 4)
    (hS : S.component 4 le_rfl = finRotate 4 ^ 2) :
    IsOffending S (evenAdjSwap₁ 4) :=
  (fin4Sq_entersInfiniteLoop S hS).isOffending

end Fin4Square

end Papers.arxiv_2601_05971
