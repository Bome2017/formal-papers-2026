module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Schwiering, Timo Ziegler, Lennart
   Binkowski, Benjamin Sambale, "Exhaustive and feasible parametrisation with applications to
   the travelling salesperson problem", arXiv:2604.24297, https://arxiv.org/abs/2604.24297.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24297.Defs
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Bubble Sort Generating Sequences for the Symmetric Group

This module formalizes the bubble sort generating sequence `Δ_n` of adjacency transpositions
in `S_n = Equiv.Perm (Fin n)` from Section 5.1 (`main.tex:601-634`, `equation:BubbleSortSequence`,
`equation:BubbleSortSequenceLength`) together with the shifted-inductive variant (`main.tex:704`)
and the inversion-number optimality lower bound (Footnote 3, `main.tex:696-700`).

## Main definitions

* `Papers.arxiv_2604_24297.adjTransposition`: adjacency transposition `τ_i = (i, i + 1) ∈ S_n`.
* `Papers.arxiv_2604_24297.embedPermCastSucc`: inclusion `S_n →* S_{n + 1}` fixing `Fin.last n`.
* `Papers.arxiv_2604_24297.embedPermSucc`: shifted inclusion `S_n →* S_{n + 1}` fixing `0`
  (`main.tex:704`).
* `Papers.arxiv_2604_24297.bubbleSortSeq`: the bubble sort sequence `Δ_n` of length
  `n (n - 1) / 2` (`equation:BubbleSortSequence`, `equation:BubbleSortSequenceLength`).
* `Papers.arxiv_2604_24297.bubbleSortSeqInductive`: the shifted-inductive bubble sort sequence
  (`main.tex:704`).
* `Papers.arxiv_2604_24297.invCount`: inversion number of a permutation `σ ∈ S_n`.

## Main results

* `Papers.arxiv_2604_24297.bubbleSortSeq_isAdjTransposition`,
  `Papers.arxiv_2604_24297.bubbleSortSeq_isInvolution`,
  `Papers.arxiv_2604_24297.bubbleSortSeq_isGeneratingSequence`: `Δ_n` is a generating sequence
  of adjacency transpositions (hence involutions) for `S_n` of length `n (n - 1) / 2`.
* `Papers.arxiv_2604_24297.bubbleSortSeqInductive_isGeneratingSequence`: the shifted-inductive
  sequence of `main.tex:704` is also a generating sequence of adjacency transpositions for `S_n`.
* `Papers.arxiv_2604_24297.adjTransposition_generatingSequence_length_ge`: Footnote 3
  (`main.tex:696-700`), every generating sequence for `S_n` consisting solely of adjacency
  transpositions has length at least `n (n - 1) / 2`.
-/

public section

namespace Papers.arxiv_2604_24297

/-! ### Adjacency transpositions and embeddings of `S_n` into `S_{n + 1}` -/

/-- The adjacency transposition `τ_i = (i, i + 1) ∈ Equiv.Perm (Fin n)` (`main.tex:626`). -/
def adjTransposition {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- Every adjacency transposition is an involution (`main.tex:330, 632`). -/
@[simp] theorem adjTransposition_mul_self {n : ℕ} (i : Fin (n - 1)) :
    adjTransposition i * adjTransposition i = 1 :=
  Equiv.swap_mul_self _ _

/-- `adjTransposition i` maps `i` to `i + 1`. -/
@[simp] theorem adjTransposition_apply_left {n : ℕ} (i : Fin (n - 1)) :
    adjTransposition i ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
  Equiv.swap_apply_left _ _

/-- `adjTransposition i` maps any `j` with `j.val = i.val` to `i + 1`. -/
theorem adjTransposition_apply_eq_left {n : ℕ} (i : Fin (n - 1)) {j : Fin n}
    (hj : j.val = i.val) :
    adjTransposition i j = ⟨i.val + 1, by have := i.isLt; omega⟩ :=
  (congrArg (adjTransposition i) (Fin.ext hj)).trans (adjTransposition_apply_left i)

/-- `adjTransposition i` maps `i + 1` to `i`. -/
@[simp] theorem adjTransposition_apply_right {n : ℕ} (i : Fin (n - 1)) :
    adjTransposition i ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ :=
  Equiv.swap_apply_right _ _

/-- `adjTransposition i` maps any `j` with `j.val = i.val + 1` to `i`. -/
theorem adjTransposition_apply_eq_right {n : ℕ} (i : Fin (n - 1)) {j : Fin n}
    (hj : j.val = i.val + 1) :
    adjTransposition i j = ⟨i.val, by have := i.isLt; omega⟩ :=
  (congrArg (adjTransposition i) (Fin.ext hj)).trans (adjTransposition_apply_right i)

/-- `adjTransposition i` fixes any index other than `i` and `i + 1`. -/
theorem adjTransposition_apply_of_ne {n : ℕ} (i : Fin (n - 1)) {j : Fin n}
    (hj1 : j.val ≠ i.val) (hj2 : j.val ≠ i.val + 1) :
    adjTransposition i j = j := by
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · intro h; exact hj1 (congrArg Fin.val h)
  · intro h; exact hj2 (congrArg Fin.val h)

/-- Canonical inclusion `S_n →* S_{n + 1}` fixing `Fin.last n` and acting on `Fin n` via
`Fin.castSucc`. -/
def embedPermCastSucc {n : ℕ} : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun σ :=
    { toFun := Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc)
      invFun := Fin.lastCases (Fin.last n) (fun i => (σ.symm i).castSucc)
      left_inv := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp
      right_inv := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp }
  map_one' := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_mul' σ τ := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[simp] theorem embedPermCastSucc_apply_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedPermCastSucc σ (Fin.last n) = Fin.last n := by
  simp [embedPermCastSucc]

@[simp] theorem embedPermCastSucc_apply_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    embedPermCastSucc σ i.castSucc = (σ i).castSucc := by
  simp [embedPermCastSucc]

/-- `embedPermCastSucc` maps an adjacency transposition in `S_n` to the same-index adjacency
transposition in `S_{n + 1}`. -/
theorem embedPermCastSucc_adjTransposition {n : ℕ} (i : Fin (n - 1)) :
    embedPermCastSucc (adjTransposition i) =
      adjTransposition (n := n + 1) ⟨i.val, by omega⟩ := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [embedPermCastSucc_apply_last]
    symm
    exact congrArg Fin.val <|
      adjTransposition_apply_of_ne (n := n + 1) ⟨i.val, by omega⟩ (j := Fin.last n)
        (by simp; omega) (by simp; omega)
  · rw [embedPermCastSucc_apply_castSucc]
    by_cases hk1 : k.val = i.val
    · rw [adjTransposition_apply_eq_left i hk1,
        adjTransposition_apply_eq_left (n := n + 1) ⟨i.val, by omega⟩ (by simpa using hk1)]
      rfl
    · by_cases hk2 : k.val = i.val + 1
      · rw [adjTransposition_apply_eq_right i hk2,
          adjTransposition_apply_eq_right (n := n + 1) ⟨i.val, by omega⟩ (by simpa using hk2)]
        rfl
      · rw [adjTransposition_apply_of_ne i hk1 hk2,
          adjTransposition_apply_of_ne (n := n + 1) ⟨i.val, by omega⟩
            (by simpa using hk1) (by simpa using hk2)]

/-- Every permutation in `S_{n + 1}` fixing `Fin.last n` lies in the image of
`embedPermCastSucc`. -/
theorem exists_embedPermCastSucc_of_fix_last {n : ℕ} {β : Equiv.Perm (Fin (n + 1))}
    (hfix : β (Fin.last n) = Fin.last n) :
    ∃ σ : Equiv.Perm (Fin n), embedPermCastSucc σ = β := by
  have hlt : ∀ i : Fin n, (β i.castSucc).val < n := by
    intro i
    have hne : β i.castSucc ≠ Fin.last n := by
      intro h
      have hinj := β.injective (h.trans hfix.symm)
      exact Fin.castSucc_ne_last i hinj
    have hle : (β i.castSucc).val ≤ n := Nat.le_of_lt_succ (β i.castSucc).isLt
    exact lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq))
  have hfix_inv : β.symm (Fin.last n) = Fin.last n := by
    rw [Equiv.symm_apply_eq]
    exact hfix.symm
  have hlt_inv : ∀ i : Fin n, (β.symm i.castSucc).val < n := by
    intro i
    have hne : β.symm i.castSucc ≠ Fin.last n := by
      intro h
      have hinj := β.symm.injective (h.trans hfix_inv.symm)
      exact Fin.castSucc_ne_last i hinj
    have hle : (β.symm i.castSucc).val ≤ n := Nat.le_of_lt_succ (β.symm i.castSucc).isLt
    exact lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq))
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(β i.castSucc).val, hlt i⟩
      invFun := fun i => ⟨(β.symm i.castSucc).val, hlt_inv i⟩
      left_inv := fun i => by
        apply Fin.ext
        change (β.symm (β i.castSucc)).val = i.val
        simp
      right_inv := fun i => by
        apply Fin.ext
        change (β (β.symm i.castSucc)).val = i.val
        simp }
  refine ⟨σ, ?_⟩
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [embedPermCastSucc_apply_last, hfix]
  · rw [embedPermCastSucc_apply_castSucc]
    rfl

/-- Shifted inclusion `S_n →* S_{n + 1}` fixing `0` and sending `i.succ ↦ (σ i).succ`
(`σ̃(i) = σ(i - 1) + 1`, `σ̃(1) = 1` in 1-indexed notation, `main.tex:704`). -/
def embedPermSucc {n : ℕ} : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun σ :=
    { toFun := Fin.cases 0 (fun i => (σ i).succ)
      invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
      left_inv := fun i => by
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := fun i => by
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  map_one' := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_mul' σ τ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] theorem embedPermSucc_apply_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedPermSucc σ 0 = 0 := by
  simp [embedPermSucc]

@[simp] theorem embedPermSucc_apply_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    embedPermSucc σ i.succ = (σ i).succ := by
  simp [embedPermSucc]

/-- `embedPermSucc` shifts an adjacency transposition `τ_i ∈ S_n` to `τ_{i + 1} ∈ S_{n + 1}`. -/
theorem embedPermSucc_adjTransposition {n : ℕ} (i : Fin (n - 1)) :
    embedPermSucc (adjTransposition i) =
      adjTransposition (n := n + 1) ⟨i.val + 1, by omega⟩ := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [embedPermSucc_apply_zero]
    symm
    exact congrArg Fin.val <|
      adjTransposition_apply_of_ne (n := n + 1) ⟨i.val + 1, by omega⟩ (j := 0)
        (by simp) (by simp)
  · rw [embedPermSucc_apply_succ]
    by_cases hk1 : k.val = i.val
    · rw [adjTransposition_apply_eq_left i hk1,
        adjTransposition_apply_eq_left (n := n + 1) ⟨i.val + 1, by omega⟩ (by simp [hk1])]
      rfl
    · by_cases hk2 : k.val = i.val + 1
      · rw [adjTransposition_apply_eq_right i hk2,
          adjTransposition_apply_eq_right (n := n + 1) ⟨i.val + 1, by omega⟩ (by simp [hk2])]
        rfl
      · rw [adjTransposition_apply_of_ne i hk1 hk2,
          adjTransposition_apply_of_ne (n := n + 1) ⟨i.val + 1, by omega⟩
            (by simp [hk1]) (by simp [hk2])]

/-- Every permutation in `S_{n + 1}` fixing `0` lies in the image of `embedPermSucc`. -/
theorem exists_embedPermSucc_of_fix_zero {n : ℕ} {β : Equiv.Perm (Fin (n + 1))}
    (hfix : β 0 = 0) :
    ∃ σ : Equiv.Perm (Fin n), embedPermSucc σ = β := by
  have hpos : ∀ i : Fin n, 0 < (β i.succ).val := by
    intro i
    have hne : β i.succ ≠ 0 := by
      intro h
      have hinj := β.injective (h.trans hfix.symm)
      exact Fin.succ_ne_zero i hinj
    exact Nat.pos_of_ne_zero (fun heq => hne (Fin.ext heq))
  have hfix_inv : β.symm 0 = 0 := by
    rw [Equiv.symm_apply_eq]
    exact hfix.symm
  have hpos_inv : ∀ i : Fin n, 0 < (β.symm i.succ).val := by
    intro i
    have hne : β.symm i.succ ≠ 0 := by
      intro h
      have hinj := β.symm.injective (h.trans hfix_inv.symm)
      exact Fin.succ_ne_zero i hinj
    exact Nat.pos_of_ne_zero (fun heq => hne (Fin.ext heq))
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(β i.succ).val - 1, by have := hpos i; omega⟩
      invFun := fun i => ⟨(β.symm i.succ).val - 1, by have := hpos_inv i; omega⟩
      left_inv := fun i => by
        apply Fin.ext
        have hp := hpos i
        have hsucc : (⟨(β i.succ).val - 1, by omega⟩ : Fin n).succ = β i.succ := by
          apply Fin.ext; simp; omega
        change (β.symm (⟨(β i.succ).val - 1, by omega⟩ : Fin n).succ).val - 1 = i.val
        rw [hsucc, Equiv.symm_apply_apply]
        simp
      right_inv := fun i => by
        apply Fin.ext
        have hp := hpos_inv i
        have hsucc : (⟨(β.symm i.succ).val - 1, by omega⟩ : Fin n).succ = β.symm i.succ := by
          apply Fin.ext; simp; omega
        change (β (⟨(β.symm i.succ).val - 1, by omega⟩ : Fin n).succ).val - 1 = i.val
        rw [hsucc, Equiv.apply_symm_apply]
        simp }
  refine ⟨σ, ?_⟩
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [embedPermSucc_apply_zero, hfix]
  · rw [embedPermSucc_apply_succ]
    have hp := hpos i
    change ((β i.succ).val - 1) + 1 = (β i.succ).val
    omega

/-! ### Bubble sort sequence `Δ_n` (Equations 3 and 4) -/

private theorem tri_succ_succ (n : ℕ) :
    (n + 1) + (n + 1) * n / 2 = (n + 2) * (n + 1) / 2 := by
  have h : 2 * (n + 1) + (n + 1) * n = (n + 2) * (n + 1) := by ring
  omega

/-- The bubble sort sequence `Δ_n` of length `n (n - 1) / 2` in `S_n`
(`equation:BubbleSortSequence`, `equation:BubbleSortSequenceLength`, `main.tex:624-631`).
At `n + 2`, it executes the full pass `τ_0, τ_1, …, τ_n` first (rightmost in `seqProd`),
followed by the embedded sequence `Δ_{n + 1}` on the first `n + 1` elements. -/
def bubbleSortSeq : (n : ℕ) → Fin (n * (n - 1) / 2) → Equiv.Perm (Fin n)
  | 0 => fun i => i.elim0
  | 1 => fun i => i.elim0
  | n + 2 =>
      (Fin.append
          (fun i : Fin (n + 1) => adjTransposition (n := n + 2) ⟨i.val, by omega⟩)
          (fun i => embedPermCastSucc (bubbleSortSeq (n + 1) i))) ∘
        Fin.cast (tri_succ_succ n).symm

/-- Every element of `bubbleSortSeq n` is an adjacency transposition. -/
theorem bubbleSortSeq_isAdjTransposition :
    ∀ (n : ℕ) (idx : Fin (n * (n - 1) / 2)),
      ∃ k : Fin (n - 1), bubbleSortSeq n idx = adjTransposition k
  | 0, idx => idx.elim0
  | 1, idx => idx.elim0
  | n + 2, idx => by
      change ∃ k : Fin (n + 1),
        Fin.append (fun i : Fin (n + 1) => adjTransposition (n := n + 2) ⟨i.val, by omega⟩)
          (fun i => embedPermCastSucc (bubbleSortSeq (n + 1) i))
          (Fin.cast (tri_succ_succ n).symm idx) = adjTransposition k
      refine Fin.addCases (fun a => ?_) (fun b => ?_) (Fin.cast (tri_succ_succ n).symm idx)
      · refine ⟨a, ?_⟩
        exact Fin.append_left
          (fun i : Fin (n + 1) => adjTransposition (n := n + 2) ⟨i.val, by omega⟩)
          (fun i => embedPermCastSucc (bubbleSortSeq (n + 1) i)) a
      · have hright := Fin.append_right
          (fun i : Fin (n + 1) => adjTransposition (n := n + 2) ⟨i.val, by omega⟩)
          (fun i => embedPermCastSucc (bubbleSortSeq (n + 1) i)) b
        rw [hright]
        obtain ⟨k, hk⟩ := bubbleSortSeq_isAdjTransposition (n + 1) b
        rw [hk, embedPermCastSucc_adjTransposition]
        exact ⟨⟨k.val, by omega⟩, rfl⟩

/-- Every element of `bubbleSortSeq n` is an involution (`main.tex:632`). -/
theorem bubbleSortSeq_isInvolution (n : ℕ) : IsInvolutionSequence (bubbleSortSeq n) := by
  rw [isInvolutionSequence_iff]
  intro idx
  obtain ⟨k, hk⟩ := bubbleSortSeq_isAdjTransposition n idx
  rw [hk, adjTransposition_mul_self]

/-- Helper for one bubble pass: applying `τ_r ⋯ τ_{j}` to `j` bubbles it up to `r + 1`. -/
private theorem bubble_pass_apply_eq (n : ℕ) (j : Fin (n + 2)) :
    ∀ (r : ℕ) (hr : r ≤ n + 1),
      seqProd (fun i : Fin r => adjTransposition (n := n + 2) ⟨i.val, by omega⟩)
        (fun i : Fin r => decide (j.val ≤ i.val)) j =
      ⟨max j.val r, by omega⟩
  | 0, _ => by
      simp only [seqProd_zero, Equiv.Perm.coe_one, id_eq]
      apply Fin.ext
      simp
  | r + 1, hr => by
      rw [seqProd_succ, Equiv.Perm.coe_mul, Function.comp_apply]
      simp only [Fin.val_castSucc]
      rw [bubble_pass_apply_eq n j r (by omega)]
      by_cases hjr : j.val ≤ r
      · simp only [Fin.val_last, hjr, decide_true, ↓reduceIte]
        rw [adjTransposition_apply_eq_left _ (by simp [max_eq_right hjr])]
        apply Fin.ext
        have : j.val ≤ r + 1 := by omega
        simp [max_eq_right this]
      · simp only [Fin.val_last, hjr, decide_false, Bool.false_eq_true, ↓reduceIte,
          Equiv.Perm.coe_one, id_eq]
        apply Fin.ext
        have h1 : max j.val r = j.val := max_eq_left (by omega)
        have h2 : max j.val (r + 1) = j.val := max_eq_left (by omega)
        simp [h1, h2]

private theorem seqProd_comp_cast {G : Type*} [Monoid G] {a b : ℕ} (hab : a = b)
    (h : Fin a → G) (c : Fin a → Bool) :
    seqProd (h ∘ Fin.cast hab.symm) (c ∘ Fin.cast hab.symm) = seqProd h c := by
  subst hab
  rfl

/-- **Bubble sort generating sequence theorem (`main.tex:622-632`).**
For every `n : ℕ`, `bubbleSortSeq n` is a generating sequence for `S_n = Equiv.Perm (Fin n)`
of length `n (n - 1) / 2`. -/
theorem bubbleSortSeq_isGeneratingSequence :
    ∀ n : ℕ, IsGeneratingSequence (bubbleSortSeq n)
  | 0 => isGeneratingSequence_empty _
  | 1 => isGeneratingSequence_empty _
  | n + 2 => by
      rw [isGeneratingSequence_iff]
      intro β
      let j : Fin (n + 2) := β.symm (Fin.last (n + 1))
      let c : Fin (n + 1) → Bool := fun i => decide (j.val ≤ i.val)
      let pass : Fin (n + 1) → Equiv.Perm (Fin (n + 2)) :=
        fun i => adjTransposition (n := n + 2) ⟨i.val, by omega⟩
      let ρ : Equiv.Perm (Fin (n + 2)) := seqProd pass c
      have hρj : ρ j = Fin.last (n + 1) := by
        have h := bubble_pass_apply_eq n j (n + 1) (le_refl _)
        have hmax : max j.val (n + 1) = n + 1 := max_eq_right (Nat.le_of_lt_succ j.isLt)
        simpa [ρ, pass, c, hmax, Fin.last] using h
      have hfix : (β * ρ⁻¹) (Fin.last (n + 1)) = Fin.last (n + 1) := by
        rw [Equiv.Perm.coe_mul, Function.comp_apply]
        have hinv : ρ⁻¹ (Fin.last (n + 1)) = j := by
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
          exact hρj.symm
        rw [hinv]
        exact Equiv.apply_symm_apply β (Fin.last (n + 1))
      obtain ⟨σ, hσ⟩ := exists_embedPermCastSucc_of_fix_last hfix
      obtain ⟨b', hb'⟩ := isGeneratingSequence_iff.mp (bubbleSortSeq_isGeneratingSequence (n + 1)) σ
      refine ⟨(Fin.append c b') ∘ Fin.cast (tri_succ_succ n).symm, ?_⟩
      change seqProd
          ((Fin.append pass (fun i => embedPermCastSucc (bubbleSortSeq (n + 1) i))) ∘
            Fin.cast (tri_succ_succ n).symm)
          ((Fin.append c b') ∘ Fin.cast (tri_succ_succ n).symm) = β
      rw [seqProd_comp_cast (tri_succ_succ n), seqProd_append]
      have hmap : seqProd (fun i => embedPermCastSucc (bubbleSortSeq (n + 1) i)) b' =
          embedPermCastSucc σ := by
        rw [← hb', map_seqProd]
        rfl
      rw [hmap, hσ]
      exact inv_mul_cancel_right β ρ

/-! ### Shifted-inductive bubble sort sequence (`main.tex:704`) -/

private theorem tri_succ_succ' (n : ℕ) :
    (n + 1) * n / 2 + (n + 1) = (n + 2) * (n + 1) / 2 := by
  have := tri_succ_succ n
  omega

/-- The shifted-inductive bubble sort sequence described at `main.tex:704`: embed `Δ_{n - 1}`
into `S_n` via `embedPermSucc` (`σ̃(i) = σ(i - 1) + 1`, `σ̃(1) = 1`) and append
`τ_1, …, τ_{n - 1}`. -/
def bubbleSortSeqInductive : (n : ℕ) → Fin (n * (n - 1) / 2) → Equiv.Perm (Fin n)
  | 0 => fun i => i.elim0
  | 1 => fun i => i.elim0
  | n + 2 =>
      (Fin.append
          (fun i => embedPermSucc (bubbleSortSeqInductive (n + 1) i))
          (fun i : Fin (n + 1) => adjTransposition (n := n + 2) ⟨i.val, by omega⟩)) ∘
        Fin.cast (tri_succ_succ' n).symm

/-- Every element of `bubbleSortSeqInductive n` is an adjacency transposition. -/
theorem bubbleSortSeqInductive_isAdjTransposition :
    ∀ (n : ℕ) (idx : Fin (n * (n - 1) / 2)),
      ∃ k : Fin (n - 1), bubbleSortSeqInductive n idx = adjTransposition k
  | 0, idx => idx.elim0
  | 1, idx => idx.elim0
  | n + 2, idx => by
      change ∃ k : Fin (n + 1),
        Fin.append (fun i => embedPermSucc (bubbleSortSeqInductive (n + 1) i))
          (fun i : Fin (n + 1) => adjTransposition (n := n + 2) ⟨i.val, by omega⟩)
          (Fin.cast (tri_succ_succ' n).symm idx) = adjTransposition k
      refine Fin.addCases (fun a => ?_) (fun b => ?_) (Fin.cast (tri_succ_succ' n).symm idx)
      · have hleft := Fin.append_left
          (fun i => embedPermSucc (bubbleSortSeqInductive (n + 1) i))
          (fun i : Fin (n + 1) => adjTransposition (n := n + 2) ⟨i.val, by omega⟩) a
        rw [hleft]
        obtain ⟨k, hk⟩ := bubbleSortSeqInductive_isAdjTransposition (n + 1) a
        rw [hk, embedPermSucc_adjTransposition]
        exact ⟨⟨k.val + 1, by omega⟩, rfl⟩
      · refine ⟨b, ?_⟩
        exact Fin.append_right
          (fun i => embedPermSucc (bubbleSortSeqInductive (n + 1) i))
          (fun i : Fin (n + 1) => adjTransposition (n := n + 2) ⟨i.val, by omega⟩) b

/-- Applying `τ_{k - 1} ⋯ τ_0` to `0` sends `0` to `k`. -/
private theorem prefix_swaps_apply_zero (n : ℕ) (k : Fin (n + 2)) :
    ∀ (r : ℕ) (hr : r ≤ n + 1),
      seqProd (fun i : Fin r => adjTransposition (n := n + 2) ⟨i.val, by omega⟩)
        (fun i : Fin r => decide (i.val < k.val)) 0 =
      ⟨min r k.val, by omega⟩
  | 0, _ => by
      simp only [seqProd_zero, Equiv.Perm.coe_one, id_eq]
      apply Fin.ext
      simp
  | r + 1, hr => by
      rw [seqProd_succ, Equiv.Perm.coe_mul, Function.comp_apply]
      simp only [Fin.val_castSucc]
      rw [prefix_swaps_apply_zero n k r (by omega)]
      by_cases hrk : r < k.val
      · simp only [Fin.val_last, hrk, decide_true, ↓reduceIte]
        rw [adjTransposition_apply_eq_left _ (by simp [min_eq_left (le_of_lt hrk)])]
        apply Fin.ext
        simp [min_eq_left (Nat.succ_le_of_lt hrk)]
      · simp only [Fin.val_last, hrk, decide_false, Bool.false_eq_true, ↓reduceIte,
          Equiv.Perm.coe_one, id_eq]
        apply Fin.ext
        have h1 : min r k.val = k.val := min_eq_right (by omega)
        have h2 : min (r + 1) k.val = k.val := min_eq_right (by omega)
        simp [h1, h2]

/-- The shifted-inductive bubble sort sequence of `main.tex:704` is a generating sequence for
`S_n`. -/
theorem bubbleSortSeqInductive_isGeneratingSequence :
    ∀ n : ℕ, IsGeneratingSequence (bubbleSortSeqInductive n)
  | 0 => isGeneratingSequence_empty _
  | 1 => isGeneratingSequence_empty _
  | n + 2 => by
      rw [isGeneratingSequence_iff]
      intro β
      let k : Fin (n + 2) := β 0
      let c : Fin (n + 1) → Bool := fun i => decide (i.val < k.val)
      let pass : Fin (n + 1) → Equiv.Perm (Fin (n + 2)) :=
        fun i => adjTransposition (n := n + 2) ⟨i.val, by omega⟩
      let ρ : Equiv.Perm (Fin (n + 2)) := seqProd pass c
      have hρ0 : ρ 0 = β 0 := by
        have h := prefix_swaps_apply_zero n k (n + 1) (le_refl _)
        have hmin : min (n + 1) k.val = k.val := min_eq_right (Nat.le_of_lt_succ k.isLt)
        apply Fin.ext
        simpa [ρ, pass, c, hmin, k] using congrArg Fin.val h
      have hfix : (ρ⁻¹ * β) 0 = 0 := by
        rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        exact hρ0.symm
      obtain ⟨σ, hσ⟩ := exists_embedPermSucc_of_fix_zero hfix
      obtain ⟨b', hb'⟩ :=
        isGeneratingSequence_iff.mp (bubbleSortSeqInductive_isGeneratingSequence (n + 1)) σ
      refine ⟨(Fin.append b' c) ∘ Fin.cast (tri_succ_succ' n).symm, ?_⟩
      change seqProd
          ((Fin.append (fun i => embedPermSucc (bubbleSortSeqInductive (n + 1) i)) pass) ∘
            Fin.cast (tri_succ_succ' n).symm)
          ((Fin.append b' c) ∘ Fin.cast (tri_succ_succ' n).symm) = β
      rw [seqProd_comp_cast (tri_succ_succ' n), seqProd_append]
      have hmap : seqProd (fun i => embedPermSucc (bubbleSortSeqInductive (n + 1) i)) b' =
          embedPermSucc σ := by
        rw [← hb', map_seqProd]
        rfl
      rw [hmap, hσ]
      exact mul_inv_cancel_left ρ β

/-! ### Optimality of bubble sort length via inversion numbers (Footnote 3) -/

/-- The inversion number of a permutation `σ ∈ S_n`: the number of pairs `(i, j)` with
`i < j` and `σ j < σ i` (`main.tex:698`). -/
def invCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card

/-- The identity permutation has inversion number `0` (`main.tex:698`). -/
@[simp] theorem invCount_one (n : ℕ) : invCount (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold invCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  exact lt_asymm h.1 h.2

/-- The order-reversing permutation `μ(i) = n - 1 - i` has inversion number `n (n - 1) / 2`
(`main.tex:697-698`). -/
theorem invCount_revPerm (n : ℕ) : invCount (Fin.revPerm (n := n)) = n * (n - 1) / 2 := by
  unfold invCount
  have hfilt :
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
        Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hij
    simpa [Fin.revPerm, Fin.rev_lt_rev] using hij
  rw [hfilt]
  have hsum :
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card =
        ∑ j : Fin n, (Finset.univ.filter fun i : Fin n => i < j).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
  have hlt_card : ∀ j : Fin n, (Finset.univ.filter fun i : Fin n => i < j).card = j.val := by
    intro j
    rw [← Finset.card_range j.val]
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr (Fin.lt_def.mp hi.2)
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, lt_trans hm j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [hsum, Finset.sum_congr rfl fun j _ => hlt_card j]
  rw [show (∑ j : Fin n, j.val) = ∑ m ∈ Finset.range n, m from
    Fin.sum_univ_eq_sum_range (fun m : ℕ => m) n, Finset.sum_range_id]

/-- Left-multiplying by an adjacency transposition increases the inversion number by at most `1`
(`main.tex:699`). -/
theorem invCount_adjTransposition_mul_le {n : ℕ} (k : Fin (n - 1)) (σ : Equiv.Perm (Fin n)) :
    invCount (adjTransposition k * σ) ≤ invCount σ + 1 := by
  let a : Fin n := ⟨k.val, by omega⟩
  let b : Fin n := ⟨k.val + 1, by omega⟩
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1
  let T : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p =>
      p.1 < p.2 ∧ (adjTransposition k * σ) p.2 < (adjTransposition k * σ) p.1
  have hsub : T ⊆ insert (σ.symm a, σ.symm b) S := by
    intro ⟨i, j⟩ hij
    have hij' : i < j ∧ adjTransposition k (σ j) < adjTransposition k (σ i) := by
      have hm := (Finset.mem_filter.mp hij).2
      simpa [Equiv.Perm.coe_mul] using hm
    by_cases hmem : σ j < σ i
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij'.1, hmem⟩)
    · suffices hpair : (i, j) = (σ.symm a, σ.symm b) by
        rw [hpair]
        exact Finset.mem_insert_self _ _
      have hlt : σ i < σ j := lt_of_le_of_ne (not_lt.mp hmem) (fun heq =>
        ne_of_lt hij'.1 (σ.injective heq))
      have hi_val : σ i = a := by
        by_contra hia
        have hia_val : (σ i).val ≠ k.val := fun h' => hia (Fin.ext h')
        by_cases hib : (σ i).val = k.val + 1
        · have hi_eq : σ i = b := Fin.ext hib
          have hj_gt : k.val + 1 < (σ j).val := by
            have := Fin.lt_def.mp hlt; rw [hi_eq] at this; exact this
          have hti : adjTransposition k (σ i) = a := by
            rw [hi_eq]; exact adjTransposition_apply_right k
          have htj : adjTransposition k (σ j) = σ j :=
            adjTransposition_apply_of_ne k (by omega) (by omega)
          have hbad := hij'.2
          rw [hti, htj] at hbad
          exact absurd (Fin.lt_def.mp hbad) (by dsimp [a]; omega)
        · have hti : adjTransposition k (σ i) = σ i :=
            adjTransposition_apply_of_ne k hia_val hib
          by_cases hja : (σ j).val = k.val
          · have hj_eq : σ j = a := Fin.ext hja
            have htj : adjTransposition k (σ j) = b := by
              rw [hj_eq]; exact adjTransposition_apply_left k
            have hbad := hij'.2
            rw [hti, htj] at hbad
            have := Fin.lt_def.mp hlt
            have := Fin.lt_def.mp hbad
            dsimp [b] at this; omega
          · by_cases hjb : (σ j).val = k.val + 1
            · have hj_eq : σ j = b := Fin.ext hjb
              have htj : adjTransposition k (σ j) = a := by
                rw [hj_eq]; exact adjTransposition_apply_right k
              have hbad := hij'.2
              rw [hti, htj] at hbad
              have := Fin.lt_def.mp hlt
              have := Fin.lt_def.mp hbad
              dsimp [a] at this; omega
            · have htj : adjTransposition k (σ j) = σ j :=
                adjTransposition_apply_of_ne k hja hjb
              have hbad := hij'.2
              rw [hti, htj] at hbad
              exact lt_asymm hlt hbad
      have hj_val : σ j = b := by
        by_contra hjb
        have hjb_val : (σ j).val ≠ k.val + 1 := fun h' => hjb (Fin.ext h')
        have hj_gt : k.val < (σ j).val := by
          have := Fin.lt_def.mp hlt; rw [hi_val] at this; exact this
        have hti : adjTransposition k (σ i) = b := by
          rw [hi_val]; exact adjTransposition_apply_left k
        have htj : adjTransposition k (σ j) = σ j :=
          adjTransposition_apply_of_ne k (by omega) hjb_val
        have hbad := hij'.2
        rw [hti, htj] at hbad
        have := Fin.lt_def.mp hbad
        dsimp [b] at this; omega
      ext
      · exact congrArg Fin.val (by rw [← hi_val, Equiv.symm_apply_apply])
      · exact congrArg Fin.val (by rw [← hj_val, Equiv.symm_apply_apply])
  calc invCount (adjTransposition k * σ)
      = T.card := rfl
    _ ≤ (insert (σ.symm a, σ.symm b) S).card := Finset.card_le_card hsub
    _ ≤ S.card + 1 := Finset.card_insert_le _ _
    _ = invCount σ + 1 := rfl

/-- Any product of `d` conditional adjacency transpositions has inversion number at most `d`. -/
theorem invCount_seqProd_le {n : ℕ} :
    ∀ {d : ℕ} (h : Fin d → Equiv.Perm (Fin n))
      (_hadj : ∀ i, ∃ k : Fin (n - 1), h i = adjTransposition k) (b : Fin d → Bool),
      invCount (seqProd h b) ≤ d
  | 0, h, _, b => by
      simp [seqProd_zero]
  | d + 1, h, hadj, b => by
      rw [seqProd_succ]
      have ih := invCount_seqProd_le (fun i => h i.castSucc) (fun i => hadj i.castSucc)
        (fun i => b i.castSucc)
      cases hb : b (Fin.last d)
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        exact le_trans ih (Nat.le_succ d)
      · simp only [↓reduceIte]
        obtain ⟨k, hk⟩ := hadj (Fin.last d)
        rw [hk]
        exact le_trans (invCount_adjTransposition_mul_le k _) (Nat.succ_le_succ ih)

/-- **Optimality of the bubble sort sequence (Footnote 3, `main.tex:696-700`).**
Every generating sequence for `S_n` consisting solely of adjacency transpositions has length
at least `n (n - 1) / 2`. -/
theorem adjTransposition_generatingSequence_length_ge {n d : ℕ}
    {h : Fin d → Equiv.Perm (Fin n)} (hgen : IsGeneratingSequence h)
    (hadj : ∀ i, ∃ k : Fin (n - 1), h i = adjTransposition k) :
    n * (n - 1) / 2 ≤ d := by
  obtain ⟨b, hb⟩ := isGeneratingSequence_iff.mp hgen (Fin.revPerm (n := n))
  rw [← invCount_revPerm n, ← hb]
  exact invCount_seqProd_le h hadj b

end Papers.arxiv_2604_24297
