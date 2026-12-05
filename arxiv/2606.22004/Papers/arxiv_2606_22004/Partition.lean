module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004,
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2606_22004.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Asymmetric Five-Vertex Model: Row Transfer Matrices and Partition Functions

This module defines the row transfer operator `rowTransfer`, proves the two-row Yang-Baxter
zipper identity `twoRow_ybe_zipper`, defines the rectangular lattice partition functions
`rectPartition`, `partitionG`, `partitionFFinite`, `partitionFTFinite`, `partitionF`,
`partitionGHom`, and `partitionGReal`, and proves basic specialization and row-splitting rules.

## Main declarations

* `Papers.arxiv_2606_22004.vertexEntry`, `rowTransfer`, `rowTransfer_succ`,
  `rowTransfer_snoc`: single-row transfer weight and column decomposition identities.
* `Papers.arxiv_2606_22004.twoRow_ybe_zipper`: two-row Yang-Baxter commutation identity.
* `Papers.arxiv_2606_22004.rectPartition`, `rectPartition_add`: multi-row rectangular
  partition function and vertical splitting identity.
* `Papers.arxiv_2606_22004.posIndicator`, `IsStrictPos`, `IsBoundedPos`: position tuple
  encodings and validity predicates.
* `Papers.arxiv_2606_22004.partitionG`, `partitionFFinite`, `partitionFTFinite`,
  `partitionF`, `partitionGHom`, `partitionGReal`, `partitionG_one_one`: finite and
  homogeneous rectangular partition functions.

## Source correspondence

* `sections/one.tex` (lines 1-44): rectangular geometry,
  boundary conditions, and `G_{x/y}(U|V)`.
* `sections/two.tex` (lines 28-40): auxiliary partition
  functions `F_x(U_+|Z)` and `FT_y(U_-|Z)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators

section PartitionFunctions

variable {K : Type*} [Field K]

/-- Single-vertex weight for a `4 × 4` operator `M` with inputs `(left, bottom)` and outputs
`(right, top)`. -/
def vertexEntry (M : Matrix (Bool × Bool) (Bool × Bool) K)
    (left bottom right top : Bool) : K :=
  M (right, top) (left, bottom)

omit [Field K] in
@[simp]
theorem vertexEntry_apply (M : Matrix (Bool × Bool) (Bool × Bool) K)
    (left bottom right top : Bool) :
    vertexEntry M left bottom right top = M (right, top) (left, bottom) := by rfl

/-- Single-row transfer weight on `N` columns with horizontal boundary occupations `leftBC, rightBC`
and vertical column occupations `bot, top : Fin N → Bool`. -/
def rowTransfer (N : ℕ) (M : Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Bool) (bot top : Fin N → Bool) : K :=
  ∑ h : Fin (N + 1) → Bool,
    if h 0 = leftBC ∧ h ⟨N, Nat.lt_succ_self N⟩ = rightBC then
      ∏ j : Fin N, vertexEntry (M j) (h j.castSucc) (bot j) (h j.succ) (top j)
    else 0

theorem rowTransfer_def (N : ℕ) (M : Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Bool) (bot top : Fin N → Bool) :
    rowTransfer N M leftBC rightBC bot top =
      ∑ h : Fin (N + 1) → Bool,
        if h 0 = leftBC ∧ h ⟨N, Nat.lt_succ_self N⟩ = rightBC then
          ∏ j : Fin N, vertexEntry (M j) (h j.castSucc) (bot j) (h j.succ) (top j)
        else 0 := by rfl

@[simp]
theorem rowTransfer_zero (M : Fin 0 → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Bool) (bot top : Fin 0 → Bool) :
    rowTransfer 0 M leftBC rightBC bot top = if leftBC = rightBC then 1 else 0 := by
  rw [rowTransfer_def]
  let heq : (Fin 1 → Bool) ≃ Bool :=
    ⟨fun h ↦ h 0, fun b _ ↦ b, fun h ↦ by ext i; rw [Fin.eq_zero i], fun _ ↦ rfl⟩
  have hsum : (∑ h : Fin 1 → Bool,
      if h 0 = leftBC ∧ h ⟨0, Nat.lt_succ_self 0⟩ = rightBC then
        ∏ j : Fin 0, vertexEntry (M j) (h j.castSucc) (bot j) (h j.succ) (top j)
      else 0) =
      ∑ b : Bool, if b = leftBC ∧ b = rightBC then (1 : K) else 0 := by
    refine Fintype.sum_equiv heq _ (fun b ↦
      if b = leftBC ∧ b = rightBC then (1 : K) else 0) (fun h ↦ ?_)
    have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
    have heqh : heq h = h 0 := rfl
    rw [h0, heqh]
    simp
  rw [hsum, Fintype.sum_bool]
  cases leftBC <;> cases rightBC <;> simp

/-- Factor out column `0` from `rowTransfer (N + 1)` by summing over the horizontal bond `h 1`. -/
theorem rowTransfer_succ (N : ℕ) (M : Fin (N + 1) → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Bool) (bot top : Fin (N + 1) → Bool) :
    rowTransfer (N + 1) M leftBC rightBC bot top =
      ∑ x : Bool,
        vertexEntry (M 0) leftBC (bot 0) x (top 0) *
          rowTransfer N (Fin.tail M) x rightBC (Fin.tail bot) (Fin.tail top) := by
  rw [rowTransfer_def]
  let heq : (Fin (N + 2) → Bool) ≃ Bool × (Fin (N + 1) → Bool) :=
    ⟨fun h ↦ (h 0, Fin.tail h), fun p ↦ Fin.cons p.1 p.2,
     fun h ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i,
     fun p ↦ by ext <;> simp⟩
  have hsplit :
      (∑ h : Fin (N + 2) → Bool,
        if h 0 = leftBC ∧ h ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = rightBC then
          ∏ j : Fin (N + 1), vertexEntry (M j) (h j.castSucc) (bot j) (h j.succ) (top j)
        else 0) =
      ∑ p : Bool × (Fin (N + 1) → Bool),
        if p.1 = leftBC ∧ p.2 ⟨N, Nat.lt_succ_self N⟩ = rightBC then
          vertexEntry (M 0) p.1 (bot 0) (p.2 0) (top 0) *
            ∏ j : Fin N, vertexEntry (Fin.tail M j) (p.2 j.castSucc) (Fin.tail bot j)
              (p.2 j.succ) (Fin.tail top j)
        else 0 := by
    refine Fintype.sum_equiv heq _ _ (fun h ↦ ?_)
    have heqh1 : (heq h).1 = h 0 := rfl
    have heqh2 : (heq h).2 = Fin.tail h := rfl
    have hlast : h ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ =
        (Fin.tail h) ⟨N, Nat.lt_succ_self N⟩ := rfl
    rw [heqh1, heqh2, hlast, Fin.prod_univ_succ]
    rfl
  rw [hsplit, Fintype.sum_prod_type]
  have hfalse_true : (∑ b : Bool, ∑ h : Fin (N + 1) → Bool,
      if b = leftBC ∧ h ⟨N, Nat.lt_succ_self N⟩ = rightBC then
        vertexEntry (M 0) b (bot 0) (h 0) (top 0) *
          ∏ j : Fin N, vertexEntry (Fin.tail M j) (h j.castSucc) (Fin.tail bot j)
            (h j.succ) (Fin.tail top j)
      else 0) =
      ∑ h : Fin (N + 1) → Bool,
        if h ⟨N, Nat.lt_succ_self N⟩ = rightBC then
          vertexEntry (M 0) leftBC (bot 0) (h 0) (top 0) *
            ∏ j : Fin N, vertexEntry (Fin.tail M j) (h j.castSucc) (Fin.tail bot j)
              (h j.succ) (Fin.tail top j)
        else 0 := by
    rw [Finset.sum_eq_single leftBC]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      simp [hb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hfalse_true]
  simp only [rowTransfer_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_eq_single (h 0)]
  · by_cases hrt : h ⟨N, Nat.lt_succ_self N⟩ = rightBC <;> simp [hrt]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Factor out the last column `N` from `rowTransfer (N + 1)` by summing over the horizontal
bond entering column `N`. -/
theorem rowTransfer_snoc (N : ℕ) (M : Fin (N + 1) → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Bool) (bot top : Fin (N + 1) → Bool) :
    rowTransfer (N + 1) M leftBC rightBC bot top =
      ∑ x : Bool,
        rowTransfer N (fun j ↦ M j.castSucc) leftBC x
            (fun j ↦ bot j.castSucc) (fun j ↦ top j.castSucc) *
          vertexEntry (M (Fin.last N)) x (bot (Fin.last N)) rightBC (top (Fin.last N)) := by
  rw [rowTransfer_def]
  let heq : (Fin (N + 2) → Bool) ≃ (Fin (N + 1) → Bool) × Bool :=
    ⟨fun h ↦ (fun i ↦ h i.castSucc, h (Fin.last (N + 1))),
     fun p ↦ Fin.snoc p.1 p.2,
     fun h ↦ by
       ext i
       refine Fin.lastCases (by simp) (fun j ↦ by simp) i,
     fun ⟨h, r⟩ ↦ by ext i <;> simp⟩
  have hsplit :
      (∑ h : Fin (N + 2) → Bool,
        if h 0 = leftBC ∧ h ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = rightBC then
          ∏ j : Fin (N + 1), vertexEntry (M j) (h j.castSucc) (bot j) (h j.succ) (top j)
        else 0) =
      ∑ p : (Fin (N + 1) → Bool) × Bool,
        if p.1 0 = leftBC ∧ p.2 = rightBC then
          (∏ j : Fin N, vertexEntry (M j.castSucc) (p.1 j.castSucc) (bot j.castSucc)
              (p.1 j.succ) (top j.castSucc)) *
            vertexEntry (M (Fin.last N)) (p.1 ⟨N, Nat.lt_succ_self N⟩) (bot (Fin.last N))
              p.2 (top (Fin.last N))
        else 0 := by
    refine Fintype.sum_equiv heq _ _ (fun h ↦ ?_)
    have heq1 : (heq h).1 = fun i : Fin (N + 1) ↦ h i.castSucc := rfl
    have heq2 : (heq h).2 = h (Fin.last (N + 1)) := rfl
    have hlast1 : h (Fin.last N).castSucc = h ⟨N, by omega⟩ := by rfl
    have hlast2 : h (Fin.last N).succ = h (Fin.last (N + 1)) := by rfl
    have hidx : (Fin.last (N + 1) : Fin (N + 2)) = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := rfl
    have h0idx : (h 0 = leftBC ∧ h ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = rightBC) ↔
        ((fun i : Fin (N + 1) ↦ h i.castSucc) 0 = leftBC ∧
          h (Fin.last (N + 1)) = rightBC) := by
      rw [← hidx]; rfl
    rw [heq1, heq2]
    have hprod : (∏ j : Fin (N + 1), vertexEntry (M j) (h j.castSucc) (bot j) (h j.succ) (top j)) =
        (∏ j : Fin N, vertexEntry (M j.castSucc) (h j.castSucc.castSucc) (bot j.castSucc)
            (h j.succ.castSucc) (top j.castSucc)) *
          vertexEntry (M (Fin.last N)) (h ⟨N, by omega⟩) (bot (Fin.last N))
            (h (Fin.last (N + 1))) (top (Fin.last N)) := by
      rw [Fin.prod_univ_castSucc, hlast1, hlast2]
      rfl
    split_ifs with hcond hcond' hcond''
    · rw [hprod]; rfl
    · exact absurd (h0idx.mp hcond) hcond'
    · exact absurd (h0idx.mpr hcond'') hcond
    · rfl
  rw [hsplit, Fintype.sum_prod_type]
  have hr : (∑ h : Fin (N + 1) → Bool, ∑ b : Bool,
      if h 0 = leftBC ∧ b = rightBC then
        (∏ j : Fin N, vertexEntry (M j.castSucc) (h j.castSucc) (bot j.castSucc)
            (h j.succ) (top j.castSucc)) *
          vertexEntry (M (Fin.last N)) (h ⟨N, Nat.lt_succ_self N⟩) (bot (Fin.last N))
            b (top (Fin.last N))
      else 0) =
      ∑ h : Fin (N + 1) → Bool,
        if h 0 = leftBC then
          (∏ j : Fin N, vertexEntry (M j.castSucc) (h j.castSucc) (bot j.castSucc)
              (h j.succ) (top j.castSucc)) *
            vertexEntry (M (Fin.last N)) (h ⟨N, Nat.lt_succ_self N⟩) (bot (Fin.last N))
              rightBC (top (Fin.last N))
        else 0 := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_eq_single rightBC]
    · simp
    · intro b _ hb; simp [hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hr]
  simp only [rowTransfer_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_eq_single (h ⟨N, Nat.lt_succ_self N⟩)]
  · by_cases hl : h 0 = leftBC <;> simp [hl]
  · intro x _ hx; simp [Ne.symm hx]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private def twoRow (N : ℕ) (T B : Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (lT lB rT rB : Bool) (bot top : Fin N → Bool) : K :=
  ∑ mid : Fin N → Bool,
    rowTransfer N T lT rT mid top * rowTransfer N B lB rB bot mid

private lemma twoRow_zero
    (T B : Fin 0 → Matrix (Bool × Bool) (Bool × Bool) K)
    (lT lB rT rB : Bool) (bot top : Fin 0 → Bool) :
    twoRow 0 T B lT lB rT rB bot top =
      (if lT = rT then 1 else 0) * (if lB = rB then 1 else 0) := by
  simp [twoRow, rowTransfer_zero]

private lemma twoRow_succ (n : ℕ)
    (T B : Fin (n + 1) → Matrix (Bool × Bool) (Bool × Bool) K)
    (lT lB rT rB : Bool) (bot top : Fin (n + 1) → Bool) :
    twoRow (n + 1) T B lT lB rT rB bot top =
      ∑ rT0 : Bool, ∑ rB0 : Bool, ∑ m0 : Bool,
        T 0 (rT0, top 0) (lT, m0) * B 0 (rB0, m0) (lB, bot 0) *
          twoRow n (Fin.tail T) (Fin.tail B) rT0 rB0 rT rB (Fin.tail bot) (Fin.tail top) := by
  unfold twoRow
  let heq_mid : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    ⟨fun f ↦ (f 0, Fin.tail f), fun p ↦ Fin.cons p.1 p.2,
     fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i,
     fun p ↦ by ext <;> simp⟩
  have hmid :
      (∑ mid : Fin (n + 1) → Bool,
        rowTransfer (n + 1) T lT rT mid top * rowTransfer (n + 1) B lB rB bot mid) =
      ∑ p : Bool × (Fin n → Bool),
        rowTransfer (n + 1) T lT rT (Fin.cons p.1 p.2) top *
          rowTransfer (n + 1) B lB rB bot (Fin.cons p.1 p.2) :=
    Fintype.sum_equiv heq_mid _ _ (fun f ↦ by
      have hf : Fin.cons (heq_mid f).1 (heq_mid f).2 = f := heq_mid.left_inv f
      rw [hf])
  rw [hmid, Fintype.sum_prod_type]
  simp only [rowTransfer_succ, vertexEntry_apply, Fin.cons_zero, Fin.tail_cons]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ mid' : Fin n → Bool,
      (∑ m0 : Bool, ∑ rB0 : Bool, ∑ rT0 : Bool,
        T 0 (rT0, top 0) (lT, m0) * rowTransfer n (Fin.tail T) rT0 rT mid' (Fin.tail top) *
          (B 0 (rB0, m0) (lB, bot 0) *
            rowTransfer n (Fin.tail B) rB0 rB (Fin.tail bot) mid')) =
      ∑ rT0 : Bool, ∑ rB0 : Bool, ∑ m0 : Bool,
        T 0 (rT0, top 0) (lT, m0) * B 0 (rB0, m0) (lB, bot 0) *
          (rowTransfer n (Fin.tail T) rT0 rT mid' (Fin.tail top) *
            rowTransfer n (Fin.tail B) rB0 rB (Fin.tail bot) mid') := by
    intro mid'
    simp only [Fintype.sum_bool]
    ring
  trans ∑ mid' : Fin n → Bool, ∑ rT0 : Bool, ∑ rB0 : Bool, ∑ m0 : Bool,
      T 0 (rT0, top 0) (lT, m0) * B 0 (rB0, m0) (lB, bot 0) *
        (rowTransfer n (Fin.tail T) rT0 rT mid' (Fin.tail top) *
          rowTransfer n (Fin.tail B) rB0 rB (Fin.tail bot) mid')
  · exact Finset.sum_congr rfl fun mid' _ ↦ hswap mid'
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun rT0 _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun rB0 _ ↦ ?_
  exact Finset.sum_comm

/-- **Two-row Yang-Baxter zipper lemma**: if column operators `A j, B j` satisfy
`embed12 R * embed13 (A j) * embed23 (B j) = embed23 (B j) * embed13 (A j) * embed12 R`
at every column `j : Fin N`, then contracting `R` on the **left** of `(A, B)` (with `B` on top
and `A` on bottom) equals contracting `R` on the **right** of `(B, A)` (with `A` on top and `B`
on bottom). -/
theorem twoRow_ybe_zipper (N : ℕ)
    (R : Matrix (Bool × Bool) (Bool × Bool) K)
    (A B : Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (hYBE : ∀ j : Fin N,
      embed12 R * embed13 (A j) * embed23 (B j) =
        embed23 (B j) * embed13 (A j) * embed12 R)
    (lA lB rA rB : Bool) (bot top : Fin N → Bool) :
    ∑ l1 : Bool, ∑ l2 : Bool,
      (∑ mid : Fin N → Bool,
        rowTransfer N B l2 rB mid top * rowTransfer N A l1 rA bot mid) *
        R (l1, l2) (lA, lB) =
    ∑ r1 : Bool, ∑ r2 : Bool,
      R (rA, rB) (r1, r2) *
        (∑ mid : Fin N → Bool,
          rowTransfer N A lA r1 mid top * rowTransfer N B lB r2 bot mid) := by
  change ∑ l1 : Bool, ∑ l2 : Bool, twoRow N B A l2 l1 rB rA bot top * R (l1, l2) (lA, lB) =
    ∑ r1 : Bool, ∑ r2 : Bool, R (rA, rB) (r1, r2) * twoRow N A B lA lB r1 r2 bot top
  induction N generalizing lA lB rA rB with
  | zero =>
      simp only [twoRow_zero]
      have hL : (∑ l1 : Bool, ∑ l2 : Bool,
          ((if l2 = rB then (1 : K) else 0) * (if l1 = rA then (1 : K) else 0)) *
            R (l1, l2) (lA, lB)) = R (rA, rB) (lA, lB) := by
        rw [Finset.sum_eq_single rA]
        · rw [Finset.sum_eq_single rB]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro l1 _ hl1
          refine Finset.sum_eq_zero fun l2 _ ↦ ?_
          simp [hl1]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hR : (∑ r1 : Bool, ∑ r2 : Bool,
          R (rA, rB) (r1, r2) *
            ((if lA = r1 then (1 : K) else 0) * (if lB = r2 then (1 : K) else 0))) =
          R (rA, rB) (lA, lB) := by
        rw [Finset.sum_eq_single lA]
        · rw [Finset.sum_eq_single lB]
          · simp
          · intro r2 _ hr2; simp [Ne.symm hr2]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro r1 _ hr1
          refine Finset.sum_eq_zero fun r2 _ ↦ ?_
          simp [Ne.symm hr1]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hL, hR]
  | succ n ih =>
      have hYBE_tail : ∀ j : Fin n,
          embed12 R * embed13 (Fin.tail A j) * embed23 (Fin.tail B j) =
            embed23 (Fin.tail B j) * embed13 (Fin.tail A j) * embed12 R :=
        fun j ↦ hYBE j.succ
      have hcol0 := (sixVertex_ybe_iff R (A 0) (B 0)).mp (hYBE 0)
      simp_rw [twoRow_succ]
      have hL1 :
          (∑ l1 : Bool, ∑ l2 : Bool,
            (∑ rT0 : Bool, ∑ rB0 : Bool, ∑ m0 : Bool,
              B 0 (rT0, top 0) (l2, m0) * A 0 (rB0, m0) (l1, bot 0) *
                twoRow n (Fin.tail B) (Fin.tail A) rT0 rB0 rB rA
                  (Fin.tail bot) (Fin.tail top)) * R (l1, l2) (lA, lB)) =
          ∑ rB0 : Bool, ∑ rT0 : Bool,
            twoRow n (Fin.tail B) (Fin.tail A) rT0 rB0 rB rA (Fin.tail bot) (Fin.tail top) *
              (∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
                B 0 (rT0, top 0) (y, m0) * A 0 (rB0, m0) (x, bot 0) * R (x, y) (lA, lB)) := by
        simp only [Fintype.sum_bool]
        ring
      have hL2 :
          (∑ rB0 : Bool, ∑ rT0 : Bool,
            twoRow n (Fin.tail B) (Fin.tail A) rT0 rB0 rB rA (Fin.tail bot) (Fin.tail top) *
              (∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
                B 0 (rT0, top 0) (y, m0) * A 0 (rB0, m0) (x, bot 0) * R (x, y) (lA, lB))) =
          ∑ rB0 : Bool, ∑ rT0 : Bool,
            twoRow n (Fin.tail B) (Fin.tail A) rT0 rB0 rB rA (Fin.tail bot) (Fin.tail top) *
              (∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
                R (rB0, rT0) (x, y) * A 0 (x, top 0) (lA, m0) * B 0 (y, m0) (lB, bot 0)) := by
        refine Finset.sum_congr rfl fun rB0 _ ↦ Finset.sum_congr rfl fun rT0 _ ↦ ?_
        congr 1
        have hcol := hcol0 rB0 rT0 (top 0) lA lB (bot 0)
        calc ∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
              B 0 (rT0, top 0) (y, m0) * A 0 (rB0, m0) (x, bot 0) * R (x, y) (lA, lB)
            = ∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
                B 0 (rT0, top 0) (y, m0) * A 0 (rB0, m0) (x, bot 0) * R (x, y) (lA, lB) := rfl
          _ = ∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
                R (rB0, rT0) (x, y) * A 0 (x, top 0) (lA, m0) * B 0 (y, m0) (lB, bot 0) := by
              have hcol' := hcol.symm
              simpa only [Fintype.sum_bool] using hcol'
      have hL3 :
          (∑ rB0 : Bool, ∑ rT0 : Bool,
            twoRow n (Fin.tail B) (Fin.tail A) rT0 rB0 rB rA (Fin.tail bot) (Fin.tail top) *
              (∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
                R (rB0, rT0) (x, y) * A 0 (x, top 0) (lA, m0) * B 0 (y, m0) (lB, bot 0))) =
          ∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
            A 0 (x, top 0) (lA, m0) * B 0 (y, m0) (lB, bot 0) *
              (∑ rB0 : Bool, ∑ rT0 : Bool,
                twoRow n (Fin.tail B) (Fin.tail A) rT0 rB0 rB rA
                  (Fin.tail bot) (Fin.tail top) * R (rB0, rT0) (x, y)) := by
        simp only [Fintype.sum_bool]; ring
      have hL4 :
          (∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
            A 0 (x, top 0) (lA, m0) * B 0 (y, m0) (lB, bot 0) *
              (∑ rB0 : Bool, ∑ rT0 : Bool,
                twoRow n (Fin.tail B) (Fin.tail A) rT0 rB0 rB rA
                  (Fin.tail bot) (Fin.tail top) * R (rB0, rT0) (x, y))) =
          ∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
            A 0 (x, top 0) (lA, m0) * B 0 (y, m0) (lB, bot 0) *
              (∑ r1 : Bool, ∑ r2 : Bool, R (rA, rB) (r1, r2) *
                twoRow n (Fin.tail A) (Fin.tail B) x y r1 r2
                  (Fin.tail bot) (Fin.tail top)) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun m0 _ ↦ ?_
        congr 1
        exact ih _ _ hYBE_tail x y rA rB (Fin.tail bot) (Fin.tail top)
      have hL5 :
          (∑ x : Bool, ∑ y : Bool, ∑ m0 : Bool,
            A 0 (x, top 0) (lA, m0) * B 0 (y, m0) (lB, bot 0) *
              (∑ r1 : Bool, ∑ r2 : Bool, R (rA, rB) (r1, r2) *
                twoRow n (Fin.tail A) (Fin.tail B) x y r1 r2
                  (Fin.tail bot) (Fin.tail top))) =
          ∑ r1 : Bool, ∑ r2 : Bool, R (rA, rB) (r1, r2) *
            ∑ rT0 : Bool, ∑ rB0 : Bool, ∑ m0 : Bool,
              A 0 (rT0, top 0) (lA, m0) * B 0 (rB0, m0) (lB, bot 0) *
                twoRow n (Fin.tail A) (Fin.tail B) rT0 rB0 r1 r2
                  (Fin.tail bot) (Fin.tail top) := by
        simp only [Fintype.sum_bool]; ring
      exact hL1.trans (hL2.trans (hL3.trans (hL4.trans hL5)))

/-- Multi-row lattice partition function on `M × N` vertices (rows indexed `0 .. M-1` from top
to bottom, i.e., row `0` connects to `topBC` and row `M - 1` connects to `botBC`). -/
def rectPartition (M N : ℕ)
    (verts : Fin M → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Fin M → Bool) (botBC topBC : Fin N → Bool) : K :=
  match M with
  | 0 => if botBC = topBC then 1 else 0
  | m + 1 =>
      ∑ mid : Fin N → Bool,
        rowTransfer N (verts 0) (leftBC 0) (rightBC 0) mid topBC *
          rectPartition m N (fun i ↦ verts i.succ) (fun i ↦ leftBC i.succ)
            (fun i ↦ rightBC i.succ) botBC mid

@[simp]
theorem rectPartition_zero (N : ℕ)
    (verts : Fin 0 → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Fin 0 → Bool) (botBC topBC : Fin N → Bool) :
    rectPartition 0 N verts leftBC rightBC botBC topBC =
      if botBC = topBC then 1 else 0 := by rfl

@[simp]
theorem rectPartition_succ (m N : ℕ)
    (verts : Fin (m + 1) → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Fin (m + 1) → Bool) (botBC topBC : Fin N → Bool) :
    rectPartition (m + 1) N verts leftBC rightBC botBC topBC =
      ∑ mid : Fin N → Bool,
        rowTransfer N (verts 0) (leftBC 0) (rightBC 0) mid topBC *
          rectPartition m N (fun i ↦ verts i.succ) (fun i ↦ leftBC i.succ)
            (fun i ↦ rightBC i.succ) botBC mid := by rfl

theorem rectPartition_one (N : ℕ)
    (verts : Fin 1 → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Fin 1 → Bool) (botBC topBC : Fin N → Bool) :
    rectPartition 1 N verts leftBC rightBC botBC topBC =
      rowTransfer N (verts 0) (leftBC 0) (rightBC 0) botBC topBC := by
  simp [rectPartition_succ, rectPartition_zero]

private lemma rectPartition_cast {M₁ M₂ N : ℕ} (h : M₁ = M₂)
    (verts₁ : Fin M₁ → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (verts₂ : Fin M₂ → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (l₁ r₁ : Fin M₁ → Bool) (l₂ r₂ : Fin M₂ → Bool)
    (hv : ∀ i : Fin M₁, verts₁ i = verts₂ (Fin.cast h i))
    (hl : ∀ i : Fin M₁, l₁ i = l₂ (Fin.cast h i))
    (hr : ∀ i : Fin M₁, r₁ i = r₂ (Fin.cast h i))
    (botBC topBC : Fin N → Bool) :
    rectPartition M₁ N verts₁ l₁ r₁ botBC topBC =
      rectPartition M₂ N verts₂ l₂ r₂ botBC topBC := by
  subst h
  have hv' : verts₁ = verts₂ := funext fun i ↦ hv i
  have hl' : l₁ = l₂ := funext fun i ↦ hl i
  have hr' : r₁ = r₂ := funext fun i ↦ hr i
  subst hv' hl' hr'
  rfl

private lemma fin_append_cons {α : Type*} {m M₂ : ℕ} (f₁ : Fin (m + 1) → α) (f₂ : Fin M₂ → α)
    (i : Fin (m + 1 + M₂)) :
    Fin.append f₁ f₂ i =
      (Fin.cons (f₁ 0) (Fin.append (fun j : Fin m ↦ f₁ j.succ) f₂) : Fin (m + M₂ + 1) → α)
        (Fin.cast (Nat.succ_add m M₂) i) := by
  rcases i with ⟨val, hval⟩
  cases val with
  | zero =>
      have h1 : (⟨0, hval⟩ : Fin (m + 1 + M₂)) = Fin.castAdd M₂ 0 := rfl
      have h2 : Fin.cast (Nat.succ_add m M₂) ⟨0, hval⟩ = 0 := rfl
      rw [h2, Fin.cons_zero, h1, Fin.append_left]
  | succ k =>
      have h2 : Fin.cast (Nat.succ_add m M₂) ⟨k + 1, hval⟩ =
          (⟨k, by omega⟩ : Fin (m + M₂)).succ := rfl
      rw [h2, Fin.cons_succ]
      by_cases hkm : k < m
      · have h1 : (⟨k + 1, hval⟩ : Fin (m + 1 + M₂)) =
            Fin.castAdd M₂ ⟨k + 1, by omega⟩ := rfl
        have hj : (⟨k, by omega⟩ : Fin (m + M₂)) = Fin.castAdd M₂ ⟨k, hkm⟩ := rfl
        rw [h1, Fin.append_left, hj, Fin.append_left]
        rfl
      · have h1 : (⟨k + 1, hval⟩ : Fin (m + 1 + M₂)) =
            Fin.natAdd (m + 1) ⟨k - m, by omega⟩ := Fin.ext (by simp; omega)
        have hj : (⟨k, by omega⟩ : Fin (m + M₂)) =
            Fin.natAdd m ⟨k - m, by omega⟩ := Fin.ext (by simp; omega)
        rw [h1, Fin.append_right, hj, Fin.append_right]

/-- Splitting a vertical stack of `M₁ + M₂` rows over the intermediate vertical edge state. -/
theorem rectPartition_add (M₁ M₂ N : ℕ)
    (verts₁ : Fin M₁ → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (verts₂ : Fin M₂ → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (l₁ r₁ : Fin M₁ → Bool) (l₂ r₂ : Fin M₂ → Bool)
    (botBC topBC : Fin N → Bool) :
    rectPartition (M₁ + M₂) N
        (Fin.append verts₁ verts₂) (Fin.append l₁ l₂) (Fin.append r₁ r₂) botBC topBC =
      ∑ mid : Fin N → Bool,
        rectPartition M₁ N verts₁ l₁ r₁ mid topBC *
          rectPartition M₂ N verts₂ l₂ r₂ botBC mid := by
  induction M₁ generalizing topBC with
  | zero =>
      simp only [rectPartition_zero, ite_mul, one_mul, zero_mul]
      have hcast := rectPartition_cast (Nat.zero_add M₂)
        (Fin.append verts₁ verts₂) verts₂
        (Fin.append l₁ l₂) (Fin.append r₁ r₂)
        l₂ r₂
        (fun i ↦ by
          have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add M₂) i) := by ext; simp
          conv_lhs => rw [hi]
          exact Fin.append_right verts₁ verts₂ _)
        (fun i ↦ by
          have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add M₂) i) := by ext; simp
          conv_lhs => rw [hi]
          exact Fin.append_right l₁ l₂ _)
        (fun i ↦ by
          have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add M₂) i) := by ext; simp
          conv_lhs => rw [hi]
          exact Fin.append_right r₁ r₂ _)
        botBC topBC
      rw [hcast, Finset.sum_eq_single topBC]
      · simp
      · intro mid _ hmid; simp [hmid]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  | succ m ih =>
      have hcast := rectPartition_cast (Nat.succ_add m M₂)
        (Fin.append verts₁ verts₂)
        (Fin.cons (verts₁ 0) (Fin.append (fun i ↦ verts₁ i.succ) verts₂))
        (Fin.append l₁ l₂) (Fin.append r₁ r₂)
        (Fin.cons (l₁ 0) (Fin.append (fun i ↦ l₁ i.succ) l₂))
        (Fin.cons (r₁ 0) (Fin.append (fun i ↦ r₁ i.succ) r₂))
        (fin_append_cons verts₁ verts₂)
        (fin_append_cons l₁ l₂)
        (fin_append_cons r₁ r₂)
        botBC topBC
      rw [hcast, rectPartition_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ih, rectPartition_succ]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mid _ ↦ Finset.sum_congr rfl fun mid' _ ↦ by ring

/-- Convert a sequence of `k` column positions `x : Fin k → ℕ` (`1`-based indices in `{1, ..., N}`)
into a Boolean occupation vector `Fin N → Bool`. -/
def posIndicator (N : ℕ) {k : ℕ} (x : Fin k → ℕ) : Fin N → Bool :=
  fun j ↦ decide (∃ i : Fin k, x i = j.1 + 1)

@[simp]
theorem posIndicator_apply (N : ℕ) {k : ℕ} (x : Fin k → ℕ) (j : Fin N) :
    posIndicator N x j = decide (∃ i : Fin k, x i = j.1 + 1) := by rfl

/-- Rectangular partition function `G_{x/y}(U|V)` on an `M × N` lattice with zero left/right
boundary conditions, bottom entry positions `y`, and top exit positions `x` (`1`-based indices
in `{1, ..., N}`). -/
def partitionG (r α : K) {M N k : ℕ} (uRt : Fin N → K) (vRt : Fin M → K)
    (x y : Fin k → ℕ) : K :=
  rectPartition M N
    (fun i j ↦ lMatrix r α (uRt j / vRt i))
    (fun _ ↦ false) (fun _ ↦ false)
    (posIndicator N y) (posIndicator N x)

theorem partitionG_def (r α : K) {M N k : ℕ} (uRt : Fin N → K) (vRt : Fin M → K)
    (x y : Fin k → ℕ) :
    partitionG r α uRt vRt x y =
      rectPartition M N
        (fun i j ↦ lMatrix r α (uRt j / vRt i))
        (fun _ ↦ false) (fun _ ↦ false)
        (posIndicator N y) (posIndicator N x) := by rfl

/-- Auxiliary finite-width partition function for `F_x(U|Z)` on `k` rows and `N` columns. -/
def partitionFFinite (r α : K) {N k : ℕ} (uRt : Fin N → K) (zRt : Fin k → K)
    (x : Fin k → ℕ) : K :=
  rectPartition k N
    (fun i j ↦ lPrimeMatrix r α (uRt j / zRt i))
    (fun _ ↦ false) (fun _ ↦ true)
    (posIndicator N x) (fun _ ↦ false)

theorem partitionFFinite_def (r α : K) {N k : ℕ} (uRt : Fin N → K) (zRt : Fin k → K)
    (x : Fin k → ℕ) :
    partitionFFinite r α uRt zRt x =
      rectPartition k N
        (fun i j ↦ lPrimeMatrix r α (uRt j / zRt i))
        (fun _ ↦ false) (fun _ ↦ true)
        (posIndicator N x) (fun _ ↦ false) := by rfl

/-- Auxiliary finite-width partition function for `FT_y(U|Z)` on `k` rows and `N` columns. -/
def partitionFTFinite (r α : K) {N k : ℕ} (uRt : Fin N → K) (zRt : Fin k → K)
    (y : Fin k → ℕ) : K :=
  rectPartition k N
    (fun i j ↦ lPrimeMatrix r α (uRt j / zRt i))
    (fun _ ↦ true) (fun _ ↦ false)
    (fun _ ↦ false) (posIndicator N y)

theorem partitionFTFinite_def (r α : K) {N k : ℕ} (uRt : Fin N → K) (zRt : Fin k → K)
    (y : Fin k → ℕ) :
    partitionFTFinite r α uRt zRt y =
      rectPartition k N
        (fun i j ↦ lPrimeMatrix r α (uRt j / zRt i))
        (fun _ ↦ true) (fun _ ↦ false)
        (fun _ ↦ false) (posIndicator N y) := by rfl

/-- Right-infinite `F_x(U_+|Z)` evaluated with `uRt : ℕ → K` up to the column support of `x`. -/
def partitionF (r α : K) {k : ℕ} (uRt : ℕ → K) (zRt : Fin k → K)
    (x : Fin k → ℕ) : K :=
  let N := Finset.univ.sup x
  partitionFFinite r α (fun j : Fin N ↦ uRt (j.1 + 1)) zRt x

theorem partitionF_def (r α : K) {k : ℕ} (uRt : ℕ → K) (zRt : Fin k → K)
    (x : Fin k → ℕ) :
    partitionF r α uRt zRt x =
      let N := Finset.univ.sup x
      partitionFFinite r α (fun j : Fin N ↦ uRt (j.1 + 1)) zRt x := by rfl

/-- Strictly increasing position tuple `1 ≤ x₀ < x₁ < ... < x_{k-1}`. -/
def IsStrictPos {k : ℕ} (x : Fin k → ℕ) : Prop :=
  (∀ i, 1 ≤ x i) ∧ StrictMono x

@[simp]
theorem isStrictPos_iff {k : ℕ} (x : Fin k → ℕ) :
    IsStrictPos x ↔ (∀ i, 1 ≤ x i) ∧ StrictMono x := by rfl

/-- Bounded strictly increasing position tuple `1 ≤ x₀ < ... < x_{k-1} ≤ N`. -/
def IsBoundedPos (N : ℕ) {k : ℕ} (x : Fin k → ℕ) : Prop :=
  IsStrictPos x ∧ ∀ i, x i ≤ N

@[simp]
theorem isBoundedPos_iff (N : ℕ) {k : ℕ} (x : Fin k → ℕ) :
    IsBoundedPos N x ↔ ((∀ i, 1 ≤ x i) ∧ StrictMono x) ∧ ∀ i, x i ≤ N := by rfl

/-- `G_{x/y}(U|V)` with positive real `u, v` parameters cast to `ℂ`. -/
noncomputable def partitionGReal (r α : ℝ) {M N k : ℕ} (u : Fin N → ℝ) (v : Fin M → ℝ)
    (x y : Fin k → ℕ) : ℂ :=
  partitionG (r : ℂ) (α : ℂ) (fun j ↦ ((Real.sqrt (u j) : ℝ) : ℂ))
    (fun i ↦ ((Real.sqrt (v i) : ℝ) : ℂ)) x y

theorem partitionGReal_def (r α : ℝ) {M N k : ℕ} (u : Fin N → ℝ) (v : Fin M → ℝ)
    (x y : Fin k → ℕ) :
    partitionGReal r α u v x y =
      partitionG (r : ℂ) (α : ℂ) (fun j ↦ ((Real.sqrt (u j) : ℝ) : ℂ))
        (fun i ↦ ((Real.sqrt (v i) : ℝ) : ℂ)) x y := by rfl

/-- Homogeneous five-vertex `L`-matrix with weights `w₁ = 1, w₃ = 1, w₄ = 1, w₅ = w₆ = r`. -/
def lMatrixHom (r : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  sixVertexMatrix 1 0 1 1 r r

theorem lMatrixHom_def (r : K) : lMatrixHom r = sixVertexMatrix 1 0 1 1 r r := by rfl

/-- Homogeneous partition function `G_{x/y}^{hom}` on an `M × N` grid. -/
def partitionGHom (r : K) {M N k : ℕ} (x y : Fin k → ℕ) : K :=
  rectPartition M N
    (fun _ _ ↦ lMatrixHom r)
    (fun _ ↦ false) (fun _ ↦ false)
    (posIndicator N y) (posIndicator N x)

theorem partitionGHom_def (r : K) {M N k : ℕ} (x y : Fin k → ℕ) :
    partitionGHom r (M := M) (N := N) x y =
      rectPartition M N (fun _ _ ↦ lMatrixHom r)
        (fun _ ↦ false) (fun _ ↦ false)
        (posIndicator N y) (posIndicator N x) := by rfl

/-- `lMatrix` specializes to `lMatrixHom` at `α = 1`, `uRt = 1`, `vRt = 1` (for `1 - r² ≠ 0`). -/
theorem lMatrix_one_one {r : K} (hr1 : 1 - r ^ 2 ≠ 0) :
    lMatrix r (1 : K) 1 = lMatrixHom r := by
  rw [lMatrix_def, lMatrixHom_def]
  simp only [one_pow, weightW1_apply, weightW3_apply, weightW4_apply, weightW5_apply,
    mul_one, one_mul, div_one]
  have hw1 : (1 - r ^ 2) / (1 - r ^ 2) = (1 : K) := div_self hr1
  simp [hw1]

/-- `partitionG` specializes to `partitionGHom` at `α = 1`, `uRt = 1`, `vRt = 1`
(for `1 - r² ≠ 0`). -/
theorem partitionG_one_one {r : K} (hr1 : 1 - r ^ 2 ≠ 0) {M N k : ℕ} (x y : Fin k → ℕ) :
    partitionG r (1 : K) (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) x y =
      partitionGHom r (M := M) (N := N) x y := by
  simp [partitionG_def, partitionGHom_def, lMatrix_one_one hr1]

end PartitionFunctions

end Papers.arxiv_2606_22004

end
