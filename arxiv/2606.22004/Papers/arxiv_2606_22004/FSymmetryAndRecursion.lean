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

public import Papers.arxiv_2606_22004.Freezing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Asymmetric Five-Vertex Model: Permutation Symmetry and Specialization Recursions

This module proves permutation invariance in the spectral parameters `zRt` (`partitionF_perm_zRt`,
`partitionFFinite_perm_zRt`, `partitionFTFinite_perm_zRt`) via the Yang-Baxter zipper, and
establishes the specialization recursions of Lemma 2.3 (`thm:recursion`, `eq:recursion`) for
`partitionFFinite`, `partitionF`, and `partitionFTFinite`.

## Main declarations

* `Papers.arxiv_2606_22004.partitionFFinite_perm_zRt`,
  `Papers.arxiv_2606_22004.partitionF_perm_zRt`,
  `Papers.arxiv_2606_22004.partitionFTFinite_perm_zRt`: symmetry of `F` and `FT` in `zRt`.
* `Papers.arxiv_2606_22004.partitionFFinite_extend_right`: right-tail invariance for
  `partitionFFinite`.
* `Papers.arxiv_2606_22004.partitionFFinite_recursion`,
  `Papers.arxiv_2606_22004.partitionF_recursion`,
  `Papers.arxiv_2606_22004.partitionFTFinite_recursion`: Lemma 2.3 specialization recursions.

## Source correspondence

* `sections/two.tex` (lines 107-132): Lemma 2.3 (`thm:recursion`),
  `RL'L'` symmetry proof, and path splitting at `u_{x_1} = r^2 z_i`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators

section Symmetry

variable {K : Type*} [Field K]

private lemma twoRow_swap_lPrime {N : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) {zA zB : K} (hzA : zA ≠ 0) (hzB : zB ≠ 0)
    (lBC rBC : Bool) (bot top : Fin N → Bool) :
    ∑ mid : Fin N → Bool,
        rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zB)) lBC rBC mid top *
          rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zA)) lBC rBC bot mid =
      ∑ mid : Fin N → Bool,
        rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zA)) lBC rBC mid top *
          rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zB)) lBC rBC bot mid := by
  have hcol : ∀ b l1 l2 : Bool,
      rMatrix r α (zB / zA) (l1, l2) (b, b) = if l1 = b ∧ l2 = b then 1 else 0 := fun b l1 l2 ↦
    by rw [rMatrix_def]; cases b <;> cases l1 <;> cases l2 <;> simp
  have hrow : ∀ b r1 r2 : Bool,
      rMatrix r α (zB / zA) (b, b) (r1, r2) = if r1 = b ∧ r2 = b then 1 else 0 := fun b r1 r2 ↦
    by rw [rMatrix_def]; cases b <;> cases r1 <;> cases r2 <;> simp
  have hzip := twoRow_ybe_zipper N (rMatrix r α (zB / zA))
    (fun j ↦ lPrimeMatrix r α (uRt j / zA)) (fun j ↦ lPrimeMatrix r α (uRt j / zB))
    (fun j ↦ ybe_RLpLp hr1 hr0 hα (hu j) hzA hzB) lBC lBC rBC rBC bot top
  simp only [hcol, hrow, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Fintype.sum_bool] at hzip
  cases lBC <;> cases rBC <;> simpa using hzip

private lemma rectPartition_succ_two {N m : ℕ}
    (verts : Fin (m + 2) → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (l r : Bool) (botBC topBC : Fin N → Bool) :
    rectPartition (m + 2) N verts (fun _ ↦ l) (fun _ ↦ r) botBC topBC =
      ∑ mid1 : Fin N → Bool,
        (∑ mid0 : Fin N → Bool,
          rowTransfer N (verts 0) l r mid0 topBC * rowTransfer N (verts 1) l r mid1 mid0) *
          rectPartition m N (fun j ↦ verts j.succ.succ) (fun _ ↦ l) (fun _ ↦ r) botBC mid1 := by
  rw [rectPartition_succ]; simp_rw [rectPartition_succ, Finset.mul_sum, Fin.succ_zero_eq_one]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun mid1 _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

private lemma rectPartition_swap_adj {N m : ℕ} (i : Fin (m + 1))
    (verts : Fin (m + 2) → Fin N → Matrix (Bool × Bool) (Bool × Bool) K) (l r : Bool)
    (hswap : ∀ a b : Fin (m + 2), ∀ bot top : Fin N → Bool,
      ∑ mid : Fin N → Bool,
          rowTransfer N (verts a) l r mid top * rowTransfer N (verts b) l r bot mid =
        ∑ mid : Fin N → Bool,
          rowTransfer N (verts b) l r mid top * rowTransfer N (verts a) l r bot mid)
    (botBC topBC : Fin N → Bool) :
    rectPartition (m + 2) N (fun p ↦ verts (Equiv.swap i.castSucc i.succ p))
        (fun _ ↦ l) (fun _ ↦ r) botBC topBC =
      rectPartition (m + 2) N verts (fun _ ↦ l) (fun _ ↦ r) botBC topBC := by
  have hzero : ∀ {m'} (v : Fin (m' + 2) → Fin N → Matrix (Bool × Bool) (Bool × Bool) K),
      (∀ a b bot top,
        ∑ mid, rowTransfer N (v a) l r mid top * rowTransfer N (v b) l r bot mid =
        ∑ mid, rowTransfer N (v b) l r mid top * rowTransfer N (v a) l r bot mid) →
      ∀ top', rectPartition (m' + 2) N (fun p ↦ v (Equiv.swap (0 : Fin (m' + 2)) 1 p))
        (fun _ ↦ l) (fun _ ↦ r) botBC top' =
      rectPartition (m' + 2) N v (fun _ ↦ l) (fun _ ↦ r) botBC top' := fun {m'} v hs top' ↦ by
    rw [rectPartition_succ_two, rectPartition_succ_two]
    have ht : (fun j : Fin m' ↦ v (Equiv.swap (0 : Fin (m' + 2)) 1 j.succ.succ)) =
        fun j ↦ v j.succ.succ := by
      ext k; rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.ne_of_val_ne (by simp))]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ht]
    exact Finset.sum_congr rfl fun mid1 _ ↦ by rw [hs 1 0 mid1 top']
  induction m generalizing topBC with
  | zero => rw [Fin.eq_zero i]; exact hzero verts hswap topBC
  | succ n ih =>
      refine Fin.cases (hzero verts hswap topBC) (fun j ↦ ?_) i
      have h0 : Equiv.swap j.succ.castSucc j.succ.succ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero _).symm)
          (Fin.succ_ne_zero _).symm
      have hsucc : ∀ p : Fin (n + 2), Equiv.swap j.succ.castSucc j.succ.succ p.succ =
          (Equiv.swap j.castSucc j.succ p).succ := fun p ↦ by
        change Equiv.swap j.castSucc.succ j.succ.succ p.succ = _
        simp only [Equiv.swap_apply_def, Fin.succ_inj]; split_ifs <;> rfl
      rw [rectPartition_succ, rectPartition_succ]; simp_rw [h0, hsucc]
      exact Finset.sum_congr rfl fun mid _ ↦ congrArg _
        (ih j (fun p ↦ verts p.succ) (fun a b ↦ hswap a.succ b.succ) mid)

private lemma rectPartition_lPrime_perm_zRt {N k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) (lBC rBC : Bool) (bot top : Fin N → Bool)
    {zRt : Fin k → K} (hz : ∀ i, zRt i ≠ 0) (σ : Equiv.Perm (Fin k)) :
    rectPartition k N (fun i j ↦ lPrimeMatrix r α (uRt j / zRt (σ i)))
        (fun _ ↦ lBC) (fun _ ↦ rBC) bot top =
      rectPartition k N (fun i j ↦ lPrimeMatrix r α (uRt j / zRt i))
        (fun _ ↦ lBC) (fun _ ↦ rBC) bot top := by
  rcases k with _ | _ | m
  · simp [show σ = 1 from by ext a; exact Fin.elim0 a]
  · simp [show σ = 1 from by ext a; exact congrArg Fin.val ((Fin.eq_zero (σ a)).trans
      (Fin.eq_zero a).symm)]
  · have hmem : σ ∈ Submonoid.closure
        (Set.range fun i : Fin (m + 1) ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ (m + 1)]; trivial
    induction hmem using Submonoid.closure_induction generalizing zRt with
    | mem τ hτ =>
        rcases hτ with ⟨i, rfl⟩
        exact rectPartition_swap_adj i (fun p j ↦ lPrimeMatrix r α (uRt j / zRt p)) lBC rBC
          (fun a b ↦ twoRow_swap_lPrime hr1 hr0 hα hu (hz b) (hz a) lBC rBC) bot top
    | one => simp
    | mul σ₁ σ₂ _ _ ih₁ ih₂ =>
        change rectPartition (m + 2) N
            (fun i j ↦ lPrimeMatrix r α (uRt j / (zRt ∘ σ₁) (σ₂ i))) _ _ _ _ = _
        exact (ih₂ (zRt := zRt ∘ σ₁) (fun i ↦ hz (σ₁ i))).trans (ih₁ hz)

/-- `partitionFFinite` is invariant under arbitrary permutations of `zRt`. -/
theorem partitionFFinite_perm_zRt {N k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) {zRt : Fin k → K} (hz : ∀ i, zRt i ≠ 0)
    (σ : Equiv.Perm (Fin k)) (x : Fin k → ℕ) :
    partitionFFinite r α uRt (zRt ∘ σ) x = partitionFFinite r α uRt zRt x := by
  rw [partitionFFinite_def, partitionFFinite_def]
  exact rectPartition_lPrime_perm_zRt hr1 hr0 hα hu false true (posIndicator N x)
    (fun _ ↦ false) hz σ

/-- Swapping adjacent `zRt` parameters leaves `partitionFFinite` invariant. -/
theorem partitionFFinite_swap_zRt {N k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) {zRt : Fin (k + 2) → K} (hz : ∀ i, zRt i ≠ 0)
    (i : Fin (k + 1)) (x : Fin (k + 2) → ℕ) :
    partitionFFinite r α uRt (zRt ∘ Equiv.swap i.castSucc i.succ) x =
      partitionFFinite r α uRt zRt x :=
  partitionFFinite_perm_zRt hr1 hr0 hα hu hz (Equiv.swap i.castSucc i.succ) x

/-- `partitionF` is invariant under arbitrary permutations of `zRt`. -/
theorem partitionF_perm_zRt {k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : ℕ → K} (hu : ∀ n, 1 ≤ n → uRt n ≠ 0)
    {zRt : Fin k → K} (hz : ∀ i, zRt i ≠ 0) (σ : Equiv.Perm (Fin k)) (x : Fin k → ℕ) :
    partitionF r α uRt (zRt ∘ σ) x = partitionF r α uRt zRt x := by
  rw [partitionF_def, partitionF_def]
  exact partitionFFinite_perm_zRt hr1 hr0 hα (fun j ↦ hu _ (Nat.succ_pos j.1)) hz σ x

/-- Swapping adjacent `zRt` parameters leaves `partitionF` invariant. -/
theorem partitionF_swap_zRt {k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : ℕ → K} (hu : ∀ n, 1 ≤ n → uRt n ≠ 0)
    {zRt : Fin (k + 2) → K} (hz : ∀ i, zRt i ≠ 0) (i : Fin (k + 1)) (x : Fin (k + 2) → ℕ) :
    partitionF r α uRt (zRt ∘ Equiv.swap i.castSucc i.succ) x = partitionF r α uRt zRt x :=
  partitionF_perm_zRt hr1 hr0 hα hu hz (Equiv.swap i.castSucc i.succ) x

/-- `partitionFTFinite` is invariant under arbitrary permutations of `zRt`. -/
theorem partitionFTFinite_perm_zRt {N k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) {zRt : Fin k → K} (hz : ∀ i, zRt i ≠ 0)
    (σ : Equiv.Perm (Fin k)) (y : Fin k → ℕ) :
    partitionFTFinite r α uRt (zRt ∘ σ) y = partitionFTFinite r α uRt zRt y := by
  rw [partitionFTFinite_def, partitionFTFinite_def]
  exact rectPartition_lPrime_perm_zRt hr1 hr0 hα hu true false (fun _ ↦ false)
    (posIndicator N y) hz σ

/-- Swapping adjacent `zRt` parameters leaves `partitionFTFinite` invariant. -/
theorem partitionFTFinite_swap_zRt {N k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) {zRt : Fin (k + 2) → K} (hz : ∀ i, zRt i ≠ 0)
    (i : Fin (k + 1)) (y : Fin (k + 2) → ℕ) :
    partitionFTFinite r α uRt (zRt ∘ Equiv.swap i.castSucc i.succ) y =
      partitionFTFinite r α uRt zRt y :=
  partitionFTFinite_perm_zRt hr1 hr0 hα hu hz (Equiv.swap i.castSucc i.succ) y

end Symmetry

section Recursion

variable {K : Type*} [Field K]

/-- Entrywise expansion of `vertexEntry (lPrimeMatrix r α ζRt)`. -/
theorem vertexEntry_lPrime_eq (r α ζRt : K) (l b ri t : Bool) :
    vertexEntry (lPrimeMatrix r α ζRt) l b ri t =
      match (ri, t), (l, b) with
      | (false, false), (false, false) => weightW1 r α (ζRt ^ 2) / weightW4 α (ζRt ^ 2)
      | (false, true), (false, true) => weightW3 α (ζRt ^ 2) / weightW4 α (ζRt ^ 2)
      | (false, true), (true, false) => weightW5 r ζRt / weightW4 α (ζRt ^ 2)
      | (true, false), (false, true) => weightW5 r ζRt / weightW4 α (ζRt ^ 2)
      | (true, false), (true, false) => 1
      | _, _ => 0 := by
  rw [vertexEntry_apply, lPrimeMatrix_def, sixVertexMatrix_apply]
  cases ri <;> cases t <;> cases l <;> cases b <;> rfl

/-- Bounded position index satisfies `x a - 1 < N`. -/
theorem bounded_sub_lt {N k : ℕ} {x : Fin k → ℕ} (hx : IsBoundedPos N x) (a : Fin k) :
    x a - 1 < N := by
  have h := (isBoundedPos_iff N x).mp hx; have := h.1.1 a; have := h.2 a; omega

private lemma lPrime_w1_zero_of_sq {r α u z : K} (hz : z ≠ 0)
    {s : K} (hs : s = 1 ∨ s = -1) (hu : u = s * r * z) : weightW1 r α ((u / z) ^ 2) = 0 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
  rw [weightW1_apply, hu, mul_div_cancel_right₀ _ hz, mul_pow, hs2, one_mul, sub_self,
    mul_zero, zero_div]

private lemma lPrime_w1_ne_zero {r α u z : K} (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0)
    (hz : z ≠ 0) (hne : u ^ 2 ≠ r ^ 2 * z ^ 2) : weightW1 r α ((u / z) ^ 2) ≠ 0 := by
  rw [weightW1_apply]; refine div_ne_zero (mul_ne_zero hα fun h ↦ hne ?_) hr1
  rwa [div_pow, sub_eq_zero, div_eq_iff (pow_ne_zero 2 hz)] at h

private lemma lPrime_row_left_false_bonds {N : ℕ} {r α : K}
    (uRt : Fin N → K) (z : K) (bot top : Fin N → Bool) (h : Fin (N + 1) → Bool)
    (h0 : h 0 = false) (m : ℕ) (hbot : ∀ j : Fin N, j.1 < m → bot j = false)
    (hfac : ∀ j : Fin N, j.1 < m →
      vertexEntry (lPrimeMatrix r α (uRt j / z)) (h j.castSucc) (bot j) (h j.succ) (top j) ≠ 0) :
    ∀ t : ℕ, t ≤ m → ∀ ht : t < N + 1, h ⟨t, ht⟩ = false := by
  intro t ht; induction t with
  | zero => intro _; exact h0
  | succ k ih =>
      intro hk; have hf := hfac ⟨k, by omega⟩ (by simp; omega)
      change vertexEntry (lPrimeMatrix r α (uRt ⟨k, by omega⟩ / z)) (h ⟨k, by omega⟩)
        (bot ⟨k, by omega⟩) (h ⟨k + 1, hk⟩) (top ⟨k, by omega⟩) ≠ 0 at hf
      rw [ih (by omega) (by omega), hbot ⟨k, by omega⟩ (by simp; omega)] at hf
      rcases hv : h ⟨k + 1, hk⟩ with _ | _
      · rfl
      · exfalso; rw [hv, vertexEntry_lPrime_eq] at hf; cases top ⟨k, by omega⟩ <;> simp at hf

private lemma lPrime_row_right_true_bonds {N : ℕ} {r α : K}
    (uRt : Fin N → K) (z : K) (bot top : Fin N → Bool) (h : Fin (N + 1) → Bool)
    (m : ℕ) (hm_lt : m < N + 1) (hm : h ⟨m, hm_lt⟩ = true)
    (htop : ∀ j : Fin N, m ≤ j.1 → top j = false)
    (hfac : ∀ j : Fin N, m ≤ j.1 →
      vertexEntry (lPrimeMatrix r α (uRt j / z)) (h j.castSucc) (bot j) (h j.succ) (top j) ≠ 0) :
    ∀ t : ℕ, m ≤ t → ∀ ht : t < N + 1, h ⟨t, ht⟩ = true := by
  intro t ht; induction t with
  | zero => intro _; obtain rfl : m = 0 := Nat.le_zero.mp ht; exact hm
  | succ k ih =>
      intro hk; rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · exact hm
      · have hf := hfac ⟨k, by omega⟩ (by simp; omega)
        change vertexEntry (lPrimeMatrix r α (uRt ⟨k, by omega⟩ / z)) (h ⟨k, by omega⟩)
          (bot ⟨k, by omega⟩) (h ⟨k + 1, hk⟩) (top ⟨k, by omega⟩) ≠ 0 at hf
        rw [ih (by omega) (by omega), htop ⟨k, by omega⟩ (by simp; omega)] at hf
        rcases hr : h ⟨k + 1, hk⟩ with _ | _
        · exfalso; rw [hr, vertexEntry_lPrime_eq] at hf; cases bot ⟨k, by omega⟩ <;> simp at hf
        · rfl

private lemma rowTransfer_lPrime_left_false_eq_zero {N : ℕ} {r α : K}
    (uRt : Fin N → K) (z : K) (rightBC : Bool) (bot top : Fin N → Bool)
    (m : ℕ) (hbot : ∀ j : Fin N, j.1 < m → bot j = false)
    (htop : ∃ j : Fin N, j.1 < m ∧ top j = true) :
    rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / z)) false rightBC bot top = 0 := by
  rw [rowTransfer_def]; refine Finset.sum_eq_zero fun h _ ↦ ?_
  split_ifs with hbc
  · by_contra hprod
    have hfac : ∀ j : Fin N, vertexEntry (lPrimeMatrix r α (uRt j / z))
        (h j.castSucc) (bot j) (h j.succ) (top j) ≠ 0 :=
      fun j hj0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj0)
    have hleft := lPrime_row_left_false_bonds uRt z bot top h hbc.1 m hbot (fun j _ ↦ hfac j)
    rcases htop with ⟨j, hj, hjt⟩; have hf := hfac j
    change vertexEntry (lPrimeMatrix r α (uRt j / z)) (h ⟨j.1, by omega⟩)
      (bot j) (h j.succ) (top j) ≠ 0 at hf
    rw [hleft j.1 hj.le (by omega), hbot j hj, hjt, vertexEntry_lPrime_eq] at hf
    cases h j.succ <;> simp at hf
  · rfl

private lemma rectPartition_lPrime_left_false_eq_zero {N : ℕ} {r α : K}
    (uRt : Fin N → K) (k : ℕ) (z : Fin k → K) (bot top : Fin N → Bool)
    (m : ℕ) (hbot : ∀ j : Fin N, j.1 < m → bot j = false)
    (htop : ∃ j : Fin N, j.1 < m ∧ top j = true) :
    rectPartition k N (fun i j ↦ lPrimeMatrix r α (uRt j / z i))
        (fun _ ↦ false) (fun _ ↦ true) bot top = 0 := by
  induction k generalizing top with
  | zero =>
      rw [rectPartition_zero]; refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
      rcases htop with ⟨j, hj, hjt⟩
      have hbt := congrFun h j; rw [hbot j hj, hjt] at hbt; exact Bool.false_ne_true hbt
  | succ n ih =>
      rw [rectPartition_succ]; refine Finset.sum_eq_zero fun mid _ ↦ ?_
      by_cases hmid : ∃ j : Fin N, j.1 < m ∧ mid j = true
      · rw [ih (fun i ↦ z i.succ) mid hmid, mul_zero]
      · exact (rowTransfer_lPrime_left_false_eq_zero uRt (z 0) true mid top m
          (fun j hj ↦ Bool.eq_false_iff.mpr fun ht ↦ hmid ⟨j, hj, ht⟩) htop).symm ▸ zero_mul _

private lemma rowTransfer_lPrime_snoc_bot_false {N : ℕ} {r α : K}
    (uRt : Fin (N + 1) → K) (z : K) (leftBC : Bool) (bot top : Fin (N + 1) → Bool)
    (hbot : bot (Fin.last N) = false) :
    rowTransfer (N + 1) (fun j ↦ lPrimeMatrix r α (uRt j / z)) leftBC true bot top =
      if top (Fin.last N) = false then
        rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j.castSucc / z)) leftBC true
          (fun j ↦ bot j.castSucc) (fun j ↦ top j.castSucc)
      else 0 := by
  rw [rowTransfer_snoc, Fintype.sum_bool]
  cases ht : top (Fin.last N) <;>
    simp [hbot, vertexEntry_apply, lPrimeMatrix_def, sixVertexMatrix_apply]

private lemma rectPartition_lPrime_snoc_bot_false {N m : ℕ} (r α : K)
    (uRt : Fin (N + 1) → K) (z : Fin m → K) (bot top : Fin (N + 1) → Bool)
    (hbot : bot (Fin.last N) = false) :
    rectPartition m (N + 1) (fun i j ↦ lPrimeMatrix r α (uRt j / z i))
        (fun _ ↦ false) (fun _ ↦ true) bot top =
      if top (Fin.last N) = false then
        rectPartition m N (fun i j ↦ lPrimeMatrix r α (uRt j.castSucc / z i))
          (fun _ ↦ false) (fun _ ↦ true) (fun j ↦ bot j.castSucc) (fun j ↦ top j.castSucc)
      else 0 := by
  induction m generalizing top with
  | zero =>
      simp only [rectPartition_zero]
      by_cases ht : top (Fin.last N) = false
      · simp only [ht, ↓reduceIte]
        by_cases hcs : (fun j : Fin N ↦ bot j.castSucc) = (fun j : Fin N ↦ top j.castSucc)
        · have hbt : bot = top :=
            funext (Fin.lastCases (by rw [hbot, ht]) (fun j ↦ congrFun hcs j))
          simp [hbt]
        · have hbt : bot ≠ top := fun h ↦ hcs (funext fun j ↦ congrFun h j.castSucc)
          simp [hbt, hcs]
      · have hbt : bot ≠ top := fun h ↦ ht (by rw [← h, hbot])
        simp [ht, hbt]
  | succ n ih =>
      let eMid : (Fin (N + 1) → Bool) ≃ (Fin N → Bool) × Bool :=
        ⟨fun f ↦ (fun j ↦ f j.castSucc, f (Fin.last N)), fun p ↦ Fin.snoc p.1 p.2,
         fun f ↦ by ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i,
         fun p ↦ by ext <;> simp⟩
      rw [rectPartition_succ, Fintype.sum_equiv eMid _ (fun p ↦
          rowTransfer (N + 1) (fun j ↦ lPrimeMatrix r α (uRt j / z 0)) false true
            (Fin.snoc p.1 p.2) top *
          rectPartition n (N + 1) (fun i j ↦ lPrimeMatrix r α (uRt j / z i.succ))
            (fun _ ↦ false) (fun _ ↦ true) bot (Fin.snoc p.1 p.2))
        (fun f ↦ by have hf : Fin.snoc (eMid f).1 (eMid f).2 = f := eMid.left_inv f; rw [hf]),
        Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ih (fun i ↦ z i.succ), Fin.snoc_last, Bool.true_eq_false,
        ↓reduceIte, mul_zero, zero_add]
      have hsn : ∀ mid' : Fin N → Bool,
          (fun j : Fin N ↦ (Fin.snoc mid' false : Fin (N + 1) → Bool) j.castSucc) = mid' :=
        fun mid' ↦ by ext j; simp
      by_cases htop : top (Fin.last N) = false
      · simp only [htop, ↓reduceIte, rectPartition_succ]
        refine Finset.sum_congr rfl fun mid' _ ↦ ?_
        rw [rowTransfer_lPrime_snoc_bot_false uRt (z 0) false (Fin.snoc mid' false) top
          (by simp), ite_eq_left_iff.mpr fun h ↦ absurd htop h, hsn mid']
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htop]
        refine Finset.sum_eq_zero fun mid' _ ↦ ?_
        rw [rowTransfer_lPrime_snoc_bot_false uRt (z 0) false (Fin.snoc mid' false) top
          (by simp), ite_eq_right_iff.mpr fun h ↦ absurd h htop, zero_mul]

/-- Adding extra empty columns on the right leaves `partitionFFinite` unchanged. -/
theorem partitionFFinite_extend_right {N₁ N₂ k : ℕ} {r α : K}
    (hN : N₁ ≤ N₂) (uRt₁ : Fin N₁ → K) (uRt₂ : Fin N₂ → K)
    (hu : ∀ j : Fin N₁, uRt₂ (Fin.castLE hN j) = uRt₁ j)
    (zRt : Fin k → K) (x : Fin k → ℕ) (hx : ∀ i, x i ≤ N₁) :
    partitionFFinite r α uRt₂ zRt x = partitionFFinite r α uRt₁ zRt x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction d with
  | zero => exact congrArg (fun f ↦ partitionFFinite r α f zRt x) (funext fun j ↦ hu j)
  | succ m ih =>
      have hstep : partitionFFinite r α uRt₂ zRt x =
          partitionFFinite r α (fun j : Fin (N₁ + m) ↦ uRt₂ j.castSucc) zRt x := by
        rw [partitionFFinite_def, partitionFFinite_def]
        have hlast : posIndicator (N₁ + m + 1) x (Fin.last (N₁ + m)) = false := by
          simp only [posIndicator_apply, Fin.val_last, decide_eq_false_iff_not, not_exists]
          intro i hi; have := hx i; omega
        have hcast := rectPartition_lPrime_snoc_bot_false r α (N := N₁ + m) uRt₂ zRt
          (posIndicator (N₁ + m + 1) x) (fun _ ↦ false) hlast
        have hcs : (fun j : Fin (N₁ + m) ↦ posIndicator (N₁ + m + 1) x j.castSucc) =
            posIndicator (N₁ + m) x := by ext j; simp [posIndicator_apply]
        have htop_f : (fun _ : Fin (N₁ + m + 1) ↦ false) (Fin.last (N₁ + m)) = false := rfl
        have hres : rectPartition k (N₁ + m + 1) (fun i j ↦ lPrimeMatrix r α (uRt₂ j / zRt i))
            (fun _ ↦ false) (fun _ ↦ true) (posIndicator (N₁ + m + 1) x) (fun _ ↦ false) =
            rectPartition k (N₁ + m) (fun i j ↦ lPrimeMatrix r α (uRt₂ j.castSucc / zRt i))
              (fun _ ↦ false) (fun _ ↦ true) (posIndicator (N₁ + m) x) (fun _ ↦ false) := by
          rw [hcast, ite_eq_left_iff.mpr fun h ↦ absurd htop_f h, hcs]
        exact hres
      rw [hstep]; exact ih (Nat.le_add_right N₁ m) _ (fun j ↦ hu j)

private lemma rowTransfer_lPrime_top_false_w1_zero {N : ℕ} {r α : K}
    (uRt : Fin N → K) {z s : K} (hz : z ≠ 0) (hs : s = 1 ∨ s = -1)
    (j₀ : Fin N) (hu0 : uRt j₀ = s * r * z) (bot : Fin N → Bool)
    (hbotL : ∀ j : Fin N, j < j₀ → bot j = false) (hne : bot ≠ fun j ↦ decide (j = j₀)) :
    rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / z)) false true bot (fun _ ↦ false) = 0 := by
  rw [rowTransfer_def]; refine Finset.sum_eq_zero fun h _ ↦ ?_
  split_ifs with hbc
  · by_contra hprod
    have hfac : ∀ j : Fin N, vertexEntry (lPrimeMatrix r α (uRt j / z))
        (h j.castSucc) (bot j) (h j.succ) false ≠ 0 :=
      fun j hj0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj0)
    have hleft := lPrime_row_left_false_bonds uRt z bot (fun _ ↦ false) h hbc.1 j₀.1
      (fun j hj ↦ hbotL j (Fin.lt_def.mpr hj)) (fun j _ ↦ hfac j)
    have hj0_left : h j₀.castSucc = false := hleft j₀.1 le_rfl (by omega)
    have hw0 := lPrime_w1_zero_of_sq (r := r) (α := α) hz hs hu0
    have hbot_j0 : bot j₀ = true := by
      have hf := hfac j₀; rw [hj0_left] at hf
      rcases hb : bot j₀ with _ | _
      · exfalso; rw [hb, vertexEntry_lPrime_eq] at hf
        cases hr : h j₀.succ with
        | false => rw [hr, hw0, zero_div] at hf; exact hf rfl
        | true => rw [hr] at hf; exact hf rfl
      · rfl
    have hj0_succ : h j₀.succ = true := by
      have hf := hfac j₀; rw [hj0_left, hbot_j0] at hf
      rcases hr : h j₀.succ with _ | _
      · exact absurd (by rw [hr, vertexEntry_lPrime_eq]) hf
      · rfl
    have hright := lPrime_row_right_true_bonds uRt z bot (fun _ ↦ false) h (j₀.1 + 1)
      (by omega) hj0_succ (fun _ _ ↦ rfl) (fun j _ ↦ hfac j)
    apply hne; ext j; rcases lt_trichotomy j j₀ with hlt | rfl | hgt
    · rw [hbotL j hlt]; simp [hlt.ne]
    · simp [hbot_j0]
    · have hf := hfac j
      have hrj : h j.castSucc = true := hright j.1 (Fin.lt_def.mp hgt) (by omega)
      rw [hrj] at hf
      rcases hb : bot j with _ | _
      · simp [hgt.ne']
      · exfalso; rw [hb, vertexEntry_lPrime_eq] at hf; cases h j.succ <;> simp at hf
  · rfl

private lemma rowTransfer_lPrime_col_true_eq {N : ℕ} {r α : K}
    (uRt : Fin N → K) (z : K) (j₀ : Fin N) (hw1 : weightW1 r α ((uRt j₀ / z) ^ 2) ≠ 0)
    (bot' top' : Fin N → Bool) (hbot : ∀ j : Fin N, j ≤ j₀ → bot' j = false)
    (htop : ∀ j : Fin N, j ≤ j₀ → top' j = false) :
    rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / z)) false true
        (Function.update bot' j₀ true) (Function.update top' j₀ true) =
      (weightW3 α ((uRt j₀ / z) ^ 2) / weightW1 r α ((uRt j₀ / z) ^ 2)) *
        rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / z)) false true bot' top' := by
  rw [rowTransfer_def, rowTransfer_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_; split_ifs with hbc
  · by_cases hl : ∀ j : Fin N, j.1 < j₀.1 →
        vertexEntry (lPrimeMatrix r α (uRt j / z)) (h j.castSucc) (bot' j) (h j.succ) (top' j) ≠ 0
    · have hj0_left : h j₀.castSucc = false := lPrime_row_left_false_bonds uRt z bot' top' h hbc.1
        j₀.1 (fun j hj ↦ hbot j (Fin.le_def.mpr hj.le)) hl j₀.1 le_rfl (by omega)
      rcases hj0_right : h j₀.succ with _ | _
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hrest : (∏ i ∈ Finset.univ.erase j₀, vertexEntry (lPrimeMatrix r α (uRt i / z))
            (h i.castSucc) (Function.update bot' j₀ true i) (h i.succ)
            (Function.update top' j₀ true i)) =
            ∏ i ∈ Finset.univ.erase j₀, vertexEntry (lPrimeMatrix r α (uRt i / z))
              (h i.castSucc) (bot' i) (h i.succ) (top' i) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
        rw [hrest, hj0_left, hj0_right]
        simp only [Function.update_self, hbot j₀ le_rfl, htop j₀ le_rfl, vertexEntry_lPrime_eq]
        rw [← mul_assoc, div_mul_div_cancel₀ hw1]
      · have hL0 : (∏ i : Fin N, vertexEntry (lPrimeMatrix r α (uRt i / z)) (h i.castSucc)
            (Function.update bot' j₀ true i) (h i.succ) (Function.update top' j₀ true i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by
            simp [hj0_left, hj0_right, lPrimeMatrix_def, sixVertexMatrix_apply])
        have hR0 : (∏ i : Fin N, vertexEntry (lPrimeMatrix r α (uRt i / z)) (h i.castSucc)
            (bot' i) (h i.succ) (top' i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by
            simp [hj0_left, hj0_right, hbot j₀ le_rfl, htop j₀ le_rfl,
              lPrimeMatrix_def, sixVertexMatrix_apply])
        rw [hL0, hR0, mul_zero]
    · push Not at hl; rcases hl with ⟨j, hjlt, hjz⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [Fin.ne_of_val_ne hjlt.ne] using hjz),
        Finset.prod_eq_zero (Finset.mem_univ j) hjz, mul_zero]
  · simp

private lemma rectPartition_lPrime_col_true_eq {N m : ℕ} {r α : K}
    (uRt : Fin N → K) (j₀ : Fin N) (z' : Fin m → K)
    (hw1 : ∀ i : Fin m, weightW1 r α ((uRt j₀ / z' i) ^ 2) ≠ 0)
    (bot' top' : Fin N → Bool) (hbot : ∀ j : Fin N, j ≤ j₀ → bot' j = false)
    (htop : ∀ j : Fin N, j ≤ j₀ → top' j = false) :
    rectPartition m N (fun i j ↦ lPrimeMatrix r α (uRt j / z' i))
        (fun _ ↦ false) (fun _ ↦ true)
        (Function.update bot' j₀ true) (Function.update top' j₀ true) =
      (∏ i : Fin m, weightW3 α ((uRt j₀ / z' i) ^ 2) / weightW1 r α ((uRt j₀ / z' i) ^ 2)) *
        rectPartition m N (fun i j ↦ lPrimeMatrix r α (uRt j / z' i))
          (fun _ ↦ false) (fun _ ↦ true) bot' top' := by
  induction m generalizing top' with
  | zero =>
      simp only [rectPartition_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      by_cases h : bot' = top'
      · simp [h]
      · have hne : Function.update bot' j₀ true ≠ Function.update top' j₀ true := fun hup ↦ h <| by
          ext j; by_cases hj : j = j₀
          · subst hj; rw [hbot j le_rfl, htop j le_rfl]
          · simpa [hj] using congrFun hup j
        simp [h, hne]
  | succ n ih =>
      let eFlip : (Fin N → Bool) ≃ (Fin N → Bool) :=
        ⟨fun f ↦ Function.update f j₀ (!f j₀), fun f ↦ Function.update f j₀ (!f j₀),
         fun f ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj],
         fun f ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj]⟩
      rw [rectPartition_succ, rectPartition_succ, Fin.prod_univ_succ, Finset.mul_sum]
      refine Fintype.sum_equiv eFlip _ _ fun mid ↦ ?_
      have hbot1 : ∀ j : Fin N, j.1 < j₀.1 → Function.update bot' j₀ true j = false :=
        fun j hj ↦ by simp [Fin.ne_of_val_ne (Nat.ne_of_lt hj), hbot j (Fin.le_def.mpr hj.le)]
      rcases hm : mid j₀ with _ | _
      · have hR : rectPartition n N (fun i j ↦ lPrimeMatrix r α (uRt j / z' i.succ))
            (fun _ ↦ false) (fun _ ↦ true) bot' (eFlip mid) = 0 :=
          rectPartition_lPrime_left_false_eq_zero uRt n (fun i ↦ z' i.succ) bot' (eFlip mid)
            (j₀.1 + 1) (fun j hj ↦ hbot j (Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)))
            ⟨j₀, by simp, by simp [eFlip, hm]⟩
        by_cases hlt : ∃ j : Fin N, j.1 < j₀.1 ∧ mid j = true
        · rw [rectPartition_lPrime_left_false_eq_zero uRt n (fun i ↦ z' i.succ)
            (Function.update bot' j₀ true) mid j₀.1 hbot1 hlt, hR, mul_zero, mul_zero, mul_zero]
        · have hle : ∀ j : Fin N, j.1 < j₀.1 + 1 → mid j = false := fun j hj ↦
            (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
              (fun hj1 ↦ Bool.eq_false_iff.mpr fun ht ↦ hlt ⟨j, hj1, ht⟩)
              (fun hj1 ↦ (Fin.ext hj1).symm ▸ hm)
          rw [rowTransfer_lPrime_left_false_eq_zero uRt (z' 0) true mid
            (Function.update top' j₀ true) (j₀.1 + 1) hle ⟨j₀, by simp, by simp⟩, hR, zero_mul,
            mul_zero, mul_zero]
      · have hmid_upd : Function.update (eFlip mid) j₀ true = mid := by
          ext j; by_cases hj : j = j₀ <;> simp [eFlip, hj, hm]
        by_cases hlt : ∃ j : Fin N, j.1 < j₀.1 ∧ (eFlip mid) j = true
        · rcases hlt with ⟨j, hj, hmj⟩
          have hne : j ≠ j₀ := Fin.ne_of_val_ne (Nat.ne_of_lt hj)
          have hmj' : mid j = true := by simpa [eFlip, hne] using hmj
          rw [rectPartition_lPrime_left_false_eq_zero uRt n (fun i ↦ z' i.succ)
            (Function.update bot' j₀ true) mid j₀.1 hbot1 ⟨j, hj, hmj'⟩,
            rectPartition_lPrime_left_false_eq_zero uRt n (fun i ↦ z' i.succ) bot' (eFlip mid) j₀.1
            (fun j hj ↦ hbot j (Fin.le_def.mpr hj.le)) ⟨j, hj, hmj⟩, mul_zero, mul_zero, mul_zero]
        · have hmid_le : ∀ j : Fin N, j ≤ j₀ → (eFlip mid) j = false := fun j hj ↦
            (Fin.lt_or_eq_of_le hj).elim
              (fun hjlt ↦ Bool.eq_false_iff.mpr fun ht ↦ hlt ⟨j, Fin.lt_def.mp hjlt, ht⟩)
              (fun hjeq ↦ by subst hjeq; simp [eFlip, hm])
          conv_lhs => rw [← hmid_upd]
          rw [rowTransfer_lPrime_col_true_eq uRt (z' 0) j₀ (hw1 0) (eFlip mid) top' hmid_le htop,
            ih (fun i ↦ z' i.succ) (fun i ↦ hw1 i.succ) (eFlip mid) hmid_le]; ring

private lemma prod_succAbove_filter {m : ℕ} (i : Fin (m + 1)) (f : Fin (m + 1) → K) :
    (∏ j : Fin m, f (i.succAbove j)) = ∏ j : Fin (m + 1) with j ≠ i, f j := by
  refine Finset.prod_bij (fun j _ ↦ i.succAbove j) (fun j _ ↦ by simp [Fin.succAbove_ne])
    (fun _ _ _ _ hab ↦ i.succAbove_right_injective hab) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj; exact ⟨j', Finset.mem_univ _, rfl⟩

private lemma posIndicator_eq_update_tail {N m : ℕ} (x : Fin (m + 1) → ℕ)
    {j₀ : Fin N} (hj₀ : j₀.1 + 1 = x 0) :
    posIndicator N x = Function.update (posIndicator N (Fin.tail x)) j₀ true := by
  ext j; by_cases hj : j = j₀
  · subst hj; simp only [posIndicator_apply, Function.update_self, decide_eq_true_eq]
    exact ⟨0, hj₀.symm⟩
  · have hne : j.1 + 1 ≠ x 0 := fun h ↦ hj (Fin.ext (by omega))
    simp only [Function.update_of_ne hj, posIndicator_apply]
    exact decide_eq_decide.mpr
      ⟨fun ⟨i, hi⟩ ↦ Fin.cases (fun h0 ↦ absurd h0.symm hne) (fun i' hi' ↦ ⟨i', hi'⟩) i hi,
       fun ⟨i', hi'⟩ ↦ ⟨i'.succ, hi'⟩⟩

private lemma partitionFFinite_recursion_zero {N m : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {zRt : Fin (m + 1) → K} (hz : ∀ j, zRt j ≠ 0)
    (hz_ne : ∀ j : Fin (m + 1), j ≠ 0 → zRt j ^ 2 ≠ zRt 0 ^ 2)
    (uRt : Fin N → K) {x : Fin (m + 1) → ℕ} (hx : IsBoundedPos N x)
    {s : K} (hs : s = 1 ∨ s = -1) (hu0 : uRt ⟨x 0 - 1, bounded_sub_lt hx 0⟩ = s * r * zRt 0) :
    partitionFFinite r α uRt zRt x =
      (∏ j : Fin m,
          weightW3 α ((uRt ⟨x 0 - 1, bounded_sub_lt hx 0⟩ / zRt j.succ) ^ 2) /
          weightW1 r α ((uRt ⟨x 0 - 1, bounded_sub_lt hx 0⟩ / zRt j.succ) ^ 2)) *
        partitionFFinite r α uRt (fun _ : Fin 1 ↦ zRt 0) (fun _ ↦ x 0) *
        partitionFFinite r α uRt (Fin.tail zRt) (Fin.tail x) := by
  have hx' := (isBoundedPos_iff N x).mp hx
  let j₀ : Fin N := ⟨x 0 - 1, bounded_sub_lt hx 0⟩
  have hj₀ : j₀.1 + 1 = x 0 := by have := hx'.1.1 0; simp [j₀]; omega
  let mid₀ : Fin N → Bool := fun j ↦ decide (j = j₀)
  have hmid₀_eq : mid₀ = posIndicator N (fun _ : Fin 1 ↦ x 0) := by
    ext j; simp [mid₀, posIndicator_apply]; omega
  rw [partitionFFinite_def, partitionFFinite_def, partitionFFinite_def, rectPartition_succ,
    Finset.sum_eq_single mid₀]
  · have hrow1 : rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt 0)) false true
        mid₀ (fun _ ↦ false) =
        rectPartition 1 N (fun i j ↦ lPrimeMatrix r α (uRt j / (fun _ : Fin 1 ↦ zRt 0) i))
          (fun _ ↦ false) (fun _ ↦ true) (posIndicator N (fun _ : Fin 1 ↦ x 0))
          (fun _ ↦ false) := by rw [rectPartition_one, hmid₀_eq]
    have hw1 : ∀ j : Fin m, weightW1 r α ((uRt j₀ / zRt j.succ) ^ 2) ≠ 0 := fun j ↦ by
      refine lPrime_w1_ne_zero hr1 hα (hz j.succ) fun heq ↦ hz_ne j.succ (Fin.succ_ne_zero j) ?_
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
      rw [hu0] at heq
      have heq' : s ^ 2 * r ^ 2 * zRt 0 ^ 2 = r ^ 2 * zRt j.succ ^ 2 := by rw [← heq]; ring
      rw [hs2, one_mul] at heq'; exact mul_left_cancel₀ (pow_ne_zero 2 hr0) heq'.symm
    have hmid₀_upd : mid₀ = Function.update (fun _ : Fin N ↦ false) j₀ true := by
      ext j; by_cases hj : j = j₀ <;> simp [mid₀, hj]
    have htail_le : ∀ j : Fin N, j ≤ j₀ → posIndicator N (Fin.tail x) j = false := fun j hj ↦ by
      simp only [posIndicator_apply, decide_eq_false_iff_not, not_exists]; intro i hi
      have h1 := hx'.1.2 (Fin.succ_pos i); have h2 := Fin.le_def.mp hj
      dsimp only [Fin.tail] at hi; omega
    have hrec2 : rectPartition m N (fun i j ↦ lPrimeMatrix r α (uRt j / zRt i.succ))
        (fun _ ↦ false) (fun _ ↦ true) (posIndicator N x) mid₀ =
        (∏ j : Fin m, weightW3 α ((uRt j₀ / zRt j.succ) ^ 2) /
          weightW1 r α ((uRt j₀ / zRt j.succ) ^ 2)) *
        rectPartition m N (fun i j ↦ lPrimeMatrix r α (uRt j / Fin.tail zRt i))
          (fun _ ↦ false) (fun _ ↦ true) (posIndicator N (Fin.tail x)) (fun _ ↦ false) := by
      rw [posIndicator_eq_update_tail x hj₀, hmid₀_upd]
      exact rectPartition_lPrime_col_true_eq uRt j₀ (Fin.tail zRt) hw1
        (posIndicator N (Fin.tail x)) (fun _ ↦ false) htail_le (fun _ _ ↦ rfl)
    rw [hrow1, hrec2]; dsimp only [j₀]; ring
  · intro mid _ hne
    have hlt_false : ∀ j : Fin N, j < j₀ → posIndicator N x j = false := fun j hj ↦ by
      simp only [posIndicator_apply, decide_eq_false_iff_not, not_exists]; intro i hi
      have h1 := hx'.1.2.monotone (Fin.zero_le i); have h2 := Fin.lt_def.mp hj; omega
    by_cases hlt : ∃ j : Fin N, j.1 < j₀.1 ∧ mid j = true
    · rw [rectPartition_lPrime_left_false_eq_zero uRt m (fun i ↦ zRt i.succ) (posIndicator N x) mid
        j₀.1 (fun j hj ↦ hlt_false j (Fin.lt_def.mpr hj)) hlt, mul_zero]
    · rw [rowTransfer_lPrime_top_false_w1_zero uRt (hz 0) hs j₀ hu0 mid
        (fun j hj ↦ Bool.eq_false_iff.mpr fun ht ↦ hlt ⟨j, Fin.lt_def.mp hj, ht⟩) hne, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Lemma 2.3 (`thm:recursion`, `eq:recursion`) for `partitionFFinite`**: specialization at
`uRt ⟨x 0 - 1, _⟩ = ± r * zRt i` for arbitrary `i : Fin (m + 1)`. -/
theorem partitionFFinite_recursion {N m : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) {zRt : Fin (m + 1) → K} (hz : ∀ j, zRt j ≠ 0)
    (i : Fin (m + 1)) (hz_ne : ∀ j : Fin (m + 1), j ≠ i → zRt j ^ 2 ≠ zRt i ^ 2)
    {x : Fin (m + 1) → ℕ} (hx : IsBoundedPos N x) {s : K} (hs : s = 1 ∨ s = -1)
    (hu0 : uRt ⟨x 0 - 1, bounded_sub_lt hx 0⟩ = s * r * zRt i) :
    partitionFFinite r α uRt zRt x =
      (∏ j : Fin (m + 1) with j ≠ i,
          weightW3 α ((uRt ⟨x 0 - 1, bounded_sub_lt hx 0⟩ / zRt j) ^ 2) /
          weightW1 r α ((uRt ⟨x 0 - 1, bounded_sub_lt hx 0⟩ / zRt j) ^ 2)) *
        partitionFFinite r α uRt (fun _ : Fin 1 ↦ zRt i) (fun _ ↦ x 0) *
        partitionFFinite r α uRt (zRt ∘ i.succAbove) (Fin.tail x) := by
  rw [← partitionFFinite_perm_zRt hr1 hr0 hα hu hz i.cycleRange.symm x]
  have hz0 : zRt (i.cycleRange.symm 0) = zRt i := by simp
  have hztail : Fin.tail (fun j ↦ zRt (i.cycleRange.symm j)) = zRt ∘ i.succAbove := by
    ext j; simp only [Fin.tail, Function.comp_apply, Fin.cycleRange_symm_succ]
  have hz_ne' : ∀ j : Fin (m + 1), j ≠ 0 →
      (fun j ↦ zRt (i.cycleRange.symm j)) j ^ 2 ≠
        (fun j ↦ zRt (i.cycleRange.symm j)) 0 ^ 2 := fun j hj ↦ by
    rcases j.eq_succ_of_ne_zero hj with ⟨j', rfl⟩
    simp only [Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ]
    exact hz_ne (i.succAbove j') (Fin.succAbove_ne i j')
  have hrec := partitionFFinite_recursion_zero hr1 hr0 hα (zRt := fun j ↦ zRt (i.cycleRange.symm j))
    (fun j ↦ hz _) hz_ne' uRt hx hs (by simpa [hz0] using hu0)
  change partitionFFinite r α uRt (fun j ↦ zRt (i.cycleRange.symm j)) x = _
  rw [hrec, hz0, hztail]; congr 2; rw [← prod_succAbove_filter i]
  exact Finset.prod_congr rfl fun j _ ↦ by simp only [Fin.cycleRange_symm_succ]

/-- **Lemma 2.3 (`thm:recursion`, `eq:recursion`) for `partitionF`**: specialization at
`uRt (x 0) = ± r * zRt i` for arbitrary `i : Fin (m + 1)`. -/
theorem partitionF_recursion {m : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : ℕ → K} (hu : ∀ n, 1 ≤ n → uRt n ≠ 0) {zRt : Fin (m + 1) → K} (hz : ∀ j, zRt j ≠ 0)
    (i : Fin (m + 1)) (hz_ne : ∀ j : Fin (m + 1), j ≠ i → zRt j ^ 2 ≠ zRt i ^ 2)
    {x : Fin (m + 1) → ℕ} (hx : IsStrictPos x)
    {s : K} (hs : s = 1 ∨ s = -1) (hu0 : uRt (x 0) = s * r * zRt i) :
    partitionF r α uRt zRt x =
      (∏ j : Fin (m + 1) with j ≠ i,
          weightW3 α ((uRt (x 0) / zRt j) ^ 2) / weightW1 r α ((uRt (x 0) / zRt j) ^ 2)) *
        partitionF r α uRt (fun _ : Fin 1 ↦ zRt i) (fun _ ↦ x 0) *
        partitionF r α uRt (zRt ∘ i.succAbove) (Fin.tail x) := by
  let N := Finset.univ.sup x
  have hx' := (isStrictPos_iff x).mp hx
  have hxN : IsBoundedPos N x :=
    (isBoundedPos_iff N x).mpr ⟨hx', fun a ↦ Finset.le_sup (Finset.mem_univ a)⟩
  have h1x : 1 ≤ x 0 := hx'.1 0
  have hx0_le : x 0 ≤ N := Finset.le_sup (Finset.mem_univ (0 : Fin (m + 1)))
  have hx0_sub : (⟨x 0 - 1, bounded_sub_lt hxN 0⟩ : Fin N).1 + 1 = x 0 := by simp; omega
  have hrec := partitionFFinite_recursion hr1 hr0 hα (fun j : Fin N ↦ hu _ (Nat.succ_pos j.1)) hz
    i hz_ne hxN hs (by simpa only [Nat.succ_eq_add_one, hx0_sub] using hu0)
  have hF1 : partitionFFinite r α (fun j : Fin N ↦ uRt (j.1 + 1))
      (fun _ : Fin 1 ↦ zRt i) (fun _ ↦ x 0) =
      partitionF r α uRt (fun _ : Fin 1 ↦ zRt i) (fun _ ↦ x 0) := by
    rw [partitionF_def]
    exact partitionFFinite_extend_right
      (by rw [Finset.sup_const Finset.univ_nonempty]; exact hx0_le)
      _ (fun j : Fin N ↦ uRt (j.1 + 1)) (fun _ ↦ rfl) _ _
      (fun _ ↦ by rw [Finset.sup_const Finset.univ_nonempty])
  have hF2 : partitionFFinite r α (fun j : Fin N ↦ uRt (j.1 + 1))
      (zRt ∘ i.succAbove) (Fin.tail x) =
      partitionF r α uRt (zRt ∘ i.succAbove) (Fin.tail x) := by
    rw [partitionF_def]
    exact partitionFFinite_extend_right
      (Finset.sup_le fun a _ ↦ Finset.le_sup (Finset.mem_univ a.succ))
      _ (fun j : Fin N ↦ uRt (j.1 + 1)) (fun _ ↦ rfl) _ _
      (fun a ↦ Finset.le_sup (Finset.mem_univ a))
  rw [partitionF_def]; change partitionFFinite r α (fun j : Fin N ↦ uRt (j.1 + 1)) zRt x = _
  rw [hrec, hF1, hF2]; simp only [Nat.succ_eq_add_one, hx0_sub]

private lemma fin_append_last {α : Type*} {m : ℕ} (f : Fin (m + 1) → α) :
    Fin.append (fun i : Fin m ↦ f i.castSucc) (fun _ : Fin 1 ↦ f (Fin.last m)) = f := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ Fin.append_left _ _ j) i
  rw [show Fin.last m = Fin.natAdd m (0 : Fin 1) from by ext; simp, Fin.append_right]

private lemma rectPartition_snoc (m N : ℕ)
    (verts : Fin (m + 1) → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Fin (m + 1) → Bool) (botBC topBC : Fin N → Bool) :
    rectPartition (m + 1) N verts leftBC rightBC botBC topBC =
      ∑ mid : Fin N → Bool,
        rectPartition m N (fun i ↦ verts i.castSucc) (fun i ↦ leftBC i.castSucc)
          (fun i ↦ rightBC i.castSucc) mid topBC *
          rowTransfer N (verts (Fin.last m)) (leftBC (Fin.last m))
            (rightBC (Fin.last m)) botBC mid := by
  have hadd := rectPartition_add m 1 N (fun i ↦ verts i.castSucc) (fun _ ↦ verts (Fin.last m))
    (fun i ↦ leftBC i.castSucc) (fun i ↦ rightBC i.castSucc)
    (fun _ ↦ leftBC (Fin.last m)) (fun _ ↦ rightBC (Fin.last m)) botBC topBC
  rw [fin_append_last verts, fin_append_last leftBC, fin_append_last rightBC] at hadd
  simpa only [rectPartition_one] using hadd

private lemma rowTransfer_lPrime_rev {N : ℕ} {r α : K} (uRt : Fin N → K) (z : K)
    (lBC rBC : Bool) (bot top : Fin N → Bool) :
    rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j.rev / z)) rBC lBC
        (top ∘ Fin.rev) (bot ∘ Fin.rev) =
      rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / z)) lBC rBC bot top := by
  have hsymm : ∀ ζ : K, ∀ l b ri t, vertexEntry (lPrimeMatrix r α ζ) ri t l b =
      vertexEntry (lPrimeMatrix r α ζ) l b ri t := fun ζ l b ri t ↦ by
    rw [vertexEntry_lPrime_eq, vertexEntry_lPrime_eq]
    cases ri <;> cases t <;> cases l <;> cases b <;> rfl
  rw [rowTransfer_def, rowTransfer_def]
  let e : (Fin (N + 1) → Bool) ≃ (Fin (N + 1) → Bool) :=
    ⟨fun h ↦ h ∘ Fin.rev, fun h ↦ h ∘ Fin.rev,
     fun h ↦ funext fun i ↦ congrArg h (Fin.rev_involutive i),
     fun h ↦ funext fun i ↦ congrArg h (Fin.rev_involutive i)⟩
  refine Fintype.sum_equiv e _ _ fun h ↦ ?_
  have he0 : e h 0 = h ⟨N, Nat.lt_succ_self N⟩ := congrArg h (Fin.ext (by simp))
  have heN : e h ⟨N, Nat.lt_succ_self N⟩ = h 0 := congrArg h (Fin.ext (by simp))
  simp only [he0, heN, and_comm]; split_ifs
  · refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
    have hc : (Fin.rev j).castSucc.rev = j.succ := Fin.ext (by simp; omega)
    have hs : (Fin.rev j).succ.rev = j.castSucc := Fin.ext (by simp; omega)
    simp only [Fin.revPerm_apply, Function.comp_apply, e, Equiv.coe_fn_mk, hc, hs, hsymm]
  · rfl

private lemma rectPartition_lPrime_rev {k N : ℕ} {r α : K} (uRt : Fin N → K) (z : Fin k → K)
    (lBC rBC : Bool) (bot top : Fin N → Bool) :
    rectPartition k N (fun i j ↦ lPrimeMatrix r α (uRt j.rev / z i.rev))
        (fun _ ↦ rBC) (fun _ ↦ lBC) (top ∘ Fin.rev) (bot ∘ Fin.rev) =
      rectPartition k N (fun i j ↦ lPrimeMatrix r α (uRt j / z i))
        (fun _ ↦ lBC) (fun _ ↦ rBC) bot top := by
  induction k generalizing bot top with
  | zero =>
      simp only [rectPartition_zero]
      have hiff : top ∘ Fin.rev = bot ∘ Fin.rev ↔ bot = top :=
        ⟨fun h ↦ funext fun j ↦ by
          simpa [Fin.rev_involutive] using (congrFun h (Fin.rev j)).symm, fun h ↦ h ▸ rfl⟩
      by_cases h : bot = top <;> simp [hiff, h]
  | succ n ih =>
      rw [rectPartition_succ, rectPartition_snoc]
      let eMid : (Fin N → Bool) ≃ (Fin N → Bool) :=
        ⟨fun f ↦ f ∘ Fin.rev, fun f ↦ f ∘ Fin.rev,
         fun f ↦ funext fun j ↦ congrArg f (Fin.rev_involutive j),
         fun f ↦ funext fun j ↦ congrArg f (Fin.rev_involutive j)⟩
      refine Fintype.sum_equiv eMid _ _ fun mid ↦ ?_
      have h0 : z (0 : Fin (n + 1)).rev = z (Fin.last n) := congrArg z (Fin.ext (by simp))
      have hs : ∀ i : Fin n, z i.succ.rev = z i.rev.castSucc := fun i ↦
        congrArg z (Fin.ext (by simp))
      have hmid : mid = eMid mid ∘ Fin.rev :=
        funext fun j ↦ (congrArg mid (Fin.rev_involutive j)).symm
      conv_lhs => rw [hmid]; simp only [h0, hs]
      rw [rowTransfer_lPrime_rev, ih (fun i ↦ z i.castSucc) (eMid mid) top, mul_comm]

/-- Reversal symmetry of `IsBoundedPos`. -/
theorem isBoundedPos_rev {N k : ℕ} {y : Fin k → ℕ} (hy : IsBoundedPos N y) :
    IsBoundedPos N (fun i ↦ N + 1 - y i.rev) := by
  have hy' := (isBoundedPos_iff N y).mp hy
  refine (isBoundedPos_iff N _).mpr ⟨⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩, fun i ↦ ?_⟩
  · have := hy'.2 i.rev; omega
  · have hrev : b.rev < a.rev := by simp only [Fin.lt_def, Fin.val_rev] at *; omega
    have hlt := hy'.1.2 hrev; have ha := hy'.2 a.rev; have hb := hy'.2 b.rev; dsimp only; omega
  · have := hy'.1.1 i.rev; omega

/-- Reflection identity relating `partitionFTFinite` to `partitionFFinite` on reversed indices. -/
theorem partitionFTFinite_eq_partitionFFinite_rev {N k : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) {zRt : Fin k → K} (hz : ∀ i, zRt i ≠ 0)
    {y : Fin k → ℕ} (hy : IsBoundedPos N y) :
    partitionFTFinite r α uRt zRt y =
      partitionFFinite r α (uRt ∘ Fin.rev) zRt (fun i ↦ N + 1 - y i.rev) := by
  have hy' := (isBoundedPos_iff N y).mp hy
  have hind : posIndicator N y ∘ Fin.rev = posIndicator N (fun i ↦ N + 1 - y i.rev) := by
    ext j; simp only [Function.comp_apply, posIndicator_apply, Fin.val_rev, decide_eq_decide]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, ?_⟩⟩
    · have := hy'.1.1 i; have := hy'.2 i; simp; omega
    · have := hy'.1.1 i.rev; have := hy'.2 i.rev; omega
  have hrev : partitionFTFinite r α uRt zRt y =
      partitionFFinite r α (uRt ∘ Fin.rev) (zRt ∘ Fin.rev) (fun i ↦ N + 1 - y i.rev) := by
    rw [partitionFTFinite_def, partitionFFinite_def, ← hind]
    exact (rectPartition_lPrime_rev uRt zRt true false (fun _ ↦ false) (posIndicator N y)).symm
  rw [hrev]; exact partitionFFinite_perm_zRt hr1 hr0 hα (fun j ↦ hu j.rev) hz Fin.revPerm _

/-- **Lemma 2.3 (`thm:recursion`, `eq:recursion`) for `partitionFTFinite`**: specialization at
`uRt ⟨y (Fin.last m) - 1, _⟩ = ± r * zRt i` for arbitrary `i : Fin (m + 1)`. -/
theorem partitionFTFinite_recursion {N m : ℕ} {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j, uRt j ≠ 0) {zRt : Fin (m + 1) → K} (hz : ∀ j, zRt j ≠ 0)
    (i : Fin (m + 1)) (hz_ne : ∀ j : Fin (m + 1), j ≠ i → zRt j ^ 2 ≠ zRt i ^ 2)
    {y : Fin (m + 1) → ℕ} (hy : IsBoundedPos N y) {s : K} (hs : s = 1 ∨ s = -1)
    (huLast : uRt ⟨y (Fin.last m) - 1, bounded_sub_lt hy (Fin.last m)⟩ = s * r * zRt i) :
    partitionFTFinite r α uRt zRt y =
      (∏ j : Fin (m + 1) with j ≠ i,
          weightW3 α ((uRt ⟨y (Fin.last m) - 1, bounded_sub_lt hy (Fin.last m)⟩ / zRt j) ^ 2) /
          weightW1 r α
            ((uRt ⟨y (Fin.last m) - 1, bounded_sub_lt hy (Fin.last m)⟩ / zRt j) ^ 2)) *
        partitionFTFinite r α uRt (fun _ : Fin 1 ↦ zRt i) (fun _ ↦ y (Fin.last m)) *
        partitionFTFinite r α uRt (zRt ∘ i.succAbove) (Fin.init y) := by
  have hy' := (isBoundedPos_iff N y).mp hy
  let x : Fin (m + 1) → ℕ := fun a ↦ N + 1 - y a.rev
  have hx : IsBoundedPos N x := isBoundedPos_rev hy
  have hx0 : x 0 = N + 1 - y (Fin.last m) := by simp [x]
  have hrev_idx : (⟨x 0 - 1, bounded_sub_lt hx 0⟩ : Fin N).rev =
      ⟨y (Fin.last m) - 1, bounded_sub_lt hy (Fin.last m)⟩ := by
    ext; simp [hx0]; have := hy'.1.1 (Fin.last m); have := hy'.2 (Fin.last m); omega
  have hu0 : (uRt ∘ Fin.rev) ⟨x 0 - 1, bounded_sub_lt hx 0⟩ = s * r * zRt i := by
    simp only [Function.comp_apply, hrev_idx]; exact huLast
  have hy_one : IsBoundedPos N (fun _ : Fin 1 ↦ y (Fin.last m)) :=
    (isBoundedPos_iff N _).mpr ⟨⟨fun _ ↦ hy'.1.1 _, fun a b hab ↦ by
      rw [Fin.eq_zero a, Fin.eq_zero b] at hab; exact absurd hab (lt_irrefl _)⟩, fun _ ↦ hy'.2 _⟩
  have hy_init : IsBoundedPos N (Fin.init y) :=
    (isBoundedPos_iff N _).mpr ⟨⟨fun _ ↦ hy'.1.1 _, fun _ _ hab ↦ hy'.1.2 hab⟩, fun _ ↦ hy'.2 _⟩
  have hrec := partitionFFinite_recursion hr1 hr0 hα (uRt := uRt ∘ Fin.rev)
    (fun j ↦ hu j.rev) hz i hz_ne hx hs hu0
  rw [partitionFTFinite_eq_partitionFFinite_rev hr1 hr0 hα hu hz hy,
    partitionFTFinite_eq_partitionFFinite_rev hr1 hr0 hα hu (fun _ ↦ hz i) hy_one,
    partitionFTFinite_eq_partitionFFinite_rev (zRt := zRt ∘ i.succAbove) hr1 hr0 hα hu
      (fun a ↦ hz _) hy_init]
  have hx1 : (fun _ : Fin 1 ↦ N + 1 - y (Fin.last m)) = fun _ : Fin 1 ↦ x 0 := by
    ext; exact hx0.symm
  have hx2 : (fun a : Fin m ↦ N + 1 - Fin.init y a.rev) = Fin.tail x := by
    ext a; simp only [x, Fin.init_def, Fin.tail]; congr 2; ext; simp
  rw [hrec, hx1, hx2]; simp_rw [Function.comp_apply, hrev_idx]

end Recursion

end Papers.arxiv_2606_22004

end
