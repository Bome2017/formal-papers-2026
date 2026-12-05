module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "N-ary groups of
   panmagic permutations from the Post coset theorem", arXiv:2606.23735,
   https://arxiv.org/abs/2606.23735, DOI: https://doi.org/10.1016/j.disc.2025.114467. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Dihedral Permutations, Magic Matrices, and Panmagic Permutations over $\mathbb{Z}/n\mathbb{Z}$

This module formalizes Section 2 (`\label{prelim}`) of Sergiy Koshkin and Jaeho Lee,
*$N$-ary groups of panmagic permutations from the Post coset theorem* (`arXiv:2606.23735`):
1. **Dihedral permutations**: `flipPerm`, `shiftPerm`, `dihedralPermSubgroup`, and the isomorphism
   `DihedralGroup n ≃* dihedralPermSubgroup n` of cardinality $2n$ for $3 \le n$.
2. **Magic and panmagic matrices**: broken diagonal and anti-diagonal sums, `IsSemimagicWith`,
   `IsSemimagic`, `IsMagicWith`, `IsMagic`, `IsPanmagicWith`, and `IsPanmagic`.
3. **Magic and panmagic permutations**: `permMatrix`, `IsMagicPerm`, `IsPanmagicPerm`, fixed and
   flipped-point counts, cyclic-shift characterization, and Lionnet's bijection criterion.

## Main declarations

- `Papers.«arxiv-2606.23735».flipPerm`, `Papers.«arxiv-2606.23735».shiftPerm`,
  `Papers.«arxiv-2606.23735».dihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».dihedralGroupMulEquivDihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».natCard_dihedralPermSubgroup`.
- `Papers.«arxiv-2606.23735».brokenDiagSum`, `Papers.«arxiv-2606.23735».brokenAntiDiagSum`,
  `Papers.«arxiv-2606.23735».mainDiagSum`, `Papers.«arxiv-2606.23735».mainAntiDiagSum`,
  `Papers.«arxiv-2606.23735».IsSemimagicWith`, `Papers.«arxiv-2606.23735».IsSemimagic`,
  `Papers.«arxiv-2606.23735».IsMagicWith`, `Papers.«arxiv-2606.23735».IsMagic`,
  `Papers.«arxiv-2606.23735».IsPanmagicWith`, `Papers.«arxiv-2606.23735».IsPanmagic`.
- `Papers.«arxiv-2606.23735».permMatrix`, `Papers.«arxiv-2606.23735».IsMagicPerm`,
  `Papers.«arxiv-2606.23735».IsPanmagicPerm`,
  `Papers.«arxiv-2606.23735».isMagicPerm_iff_card_fixed_and_flipped`,
  `Papers.«arxiv-2606.23735».isPanmagicPerm_iff_forall_shift_isMagicPerm`,
  `Papers.«arxiv-2606.23735».isPanmagicPerm_iff_bijective_add_and_sub`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 2
  (`\label{prelim}`, lines 191–208): `flipPerm`, `shiftPerm`, `dihedralPermSubgroup`,
  `dihedralGroupMulEquivDihedralPermSubgroup`, `IsSemimagic`, `IsMagic`, `IsPanmagic`,
  `permMatrix`, `IsMagicPerm`, `IsPanmagicPerm`, `isMagicPerm_iff_card_fixed_and_flipped`,
  `isPanmagicPerm_iff_forall_shift_isMagicPerm`, `isPanmagicPerm_iff_bijective_add_and_sub`.
-/

public section

namespace Papers.arxiv_2606_23735

open scoped Matrix Pointwise

section DihedralPerm

/-- The flip permutation $\phi$ on `ZMod n` given by $i \mapsto 1 - i$. -/
def flipPerm (n : ℕ) : Equiv.Perm (ZMod n) := Equiv.subLeft (1 : ZMod n)

theorem flipPerm_def (n : ℕ) : flipPerm n = Equiv.subLeft (1 : ZMod n) := by rfl

@[simp, grind =] theorem flipPerm_apply {n : ℕ} (i : ZMod n) : flipPerm n i = 1 - i := by rfl

@[simp] theorem flipPerm_symm (n : ℕ) : (flipPerm n).symm = flipPerm n :=
  Equiv.ext fun i ↦ by simp [flipPerm_def, sub_eq_neg_add]

@[simp] theorem flipPerm_inv (n : ℕ) : (flipPerm n)⁻¹ = flipPerm n :=
  Equiv.ext fun i ↦ by simp [Equiv.Perm.inv_def]

/-- The flip permutation is an involution: $\phi \cdot \phi = 1$. -/
@[simp] theorem flipPerm_mul_self (n : ℕ) : flipPerm n * flipPerm n = 1 :=
  Equiv.ext fun i ↦ by simp

/-- The square of `flipPerm` is the identity permutation: $\phi^2 = 1$. -/
theorem flipPerm_sq (n : ℕ) : flipPerm n ^ 2 = 1 := by rw [sq, flipPerm_mul_self]

/-- The cyclic shift permutation $\kappa$ on `ZMod n` given by $i \mapsto i + 1$. -/
def shiftPerm (n : ℕ) : Equiv.Perm (ZMod n) := Equiv.addRight (1 : ZMod n)

theorem shiftPerm_def (n : ℕ) : shiftPerm n = Equiv.addRight (1 : ZMod n) := by rfl

@[simp, grind =] theorem shiftPerm_apply {n : ℕ} (i : ZMod n) : shiftPerm n i = i + 1 := by rfl

@[simp] theorem shiftPerm_symm_apply {n : ℕ} (i : ZMod n) : (shiftPerm n).symm i = i - 1 := by
  simp [shiftPerm_def, sub_eq_add_neg]

@[simp] theorem shiftPerm_inv_apply {n : ℕ} (i : ZMod n) : (shiftPerm n)⁻¹ i = i - 1 := by
  rw [Equiv.Perm.inv_def, shiftPerm_symm_apply]

@[simp] theorem shiftPerm_pow_apply {n : ℕ} (k : ℕ) (i : ZMod n) : (shiftPerm n ^ k) i = i + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, shiftPerm_apply, Nat.cast_add, Nat.cast_one, add_assoc]

@[simp] theorem shiftPerm_zpow_apply {n : ℕ} (k : ℤ) (i : ZMod n) :
    (shiftPerm n ^ k) i = i + k := by
  cases k with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using shiftPerm_pow_apply k i
  | negSucc k =>
    rw [zpow_negSucc]
    have hinv : ∀ m : ℕ, ((shiftPerm n ^ m)⁻¹) i = i - (m : ZMod n) := fun m ↦
      (shiftPerm n ^ m).injective <| by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, shiftPerm_pow_apply,
          sub_add_cancel]
    rw [hinv (k + 1), Int.cast_negSucc, Nat.cast_add, Nat.cast_one, sub_eq_add_neg]

/-- The $n$-th power of `shiftPerm` is the identity permutation: $\kappa^n = 1$. -/
theorem shiftPerm_pow_self (n : ℕ) : shiftPerm n ^ n = 1 := Equiv.ext fun i ↦ by simp

/-- For $n \neq 0$, `shiftPerm n` has multiplicative order $n$. -/
theorem orderOf_shiftPerm (n : ℕ) [NeZero n] : orderOf (shiftPerm n) = n := by
  rw [orderOf_eq_iff (NeZero.pos n)]
  refine ⟨shiftPerm_pow_self n, fun m hm_lt hm_pos hpow ↦ ?_⟩
  have h0 : (shiftPerm n ^ m) 0 = (0 : ZMod n) := by rw [hpow, Equiv.Perm.one_apply]
  rw [shiftPerm_pow_apply, zero_add] at h0
  exact (Nat.le_of_dvd hm_pos ((ZMod.natCast_eq_zero_iff m n).mp h0)).not_gt hm_lt

/-- Dihedral commutation relation $\phi \kappa = \kappa^{-1} \phi$. -/
theorem flipPerm_mul_shiftPerm (n : ℕ) :
    flipPerm n * shiftPerm n = (shiftPerm n)⁻¹ * flipPerm n := Equiv.ext fun i ↦ by simp

/-- Integer-power dihedral commutation relation $\phi \kappa^k = \kappa^{-k} \phi$. -/
theorem flipPerm_mul_shiftPerm_zpow (n : ℕ) (k : ℤ) :
    flipPerm n * shiftPerm n ^ k = shiftPerm n ^ (-k) * flipPerm n := by
  ext i
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shiftPerm_zpow_apply, flipPerm_apply,
    flipPerm_apply, shiftPerm_zpow_apply]
  push_cast
  ring

/-- The dihedral permutation subgroup $D_n = \langle \phi, \kappa \rangle \le
\mathrm{Perm}(\mathbb{Z}/n\mathbb{Z})$. -/
def dihedralPermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (ZMod n)) :=
  Subgroup.closure {flipPerm n, shiftPerm n}

theorem dihedralPermSubgroup_def (n : ℕ) :
    dihedralPermSubgroup n = Subgroup.closure {flipPerm n, shiftPerm n} := by rfl

theorem flipPerm_mem_dihedralPermSubgroup (n : ℕ) : flipPerm n ∈ dihedralPermSubgroup n :=
  Subgroup.subset_closure (by simp)

theorem shiftPerm_mem_dihedralPermSubgroup (n : ℕ) : shiftPerm n ∈ dihedralPermSubgroup n :=
  Subgroup.subset_closure (by simp)

private lemma mem_dihedralPermSubgroup_iff_zpow {n : ℕ} {σ : Equiv.Perm (ZMod n)} :
    σ ∈ dihedralPermSubgroup n ↔
      (∃ z : ℤ, σ = shiftPerm n ^ z) ∨ (∃ z : ℤ, σ = flipPerm n * shiftPerm n ^ z) := by
  refine ⟨fun hσ ↦ Subgroup.closure_induction
    (p := fun x _ ↦ (∃ z : ℤ, x = shiftPerm n ^ z) ∨ (∃ z : ℤ, x = flipPerm n * shiftPerm n ^ z))
    ?_ (Or.inl ⟨0, by simp⟩) ?_ ?_ hσ, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inl ⟨1, by simp⟩
  · rintro x y _ _ (⟨a, rfl⟩ | ⟨a, rfl⟩) (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact Or.inl ⟨a + b, (zpow_add (shiftPerm n) a b).symm⟩
    · have hc : shiftPerm n ^ a * flipPerm n = flipPerm n * shiftPerm n ^ (-a) := by
        simpa using (flipPerm_mul_shiftPerm_zpow n (-a)).symm
      exact Or.inr ⟨-a + b, by rw [← mul_assoc, hc, mul_assoc, ← zpow_add]⟩
    · exact Or.inr ⟨a + b, by rw [mul_assoc, ← zpow_add]⟩
    · have hc : shiftPerm n ^ a * flipPerm n = flipPerm n * shiftPerm n ^ (-a) := by
        simpa using (flipPerm_mul_shiftPerm_zpow n (-a)).symm
      refine Or.inl ⟨-a + b, ?_⟩
      calc
        flipPerm n * shiftPerm n ^ a * (flipPerm n * shiftPerm n ^ b)
          = (flipPerm n * flipPerm n) * shiftPerm n ^ (-a) * shiftPerm n ^ b := by
            rw [mul_assoc (flipPerm n) (shiftPerm n ^ a), ← mul_assoc (shiftPerm n ^ a), hc]
            simp only [mul_assoc]
        _ = shiftPerm n ^ (-a + b) := by rw [flipPerm_mul_self, one_mul, ← zpow_add]
  · rintro x _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨-a, (zpow_neg (shiftPerm n) a).symm⟩
    · refine Or.inr ⟨a, ?_⟩
      rw [mul_inv_rev, flipPerm_inv, ← zpow_neg]
      simpa using (flipPerm_mul_shiftPerm_zpow n a).symm
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact zpow_mem (shiftPerm_mem_dihedralPermSubgroup n) z
    · exact mul_mem (flipPerm_mem_dihedralPermSubgroup n)
        (zpow_mem (shiftPerm_mem_dihedralPermSubgroup n) z)

/-- Explicit element characterization of `dihedralPermSubgroup n` for $n \neq 0$: every
dihedral permutation has the form $\kappa^k$ or $\phi \kappa^k$ for some $0 \le k < n$. -/
theorem mem_dihedralPermSubgroup_iff {n : ℕ} [NeZero n] {σ : Equiv.Perm (ZMod n)} :
    σ ∈ dihedralPermSubgroup n ↔
      (∃ k < n, σ = shiftPerm n ^ k) ∨ (∃ k < n, σ = flipPerm n * shiftPerm n ^ k) := by
  rw [mem_dihedralPermSubgroup_iff_zpow]
  have hzpow : ∀ z : ℤ, shiftPerm n ^ z = shiftPerm n ^ (z : ZMod n).val := fun z ↦
    Equiv.ext fun i ↦ by rw [shiftPerm_zpow_apply, shiftPerm_pow_apply, ZMod.natCast_zmod_val]
  refine ⟨?_, ?_⟩
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact Or.inl ⟨(z : ZMod n).val, ZMod.val_lt _, hzpow z⟩
    · exact Or.inr ⟨(z : ZMod n).val, ZMod.val_lt _, by rw [hzpow z]⟩
  · rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩)
    · exact Or.inl ⟨k, (zpow_natCast (shiftPerm n) k).symm⟩
    · exact Or.inr ⟨k, by rw [zpow_natCast]⟩

/-- Group isomorphism `DihedralGroup n ≃* dihedralPermSubgroup n` for $3 \le n$, sending `.r i` to
$\kappa^i$ and `.sr i` to $\phi \kappa^i$. -/
noncomputable def dihedralGroupMulEquivDihedralPermSubgroup {n : ℕ} (hn : 3 ≤ n) :
    DihedralGroup n ≃* dihedralPermSubgroup n :=
  let s : dihedralPermSubgroup n := ⟨flipPerm n, flipPerm_mem_dihedralPermSubgroup n⟩
  let t : dihedralPermSubgroup n :=
    ⟨flipPerm n * shiftPerm n,
      mul_mem (flipPerm_mem_dihedralPermSubgroup n) (shiftPerm_mem_dihedralPermSubgroup n)⟩
  have hst : s * t = ⟨shiftPerm n, shiftPerm_mem_dihedralPermSubgroup n⟩ := Subtype.ext (by
    change flipPerm n * (flipPerm n * shiftPerm n) = shiftPerm n
    rw [← mul_assoc, flipPerm_mul_self, one_mul])
  TauCeti.dihedralGroupMulEquiv (s := s) (t := t)
    (Subtype.ext (flipPerm_mul_self n))
    (Subtype.ext (Equiv.ext fun i ↦ by simp [t]))
    (fun h ↦ by
      have h0 : flipPerm n 0 = (0 : ZMod n) := DFunLike.congr_fun (congrArg Subtype.val h) 0
      rw [flipPerm_apply, sub_zero] at h0
      have _ : Fact (1 < n) := ⟨by omega⟩
      exact one_ne_zero h0)
    (fun h ↦ by
      have h1 : (flipPerm n * shiftPerm n) 1 = (1 : ZMod n) :=
        DFunLike.congr_fun (congrArg Subtype.val h) 1
      rw [Equiv.Perm.mul_apply, shiftPerm_apply, flipPerm_apply] at h1
      have h2 : ((2 : ℕ) : ZMod n) = 0 := by
        push_cast
        linear_combination -h1
      have hle : n ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h2)
      omega)
    (by
      let _ : NeZero n := ⟨by omega⟩
      rw [hst, Subgroup.orderOf_mk, orderOf_shiftPerm])
    (by
      have hs : s ∈ Subgroup.closure ({s, t} : Set (dihedralPermSubgroup n)) :=
        Subgroup.subset_closure (by simp)
      have ht : t ∈ Subgroup.closure ({s, t} : Set (dihedralPermSubgroup n)) :=
        Subgroup.subset_closure (by simp)
      rw [Subgroup.eq_top_iff']
      rintro ⟨g, hg⟩
      refine Subgroup.closure_induction (p := fun x hx ↦
        (⟨x, hx⟩ : dihedralPermSubgroup n) ∈
          Subgroup.closure ({s, t} : Set (dihedralPermSubgroup n)))
        ?_ (one_mem _) (fun _ _ _ _ hx hy ↦ mul_mem hx hy) (fun _ _ hx ↦ inv_mem hx) hg
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hs
      · exact hst ▸ mul_mem hs ht)

@[simp] theorem coe_dihedralGroupMulEquivDihedralPermSubgroup_r {n : ℕ} (hn : 3 ≤ n)
    (i : ZMod n) :
    (dihedralGroupMulEquivDihedralPermSubgroup hn (.r i) : Equiv.Perm (ZMod n)) =
      shiftPerm n ^ (ZMod.cast i : ℤ) := by
  dsimp only [dihedralGroupMulEquivDihedralPermSubgroup]
  rw [TauCeti.dihedralGroupMulEquiv_apply, TauCeti.dihedralHom_r, Subgroup.coe_zpow]
  simp [← mul_assoc]

@[simp] theorem coe_dihedralGroupMulEquivDihedralPermSubgroup_sr {n : ℕ} (hn : 3 ≤ n)
    (i : ZMod n) :
    (dihedralGroupMulEquivDihedralPermSubgroup hn (.sr i) : Equiv.Perm (ZMod n)) =
      flipPerm n * shiftPerm n ^ (ZMod.cast i : ℤ) := by
  dsimp only [dihedralGroupMulEquivDihedralPermSubgroup]
  rw [TauCeti.dihedralGroupMulEquiv_apply, TauCeti.dihedralHom_sr, Subgroup.coe_mul,
    Subgroup.coe_zpow]
  simp [← mul_assoc]

/-- For $3 \le n$, `dihedralPermSubgroup n` has cardinality $2n$. -/
theorem natCard_dihedralPermSubgroup {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (dihedralPermSubgroup n) = 2 * n := by
  let _ : NeZero n := ⟨by omega⟩
  rw [← Nat.card_congr (dihedralGroupMulEquivDihedralPermSubgroup hn).toEquiv,
    DihedralGroup.nat_card]

end DihedralPerm

section DiagAndMagic

variable {n : ℕ} [NeZero n] {R : Type*} [AddCommMonoid R]

/-- The $c$-th broken diagonal sum $\sum_{j \in \mathbb{Z}/n\mathbb{Z}} A_{j + c, j}$ of $A$. -/
def brokenDiagSum (c : ZMod n) (A : Matrix (ZMod n) (ZMod n) R) : R := ∑ j : ZMod n, A (j + c) j

theorem brokenDiagSum_def (c : ZMod n) (A : Matrix (ZMod n) (ZMod n) R) :
    brokenDiagSum c A = ∑ j : ZMod n, A (j + c) j := by rfl

/-- The $c$-th broken anti-diagonal sum $\sum_{j \in \mathbb{Z}/n\mathbb{Z}} A_{c - j, j}$. -/
def brokenAntiDiagSum (c : ZMod n) (A : Matrix (ZMod n) (ZMod n) R) : R :=
  ∑ j : ZMod n, A (c - j) j

theorem brokenAntiDiagSum_def (c : ZMod n) (A : Matrix (ZMod n) (ZMod n) R) :
    brokenAntiDiagSum c A = ∑ j : ZMod n, A (c - j) j := by rfl

/-- The main diagonal sum $\sum_{j \in \mathbb{Z}/n\mathbb{Z}} A_{j, j}$ of $A$. -/
def mainDiagSum (A : Matrix (ZMod n) (ZMod n) R) : R := brokenDiagSum 0 A

theorem mainDiagSum_def (A : Matrix (ZMod n) (ZMod n) R) : mainDiagSum A = brokenDiagSum 0 A := by
  rfl

/-- The main diagonal sum of $A$ equals its matrix trace `Matrix.trace A`. -/
theorem mainDiagSum_eq_trace (A : Matrix (ZMod n) (ZMod n) R) : mainDiagSum A = A.trace := by
  simp [mainDiagSum_def, brokenDiagSum_def, Matrix.trace]

/-- The main anti-diagonal sum $\sum_{j \in \mathbb{Z}/n\mathbb{Z}} A_{1 - j, j}$ of $A$. -/
def mainAntiDiagSum (A : Matrix (ZMod n) (ZMod n) R) : R := brokenAntiDiagSum 1 A

theorem mainAntiDiagSum_def (A : Matrix (ZMod n) (ZMod n) R) :
    mainAntiDiagSum A = brokenAntiDiagSum 1 A := by rfl

/-- The main anti-diagonal sum evaluates $\sum_j A_{\phi(j), j}$ along `flipPerm n`. -/
theorem mainAntiDiagSum_eq_sum_flipPerm (A : Matrix (ZMod n) (ZMod n) R) :
    mainAntiDiagSum A = ∑ j : ZMod n, A (flipPerm n j) j := by
  simp [mainAntiDiagSum_def, brokenAntiDiagSum_def]

/-- A matrix $A$ over `ZMod n` is semimagic with sum $s$ when all row and column sums equal $s$. -/
def IsSemimagicWith (s : R) (A : Matrix (ZMod n) (ZMod n) R) : Prop :=
  (∀ i : ZMod n, ∑ j : ZMod n, A i j = s) ∧ (∀ j : ZMod n, ∑ i : ZMod n, A i j = s)

theorem isSemimagicWith_def (s : R) (A : Matrix (ZMod n) (ZMod n) R) :
    IsSemimagicWith s A =
      ((∀ i : ZMod n, ∑ j : ZMod n, A i j = s) ∧ (∀ j : ZMod n, ∑ i : ZMod n, A i j = s)) := by rfl

@[simp, grind =] theorem isSemimagicWith_iff {s : R} {A : Matrix (ZMod n) (ZMod n) R} :
    IsSemimagicWith s A ↔
      (∀ i : ZMod n, ∑ j : ZMod n, A i j = s) ∧ (∀ j : ZMod n, ∑ i : ZMod n, A i j = s) := by rfl

/-- For $n \neq 0$, the magic sum of a semimagic matrix is uniquely determined. -/
theorem IsSemimagicWith.eq {s s' : R} {A : Matrix (ZMod n) (ZMod n) R}
    (hs : IsSemimagicWith s A) (hs' : IsSemimagicWith s' A) : s = s' :=
  (hs.1 0).symm.trans (hs'.1 0)

/-- A matrix $A$ indexed by `ZMod n` is semimagic if it is semimagic with some magic sum $s$. -/
def IsSemimagic (A : Matrix (ZMod n) (ZMod n) R) : Prop := ∃ s : R, IsSemimagicWith s A

theorem isSemimagic_def (A : Matrix (ZMod n) (ZMod n) R) :
    IsSemimagic A = ∃ s : R, IsSemimagicWith s A := by rfl

@[simp, grind =] theorem isSemimagic_iff {A : Matrix (ZMod n) (ZMod n) R} :
    IsSemimagic A ↔ ∃ s : R, IsSemimagicWith s A := by rfl

/-- A matrix $A$ over `ZMod n` is magic with sum $s$ when it is semimagic with sum $s$ and both main
diagonal sums equal $s$. -/
def IsMagicWith (s : R) (A : Matrix (ZMod n) (ZMod n) R) : Prop :=
  IsSemimagicWith s A ∧ mainDiagSum A = s ∧ mainAntiDiagSum A = s

theorem isMagicWith_def (s : R) (A : Matrix (ZMod n) (ZMod n) R) :
    IsMagicWith s A = (IsSemimagicWith s A ∧ mainDiagSum A = s ∧ mainAntiDiagSum A = s) := by rfl

@[simp, grind =] theorem isMagicWith_iff {s : R} {A : Matrix (ZMod n) (ZMod n) R} :
    IsMagicWith s A ↔ IsSemimagicWith s A ∧ mainDiagSum A = s ∧ mainAntiDiagSum A = s := by rfl

/-- A matrix $A$ indexed by `ZMod n` is magic if it is magic with some magic sum $s$. -/
def IsMagic (A : Matrix (ZMod n) (ZMod n) R) : Prop := ∃ s : R, IsMagicWith s A

theorem isMagic_def (A : Matrix (ZMod n) (ZMod n) R) : IsMagic A = ∃ s : R, IsMagicWith s A := by
  rfl

@[simp, grind =] theorem isMagic_iff {A : Matrix (ZMod n) (ZMod n) R} :
    IsMagic A ↔ ∃ s : R, IsMagicWith s A := by rfl

/-- A matrix $A$ over `ZMod n` is panmagic with sum $s$ when it is semimagic with sum $s$ and all
broken diagonal and broken anti-diagonal sums equal $s$. -/
def IsPanmagicWith (s : R) (A : Matrix (ZMod n) (ZMod n) R) : Prop :=
  IsSemimagicWith s A ∧
    (∀ c : ZMod n, brokenDiagSum c A = s) ∧ (∀ c : ZMod n, brokenAntiDiagSum c A = s)

theorem isPanmagicWith_def (s : R) (A : Matrix (ZMod n) (ZMod n) R) :
    IsPanmagicWith s A =
      (IsSemimagicWith s A ∧
        (∀ c : ZMod n, brokenDiagSum c A = s) ∧ (∀ c : ZMod n, brokenAntiDiagSum c A = s)) := by rfl

@[simp, grind =] theorem isPanmagicWith_iff {s : R} {A : Matrix (ZMod n) (ZMod n) R} :
    IsPanmagicWith s A ↔
      IsSemimagicWith s A ∧
        (∀ c : ZMod n, brokenDiagSum c A = s) ∧ (∀ c : ZMod n, brokenAntiDiagSum c A = s) := by
  rfl

/-- Every panmagic matrix with magic sum $s$ is magic with magic sum $s$. -/
theorem IsPanmagicWith.isMagicWith {s : R} {A : Matrix (ZMod n) (ZMod n) R}
    (h : IsPanmagicWith s A) : IsMagicWith s A := ⟨h.1, h.2.1 0, h.2.2 1⟩

/-- A matrix $A$ indexed by `ZMod n` is panmagic if it is panmagic with some magic sum $s$. -/
def IsPanmagic (A : Matrix (ZMod n) (ZMod n) R) : Prop := ∃ s : R, IsPanmagicWith s A

theorem isPanmagic_def (A : Matrix (ZMod n) (ZMod n) R) :
    IsPanmagic A = ∃ s : R, IsPanmagicWith s A := by rfl

@[simp, grind =] theorem isPanmagic_iff {A : Matrix (ZMod n) (ZMod n) R} :
    IsPanmagic A ↔ ∃ s : R, IsPanmagicWith s A := by rfl

/-- Every panmagic matrix is magic. -/
theorem IsPanmagic.isMagic {A : Matrix (ZMod n) (ZMod n) R} (h : IsPanmagic A) : IsMagic A :=
  let ⟨s, hs⟩ := h; ⟨s, hs.isMagicWith⟩

end DiagAndMagic

section PermMatrix

/-- The permutation matrix $P_\sigma$ over $R$ acting on column vectors by
$P_\sigma e_j = e_{\sigma(j)}$, defined via `σ.symm.toPEquiv.toMatrix`. -/
def permMatrix {n : ℕ} (R : Type*) [NonAssocSemiring R] (σ : Equiv.Perm (ZMod n)) :
    Matrix (ZMod n) (ZMod n) R := σ.symm.toPEquiv.toMatrix

theorem permMatrix_def {n : ℕ} (R : Type*) [NonAssocSemiring R] (σ : Equiv.Perm (ZMod n)) :
    permMatrix R σ = σ.symm.toPEquiv.toMatrix := by rfl

@[simp, grind =] theorem permMatrix_apply {n : ℕ} (R : Type*) [NonAssocSemiring R]
    (σ : Equiv.Perm (ZMod n)) (i j : ZMod n) :
    permMatrix R σ i j = if σ j = i then 1 else 0 := by
  rw [permMatrix_def, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  by_cases h : σ j = i
  · have h' : σ.symm i = j := σ.symm_apply_eq.mpr h.symm
    simp [h, h']
  · have h' : σ.symm i ≠ j := fun hs ↦ h (σ.symm_apply_eq.mp hs).symm
    simp [h, h']

@[simp] theorem permMatrix_one {n : ℕ} (R : Type*) [NonAssocSemiring R] :
    permMatrix R (1 : Equiv.Perm (ZMod n)) = 1 := PEquiv.toMatrix_refl

variable {n : ℕ} [NeZero n]

/-- Covariant homomorphism law for permutation matrices: $P_{\sigma \tau} = P_\sigma P_\tau$. -/
theorem permMatrix_mul (R : Type*) [NonAssocSemiring R] (σ τ : Equiv.Perm (ZMod n)) :
    permMatrix R (σ * τ) = permMatrix R σ * permMatrix R τ := by
  rw [permMatrix_def, permMatrix_def, permMatrix_def, ← PEquiv.toMatrix_trans]
  rfl

/-- Standard basis action of `permMatrix`: $P_\sigma e_j = e_{\sigma(j)}$. -/
theorem permMatrix_mulVec_single (R : Type*) [NonAssocSemiring R]
    (σ : Equiv.Perm (ZMod n)) (j : ZMod n) :
    permMatrix R σ *ᵥ Pi.single j 1 = Pi.single (σ j) 1 := by
  rw [permMatrix_def, PEquiv.toMatrix_toPEquiv_mulVec]
  ext i
  simp [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- Every permutation matrix is semimagic with magic sum $1$. -/
theorem isSemimagicWith_one_permMatrix (R : Type*) [NonAssocSemiring R]
    (σ : Equiv.Perm (ZMod n)) : IsSemimagicWith (1 : R) (permMatrix R σ) := by
  rw [isSemimagicWith_def]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro j _ hj
      rw [permMatrix_apply, ite_eq_right_iff]
      exact fun h ↦ False.elim (hj (σ.injective (by simpa using h)))
    · simp
  · rw [Finset.sum_eq_single (σ j)]
    · simp
    · intro i _ hi
      rw [permMatrix_apply, ite_eq_right_iff]
      exact fun h ↦ False.elim (hi h.symm)
    · simp

section MatrixAction
variable {R : Type*} [NonAssocSemiring R]

@[simp] theorem permMatrix_mul_matrix_apply (σ : Equiv.Perm (ZMod n))
    (A : Matrix (ZMod n) (ZMod n) R) (i j : ZMod n) :
    (permMatrix R σ * A) i j = A (σ.symm i) j := by
  rw [permMatrix_def, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id]

/-- Left multiplication by $P_\phi$ swaps the $i$-th and $(1 - i)$-th rows. -/
theorem permMatrix_flipPerm_mul_apply (A : Matrix (ZMod n) (ZMod n) R) (i j : ZMod n) :
    (permMatrix R (flipPerm n) * A) i j = A (flipPerm n i) j := by
  rw [permMatrix_mul_matrix_apply, flipPerm_symm]

/-- Left multiplication by $P_\phi$ sends the $c$-th broken diagonal sum to $(1 - c)$-th
anti-diagonal sum. -/
theorem brokenDiagSum_permMatrix_flipPerm_mul (c : ZMod n) (A : Matrix (ZMod n) (ZMod n) R) :
    brokenDiagSum c (permMatrix R (flipPerm n) * A) = brokenAntiDiagSum (1 - c) A := by
  simp only [brokenDiagSum_def, brokenAntiDiagSum_def, permMatrix_flipPerm_mul_apply,
    flipPerm_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring_nf

/-- Left multiplication by $P_\phi$ sends the $c$-th broken anti-diagonal sum to $(1 - c)$-th
diagonal sum. -/
theorem brokenAntiDiagSum_permMatrix_flipPerm_mul (c : ZMod n) (A : Matrix (ZMod n) (ZMod n) R) :
    brokenAntiDiagSum c (permMatrix R (flipPerm n) * A) = brokenDiagSum (1 - c) A := by
  simp only [brokenDiagSum_def, brokenAntiDiagSum_def, permMatrix_flipPerm_mul_apply,
    flipPerm_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring_nf

/-- Left multiplication by $P_\phi$ turns the main diagonal sum into the main anti-diagonal sum. -/
theorem mainDiagSum_permMatrix_flipPerm_mul (A : Matrix (ZMod n) (ZMod n) R) :
    mainDiagSum (permMatrix R (flipPerm n) * A) = mainAntiDiagSum A := by
  rw [mainDiagSum_def, brokenDiagSum_permMatrix_flipPerm_mul, sub_zero, mainAntiDiagSum_def]

/-- Left multiplication by $P_\phi$ turns the main anti-diagonal sum into the main diagonal sum. -/
theorem mainAntiDiagSum_permMatrix_flipPerm_mul (A : Matrix (ZMod n) (ZMod n) R) :
    mainAntiDiagSum (permMatrix R (flipPerm n) * A) = mainDiagSum A := by
  rw [mainAntiDiagSum_def, brokenAntiDiagSum_permMatrix_flipPerm_mul, sub_self, mainDiagSum_def]

/-- Left multiplication by $P_{\kappa^k}$ ($k \in \mathbb{N}$) cyclically shifts rows by $k$. -/
theorem permMatrix_shiftPerm_pow_mul_apply (k : ℕ) (A : Matrix (ZMod n) (ZMod n) R)
    (i j : ZMod n) : (permMatrix R (shiftPerm n ^ k) * A) i j = A (i - k) j := by
  rw [permMatrix_mul_matrix_apply]
  exact congrArg (A · j) ((shiftPerm n ^ k).injective
    (by rw [Equiv.apply_symm_apply, shiftPerm_pow_apply, sub_add_cancel]))

/-- Left multiplication by $P_{\kappa^k}$ ($k \in \mathbb{N}$) shifts broken diagonal indices. -/
theorem brokenDiagSum_permMatrix_shiftPerm_pow_mul (k : ℕ) (c : ZMod n)
    (A : Matrix (ZMod n) (ZMod n) R) :
    brokenDiagSum c (permMatrix R (shiftPerm n ^ k) * A) = brokenDiagSum (c - (k : ZMod n)) A := by
  simp only [brokenDiagSum_def, permMatrix_shiftPerm_pow_mul_apply, add_sub_assoc]

/-- Left multiplication by $P_{\kappa^k}$ ($k \in \mathbb{N}$) shifts broken anti-diagonal indices.
-/
theorem brokenAntiDiagSum_permMatrix_shiftPerm_pow_mul (k : ℕ) (c : ZMod n)
    (A : Matrix (ZMod n) (ZMod n) R) :
    brokenAntiDiagSum c (permMatrix R (shiftPerm n ^ k) * A) =
      brokenAntiDiagSum (c - (k : ZMod n)) A := by
  simp only [brokenAntiDiagSum_def, permMatrix_shiftPerm_pow_mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring_nf

/-- Left multiplication by $P_{\kappa^k}$ moves the $(-k)$-th broken diagonal to main diagonal. -/
theorem mainDiagSum_permMatrix_shiftPerm_pow_mul (k : ℕ) (A : Matrix (ZMod n) (ZMod n) R) :
    mainDiagSum (permMatrix R (shiftPerm n ^ k) * A) = brokenDiagSum (-(k : ZMod n)) A := by
  rw [mainDiagSum_def, brokenDiagSum_permMatrix_shiftPerm_pow_mul, zero_sub]

/-- Left multiplication by $P_{\kappa^k}$ moves $(1 - k)$-th broken anti-diagonal to main. -/
theorem mainAntiDiagSum_permMatrix_shiftPerm_pow_mul (k : ℕ) (A : Matrix (ZMod n) (ZMod n) R) :
    mainAntiDiagSum (permMatrix R (shiftPerm n ^ k) * A) =
      brokenAntiDiagSum (1 - (k : ZMod n)) A := by
  rw [mainAntiDiagSum_def, brokenAntiDiagSum_permMatrix_shiftPerm_pow_mul]

end MatrixAction

/-- A permutation $\sigma$ on `ZMod n` ($n \neq 0$) is magic when $P_\sigma$ is magic with sum $1$.
-/
def IsMagicPerm (σ : Equiv.Perm (ZMod n)) : Prop := IsMagicWith (1 : ℕ) (permMatrix ℕ σ)

theorem isMagicPerm_def (σ : Equiv.Perm (ZMod n)) :
    IsMagicPerm σ = IsMagicWith (1 : ℕ) (permMatrix ℕ σ) := by exact rfl

private lemma brokenDiagSum_permMatrix_int_eq_one_iff (σ : Equiv.Perm (ZMod n)) (c : ZMod n) :
    brokenDiagSum c (permMatrix ℤ σ) = 1 ↔ brokenDiagSum c (permMatrix ℕ σ) = 1 := by
  have hc : brokenDiagSum c (permMatrix ℤ σ) = Nat.cast (brokenDiagSum c (permMatrix ℕ σ)) := by
    simp [brokenDiagSum_def]
  rw [hc, Nat.cast_eq_one]

private lemma brokenAntiDiagSum_permMatrix_int_eq_one_iff (σ : Equiv.Perm (ZMod n)) (c : ZMod n) :
    brokenAntiDiagSum c (permMatrix ℤ σ) = 1 ↔ brokenAntiDiagSum c (permMatrix ℕ σ) = 1 := by
  have hc : brokenAntiDiagSum c (permMatrix ℤ σ) =
      Nat.cast (brokenAntiDiagSum c (permMatrix ℕ σ)) := by simp [brokenAntiDiagSum_def]
  rw [hc, Nat.cast_eq_one]

/-- `permMatrix ℕ σ` is magic if and only if `σ` is a magic permutation. -/
theorem isMagic_permMatrix_nat_iff {σ : Equiv.Perm (ZMod n)} :
    IsMagic (permMatrix ℕ σ) ↔ IsMagicPerm σ := by
  rw [isMagic_iff, isMagicPerm_def]
  exact ⟨fun ⟨s, hs⟩ ↦ (isSemimagicWith_one_permMatrix ℕ σ).eq hs.1 ▸ hs, fun h ↦ ⟨1, h⟩⟩

/-- `permMatrix ℤ σ` is magic if and only if `σ` is a magic permutation. -/
theorem isMagic_permMatrix_int_iff {σ : Equiv.Perm (ZMod n)} :
    IsMagic (permMatrix ℤ σ) ↔ IsMagicPerm σ := by
  rw [isMagic_iff, isMagicPerm_def]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ⟨1, isSemimagicWith_one_permMatrix ℤ σ,
    (brokenDiagSum_permMatrix_int_eq_one_iff σ 0).mpr h.2.1,
    (brokenAntiDiagSum_permMatrix_int_eq_one_iff σ 1).mpr h.2.2⟩⟩
  obtain rfl : s = 1 := ((isSemimagicWith_one_permMatrix ℤ σ).eq hs.1).symm
  exact ⟨isSemimagicWith_one_permMatrix ℕ σ,
    (brokenDiagSum_permMatrix_int_eq_one_iff σ 0).mp hs.2.1,
    (brokenAntiDiagSum_permMatrix_int_eq_one_iff σ 1).mp hs.2.2⟩

/-- A permutation $\sigma$ on `ZMod n` ($n \neq 0$) is panmagic when $P_\sigma$ is panmagic with
sum $1$. -/
def IsPanmagicPerm (σ : Equiv.Perm (ZMod n)) : Prop := IsPanmagicWith (1 : ℕ) (permMatrix ℕ σ)

theorem isPanmagicPerm_def (σ : Equiv.Perm (ZMod n)) :
    IsPanmagicPerm σ = IsPanmagicWith (1 : ℕ) (permMatrix ℕ σ) := by exact rfl

/-- Every panmagic permutation is a magic permutation. -/
theorem IsPanmagicPerm.isMagicPerm {σ : Equiv.Perm (ZMod n)} (h : IsPanmagicPerm σ) :
    IsMagicPerm σ := by
  exact IsPanmagicWith.isMagicWith h

/-- `permMatrix ℕ σ` is panmagic if and only if `σ` is a panmagic permutation. -/
theorem isPanmagic_permMatrix_nat_iff {σ : Equiv.Perm (ZMod n)} :
    IsPanmagic (permMatrix ℕ σ) ↔ IsPanmagicPerm σ := by
  rw [isPanmagic_iff, isPanmagicPerm_def]
  exact ⟨fun ⟨s, hs⟩ ↦ (isSemimagicWith_one_permMatrix ℕ σ).eq hs.1 ▸ hs, fun h ↦ ⟨1, h⟩⟩

/-- `permMatrix ℤ σ` is panmagic if and only if `σ` is a panmagic permutation. -/
theorem isPanmagic_permMatrix_int_iff {σ : Equiv.Perm (ZMod n)} :
    IsPanmagic (permMatrix ℤ σ) ↔ IsPanmagicPerm σ := by
  rw [isPanmagic_iff, isPanmagicPerm_def]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ⟨1, isSemimagicWith_one_permMatrix ℤ σ,
    fun c ↦ (brokenDiagSum_permMatrix_int_eq_one_iff σ c).mpr (h.2.1 c),
    fun c ↦ (brokenAntiDiagSum_permMatrix_int_eq_one_iff σ c).mpr (h.2.2 c)⟩⟩
  obtain rfl : s = 1 := ((isSemimagicWith_one_permMatrix ℤ σ).eq hs.1).symm
  exact ⟨isSemimagicWith_one_permMatrix ℕ σ,
    fun c ↦ (brokenDiagSum_permMatrix_int_eq_one_iff σ c).mp (hs.2.1 c),
    fun c ↦ (brokenAntiDiagSum_permMatrix_int_eq_one_iff σ c).mp (hs.2.2 c)⟩

/-- Fixed-point and flipped-point characterization of magic permutations. -/
theorem isMagicPerm_iff_card_fixed_and_flipped {σ : Equiv.Perm (ZMod n)} :
    IsMagicPerm σ ↔
      Fintype.card {i : ZMod n // σ i = i} = 1 ∧
        Fintype.card {i : ZMod n // σ i = flipPerm n i} = 1 := by
  rw [isMagicPerm_def, isMagicWith_iff]
  have hfix : mainDiagSum (permMatrix ℕ σ) = Fintype.card {i : ZMod n // σ i = i} := by
    rw [mainDiagSum_def, brokenDiagSum_def, Fintype.card_subtype, Finset.card_filter]
    simp only [add_zero, permMatrix_apply]
  have hflip : mainAntiDiagSum (permMatrix ℕ σ) =
      Fintype.card {i : ZMod n // σ i = flipPerm n i} := by
    rw [mainAntiDiagSum_eq_sum_flipPerm, Fintype.card_subtype, Finset.card_filter]
    simp only [permMatrix_apply]
  rw [hfix, hflip]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isSemimagicWith_one_permMatrix ℕ σ, h⟩⟩

/-- Shift characterization of panmagic permutations ($\mathbb{N}$-powers). -/
theorem isPanmagicPerm_iff_forall_shift_isMagicPerm {σ : Equiv.Perm (ZMod n)} :
    IsPanmagicPerm σ ↔ ∀ k : ℕ, IsMagicPerm (shiftPerm n ^ k * σ) := by
  rw [isPanmagicPerm_def, isPanmagicWith_iff]
  refine ⟨?_, fun h ↦ ⟨isSemimagicWith_one_permMatrix ℕ σ, fun c ↦ ?_, fun c ↦ ?_⟩⟩
  · rintro ⟨_, hdiag, hanti⟩ k
    refine ⟨isSemimagicWith_one_permMatrix ℕ _, ?_, ?_⟩
    · rw [permMatrix_mul, mainDiagSum_permMatrix_shiftPerm_pow_mul, hdiag]
    · rw [permMatrix_mul, mainAntiDiagSum_permMatrix_shiftPerm_pow_mul, hanti]
  · have hk := (h (-c).val).2.1
    rwa [permMatrix_mul, mainDiagSum_permMatrix_shiftPerm_pow_mul, ZMod.natCast_zmod_val,
      neg_neg] at hk
  · have hk := (h (1 - c).val).2.2
    rwa [permMatrix_mul, mainAntiDiagSum_permMatrix_shiftPerm_pow_mul, ZMod.natCast_zmod_val,
      sub_sub_cancel] at hk

/-- Shift characterization of panmagic permutations ($\mathbb{Z}$-powers). -/
theorem isPanmagicPerm_iff_forall_zpow_shift_isMagicPerm {σ : Equiv.Perm (ZMod n)} :
    IsPanmagicPerm σ ↔ ∀ k : ℤ, IsMagicPerm (shiftPerm n ^ k * σ) := by
  rw [isPanmagicPerm_iff_forall_shift_isMagicPerm]
  refine ⟨fun h k ↦ ?_, fun h k ↦ by simpa only [zpow_natCast] using h k⟩
  have hz : shiftPerm n ^ k = shiftPerm n ^ (k : ZMod n).val :=
    Equiv.ext fun i ↦ by rw [shiftPerm_zpow_apply, shiftPerm_pow_apply, ZMod.natCast_zmod_val]
  exact hz ▸ h (k : ZMod n).val

private lemma forall_card_fiber_eq_one_iff_bijective {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) :
    (∀ c : α, (Finset.univ.filter fun j : α ↦ f j = c).card = 1) ↔ Function.Bijective f := by
  refine ⟨fun h ↦ ?_, fun hf c ↦ ?_⟩
  · have hsurj : Function.Surjective f := fun c ↦
      let ⟨j, hj⟩ := Finset.card_pos.mp (h c ▸ Nat.one_pos)
      ⟨j, (Finset.mem_filter.mp hj).2⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  · obtain ⟨j, hj, huniq⟩ := hf.existsUnique c
    refine Finset.card_eq_one.mpr ⟨j, Finset.ext fun x ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hj⟩

/-- Lionnet's characterization: $\sigma$ is panmagic iff $i \mapsto \sigma(i) \pm i$ are bijective.
-/
theorem isPanmagicPerm_iff_bijective_add_and_sub {σ : Equiv.Perm (ZMod n)} :
    IsPanmagicPerm σ ↔
      Function.Bijective (fun i : ZMod n ↦ σ i + i) ∧
        Function.Bijective (fun i : ZMod n ↦ σ i - i) := by
  rw [isPanmagicPerm_def, isPanmagicWith_iff]
  have hdiag : ∀ c : ZMod n, brokenDiagSum c (permMatrix ℕ σ) =
      (Finset.univ.filter fun j : ZMod n ↦ σ j - j = c).card := fun c ↦ by
    rw [brokenDiagSum_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [permMatrix_apply]
    by_cases h : σ j - j = c
    · have h' : σ j = j + c := by linear_combination h
      simp [h']
    · have h' : σ j ≠ j + c := fun hc ↦ h (by linear_combination hc)
      simp [h, h']
  have hanti : ∀ c : ZMod n, brokenAntiDiagSum c (permMatrix ℕ σ) =
      (Finset.univ.filter fun j : ZMod n ↦ σ j + j = c).card := fun c ↦ by
    rw [brokenAntiDiagSum_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [permMatrix_apply]
    by_cases h : σ j + j = c
    · have h' : σ j = c - j := by linear_combination h
      simp [h']
    · have h' : σ j ≠ c - j := fun hc ↦ h (by linear_combination hc)
      simp [h, h']
  simp_rw [hdiag, hanti, forall_card_fiber_eq_one_iff_bijective]
  exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨isSemimagicWith_one_permMatrix ℕ σ, h.2, h.1⟩⟩

end PermMatrix

end Papers.arxiv_2606_23735
