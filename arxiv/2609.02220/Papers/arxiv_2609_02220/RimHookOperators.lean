module

/-
Source paper attribution (adapted work):
Title: Recurrences for permutations with long increasing subsequences
Authors / Creators: Manuel Kauers, Chen Wang
Source: arXiv:2609.02220v1 (submitted 2026-09-02, updated 2026-09-03),
https://arxiv.org/abs/2609.02220v1
Copyright © 2026 Manuel Kauers, Chen Wang (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
This work is provided without warranties (disclaimer of warranties, Section 5 of CC BY 4.0).
Adapted work: AI-generated Lean 4 formalization modified and adapted from the source preprint.
No endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2609_02220.Basic
public import TauCeti.GroupTheory.Perm.SumCongr
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import PaperLib.RepresentationTheory.Symmetric.Branching
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Rim-Hook Operators, Parseval Identity, and Long-First-Row Branching Relations

This module formalizes the representation-theoretic operator identities from Section 3 of
Kauers and Wang, *Recurrences for permutations with long increasing subsequences*
(`arXiv:2609.02220v1`, submitted 2026-09-02, updated 2026-09-03):

1. **Regular element branching**:
   - `PermLIS.rimRemOp_one_regElem`: $D_1 R_{n+1} = (n + 1) R_n$.
   - `PermLIS.rimAddOp_one_regElem`: $U_1 R_n = R_{n+1}$.
2. **Character-norm formulas and the Parseval identity (Lemma 1)**:
   - `PermLIS.norm_sq_eq_inv_factorial_sum_spechtChar` (Eq. (7)):
     $\|V\|^2 = \frac{1}{m!} \sum_{\sigma \in S_m} (\sum_\lambda v_\lambda \chi^\lambda(\sigma))^2$.
   - `PermLIS.norm_sq_rimRemOp_eq_inv_factorial_sum_spechtChar` (Eq. (8)):
     $\|D_s V\|^2 = \frac{1}{m!} \sum_{\tau \in S_m}
       (\sum_\lambda v_\lambda \chi^\lambda(c_s \tau))^2$.
   - `PermLIS.sum_norm_sq_rimRemoval_eq` (Lemma 1, Eq. (6)):
     $\sum_{s=1}^m \|D_s V\|^2 = m \|V\|^2$.
3. **Vanishing of higher rim-hook removals on $R_n$ (Lemma 2)**:
   - `PermLIS.rimRemOp_regElem_eq_zero` and `PermLIS.rimRemoval_regElem_eq_zero`:
     $D_s R_n = 0$ for $n \ge s \ge 2$.
4. **Long-first-row operator identities (Lemmas 3–4)**:
   - `PermLIS.rimRemOp_longRowElem_eq_neg` and `PermLIS.rimRemoval_longRowElem_eq_neg`
     (Eq. (9)): $D_s W_{k,m} = -W_{k+s, m-s}$ for $m \le k + 1$ and $2 \le s \le m$.
   - `PermLIS.rimRemOp_one_longRowElem` and `PermLIS.rimRemoval_one_longRowElem` (Eq. (10)):
     $D_1 W_{l,m} = (l + m) W_{l, m-1} - W_{l+1, m-1}$ for $l \ge 1$ and $1 \le m \le l + 1$.
   - `PermLIS.rimAddOp_one_longRowElem` (Eq. (11)):
     $U_1 W_{l,m} = W_{l, m+1} - W_{l-1, m+1}$ for $l \ge 1$ and $0 \le m < l$.

## Main declarations

* `PermLIS.rimRemOp_one_regElem`, `PermLIS.rimAddOp_one_regElem`
* `PermLIS.norm_sq_eq_inv_factorial_sum_spechtChar`
* `PermLIS.norm_sq_rimRemOp_eq_inv_factorial_sum_spechtChar`
* `PermLIS.sum_norm_sq_rimRemoval_eq`
* `PermLIS.rimRemOp_regElem_eq_zero`, `PermLIS.rimRemoval_regElem_eq_zero`
* `PermLIS.rimRemOp_longRowElem_eq_neg`, `PermLIS.rimRemoval_longRowElem_eq_neg`
* `PermLIS.rimRemOp_one_longRowElem`, `PermLIS.rimRemoval_one_longRowElem`
* `PermLIS.rimAddOp_one_longRowElem`

## Source correspondence

* Section 3 (`main.tex:257-259`): `PermLIS.rimRemOp_one_regElem`, `PermLIS.rimAddOp_one_regElem`.
* Lemma 1 (Eq. (6), Eq. (7), Eq. (8)):
  `PermLIS.norm_sq_eq_inv_factorial_sum_spechtChar`,
  `PermLIS.norm_sq_rimRemOp_eq_inv_factorial_sum_spechtChar`, `PermLIS.sum_norm_sq_rimRemoval_eq`.
* Lemma 2: `PermLIS.rimRemOp_regElem_eq_zero`,
  `PermLIS.rimRemoval_regElem_eq_zero`.
* Lemma 3 (Eq. (9)): `PermLIS.rimRemOp_longRowElem_eq_neg`,
  `PermLIS.rimRemoval_longRowElem_eq_neg`.
* Lemma 4 (Eq. (10), Eq. (11)):
  `PermLIS.rimRemOp_one_longRowElem`, `PermLIS.rimRemoval_one_longRowElem`,
  `PermLIS.rimAddOp_one_longRowElem`.

-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_02220.PermLIS

open YoungDiagram

private theorem eq_of_inner_partVec_eq {m : ℕ} {x y : PartitionSpace m}
    (h : ∀ mu : m.Partition, ⟪partVec mu, x⟫ = ⟪partVec mu, y⟫) : x = y := by
  rw [← sum_inner_smul_partVec x, ← sum_inner_smul_partVec y]
  exact Finset.sum_congr rfl fun mu _ ↦ by rw [h mu]

private theorem inner_partVec_rimRemOp_apply {m s : ℕ} (V : PartitionSpace (m + s))
    (mu : m.Partition) :
    ⟪partVec mu, rimRemOp m s V⟫ =
      let _ := Classical.propDecidable
      ∑ lam : (m + s).Partition with (ofPartition lam).IsRimHook (ofPartition mu),
        (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu) * ⟪partVec lam, V⟫ := by
  classical
  conv_lhs => rw [← sum_inner_smul_partVec V]
  rw [map_sum, inner_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, inner_smul_right, ← real_inner_comm (partVec mu), inner_rimRemOp_partVec]
  split_ifs <;> ring

private theorem inner_partVec_rimAddOp_apply {m s : ℕ} (V : PartitionSpace m)
    (lam : (m + s).Partition) :
    ⟪partVec lam, rimAddOp m s V⟫ =
      let _ := Classical.propDecidable
      ∑ mu : m.Partition with (ofPartition lam).IsRimHook (ofPartition mu),
        (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu) * ⟪partVec mu, V⟫ := by
  classical
  conv_lhs => rw [← sum_inner_smul_partVec V]
  rw [map_sum, inner_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [map_smul, inner_smul_right, inner_rimAddOp_partVec]
  split_ifs <;> ring

private theorem ofPartition_cast {a b : ℕ} (h : a = b) (p : a.Partition) :
    ofPartition (Equiv.cast (congrArg Nat.Partition h) p) = ofPartition p := by
  subst h; rfl

private theorem standardCount_ofPartition_cast {a b : ℕ} (h : a = b) (p : a.Partition) :
    TauCeti.standardCount (ofPartition (Equiv.cast (congrArg Nat.Partition h) p)) =
      TauCeti.standardCount (ofPartition p) := by
  subst h; rfl

private theorem spechtChar_equivCast {a b : ℕ} (h : a = b) (lam : a.Partition)
    (σ : Equiv.Perm (Fin b)) :
    TauCeti.spechtChar (Equiv.cast (congrArg Nat.Partition h) lam) σ =
      TauCeti.spechtChar lam ((finCongr h.symm).permCongr σ) := by
  subst h
  simp

private theorem inner_partVec_equivCast {a b : ℕ} (h : a = b) (V : PartitionSpace a)
    (lam : a.Partition) :
    ⟪partVec (Equiv.cast (congrArg Nat.Partition h) lam),
      ((partBasis a).equiv (partBasis b) (Equiv.cast (congrArg Nat.Partition h))) V⟫ =
      ⟪partVec lam, V⟫ := by
  have he := (partBasis a).equiv_apply_basis (partBasis b)
    (Equiv.cast (congrArg Nat.Partition h)) lam
  rw [partVec_def, partVec_def, ← he, LinearIsometryEquiv.inner_map_map]

private theorem rowLen_zero_le {m : ℕ} (lam : m.Partition) :
    (ofPartition lam).rowLen 0 ≤ m := by
  rw [YoungDiagram.rowLen_ofPartition]
  cases hs : lam.parts.sort (· ≥ ·) with
  | nil => simp
  | cons a t =>
    have hsum : (a :: t).sum = m := hs ▸ lam.sum_sort_parts
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    rw [List.sum_cons] at hsum
    omega

private theorem one_le_rowLen_zero {m : ℕ} (lam : (m + 1).Partition) :
    1 ≤ (ofPartition lam).rowLen 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  cases hs : lam.parts.sort (· ≥ ·) with
  | nil =>
    have hsum : ([] : List ℕ).sum = m + 1 := hs ▸ lam.sum_sort_parts
    simp at hsum
  | cons a t =>
    have ha : a ∈ lam.parts := (Multiset.mem_sort (· ≥ ·)).mp (by rw [hs]; exact List.mem_cons_self)
    exact lam.parts_pos ha

/-! ### Regular Element Branching (`D_1 R_{n+1} = (n + 1) R_n`, `U_1 R_n = R_{n+1}`) -/

/-- One-box removal on the regular representation element: $D_1 R_{n+1} = (n + 1) R_n$. -/
theorem rimRemOp_one_regElem (n : ℕ) :
    rimRemOp n 1 (regElem (n + 1)) = ((n + 1 : ℕ) : ℝ) • regElem n := by
  classical
  refine eq_of_inner_partVec_eq fun mu ↦ ?_
  rw [inner_partVec_rimRemOp_apply, inner_smul_right, inner_partVec_regElem]
  have hcard : ∀ lam : (n + 1).Partition, (ofPartition lam).card = (ofPartition mu).card + 1 :=
    fun lam ↦ by rw [card_ofPartition, card_ofPartition]
  have hsum : (∑ lam : (n + 1).Partition with (ofPartition lam).IsRimHook (ofPartition mu),
      (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu) *
        ⟪partVec lam, regElem (n + 1)⟫) =
      ∑ lam : (n + 1).Partition with ofPartition mu ≤ ofPartition lam,
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    by_cases hle : ofPartition mu ≤ ofPartition lam
    · have hrim : (ofPartition lam).IsRimHook (ofPartition mu) :=
        (isRimHook_iff_le_of_card_eq_succ (hcard lam)).mpr hle
      rw [ite_eq_left hrim, ite_eq_left hle, rimHookHeight_eq_zero_of_card_eq_succ (hcard lam) hle,
        pow_zero, one_mul, inner_partVec_regElem, TauCeti.finrank_spechtModule]
    · have hrim : ¬ (ofPartition lam).IsRimHook (ofPartition mu) :=
        fun h ↦ hle ((isRimHook_iff_le_of_card_eq_succ (hcard lam)).mp h)
      rw [ite_eq_right hrim, ite_eq_right hle]
  rw [hsum, ← Nat.cast_sum, ← TauCeti.mul_finrank_spechtModule_eq_sum_le mu, Nat.cast_mul,
    TauCeti.finrank_spechtModule]

/-- One-box addition on the regular representation element: $U_1 R_n = R_{n+1}$. -/
theorem rimAddOp_one_regElem (n : ℕ) :
    rimAddOp n 1 (regElem n) = regElem (n + 1) := by
  classical
  refine eq_of_inner_partVec_eq fun lam ↦ ?_
  rw [inner_partVec_rimAddOp_apply, inner_partVec_regElem]
  have hcard : ∀ mu : n.Partition, (ofPartition lam).card = (ofPartition mu).card + 1 :=
    fun mu ↦ by rw [card_ofPartition, card_ofPartition]
  have hsum : (∑ mu : n.Partition with (ofPartition lam).IsRimHook (ofPartition mu),
      (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu) *
        ⟪partVec mu, regElem n⟫) =
      ∑ mu : n.Partition with ofPartition mu ≤ ofPartition lam,
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) mu) : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    by_cases hle : ofPartition mu ≤ ofPartition lam
    · have hrim : (ofPartition lam).IsRimHook (ofPartition mu) :=
        (isRimHook_iff_le_of_card_eq_succ (hcard mu)).mpr hle
      rw [ite_eq_left hrim, ite_eq_left hle, rimHookHeight_eq_zero_of_card_eq_succ (hcard mu) hle,
        pow_zero, one_mul, inner_partVec_regElem, TauCeti.finrank_spechtModule]
    · have hrim : ¬ (ofPartition lam).IsRimHook (ofPartition mu) :=
        fun h ↦ hle ((isRimHook_iff_le_of_card_eq_succ (hcard mu)).mp h)
      rw [ite_eq_right hrim, ite_eq_right hle]
  rw [hsum, ← Nat.cast_sum, ← TauCeti.finrank_spechtModule_eq_sum_le lam,
    TauCeti.finrank_spechtModule]

/-! ### Character Orthogonality, `eq:vnorm`, `eq:dvnorm`, and `lem:parseval` -/

private theorem sum_spechtChar_mul_spechtChar_perm {m : ℕ} (lam eta : m.Partition) :
    ∑ σ : Equiv.Perm (Fin m), (TauCeti.spechtChar lam σ : ℝ) * TauCeti.spechtChar eta σ =
      if lam = eta then (m.factorial : ℝ) else 0 := by
  have hc : ∑ σ : Equiv.Perm (Fin m),
      (TauCeti.spechtChar lam σ : ℂ) * TauCeti.spechtChar eta σ =
      if lam = eta then (m.factorial : ℂ) else 0 := by
    let _ : Invertible (Nat.card (Equiv.Perm (Fin m)) : ℂ) := invertibleOfNonzero (by simp)
    have horth := TauCeti.ClassFunction.characterPairing_ofFDRep_orthonormal
      (TauCeti.spechtModuleℂ lam) (TauCeti.spechtModuleℂ eta)
    rw [TauCeti.ClassFunction.characterPairing_ofFDRep, TauCeti.spechtModuleℂ_iso_iff,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at horth
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    have hsum := congrArg ((m.factorial : ℂ) * ·) horth
    rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul] at hsum
    have hcast : ∀ σ : Equiv.Perm (Fin m),
        (TauCeti.spechtModuleℂ lam).character σ * (TauCeti.spechtModuleℂ eta).character σ⁻¹ =
          (TauCeti.spechtChar lam σ : ℂ) * TauCeti.spechtChar eta σ := fun σ ↦ by
      rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.character_spechtModuleℂ_intCast,
        TauCeti.spechtChar_eq_of_partition_eq eta
          (Nat.Partition.ext (Equiv.Perm.parts_partition_inv σ))]
    simp_rw [← hcast, hsum]
    split_ifs <;> ring
  have hr := congrArg Complex.re hc
  rw [Complex.re_sum] at hr
  refine Eq.trans ?_ (hr.trans (by split_ifs <;> simp))
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  norm_cast

/-- Character-orthogonality norm formula: for every $V = \sum_{\lambda \vdash m} v_\lambda
x_\lambda \in P_m$,
$\|V\|^2 = \frac{1}{m!} \sum_{\sigma \in S_m} (\sum_\lambda v_\lambda \chi^\lambda(\sigma))^2$. -/
theorem norm_sq_eq_inv_factorial_sum_spechtChar {m : ℕ} (V : PartitionSpace m) :
    ‖V‖ ^ 2 = (m.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m),
      (∑ lam : m.Partition, ⟪partVec lam, V⟫ * (TauCeti.spechtChar lam σ : ℝ)) ^ 2 := by
  have hsq : ∀ σ : Equiv.Perm (Fin m),
      (∑ lam : m.Partition, ⟪partVec lam, V⟫ * (TauCeti.spechtChar lam σ : ℝ)) ^ 2 =
      ∑ lam : m.Partition, ∑ eta : m.Partition,
        (⟪partVec lam, V⟫ * ⟪partVec eta, V⟫) *
          ((TauCeti.spechtChar lam σ : ℝ) * TauCeti.spechtChar eta σ) := fun σ ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun eta _ ↦ ?_
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : (∑ lam : m.Partition, ∑ σ : Equiv.Perm (Fin m), ∑ eta : m.Partition,
      (⟪partVec lam, V⟫ * ⟪partVec eta, V⟫) *
        ((TauCeti.spechtChar lam σ : ℝ) * TauCeti.spechtChar eta σ)) =
      ∑ lam : m.Partition, ∑ eta : m.Partition,
        (⟪partVec lam, V⟫ * ⟪partVec eta, V⟫) *
          ∑ σ : Equiv.Perm (Fin m), (TauCeti.spechtChar lam σ : ℝ) * TauCeti.spechtChar eta σ := by
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun eta _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hswap]
  simp_rw [sum_spechtChar_mul_spechtChar_perm]
  have hinner (lam : m.Partition) :
      (∑ eta : m.Partition, (⟪partVec lam, V⟫ * ⟪partVec eta, V⟫) *
        if lam = eta then (m.factorial : ℝ) else 0) = (m.factorial : ℝ) * ⟪partVec lam, V⟫ ^ 2 := by
    rw [Finset.sum_eq_single lam]
    · simp [sq]; ring
    · intro eta _ hne
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ lam) h
  simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  rw [inv_mul_cancel₀ hfac, one_mul, norm_sq_eq_sum_inner_sq]

/-- Rim-hook removal character-norm formula: for `s ≥ 1` and `V ∈ P_{m + s}`,
$\|D_s V\|^2 = \frac{1}{m!} \sum_{\tau \in S_m}
(\sum_\lambda v_\lambda \chi^\lambda(\tau \oplus c_s))^2$,
where $c_s$ is the canonical $s$-cycle `finRotate s` on the last `s` coordinates. -/
theorem norm_sq_rimRemOp_eq_inv_factorial_sum_spechtChar {m s : ℕ} (hs : 1 ≤ s)
    (V : PartitionSpace (m + s)) :
    ‖rimRemOp m s V‖ ^ 2 = (m.factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
      (∑ lam : (m + s).Partition, ⟪partVec lam, V⟫ *
        (TauCeti.spechtChar lam (Equiv.Perm.finSumPerm τ (finRotate s)) : ℝ)) ^ 2 := by
  classical
  rw [norm_sq_eq_inv_factorial_sum_spechtChar (rimRemOp m s V)]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 1
  simp_rw [inner_partVec_rimRemOp_apply, Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hmn := TauCeti.spechtChar_eq_sum_rimHook lam (Equiv.Perm.finSumPerm τ (finRotate s)) τ
    (by
      rw [Equiv.Perm.parts_partition_finSumPerm, TauCeti.parts_partition_finRotate (by omega),
        add_comm, Multiset.singleton_add])
  have hmnR := congrArg (Int.cast : ℤ → ℝ) hmn
  push_cast at hmnR
  rw [hmnR, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  split_ifs <;> ring

private def remFinset {m' r : ℕ} (f : Fin r ↪ Fin m') : Finset (Fin m') :=
  Finset.univ \ Finset.univ.image f

private theorem remFinset_card {m' r : ℕ} (f : Fin r ↪ Fin m') :
    (remFinset f).card = m' - r := by
  rw [remFinset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ f.injective, Finset.card_univ,
    Fintype.card_fin]

private noncomputable def remEquiv {m' r : ℕ} (f : Fin r ↪ Fin m') :
    Fin (m' - r) ≃ ↥(remFinset f) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, remFinset_card f])).symm

private noncomputable def packFun {m' r : ℕ} (f : Fin r ↪ Fin m') :
    Fin (m' - r) ⊕ Fin (r + 1) → Fin (m' + 1)
  | Sum.inl i => ((remEquiv f i).1).castSucc
  | Sum.inr j => Fin.lastCases (Fin.last m') (fun k ↦ (f k).castSucc) j

private theorem packFun_injective {m' r : ℕ} (f : Fin r ↪ Fin m') :
    Function.Injective (packFun f) := by
  rintro (i₁ | j₁) (i₂ | j₂) h
  · dsimp only [packFun] at h
    exact congrArg Sum.inl ((remEquiv f).injective (Subtype.ext (Fin.castSucc_injective _ h)))
  · dsimp only [packFun] at h
    revert h
    refine Fin.lastCases ?_ (fun k ↦ ?_) j₂
    · simp only [Fin.lastCases_last]
      exact fun h0 ↦ absurd h0 (Fin.castSucc_ne_last _)
    · simp only [Fin.lastCases_castSucc]
      intro h0
      have hmem : f k ∈ remFinset f := Fin.castSucc_injective _ h0 ▸ (remEquiv f i₁).2
      exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
        (Finset.mem_sdiff.mp hmem).2
  · dsimp only [packFun] at h
    revert h
    refine Fin.lastCases ?_ (fun k ↦ ?_) j₁
    · simp only [Fin.lastCases_last]
      exact fun h0 ↦ absurd h0.symm (Fin.castSucc_ne_last _)
    · simp only [Fin.lastCases_castSucc]
      intro h0
      have hmem : f k ∈ remFinset f := Fin.castSucc_injective _ h0.symm ▸ (remEquiv f i₂).2
      exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
        (Finset.mem_sdiff.mp hmem).2
  · dsimp only [packFun] at h
    refine congrArg Sum.inr ?_
    revert h
    refine Fin.lastCases ?_ (fun k₁ ↦ ?_) j₁ <;> refine Fin.lastCases ?_ (fun k₂ ↦ ?_) j₂
    · exact fun _ ↦ rfl
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact fun h0 ↦ absurd h0.symm (Fin.castSucc_ne_last _)
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact fun h0 ↦ absurd h0 (Fin.castSucc_ne_last _)
    · simp only [Fin.lastCases_castSucc]
      intro h0
      exact congrArg Fin.castSucc (f.injective (Fin.castSucc_injective _ h0))

private noncomputable def packEquiv {m' r : ℕ} (hr : r ≤ m') (f : Fin r ↪ Fin m') :
    Fin ((m' - r) + (r + 1)) ≃ Fin (m' + 1) :=
  finSumFinEquiv.symm.trans (Equiv.ofBijective (packFun f)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨packFun_injective f, by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      omega⟩))

private theorem packEquiv_natAdd {m' r : ℕ} (hr : r ≤ m') (f : Fin r ↪ Fin m')
    (j : Fin (r + 1)) :
    packEquiv hr f (Fin.natAdd (m' - r) j) =
      Fin.lastCases (Fin.last m') (fun k ↦ (f k).castSucc) j := by
  simp [packEquiv, packFun]

private theorem iterate_finRotate_last (r j : ℕ) :
    ((finRotate (r + 1))^[j] (Fin.last r)) =
      if h : j % (r + 1) = 0 then Fin.last r
      else Fin.castSucc ⟨j % (r + 1) - 1, by
        have hlt := Nat.mod_lt j (Nat.succ_pos r)
        rw [Nat.succ_eq_add_one] at hlt
        omega⟩ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [finRotate_one]
    · have hmod := Nat.mod_lt j (Nat.succ_pos r)
      rw [Nat.succ_eq_add_one] at hmod
      have hj : (j + 1) % (r + 1) = if j % (r + 1) = r then 0 else j % (r + 1) + 1 := by
        split_ifs with h
        · rw [← Nat.div_add_mod j (r + 1), h]
          have : (r + 1) * (j / (r + 1)) + r + 1 = (r + 1) * (j / (r + 1) + 1) := by ring
          rw [this, Nat.mul_mod_right]
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r + 1), Nat.mod_eq_of_lt (by omega)]
      by_cases h0 : j % (r + 1) = 0
      · rw [dite_eq_left h0, finRotate_last]
        have hj1 : (j + 1) % (r + 1) = 1 := by rw [hj, ite_eq_right (by omega), h0]
        rw [dite_eq_right (by omega : (j + 1) % (r + 1) ≠ 0)]
        ext
        simp [hj1]
      · rw [dite_eq_right h0]
        by_cases hlast : j % (r + 1) = r
        · have hj0 : (j + 1) % (r + 1) = 0 := by rw [hj, ite_eq_left hlast]
          rw [dite_eq_left hj0]
          have hne : (Fin.castSucc ⟨j % (r + 1) - 1, by omega⟩ : Fin (r + 1)) ≠ Fin.last r :=
            Fin.castSucc_ne_last _
          ext
          rw [coe_finRotate, ite_eq_right hne]
          simp only [Fin.val_castSucc, Fin.val_last]
          omega
        · have hj1 : (j + 1) % (r + 1) = j % (r + 1) + 1 := by rw [hj, ite_eq_right hlast]
          rw [dite_eq_right (by omega : (j + 1) % (r + 1) ≠ 0)]
          have hne : (Fin.castSucc ⟨j % (r + 1) - 1, by omega⟩ : Fin (r + 1)) ≠ Fin.last r :=
            Fin.castSucc_ne_last _
          ext
          rw [coe_finRotate, ite_eq_right hne]
          simp only [Fin.val_castSucc, hj1]
          omega

private noncomputable def packPerm (m' : ℕ) (r : Fin (m' + 1)) (f : Fin r.1 ↪ Fin m')
    (τ : Equiv.Perm (Fin (m' - r.1))) : Equiv.Perm (Fin (m' + 1)) :=
  (packEquiv (Nat.le_of_lt_succ r.isLt) f).permCongr
    (Equiv.Perm.finSumPerm τ (finRotate (r.1 + 1)))

private theorem iterate_packPerm_last (m' : ℕ) (r : Fin (m' + 1)) (f : Fin r.1 ↪ Fin m')
    (τ : Equiv.Perm (Fin (m' - r.1))) (j : ℕ) :
    (packPerm m' r f τ)^[j] (Fin.last m') =
      if h : j % (r.1 + 1) = 0 then Fin.last m'
      else (f ⟨j % (r.1 + 1) - 1, by
        have hlt := Nat.mod_lt j (Nat.succ_pos r.1)
        rw [Nat.succ_eq_add_one] at hlt
        omega⟩).castSucc := by
  have hr := Nat.le_of_lt_succ r.isLt
  have hlast : Fin.last m' = packEquiv hr f (Fin.natAdd (m' - r.1) (Fin.last r.1)) := by
    rw [packEquiv_natAdd, Fin.lastCases_last]
  have hiter : ∀ k : ℕ,
      (packPerm m' r f τ)^[k] (packEquiv hr f (Fin.natAdd (m' - r.1) (Fin.last r.1))) =
        packEquiv hr f (Fin.natAdd (m' - r.1) ((finRotate (r.1 + 1))^[k] (Fin.last r.1))) :=
    fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        simp only [packPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          Equiv.Perm.finSumPerm_apply_natAdd]
  rw [hlast, hiter j, iterate_finRotate_last]
  by_cases h0 : j % (r.1 + 1) = 0
  · rw [dite_eq_left h0, dite_eq_left h0, packEquiv_natAdd, Fin.lastCases_last]
  · rw [dite_eq_right h0, dite_eq_right h0, packEquiv_natAdd, Fin.lastCases_castSucc]

private theorem minimalPeriod_packPerm_last (m' : ℕ) (r : Fin (m' + 1)) (f : Fin r.1 ↪ Fin m')
    (τ : Equiv.Perm (Fin (m' - r.1))) :
    Function.minimalPeriod (packPerm m' r f τ) (Fin.last m') = r.1 + 1 := by
  have hper : Function.IsPeriodicPt (packPerm m' r f τ) (r.1 + 1) (Fin.last m') := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, iterate_packPerm_last]
  have hpos : 0 < Function.minimalPeriod (packPerm m' r f τ) (Fin.last m') :=
    hper.minimalPeriod_pos (Nat.succ_pos r.1)
  have hle : Function.minimalPeriod (packPerm m' r f τ) (Fin.last m') ≤ r.1 + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r.1) hper.minimalPeriod_dvd
  apply Nat.le_antisymm hle
  by_contra hlt
  have hp_lt : Function.minimalPeriod (packPerm m' r f τ) (Fin.last m') < r.1 + 1 :=
    Nat.lt_of_not_ge hlt
  have hfp : (packPerm m' r f τ)^[Function.minimalPeriod (packPerm m' r f τ) (Fin.last m')]
      (Fin.last m') = Fin.last m' :=
    Function.iterate_minimalPeriod
  rw [iterate_packPerm_last,
    dite_eq_right (by rw [Nat.mod_eq_of_lt hp_lt]; exact hpos.ne')] at hfp
  exact (Fin.castSucc_ne_last _) hfp

private theorem packPerm_injective (m' : ℕ) :
    Function.Injective
      (fun x : Σ r : Fin (m' + 1), (Fin r.1 ↪ Fin m') × Equiv.Perm (Fin (m' - r.1)) ↦
        packPerm m' x.1 x.2.1 x.2.2) := by
  rintro ⟨r₁, f₁, τ₁⟩ ⟨r₂, f₂, τ₂⟩ h
  dsimp only at h
  have hr_eq : r₁ = r₂ := by
    have hp := congrArg (fun σ : Equiv.Perm (Fin (m' + 1)) ↦
      Function.minimalPeriod σ (Fin.last m')) h
    rw [minimalPeriod_packPerm_last, minimalPeriod_packPerm_last] at hp
    exact Fin.ext (by omega)
  subst hr_eq
  have hf_eq : f₁ = f₂ := by
    ext k
    have hk := congrArg (fun σ : Equiv.Perm (Fin (m' + 1)) ↦
      (σ : Fin (m' + 1) → Fin (m' + 1))^[k.1 + 1] (Fin.last m')) h
    rw [iterate_packPerm_last, iterate_packPerm_last,
      dite_eq_right (by rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < r₁.1 + 1)]; omega),
      dite_eq_right (by rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < r₁.1 + 1)]; omega)] at hk
    have hk' := congrArg Fin.val (Fin.castSucc_injective _ hk)
    simpa [Nat.mod_eq_of_lt (by omega : k.1 + 1 < r₁.1 + 1)] using hk'
  subst hf_eq
  have hτ_eq : τ₁ = τ₂ := by
    ext i
    have hi := congrArg (fun σ : Equiv.Perm (Fin (m' + 1)) ↦
      σ (packEquiv (Nat.le_of_lt_succ r₁.isLt) f₁ (Fin.castAdd (r₁.1 + 1) i))) h
    simp only [packPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.Perm.finSumPerm_apply_castAdd, Equiv.apply_eq_iff_eq] at hi
    exact congrArg Fin.val (Fin.castAdd_injective _ (r₁.1 + 1) hi)
  subst hτ_eq
  rfl

private theorem card_sigma_embedding_perm (m' : ℕ) :
    Fintype.card (Σ r : Fin (m' + 1), (Fin r.1 ↪ Fin m') × Equiv.Perm (Fin (m' - r.1))) =
      (m' + 1).factorial := by
  rw [Fintype.card_sigma]
  have hterm : ∀ r : Fin (m' + 1),
      Fintype.card ((Fin r.1 ↪ Fin m') × Equiv.Perm (Fin (m' - r.1))) = m'.factorial := fun r ↦ by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose,
      mul_comm r.1.factorial _, Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ r.isLt)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.factorial_succ]

private noncomputable def cycleAtLastEquiv (m' : ℕ) :
    (Σ r : Fin (m' + 1), (Fin r.1 ↪ Fin m') × Equiv.Perm (Fin (m' - r.1))) ≃
      Equiv.Perm (Fin (m' + 1)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨packPerm_injective m', by
      rw [card_sigma_embedding_perm, Fintype.card_perm, Fintype.card_fin]⟩)

/-- **Rim-hook Parseval identity**: for every $V \in P_m$,
$\sum_{s=1}^m \|D_s V\|^2 = m \|V\|^2$. -/
theorem sum_norm_sq_rimRemoval_eq {m : ℕ} (V : PartitionSpace m) :
    ∑ s ∈ Finset.Icc 1 m, ‖rimRemoval m s V‖ ^ 2 = (m : ℝ) * ‖V‖ ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set F : Equiv.Perm (Fin (m' + 1)) → ℝ := fun σ ↦
    (∑ lam : (m' + 1).Partition, ⟪partVec lam, V⟫ * (TauCeti.spechtChar lam σ : ℝ)) ^ 2
  have hbij : ∑ σ : Equiv.Perm (Fin (m' + 1)), F σ =
      ∑ r : Fin (m' + 1), ∑ f : Fin r.1 ↪ Fin m', ∑ τ : Equiv.Perm (Fin (m' - r.1)),
        F (packPerm m' r f τ) := by
    rw [← Equiv.sum_comp (cycleAtLastEquiv m')]
    simp only [cycleAtLastEquiv, Equiv.coe_ofBijective, Fintype.sum_sigma, Fintype.sum_prod_type]
  have hclass : ∀ (r : Fin (m' + 1)) (f : Fin r.1 ↪ Fin m') (τ : Equiv.Perm (Fin (m' - r.1))),
      F (packPerm m' r f τ) =
        (∑ lam : (m' + 1).Partition, ⟪partVec lam, V⟫ *
          (TauCeti.spechtChar lam ((finCongr (by have := Nat.le_of_lt_succ r.isLt; omega :
            (m' - r.1) + (r.1 + 1) = m' + 1)).permCongr
              (Equiv.Perm.finSumPerm τ (finRotate (r.1 + 1)))) : ℝ)) ^ 2 := fun r f τ ↦ by
    dsimp only [F, packPerm]
    congr 1
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    congr 1
    let e₁ := packEquiv (Nat.le_of_lt_succ r.isLt) f
    let e₂ := finCongr (by have := Nat.le_of_lt_succ r.isLt; omega :
      (m' - r.1) + (r.1 + 1) = m' + 1)
    let π := Equiv.Perm.finSumPerm τ (finRotate (r.1 + 1))
    exact congrArg (Int.cast : ℤ → ℝ) (TauCeti.spechtChar_eq_of_partition_eq lam
      (Nat.Partition.ext
        ((Equiv.Perm.parts_partition_permCongr e₁ π).trans
          (Equiv.Perm.parts_partition_permCongr e₂ π).symm)))
  simp_rw [hclass] at hbij
  have hsum_f : ∀ r : Fin (m' + 1),
      (∑ _f : Fin r.1 ↪ Fin m', ∑ τ : Equiv.Perm (Fin (m' - r.1)),
        (∑ lam : (m' + 1).Partition, ⟪partVec lam, V⟫ *
          (TauCeti.spechtChar lam ((finCongr (by have := Nat.le_of_lt_succ r.isLt; omega :
            (m' - r.1) + (r.1 + 1) = m' + 1)).permCongr
              (Equiv.Perm.finSumPerm τ (finRotate (r.1 + 1)))) : ℝ)) ^ 2) =
      (m'.descFactorial r.1 : ℝ) * ∑ τ : Equiv.Perm (Fin (m' - r.1)),
        (∑ lam : (m' + 1).Partition, ⟪partVec lam, V⟫ *
          (TauCeti.spechtChar lam ((finCongr (by have := Nat.le_of_lt_succ r.isLt; omega :
            (m' - r.1) + (r.1 + 1) = m' + 1)).permCongr
              (Equiv.Perm.finSumPerm τ (finRotate (r.1 + 1)))) : ℝ)) ^ 2 := fun r ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hsum_f] at hbij
  have hdesc : ∀ r : Fin (m' + 1),
      ((m' + 1 : ℕ) : ℝ) * ((m' + 1).factorial : ℝ)⁻¹ * (m'.descFactorial r.1 : ℝ) =
        ((m' - r.1).factorial : ℝ)⁻¹ := fun r ↦ by
    have h2 : m'.descFactorial r.1 * (m' - r.1).factorial = m'.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm r.1.factorial _,
        Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ r.isLt)]
    have h2r : (m'.descFactorial r.1 : ℝ) * ((m' - r.1).factorial : ℝ) = (m'.factorial : ℝ) := by
      exact_mod_cast h2
    have hm1 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac1 : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m').ne'
    have hfac2 : ((m' - r.1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos (m' - r.1)).ne'
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hm1, hfac1, hfac2]
    exact h2r
  have hterm_eq : ∀ r : Fin (m' + 1),
      ((m' - r.1).factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin (m' - r.1)),
        (∑ lam : (m' + 1).Partition, ⟪partVec lam, V⟫ *
          (TauCeti.spechtChar lam ((finCongr (by have := Nat.le_of_lt_succ r.isLt; omega :
            (m' - r.1) + (r.1 + 1) = m' + 1)).permCongr
              (Equiv.Perm.finSumPerm τ (finRotate (r.1 + 1)))) : ℝ)) ^ 2 =
        ‖rimRemoval (m' + 1) (r.1 + 1) V‖ ^ 2 := fun r ↦ by
    have hsle : r.1 + 1 ≤ m' + 1 := r.isLt
    have heq_sub : m' + 1 - (r.1 + 1) = m' - r.1 := Nat.succ_sub_succ m' r.1
    have heq_add : (m' - r.1) + (r.1 + 1) = m' + 1 := by omega
    let V' : PartitionSpace ((m' - r.1) + (r.1 + 1)) :=
      ((partBasis (m' + 1)).equiv (partBasis ((m' - r.1) + (r.1 + 1)))
        (Equiv.cast (congrArg Nat.Partition heq_add.symm))) V
    have hrem : ‖rimRemoval (m' + 1) (r.1 + 1) V‖ ^ 2 =
        ‖rimRemOp (m' - r.1) (r.1 + 1) V'‖ ^ 2 := by
      rw [norm_sq_eq_sum_inner_sq, norm_sq_eq_sum_inner_sq]
      refine Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition heq_sub)) _ _ fun mu ↦ ?_
      congr 1
      rw [inner_partVec_rimRemoval hsle, inner_partVec_rimRemOp_apply, Finset.sum_filter,
        Finset.sum_filter]
      refine Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition heq_add.symm)) _ _
        fun lam ↦ ?_
      rw [ofPartition_cast heq_sub, ofPartition_cast heq_add.symm,
        inner_partVec_equivCast heq_add.symm]
    rw [hrem, norm_sq_rimRemOp_eq_inv_factorial_sum_spechtChar (Nat.succ_pos r.1) V']
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
    symm
    refine Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition heq_add)) _ _ fun lam' ↦ ?_
    have hcast_part : Equiv.cast (congrArg Nat.Partition heq_add.symm)
        (Equiv.cast (congrArg Nat.Partition heq_add) lam') = lam' := by
      apply Nat.Partition.ext
      rw [TauCeti.parts_equivCast heq_add.symm, TauCeti.parts_equivCast heq_add]
    have hinner_eq := inner_partVec_equivCast heq_add.symm V
      (Equiv.cast (congrArg Nat.Partition heq_add) lam')
    rw [hcast_part] at hinner_eq
    rw [← hinner_eq, spechtChar_equivCast heq_add]
    congr 3
  rw [norm_sq_eq_inv_factorial_sum_spechtChar V]
  dsimp only [F] at hbij
  rw [← eq_comm, ← mul_assoc, hbij, Finset.mul_sum]
  simp_rw [← mul_assoc, hdesc, hterm_eq]
  have hIcc : Finset.Icc 1 (m' + 1) = Finset.univ.image (fun r : Fin (m' + 1) ↦ r.1 + 1) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hs1, hsm⟩ ↦ ⟨⟨s - 1, by omega⟩, by simp; omega⟩,
      fun ⟨r, hr⟩ ↦ ⟨by omega, by have := r.isLt; omega⟩⟩
  have hinj : Function.Injective (fun r : Fin (m' + 1) ↦ r.1 + 1) :=
    fun r₁ r₂ h ↦ Fin.ext (Nat.succ.inj h)
  rw [hIcc, Finset.sum_image (fun r₁ _ r₂ _ h ↦ hinj h)]

/-! ### Vanishing of Higher Rim-Hook Removals on `R_n` -/

/-- For every $s \ge 2$, removing rim hooks of size $s$ annihilates the regular element
$R_{m + s}$: $D_s R_{m + s} = 0$. -/
theorem rimRemOp_regElem_eq_zero {m s : ℕ} (hs : 2 ≤ s) :
    rimRemOp m s (regElem (m + s)) = 0 := by
  classical
  refine eq_of_inner_partVec_eq fun eta ↦ ?_
  rw [inner_zero_right]
  have hchar : ∀ τ : Equiv.Perm (Fin m),
      ∑ mu : m.Partition,
        ⟪partVec mu, rimRemOp m s (regElem (m + s))⟫ * (TauCeti.spechtChar mu τ : ℝ) = 0 :=
    fun τ ↦ by
      let σ : Equiv.Perm (Fin (m + s)) := Equiv.Perm.finSumPerm τ (finRotate s)
      have hne1 : σ ≠ 1 := by
        intro h1
        have hs0 : (finRotate s) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          have h := congrArg (fun π : Equiv.Perm (Fin (m + s)) ↦ π (Fin.natAdd m ⟨0, by omega⟩)) h1
          dsimp only [σ] at h
          rw [Equiv.Perm.finSumPerm_apply_natAdd, Equiv.Perm.one_apply] at h
          exact @Fin.natAdd_injective _ m _ _ h
        have hval := congrArg Fin.val hs0
        obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        subst hs'
        have hne_last : (⟨0, by omega⟩ : Fin (s' + 1)) ≠ Fin.last s' := by
          intro he
          have := congrArg Fin.val he
          simp only [Fin.val_last] at this
          omega
        rw [coe_finRotate, ite_eq_right hne_last] at hval
        simp at hval
      have hreg := congrArg (Int.cast : ℤ → ℝ) (TauCeti.sum_finrank_spechtModule_mul_spechtChar σ)
      rw [ite_eq_right hne1, Int.cast_zero, Int.cast_sum] at hreg
      have hmn : ∀ lam : (m + s).Partition,
          (TauCeti.spechtChar lam σ : ℝ) =
            ∑ mu : m.Partition with (ofPartition lam).IsRimHook (ofPartition mu),
              (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu) *
                TauCeti.spechtChar mu τ := fun lam ↦ by
        have h := congrArg (Int.cast : ℤ → ℝ) (TauCeti.spechtChar_eq_sum_rimHook lam σ τ (by
          rw [Equiv.Perm.parts_partition_finSumPerm, TauCeti.parts_partition_finRotate (by omega),
            add_comm, Multiset.singleton_add]))
        push_cast at h
        exact h
      refine Eq.trans ?_ hreg
      simp_rw [inner_partVec_rimRemOp_apply, inner_partVec_regElem, Finset.sum_filter,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [TauCeti.finrank_spechtModule, Int.cast_mul, Int.cast_natCast, hmn lam, Finset.sum_filter,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      split_ifs <;> ring
  have hsum : ∑ τ : Equiv.Perm (Fin m),
      (∑ mu : m.Partition,
        ⟪partVec mu, rimRemOp m s (regElem (m + s))⟫ * (TauCeti.spechtChar mu τ : ℝ)) *
        (TauCeti.spechtChar eta τ : ℝ) = 0 :=
    Finset.sum_eq_zero fun τ _ ↦ by rw [hchar τ, zero_mul]
  simp_rw [Finset.sum_mul] at hsum
  rw [Finset.sum_comm] at hsum
  have hsimp : ∑ mu : m.Partition, ∑ τ : Equiv.Perm (Fin m),
      ⟪partVec mu, rimRemOp m s (regElem (m + s))⟫ * (TauCeti.spechtChar mu τ : ℝ) *
        (TauCeti.spechtChar eta τ : ℝ) =
      (m.factorial : ℝ) * ⟪partVec eta, rimRemOp m s (regElem (m + s))⟫ := by
    have hterm : ∀ mu : m.Partition, (∑ τ : Equiv.Perm (Fin m),
        ⟪partVec mu, rimRemOp m s (regElem (m + s))⟫ * (TauCeti.spechtChar mu τ : ℝ) *
          (TauCeti.spechtChar eta τ : ℝ)) =
        ⟪partVec mu, rimRemOp m s (regElem (m + s))⟫ *
          if mu = eta then (m.factorial : ℝ) else 0 := fun mu ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_spechtChar_mul_spechtChar_perm]
    simp_rw [hterm]
    rw [Finset.sum_eq_single eta]
    · simp [mul_comm]
    · intro mu _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ eta) h
  rw [hsimp] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne')

/-- Domain-guarded higher rim-hook annihilation on $R_n$: for $n \ge s \ge 2$,
$D_s R_n = 0$. -/
theorem rimRemoval_regElem_eq_zero {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    rimRemoval n s (regElem n) = 0 := by
  rw [rimRemoval_apply_le hsn]
  have hreg : ((partBasis n).equiv (partBasis ((n - s) + s))
      (Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel hsn).symm))) (regElem n) =
      regElem ((n - s) + s) := by
    refine eq_of_inner_partVec_eq fun lam ↦ ?_
    have hback := inner_partVec_equivCast (Nat.sub_add_cancel hsn).symm (regElem n)
      (Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel hsn)) lam)
    have hlam : Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel hsn).symm)
        (Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel hsn)) lam) = lam := by
      apply Nat.Partition.ext
      rw [TauCeti.parts_equivCast (Nat.sub_add_cancel hsn).symm,
        TauCeti.parts_equivCast (Nat.sub_add_cancel hsn)]
    rw [hlam] at hback
    rw [hback, inner_partVec_regElem, inner_partVec_regElem,
      standardCount_ofPartition_cast (Nat.sub_add_cancel hsn)]
  rw [hreg, rimRemOp_regElem_eq_zero hs]

/-! ### Long-First-Row Rim-Hook Relations (`lem:Ds` and `lem:D1U1`) -/

private theorem isRimHook_consFirstRow_iff {m m' k : ℕ} (hk : 1 ≤ k)
    (lam : m.Partition) (hlam : (ofPartition lam).rowLen 0 ≤ k)
    (nu : m'.Partition) (hnu : (ofPartition nu).rowLen 0 ≤ k) :
    (ofPartition (consFirstRow k nu hk hnu)).IsRimHook (ofPartition (consFirstRow k lam hk hlam)) ↔
      (ofPartition nu).IsRimHook (ofPartition lam) := by
  set D := ofPartition (consFirstRow k nu hk hnu)
  set E := ofPartition (consFirstRow k lam hk hlam)
  set D' := ofPartition nu
  set E' := ofPartition lam
  have hD0 : D.rowLen 0 = k := rowLen_ofPartition_consFirstRow_zero k nu hk hnu
  have hE0 : E.rowLen 0 = k := rowLen_ofPartition_consFirstRow_zero k lam hk hlam
  have hDs : ∀ i, D.rowLen (i + 1) = D'.rowLen i :=
    rowLen_ofPartition_consFirstRow_succ k nu hk hnu
  have hEs : ∀ i, E.rowLen (i + 1) = E'.rowLen i :=
    rowLen_ofPartition_consFirstRow_succ k lam hk hlam
  constructor
  · intro h
    refine ⟨le_of_forall_rowLen_le fun i ↦ ?_,
      fun heq ↦ h.ne (rowLen_injective (funext fun i ↦ by
        rcases i with _ | i
        · exact hE0.trans hD0.symm
        · rw [hEs, hDs, heq])),
      ⟨fun a ha b hb z hz ↦ ?_⟩,
      fun i hi hi' ↦ ?_⟩
    · have := rowLen_le_of_le h.le (i + 1)
      rwa [hEs, hDs] at this
    · obtain ⟨hz1, hz2⟩ := Set.mem_Icc.mp hz
      have ha' : E.rowLen (a + 1) < D.rowLen (a + 1) := by rw [hEs, hDs]; exact ha
      have hb' : E.rowLen (b + 1) < D.rowLen (b + 1) := by rw [hEs, hDs]; exact hb
      have hz' := h.ordConnected.out' ha' hb'
        (show z + 1 ∈ Set.Icc (a + 1) (b + 1) from Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      change E'.rowLen z < D'.rowLen z
      rw [← hEs z, ← hDs z]
      exact hz'
    · have hi1 : E.rowLen (i + 1) < D.rowLen (i + 1) := by rw [hEs, hDs]; exact hi
      have hi2 : E.rowLen (i + 1 + 1) < D.rowLen (i + 1 + 1) := by rw [hEs, hDs]; exact hi'
      have hstep := h.rowLen_succ (i + 1) hi1 hi2
      rwa [hDs, hEs] at hstep
  · intro h
    refine ⟨le_of_forall_rowLen_le fun i ↦ ?_,
      fun heq ↦ h.ne (rowLen_injective (funext fun i ↦ by
        have h0 := congrFun (congrArg YoungDiagram.rowLen heq) (i + 1)
        rwa [hEs, hDs] at h0)),
      ⟨fun a ha b hb z hz ↦ ?_⟩,
      fun i hi hi' ↦ ?_⟩
    · rcases i with _ | i
      · exact hE0.le.trans hD0.symm.le
      · rw [hEs, hDs]; exact rowLen_le_of_le h.le i
    · rcases a with _ | a
      · change E.rowLen 0 < D.rowLen 0 at ha; rw [hE0, hD0] at ha; exact absurd ha (lt_irrefl _)
      · rcases b with _ | b
        · change E.rowLen 0 < D.rowLen 0 at hb; rw [hE0, hD0] at hb; exact absurd hb (lt_irrefl _)
        · obtain ⟨hz1, hz2⟩ := Set.mem_Icc.mp hz
          rcases z with _ | z
          · omega
          · have ha' : E'.rowLen a < D'.rowLen a := by rw [← hEs, ← hDs]; exact ha
            have hb' : E'.rowLen b < D'.rowLen b := by rw [← hEs, ← hDs]; exact hb
            have hz' := h.ordConnected.out' ha' hb'
              (show z ∈ Set.Icc a b from Set.mem_Icc.mpr ⟨by omega, by omega⟩)
            change E.rowLen (z + 1) < D.rowLen (z + 1)
            rw [hEs z, hDs z]
            exact hz'
    · rcases i with _ | i
      · change E.rowLen 0 < D.rowLen 0 at hi; rw [hE0, hD0] at hi; exact absurd hi (lt_irrefl _)
      · have hi1 : E'.rowLen i < D'.rowLen i := by rw [← hEs, ← hDs]; exact hi
        have hi2 : E'.rowLen (i + 1) < D'.rowLen (i + 1) := by rw [← hEs, ← hDs]; exact hi'
        have hstep := h.rowLen_succ i hi1 hi2
        rwa [← hDs, ← hEs] at hstep

private theorem rimHookHeight_consFirstRow {m m' k : ℕ} (hk : 1 ≤ k)
    (lam : m.Partition) (hlam : (ofPartition lam).rowLen 0 ≤ k)
    (nu : m'.Partition) (hnu : (ofPartition nu).rowLen 0 ≤ k)
    (hrim : (ofPartition nu).IsRimHook (ofPartition lam)) :
    (ofPartition (consFirstRow k nu hk hnu)).rimHookHeight
        (ofPartition (consFirstRow k lam hk hlam)) =
      (ofPartition nu).rimHookHeight (ofPartition lam) := by
  set D := ofPartition (consFirstRow k nu hk hnu)
  set E := ofPartition (consFirstRow k lam hk hlam)
  have hD0 : D.rowLen 0 = k := rowLen_ofPartition_consFirstRow_zero k nu hk hnu
  have hE0 : E.rowLen 0 = k := rowLen_ofPartition_consFirstRow_zero k lam hk hlam
  obtain ⟨a, b, hab, hIcc⟩ := hrim.exists_rimHookRows_eq_Icc
  have hIcc' : D.rimHookRows E = Finset.Icc (a + 1) (b + 1) := by
    ext i
    simp only [mem_rimHookRows, Finset.mem_Icc]
    rcases i with _ | i
    · rw [hD0, hE0]; omega
    · dsimp only [D, E]
      rw [rowLen_ofPartition_consFirstRow_succ,
        rowLen_ofPartition_consFirstRow_succ]
      have hi := (congrArg (i ∈ ·) hIcc)
      simp only [mem_rimHookRows, Finset.mem_Icc, eq_iff_iff] at hi
      rw [hi]
      omega
  rw [rimHookHeight_eq_sub hIcc', rimHookHeight_eq_sub hIcc]
  omega

private theorem sum_filter_rowLen_consFirstRow {m k : ℕ} (hk : 1 ≤ k) (f : YoungDiagram → ℝ) :
    (∑ eta : (m + k).Partition with (ofPartition eta).rowLen 0 = k, f (ofPartition eta)) =
      ∑ nu : {nu : m.Partition // (ofPartition nu).rowLen 0 ≤ k},
        f (ofPartition (consFirstRow k nu.1 hk nu.2)) := by
  classical
  let e : {eta : (m + k).Partition // (ofPartition eta).rowLen 0 = k} ≃
      {nu : m.Partition // (ofPartition nu).rowLen 0 ≤ k} :=
    partitionFirstRowEquiv m k hk
  rw [Finset.sum_filter, ← Fintype.sum_subtype_add_sum_subtype
    (p := fun eta : (m + k).Partition ↦ (ofPartition eta).rowLen 0 = k)]
  have hzero : (∑ eta : {eta : (m + k).Partition // ¬ (ofPartition eta).rowLen 0 = k},
      if (ofPartition eta.1).rowLen 0 = k then f (ofPartition eta.1) else 0) = 0 :=
    Finset.sum_eq_zero fun eta _ ↦ ite_eq_right eta.2
  rw [hzero, add_zero]
  exact (Fintype.sum_equiv e.symm
    (fun nu : {nu : m.Partition // (ofPartition nu).rowLen 0 ≤ k} ↦
      f (ofPartition (consFirstRow k nu.1 hk nu.2)))
    (fun eta : {eta : (m + k).Partition // (ofPartition eta).rowLen 0 = k} ↦
      if (ofPartition eta.1).rowLen 0 = k then f (ofPartition eta.1) else 0)
    fun nu ↦ by
      rw [ite_eq_left (e.symm nu).2]
      congr 2
      exact (partitionFirstRowEquiv_symm_apply hk nu).symm).symm

private theorem sum_subtype_rowLen_le_longRowElem {m k : ℕ} (hk : 1 ≤ k)
    (P : m.Partition → Prop) [DecidablePred P] (f : m.Partition → ℝ) :
    (∑ nu : {nu : m.Partition // (ofPartition nu).rowLen 0 ≤ k},
      if P nu.1 then
        f nu.1 * (TauCeti.standardCount (ofPartition (consFirstRow k nu.1 hk nu.2)) : ℝ)
      else 0) =
      ∑ nu : m.Partition, if P nu then f nu * ⟪partVec nu, longRowElem k m⟫ else 0 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype
    (p := fun nu : m.Partition ↦ (ofPartition nu).rowLen 0 ≤ k)]
  have hzero : (∑ nu : {nu : m.Partition // ¬ (ofPartition nu).rowLen 0 ≤ k},
      if P nu.1 then f nu.1 * ⟪partVec nu.1, longRowElem k m⟫ else 0) = 0 :=
    Finset.sum_eq_zero fun nu _ ↦ by
      rw [inner_partVec_longRowElem hk, dite_eq_right nu.2, mul_zero, ite_self]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun nu _ ↦ ?_
  rw [inner_partVec_longRowElem hk, dite_eq_left nu.2]

private theorem isRimHook_topAdd {m k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (lam : m.Partition) (hlam : (ofPartition lam).rowLen 0 ≤ k) :
    (ofPartition (consFirstRow (k + s) lam (by omega) (hlam.trans (by omega)))).IsRimHook
        (ofPartition (consFirstRow k lam hk hlam)) ∧
      (ofPartition (consFirstRow (k + s) lam (by omega) (hlam.trans (by omega)))).rimHookHeight
        (ofPartition (consFirstRow k lam hk hlam)) = 0 := by
  set D := ofPartition (consFirstRow (k + s) lam (by omega) (hlam.trans (by omega)))
  set E := ofPartition (consFirstRow k lam hk hlam)
  have hD0 : D.rowLen 0 = k + s := rowLen_ofPartition_consFirstRow_zero _ _ _ _
  have hE0 : E.rowLen 0 = k := rowLen_ofPartition_consFirstRow_zero _ _ _ _
  have hrows : D.rimHookRows E = Finset.Icc 0 0 := by
    ext i
    simp only [mem_rimHookRows, Finset.mem_Icc]
    rcases i with _ | i
    · rw [hD0, hE0]; omega
    · dsimp only [D, E]
      rw [rowLen_ofPartition_consFirstRow_succ,
        rowLen_ofPartition_consFirstRow_succ]
      omega
  have hmem0 : ∀ x, E.rowLen x < D.rowLen x → x = 0 := fun x hx ↦ by
    have hx' := hrows ▸ mem_rimHookRows.mpr hx
    simp only [Finset.mem_Icc] at hx'
    omega
  refine ⟨⟨le_of_forall_rowLen_le fun i ↦ ?_, fun h ↦ ?_, ⟨fun a ha b hb z hz ↦ ?_⟩,
      fun i hi hi' ↦ ?_⟩, rimHookHeight_eq_sub hrows⟩
  · rcases i with _ | i
    · rw [hD0, hE0]; omega
    · dsimp only [D, E]
      rw [rowLen_ofPartition_consFirstRow_succ,
        rowLen_ofPartition_consFirstRow_succ]
  · have h0 := congrFun (congrArg YoungDiagram.rowLen h) 0
    rw [hD0, hE0] at h0
    omega
  · have ha0 := hmem0 a ha
    have hb0 := hmem0 b hb
    obtain ⟨hz1, hz2⟩ := Set.mem_Icc.mp hz
    have hz' : z = 0 := by omega
    subst hz'
    change E.rowLen 0 < D.rowLen 0
    rw [hD0, hE0]; omega
  · have hi0 := hmem0 i hi
    have hi1 := hmem0 (i + 1) hi'
    omega

private theorem exists_card_eq_rowLen_zero_add_sum (D E : YoungDiagram) :
    ∃ N', 1 ≤ N' ∧
      D.card = D.rowLen 0 + ∑ i ∈ Finset.range N', D.rowLen (i + 1) ∧
      E.card = E.rowLen 0 + ∑ i ∈ Finset.range N', E.rowLen (i + 1) ∧
      (∀ i, N' ≤ i → D.rowLen (i + 1) = 0 ∧ E.rowLen (i + 1) = 0) := by
  let N' := max (D.colLen 0) (E.colLen 0) + 1
  have hD := card_eq_sum_range_rowLen D (by omega : D.colLen 0 ≤ N' + 1)
  have hE := card_eq_sum_range_rowLen E (by omega : E.colLen 0 ≤ N' + 1)
  rw [Finset.sum_range_succ', add_comm] at hD hE
  exact ⟨N', by omega, hD, hE, fun i hi ↦
    ⟨rowLen_eq_zero_of_colLen_le (by omega), rowLen_eq_zero_of_colLen_le (by omega)⟩⟩

private theorem isRimHook_longFirstRow_cases {k m s : ℕ} (hk : 1 ≤ k) (hm : m + s ≤ k + 1)
    (hs : 2 ≤ s) (lam : m.Partition) (hlam : (ofPartition lam).rowLen 0 ≤ k)
    (eta : ((m + s) + k).Partition)
    (hrim : (ofPartition eta).IsRimHook (ofPartition (consFirstRow k lam hk hlam))) :
    (ofPartition eta).rowLen 0 = k ∨
      eta = Equiv.cast (congrArg Nat.Partition (by omega : m + (k + s) = (m + s) + k))
        (consFirstRow (k + s) lam (by omega) (hlam.trans (by omega))) := by
  set D := ofPartition eta
  set E := ofPartition (consFirstRow k lam hk hlam)
  have hE0 : E.rowLen 0 = k := rowLen_ofPartition_consFirstRow_zero k lam hk hlam
  have h0le : k ≤ D.rowLen 0 := hE0 ▸ rowLen_le_of_le hrim.le 0
  rcases eq_or_lt_of_le h0le with h0eq | h0lt
  · exact Or.inl h0eq.symm
  · right
    have h0mem : 0 ∈ D.rimHookRows E := mem_rimHookRows.mpr (by omega)
    have h1notMem : 1 ∉ D.rimHookRows E := by
      intro h1mem
      have h1lt : E.rowLen 1 < D.rowLen 1 := mem_rimHookRows.mp h1mem
      have hstep := hrim.rowLen_succ 0 (by omega) h1lt
      change D.rowLen 1 = E.rowLen 0 + 1 at hstep
      have hsum : ∑ i ∈ Finset.range 2, D.rowLen i ≤ D.card := by
        rw [sum_range_rowLen_eq_card_filter_fst]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      have hcardD : D.card = m + s + k := card_ofPartition eta
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
      omega
    obtain ⟨a, b, hab, hIcc⟩ := hrim.exists_rimHookRows_eq_Icc
    have ha0 : a = 0 := by
      have := hIcc ▸ h0mem
      simp only [Finset.mem_Icc] at this
      omega
    have hb0 : b = 0 := by
      by_contra hbne
      have : 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact h1notMem (hIcc ▸ this)
    have hrows : D.rimHookRows E = {0} := by
      rw [hIcc, ha0, hb0]; ext x; simp
    have hsucc : ∀ i, D.rowLen (i + 1) = E.rowLen (i + 1) := fun i ↦
      (rowLen_eq_of_notMem_rimHookRows hrim.le (by rw [hrows]; simp)).symm
    obtain ⟨N', _, hcardD, hcardE, _⟩ := exists_card_eq_rowLen_zero_add_sum D E
    have hsub_sum : ∑ i ∈ Finset.range N', D.rowLen (i + 1) =
        ∑ i ∈ Finset.range N', E.rowLen (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ hsucc i
    have hD0_eq : D.rowLen 0 = k + s := by
      rw [card_ofPartition] at hcardD hcardE
      omega
    apply ofPartition_injective (n := (m + s) + k)
    apply YoungDiagram.rowLen_injective
    ext i
    rw [ofPartition_cast (by omega : m + (k + s) = (m + s) + k)]
    rcases i with _ | i
    · rw [hD0_eq, rowLen_ofPartition_consFirstRow_zero]
    · rw [hsucc i, rowLen_ofPartition_consFirstRow_succ,
        rowLen_ofPartition_consFirstRow_succ]

/-- Long-first-row higher rim-hook removal: if $m + s \le k + 1$ and $2 \le s$, then
$D_s W_{k, m+s} = -W_{k+s, m}$. -/
theorem rimRemOp_longRowElem_eq_neg {k m s : ℕ} (hm : m + s ≤ k + 1) (hs : 2 ≤ s) :
    rimRemOp m s (longRowElem k (m + s)) = -longRowElem (k + s) m := by
  classical
  have hk : 1 ≤ k := by omega
  have hks : 1 ≤ k + s := by omega
  refine eq_of_inner_partVec_eq fun lam ↦ ?_
  have hlam_k : (ofPartition lam).rowLen 0 ≤ k := (rowLen_zero_le lam).trans (by omega)
  have hlam_ks : (ofPartition lam).rowLen 0 ≤ k + s := hlam_k.trans (by omega)
  let mu₀ : (m + k).Partition := consFirstRow k lam hk hlam_k
  have hreg := congrArg (⟪partVec mu₀, ·⟫) (rimRemOp_regElem_eq_zero (m := m + k) hs)
  rw [inner_zero_right, inner_partVec_rimRemOp_apply, Finset.sum_filter] at hreg
  simp_rw [inner_partVec_regElem] at hreg
  have hadd : (m + k) + s = (m + s) + k := by omega
  have hreg' : ∑ eta : ((m + s) + k).Partition,
      (if (ofPartition eta).IsRimHook (ofPartition mu₀) then
        (-1 : ℝ) ^ (ofPartition eta).rimHookHeight (ofPartition mu₀) *
          (TauCeti.standardCount (ofPartition eta) : ℝ)
      else 0) = 0 := by
    refine Eq.trans ?_ hreg
    refine (Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition hadd))
      (fun eta : ((m + k) + s).Partition ↦
        if (ofPartition eta).IsRimHook (ofPartition mu₀) then
          (-1 : ℝ) ^ (ofPartition eta).rimHookHeight (ofPartition mu₀) *
            (TauCeti.standardCount (ofPartition eta) : ℝ)
        else 0)
      (fun eta : ((m + s) + k).Partition ↦
        if (ofPartition eta).IsRimHook (ofPartition mu₀) then
          (-1 : ℝ) ^ (ofPartition eta).rimHookHeight (ofPartition mu₀) *
            (TauCeti.standardCount (ofPartition eta) : ℝ)
        else 0)
      fun eta ↦ ?_).symm
    rw [ofPartition_cast hadd]
  let topEta : ((m + s) + k).Partition :=
    Equiv.cast (congrArg Nat.Partition (by omega : m + (k + s) = (m + s) + k))
      (consFirstRow (k + s) lam hks hlam_ks)
  obtain ⟨htop_rim, htop_ht⟩ := isRimHook_topAdd hk (by omega : 1 ≤ s) lam hlam_k
  have htop_diag : ofPartition topEta =
      ofPartition (consFirstRow (k + s) lam hks hlam_ks) :=
    ofPartition_cast (by omega : m + (k + s) = (m + s) + k) _
  have htop_rim' : (ofPartition topEta).IsRimHook (ofPartition mu₀) := by
    rw [htop_diag]; exact htop_rim
  have htop_ht' : (ofPartition topEta).rimHookHeight (ofPartition mu₀) = 0 := by
    rw [htop_diag]; exact htop_ht
  have htop_val : (TauCeti.standardCount (ofPartition topEta) : ℝ) =
      ⟪partVec lam, longRowElem (k + s) m⟫ := by
    rw [inner_partVec_longRowElem hks, dite_eq_left hlam_ks,
      standardCount_ofPartition_cast (by omega : m + (k + s) = (m + s) + k)]
  have hsum_split :
      (∑ eta : ((m + s) + k).Partition,
        if (ofPartition eta).IsRimHook (ofPartition mu₀) then
          (-1 : ℝ) ^ (ofPartition eta).rimHookHeight (ofPartition mu₀) *
            (TauCeti.standardCount (ofPartition eta) : ℝ)
        else 0) =
      (TauCeti.standardCount (ofPartition topEta) : ℝ) +
        ∑ eta : ((m + s) + k).Partition with (ofPartition eta).rowLen 0 = k,
          if (ofPartition eta).IsRimHook (ofPartition mu₀) then
            (-1 : ℝ) ^ (ofPartition eta).rimHookHeight (ofPartition mu₀) *
              (TauCeti.standardCount (ofPartition eta) : ℝ)
          else 0 := by
    have hsplit_top := Finset.add_sum_erase (Finset.univ : Finset (((m + s) + k).Partition))
      (fun eta ↦ if (ofPartition eta).IsRimHook (ofPartition mu₀) then
        (-1 : ℝ) ^ (ofPartition eta).rimHookHeight (ofPartition mu₀) *
          (TauCeti.standardCount (ofPartition eta) : ℝ)
      else 0) (Finset.mem_univ topEta)
    rw [ite_eq_left htop_rim', htop_ht', pow_zero, one_mul] at hsplit_top
    rw [← hsplit_top, add_right_inj, ← Finset.filter_ne' Finset.univ topEta,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun eta _ ↦ ?_
    by_cases heq : eta = topEta
    · subst heq
      have hne : (ofPartition topEta).rowLen 0 ≠ k := by
        rw [htop_diag, rowLen_ofPartition_consFirstRow_zero]; omega
      rw [ite_eq_right (fun h ↦ h rfl), ite_eq_right hne]
    · rw [ite_eq_left heq]
      by_cases hrim : (ofPartition eta).IsRimHook (ofPartition mu₀)
      · have hrow : (ofPartition eta).rowLen 0 = k :=
          (isRimHook_longFirstRow_cases hk hm hs lam hlam_k eta hrim).resolve_right heq
        rw [ite_eq_left hrow]
      · rw [ite_eq_right hrim, ite_self]
  have hrem_eq :
      (∑ eta : ((m + s) + k).Partition with (ofPartition eta).rowLen 0 = k,
        if (ofPartition eta).IsRimHook (ofPartition mu₀) then
          (-1 : ℝ) ^ (ofPartition eta).rimHookHeight (ofPartition mu₀) *
            (TauCeti.standardCount (ofPartition eta) : ℝ)
        else 0) = ⟪partVec lam, rimRemOp m s (longRowElem k (m + s))⟫ := by
    rw [sum_filter_rowLen_consFirstRow hk (fun D ↦ if D.IsRimHook (ofPartition mu₀) then
      (-1 : ℝ) ^ D.rimHookHeight (ofPartition mu₀) * (TauCeti.standardCount D : ℝ) else 0),
      inner_partVec_rimRemOp_apply, Finset.sum_filter,
      ← sum_subtype_rowLen_le_longRowElem hk
        (fun nu ↦ (ofPartition nu).IsRimHook (ofPartition lam))
        (fun nu ↦ (-1 : ℝ) ^ (ofPartition nu).rimHookHeight (ofPartition lam))]
    refine Finset.sum_congr rfl fun nu _ ↦ ?_
    have hrim_iff := isRimHook_consFirstRow_iff hk lam hlam_k nu.1 nu.2
    rw [hrim_iff]
    by_cases hrim : (ofPartition nu.1).IsRimHook (ofPartition lam)
    · rw [ite_eq_left hrim, ite_eq_left hrim,
        rimHookHeight_consFirstRow hk lam hlam_k nu.1 nu.2 hrim]
    · rw [ite_eq_right hrim, ite_eq_right hrim]
  rw [hsum_split, htop_val, hrem_eq] at hreg'
  rw [inner_neg_right]
  linarith

/-- Domain-guarded long-first-row higher rim-hook removal: if $m \le k + 1$ and
$2 \le s \le m$, then $D_s W_{k,m} = -W_{k+s, m-s}$. -/
theorem rimRemoval_longRowElem_eq_neg {k m s : ℕ} (hm : m ≤ k + 1) (hs : 2 ≤ s) (hsm : s ≤ m) :
    rimRemoval m s (longRowElem k m) = -longRowElem (k + s) (m - s) := by
  have hadd : m - s + s = m := Nat.sub_add_cancel hsm
  have hk : 1 ≤ k := by omega
  have hlong : ((partBasis m).equiv (partBasis ((m - s) + s))
      (Equiv.cast (congrArg Nat.Partition hadd.symm))) (longRowElem k m) =
      longRowElem k ((m - s) + s) := by
    refine eq_of_inner_partVec_eq fun lam ↦ ?_
    have hback := inner_partVec_equivCast hadd.symm (longRowElem k m)
      (Equiv.cast (congrArg Nat.Partition hadd) lam)
    have hlam : Equiv.cast (congrArg Nat.Partition hadd.symm)
        (Equiv.cast (congrArg Nat.Partition hadd) lam) = lam := by
      apply Nat.Partition.ext
      rw [TauCeti.parts_equivCast hadd.symm, TauCeti.parts_equivCast hadd]
    rw [hlam] at hback
    rw [hback, inner_partVec_longRowElem hk, inner_partVec_longRowElem hk]
    have hcast_diag := ofPartition_cast hadd lam
    by_cases hrow : (ofPartition lam).rowLen 0 ≤ k
    · have hrow' : (ofPartition (Equiv.cast (congrArg Nat.Partition hadd) lam)).rowLen 0 ≤ k := by
        rw [hcast_diag]; exact hrow
      rw [dite_eq_left hrow', dite_eq_left hrow]
      refine congrArg (Nat.cast : ℕ → ℝ) (congrArg TauCeti.standardCount ?_)
      apply YoungDiagram.rowLen_injective
      ext i
      rcases i with _ | i
      · rw [rowLen_ofPartition_consFirstRow_zero,
          rowLen_ofPartition_consFirstRow_zero]
      · rw [rowLen_ofPartition_consFirstRow_succ,
          rowLen_ofPartition_consFirstRow_succ, hcast_diag]
    · have hrow' : ¬ (ofPartition (Equiv.cast (congrArg Nat.Partition hadd) lam)).rowLen 0 ≤ k := by
        rw [hcast_diag]; exact hrow
      rw [dite_eq_right hrow', dite_eq_right hrow]
  rw [rimRemoval_apply_le hsm, hlong, rimRemOp_longRowElem_eq_neg (by omega) hs]

private theorem longFirstRow_addOne_cases {l m : ℕ} (hl : 1 ≤ l)
    (nu : m.Partition) (hnu : (ofPartition nu).rowLen 0 ≤ l)
    (eta : ((m + 1) + l).Partition)
    (hle : ofPartition (consFirstRow l nu hl hnu) ≤ ofPartition eta) :
    (ofPartition eta).rowLen 0 = l ∨
      eta = Equiv.cast (congrArg Nat.Partition (by omega : m + (l + 1) = (m + 1) + l))
        (consFirstRow (l + 1) nu (by omega) (hnu.trans (by omega))) := by
  set D := ofPartition eta
  set E := ofPartition (consFirstRow l nu hl hnu)
  have hE0 : E.rowLen 0 = l := rowLen_ofPartition_consFirstRow_zero l nu hl hnu
  have h0le : l ≤ D.rowLen 0 := hE0 ▸ rowLen_le_of_le hle 0
  obtain ⟨N', _, hcardD, hcardE, hzero⟩ := exists_card_eq_rowLen_zero_add_sum D E
  have htail : ∑ i ∈ Finset.range N', E.rowLen (i + 1) ≤ ∑ i ∈ Finset.range N', D.rowLen (i + 1) :=
    Finset.sum_le_sum fun i _ ↦ rowLen_le_of_le hle (i + 1)
  rw [card_ofPartition] at hcardD hcardE
  rw [hE0] at hcardE
  have h0le1 : D.rowLen 0 ≤ l + 1 := by omega
  rcases eq_or_lt_of_le h0le1 with h0_eq | h0_lt
  · right
    have htail_eq : ∑ i ∈ Finset.range N', D.rowLen (i + 1) =
        ∑ i ∈ Finset.range N', E.rowLen (i + 1) := by omega
    have hsucc : ∀ i ∈ Finset.range N', D.rowLen (i + 1) = E.rowLen (i + 1) := fun i hi ↦
      ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ rowLen_le_of_le hle (j + 1)).mp
        htail_eq.symm i hi).symm
    apply ofPartition_injective (n := (m + 1) + l)
    apply YoungDiagram.rowLen_injective
    ext i
    rw [ofPartition_cast (by omega : m + (l + 1) = (m + 1) + l)]
    rcases i with _ | i
    · rw [h0_eq, rowLen_ofPartition_consFirstRow_zero]
    · by_cases hi : i < N'
      · rw [hsucc i (Finset.mem_range.mpr hi),
          rowLen_ofPartition_consFirstRow_succ,
          rowLen_ofPartition_consFirstRow_succ]
      · obtain ⟨hD0', hE0'⟩ := hzero i (by omega)
        rw [rowLen_ofPartition_consFirstRow_succ]
        rw [rowLen_ofPartition_consFirstRow_succ] at hE0'
        exact hD0'.trans hE0'.symm
  · exact Or.inl (by omega)

/-- One-box removal branching on `longRowElem`: for $l \ge 1$ and $m + 1 \le l + 1$,
$D_1 W_{l, m+1} = (l + m + 1) W_{l, m} - W_{l+1, m}$. -/
theorem rimRemOp_one_longRowElem {l m : ℕ} (hl : 1 ≤ l) (hm : m + 1 ≤ l + 1) :
    rimRemOp m 1 (longRowElem l (m + 1)) =
      ((l + m + 1 : ℕ) : ℝ) • longRowElem l m - longRowElem (l + 1) m := by
  classical
  refine eq_of_inner_partVec_eq fun nu ↦ ?_
  have hnu_l : (ofPartition nu).rowLen 0 ≤ l := (rowLen_zero_le nu).trans (by omega)
  have hnu_l1 : (ofPartition nu).rowLen 0 ≤ l + 1 := hnu_l.trans (by omega)
  let base : (m + l).Partition := consFirstRow l nu hl hnu_l
  have hbr := congrArg (Nat.cast : ℕ → ℝ) (TauCeti.mul_finrank_spechtModule_eq_sum_le base)
  push_cast at hbr
  have hbr' : ((l + m + 1 : ℕ) : ℝ) * (TauCeti.standardCount (ofPartition base) : ℝ) =
      ∑ eta : ((m + 1) + l).Partition with ofPartition base ≤ ofPartition eta,
        (TauCeti.standardCount (ofPartition eta) : ℝ) := by
    have hadd : m + l + 1 = (m + 1) + l := by omega
    rw [← TauCeti.finrank_spechtModule, show ((l + m + 1 : ℕ) : ℝ) = (m : ℝ) + l + 1 by
      push_cast; ring, hbr, Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition hadd))
      (fun z : (m + l + 1).Partition ↦
        if ofPartition base ≤ ofPartition z then
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) z) : ℝ) else 0)
      (fun z : ((m + 1) + l).Partition ↦
        if ofPartition base ≤ ofPartition z then
          (TauCeti.standardCount (ofPartition z) : ℝ) else 0)
      fun eta ↦ ?_
    rw [ofPartition_cast hadd, TauCeti.finrank_spechtModule]
  let topEta : ((m + 1) + l).Partition :=
    Equiv.cast (congrArg Nat.Partition (by omega : m + (l + 1) = (m + 1) + l))
      (consFirstRow (l + 1) nu (by omega) hnu_l1)
  have htop_le : ofPartition base ≤ ofPartition topEta := by
    rw [ofPartition_cast (by omega : m + (l + 1) = (m + 1) + l), le_iff_forall_rowLen_le]
    rintro (_ | i)
    · rw [rowLen_ofPartition_consFirstRow_zero,
        rowLen_ofPartition_consFirstRow_zero]; omega
    · rw [rowLen_ofPartition_consFirstRow_succ,
        rowLen_ofPartition_consFirstRow_succ]
  have hsplit : (∑ eta : ((m + 1) + l).Partition with ofPartition base ≤ ofPartition eta,
      (TauCeti.standardCount (ofPartition eta) : ℝ)) =
      (TauCeti.standardCount (ofPartition topEta) : ℝ) +
        ∑ eta : ((m + 1) + l).Partition with
          ofPartition base ≤ ofPartition eta ∧ (ofPartition eta).rowLen 0 = l,
          (TauCeti.standardCount (ofPartition eta) : ℝ) := by
    rw [Finset.sum_filter]
    have hsplit_top := Finset.add_sum_erase (Finset.univ : Finset (((m + 1) + l).Partition))
      (fun eta ↦ if ofPartition base ≤ ofPartition eta then
        (TauCeti.standardCount (ofPartition eta) : ℝ) else 0)
      (Finset.mem_univ topEta)
    rw [ite_eq_left htop_le] at hsplit_top
    rw [← hsplit_top, add_right_inj, ← Finset.filter_ne' Finset.univ topEta,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun eta _ ↦ ?_
    by_cases heq : eta = topEta
    · subst heq
      have hne : (ofPartition topEta).rowLen 0 ≠ l := by
        rw [ofPartition_cast (by omega : m + (l + 1) = (m + 1) + l),
          rowLen_ofPartition_consFirstRow_zero]; omega
      rw [ite_eq_right (fun h ↦ h rfl), ite_eq_right (fun h ↦ hne h.2)]
    · rw [ite_eq_left heq]
      by_cases hle : ofPartition base ≤ ofPartition eta
      · have hrow := (longFirstRow_addOne_cases hl nu hnu_l eta hle).resolve_right heq
        rw [ite_eq_left hle, ite_eq_left ⟨hle, hrow⟩]
      · rw [ite_eq_right hle, ite_eq_right (fun h ↦ hle h.1)]
  have hrem_sum : (∑ eta : ((m + 1) + l).Partition with
      ofPartition base ≤ ofPartition eta ∧ (ofPartition eta).rowLen 0 = l,
      (TauCeti.standardCount (ofPartition eta) : ℝ)) =
      ⟪partVec nu, rimRemOp m 1 (longRowElem l (m + 1))⟫ := by
    have hreord : (∑ eta : ((m + 1) + l).Partition with
        ofPartition base ≤ ofPartition eta ∧ (ofPartition eta).rowLen 0 = l,
        (TauCeti.standardCount (ofPartition eta) : ℝ)) =
        ∑ eta : ((m + 1) + l).Partition with (ofPartition eta).rowLen 0 = l,
          if ofPartition base ≤ ofPartition eta then
            (TauCeti.standardCount (ofPartition eta) : ℝ) else 0 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun eta _ ↦ ?_
      by_cases hrow : (ofPartition eta).rowLen 0 = l
      · rw [ite_eq_left hrow]
        by_cases hle : ofPartition base ≤ ofPartition eta <;> simp [hle, hrow]
      · rw [ite_eq_right (fun h ↦ hrow h.2), ite_eq_right hrow]
    rw [hreord, sum_filter_rowLen_consFirstRow hl (fun D ↦
      if ofPartition base ≤ D then (TauCeti.standardCount D : ℝ) else 0),
      inner_partVec_rimRemOp_apply, Finset.sum_filter]
    refine (Eq.trans ?_
      (sum_subtype_rowLen_le_longRowElem (m := m + 1) hl
        (fun lam ↦ (ofPartition lam).IsRimHook (ofPartition nu)) (fun _ ↦ (1 : ℝ)))).trans ?_
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      have hrim_iff := isRimHook_consFirstRow_iff hl nu hnu_l lam.1 lam.2
      have hle_iff : ofPartition base ≤ ofPartition (consFirstRow l lam.1 hl lam.2) ↔
          (ofPartition lam.1).IsRimHook (ofPartition nu) := by
        rw [← hrim_iff, isRimHook_iff_le_of_card_eq_succ]
        rw [card_ofPartition, card_ofPartition]; omega
      by_cases hrim : (ofPartition lam.1).IsRimHook (ofPartition nu)
      · rw [ite_eq_left (hle_iff.mpr hrim), ite_eq_left hrim, one_mul]
      · rw [ite_eq_right (fun h ↦ hrim (hle_iff.mp h)), ite_eq_right hrim]
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      by_cases hrim : (ofPartition lam).IsRimHook (ofPartition nu)
      · have hcard : (ofPartition lam).card = (ofPartition nu).card + 1 := by
          rw [card_ofPartition, card_ofPartition]
        have hht := rimHookHeight_eq_zero_of_card_eq_succ hcard hrim.le
        rw [ite_eq_left hrim, ite_eq_left hrim, hht, pow_zero]
      · rw [ite_eq_right hrim, ite_eq_right hrim]
  rw [hsplit, hrem_sum] at hbr'
  rw [inner_sub_right, inner_smul_right, inner_partVec_longRowElem hl, dite_eq_left hnu_l,
    inner_partVec_longRowElem (by omega : 1 ≤ l + 1), dite_eq_left hnu_l1]
  have htop_val : (TauCeti.standardCount (ofPartition topEta) : ℝ) =
      (TauCeti.standardCount (ofPartition (consFirstRow (l + 1) nu (by omega) hnu_l1)) : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ)
      (standardCount_ofPartition_cast (by omega : m + (l + 1) = (m + 1) + l)
        (consFirstRow (l + 1) nu (by omega) hnu_l1))
  rw [htop_val] at hbr'
  linarith

private theorem rimRemoval_succ_one {m : ℕ} (V : PartitionSpace (m + 1)) :
    rimRemoval (m + 1) 1 V = rimRemOp m 1 V := by
  refine eq_of_inner_partVec_eq fun mu ↦ ?_
  rw [inner_partVec_rimRemoval (by omega)]
  exact (inner_partVec_rimRemOp_apply V mu).symm

/-- Domain-guarded one-box removal branching on `longRowElem`: for $l \ge 1$ and
$1 \le m \le l + 1$, $D_1 W_{l, m} = (l + m) W_{l, m-1} - W_{l+1, m-1}$. -/
theorem rimRemoval_one_longRowElem {l m : ℕ} (hl : 1 ≤ l) (hm1 : 1 ≤ m) (hm2 : m ≤ l + 1) :
    rimRemoval m 1 (longRowElem l m) =
      ((l + m : ℕ) : ℝ) • longRowElem l (m - 1) - longRowElem (l + 1) (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  change rimRemoval (m' + 1) 1 (longRowElem l (m' + 1)) =
    ((l + (m' + 1) : ℕ) : ℝ) • longRowElem l m' - longRowElem (l + 1) m'
  rw [rimRemoval_succ_one, rimRemOp_one_longRowElem hl hm2, Nat.add_assoc]

private theorem longFirstRow_subOne_cases {l m : ℕ} (hl : 1 ≤ l)
    (mu : (m + 1).Partition) (hmu : (ofPartition mu).rowLen 0 ≤ l)
    (eta : (m + l).Partition)
    (hle : ofPartition eta ≤ ofPartition (consFirstRow l mu hl hmu)) :
    (ofPartition eta).rowLen 0 = l ∨
      ∃ hl1 : 1 ≤ l - 1, ∃ hmu1 : (ofPartition mu).rowLen 0 ≤ l - 1,
        eta = Equiv.cast (congrArg Nat.Partition (by omega : (m + 1) + (l - 1) = m + l))
          (consFirstRow (l - 1) mu hl1 hmu1) := by
  set D := ofPartition (consFirstRow l mu hl hmu)
  set E := ofPartition eta
  have hD0 : D.rowLen 0 = l := rowLen_ofPartition_consFirstRow_zero l mu hl hmu
  have h0le : E.rowLen 0 ≤ l := hD0 ▸ rowLen_le_of_le hle 0
  obtain ⟨N', h1N', hcardD, hcardE, hzero⟩ := exists_card_eq_rowLen_zero_add_sum D E
  have htail : ∑ i ∈ Finset.range N', E.rowLen (i + 1) ≤ ∑ i ∈ Finset.range N', D.rowLen (i + 1) :=
    Finset.sum_le_sum fun i _ ↦ rowLen_le_of_le hle (i + 1)
  rw [card_ofPartition] at hcardD hcardE
  rw [hD0] at hcardD
  rcases eq_or_lt_of_le h0le with h0_eq | h0_lt
  · exact Or.inl h0_eq
  · right
    have h0_eq : E.rowLen 0 = l - 1 := by omega
    have htail_eq : ∑ i ∈ Finset.range N', E.rowLen (i + 1) =
        ∑ i ∈ Finset.range N', D.rowLen (i + 1) := by omega
    have hsucc : ∀ i ∈ Finset.range N', E.rowLen (i + 1) = D.rowLen (i + 1) :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ rowLen_le_of_le hle (i + 1)).mp htail_eq
    have hmu1 : (ofPartition mu).rowLen 0 ≤ l - 1 := by
      rcases eq_or_lt_of_le hmu with hmul | hmul
      · exfalso
        have h1mem : 0 ∈ Finset.range N' := Finset.mem_range.mpr (by omega)
        have h1eq := hsucc 0 h1mem
        rw [rowLen_ofPartition_consFirstRow_succ, hmul] at h1eq
        change E.rowLen 1 = l at h1eq
        have := E.rowLen_anti 0 1 (Nat.zero_le 1)
        omega
      · omega
    have hl1 : 1 ≤ l - 1 := (one_le_rowLen_zero mu).trans hmu1
    refine ⟨hl1, hmu1, ?_⟩
    apply ofPartition_injective (n := m + l)
    apply YoungDiagram.rowLen_injective
    ext i
    rw [ofPartition_cast (by omega : (m + 1) + (l - 1) = m + l)]
    rcases i with _ | i
    · rw [h0_eq, rowLen_ofPartition_consFirstRow_zero]
    · by_cases hi : i < N'
      · rw [hsucc i (Finset.mem_range.mpr hi),
          rowLen_ofPartition_consFirstRow_succ,
          rowLen_ofPartition_consFirstRow_succ]
      · obtain ⟨hD0', hE0'⟩ := hzero i (by omega)
        rw [rowLen_ofPartition_consFirstRow_succ]
        rw [rowLen_ofPartition_consFirstRow_succ] at hD0'
        exact hE0'.trans hD0'.symm

/-- One-box addition branching on `longRowElem`: for $l \ge 1$ and $0 \le m < l$,
$U_1 W_{l,m} = W_{l, m+1} - W_{l-1, m+1}$. -/
theorem rimAddOp_one_longRowElem {l m : ℕ} (hl : 1 ≤ l) (hm : m < l) :
    rimAddOp m 1 (longRowElem l m) = longRowElem l (m + 1) - longRowElem (l - 1) (m + 1) := by
  classical
  refine eq_of_inner_partVec_eq fun mu ↦ ?_
  have hmu_l : (ofPartition mu).rowLen 0 ≤ l := (rowLen_zero_le mu).trans (by omega)
  let top : ((m + 1) + l).Partition := consFirstRow l mu hl hmu_l
  let top' : ((m + l) + 1).Partition :=
    Equiv.cast (congrArg Nat.Partition (by omega : (m + 1) + l = (m + l) + 1)) top
  have hbr := congrArg (Nat.cast : ℕ → ℝ) (TauCeti.finrank_spechtModule_eq_sum_le top')
  push_cast at hbr
  have hbr' : (TauCeti.standardCount (ofPartition top) : ℝ) =
      ∑ eta : (m + l).Partition with ofPartition eta ≤ ofPartition top,
        (TauCeti.standardCount (ofPartition eta) : ℝ) := by
    have htop' : ofPartition top' = ofPartition top :=
      ofPartition_cast (by omega : (m + 1) + l = (m + l) + 1) top
    rw [← standardCount_ofPartition_cast (by omega : (m + 1) + l = (m + l) + 1) top,
      ← TauCeti.finrank_spechtModule, hbr, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun eta _ ↦ ?_
    rw [htop', TauCeti.finrank_spechtModule]
  have hfirst_term : (∑ eta : (m + l).Partition with
      ofPartition eta ≤ ofPartition top ∧ (ofPartition eta).rowLen 0 = l,
      (TauCeti.standardCount (ofPartition eta) : ℝ)) =
      ⟪partVec mu, rimAddOp m 1 (longRowElem l m)⟫ := by
    have hreord : (∑ eta : (m + l).Partition with
        ofPartition eta ≤ ofPartition top ∧ (ofPartition eta).rowLen 0 = l,
        (TauCeti.standardCount (ofPartition eta) : ℝ)) =
        ∑ eta : (m + l).Partition with (ofPartition eta).rowLen 0 = l,
          if ofPartition eta ≤ ofPartition top then
            (TauCeti.standardCount (ofPartition eta) : ℝ) else 0 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun eta _ ↦ ?_
      by_cases hrow : (ofPartition eta).rowLen 0 = l
      · rw [ite_eq_left hrow]; by_cases hle : ofPartition eta ≤ ofPartition top <;> simp [hle, hrow]
      · rw [ite_eq_right (fun h ↦ hrow h.2), ite_eq_right hrow]
    rw [hreord, sum_filter_rowLen_consFirstRow hl (fun D ↦
      if D ≤ ofPartition top then (TauCeti.standardCount D : ℝ) else 0),
      inner_partVec_rimAddOp_apply, Finset.sum_filter]
    refine (Eq.trans ?_ (sum_subtype_rowLen_le_longRowElem (m := m) hl
      (fun lam ↦ (ofPartition mu).IsRimHook (ofPartition lam)) (fun _ ↦ (1 : ℝ)))).trans ?_
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      have hrim_iff := isRimHook_consFirstRow_iff hl lam.1 lam.2 mu hmu_l
      have hle_iff : ofPartition (consFirstRow l lam.1 hl lam.2) ≤ ofPartition top ↔
          (ofPartition mu).IsRimHook (ofPartition lam.1) := by
        rw [← hrim_iff, isRimHook_iff_le_of_card_eq_succ]
        rw [card_ofPartition, card_ofPartition]; omega
      by_cases hrim : (ofPartition mu).IsRimHook (ofPartition lam.1)
      · rw [ite_eq_left (hle_iff.mpr hrim), ite_eq_left hrim, one_mul]
      · rw [ite_eq_right (fun h ↦ hrim (hle_iff.mp h)), ite_eq_right hrim]
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      by_cases hrim : (ofPartition mu).IsRimHook (ofPartition lam)
      · have hcard : (ofPartition mu).card = (ofPartition lam).card + 1 := by
          rw [card_ofPartition, card_ofPartition]
        have hht := rimHookHeight_eq_zero_of_card_eq_succ hcard hrim.le
        rw [ite_eq_left hrim, ite_eq_left hrim, hht, pow_zero]
      · rw [ite_eq_right hrim, ite_eq_right hrim]
  by_cases hmul : (ofPartition mu).rowLen 0 < l
  · have hmu1 : (ofPartition mu).rowLen 0 ≤ l - 1 := by omega
    have hl1 : 1 ≤ l - 1 := (one_le_rowLen_zero mu).trans hmu1
    let botEta : (m + l).Partition :=
      Equiv.cast (congrArg Nat.Partition (by omega : (m + 1) + (l - 1) = m + l))
        (consFirstRow (l - 1) mu hl1 hmu1)
    have hbot_le : ofPartition botEta ≤ ofPartition top := by
      rw [ofPartition_cast (by omega : (m + 1) + (l - 1) = m + l), le_iff_forall_rowLen_le]
      rintro (_ | i)
      · rw [rowLen_ofPartition_consFirstRow_zero,
          rowLen_ofPartition_consFirstRow_zero]; omega
      · rw [rowLen_ofPartition_consFirstRow_succ,
          rowLen_ofPartition_consFirstRow_succ]
    have hsplit : (∑ eta : (m + l).Partition with ofPartition eta ≤ ofPartition top,
        (TauCeti.standardCount (ofPartition eta) : ℝ)) =
        (TauCeti.standardCount (ofPartition botEta) : ℝ) +
          ∑ eta : (m + l).Partition with
            ofPartition eta ≤ ofPartition top ∧ (ofPartition eta).rowLen 0 = l,
            (TauCeti.standardCount (ofPartition eta) : ℝ) := by
      rw [Finset.sum_filter]
      have hbmem := Finset.mem_univ botEta
      have hsplit_bot := Finset.add_sum_erase (Finset.univ : Finset ((m + l).Partition))
        (fun eta ↦ if ofPartition eta ≤ ofPartition top then
          (TauCeti.standardCount (ofPartition eta) : ℝ) else 0) hbmem
      rw [ite_eq_left hbot_le] at hsplit_bot
      rw [← hsplit_bot, add_right_inj, ← Finset.filter_ne' Finset.univ botEta,
        Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun eta _ ↦ ?_
      by_cases heq : eta = botEta
      · subst heq
        have hne : (ofPartition botEta).rowLen 0 ≠ l := by
          rw [ofPartition_cast (by omega : (m + 1) + (l - 1) = m + l),
            rowLen_ofPartition_consFirstRow_zero]; omega
        rw [ite_eq_right (fun h ↦ h rfl), ite_eq_right (fun h ↦ hne h.2)]
      · rw [ite_eq_left heq]
        by_cases hle : ofPartition eta ≤ ofPartition top
        · rcases longFirstRow_subOne_cases hl mu hmu_l eta hle with hrow | ⟨hl1', hmu1', heta'⟩
          · rw [ite_eq_left hle, ite_eq_left ⟨hle, hrow⟩]
          · exfalso
            exact heq (heta'.trans (by congr 1))
        · rw [ite_eq_right hle, ite_eq_right (fun h ↦ hle h.1)]
    rw [hsplit, hfirst_term] at hbr'
    rw [inner_sub_right, inner_partVec_longRowElem hl, dite_eq_left hmu_l,
      inner_partVec_longRowElem hl1, dite_eq_left hmu1]
    have hbot_val : (TauCeti.standardCount (ofPartition botEta) : ℝ) =
        (TauCeti.standardCount (ofPartition (consFirstRow (l - 1) mu hl1 hmu1)) : ℝ) :=
      congrArg (Nat.cast : ℕ → ℝ)
        (standardCount_ofPartition_cast (by omega : (m + 1) + (l - 1) = m + l)
          (consFirstRow (l - 1) mu hl1 hmu1))
    rw [hbot_val] at hbr'
    linarith
  · have hrow_eq : (ofPartition mu).rowLen 0 = l := by omega
    have hfilt_eq : (Finset.univ.filter fun eta : (m + l).Partition ↦
        ofPartition eta ≤ ofPartition top) =
        Finset.univ.filter fun eta : (m + l).Partition ↦
          ofPartition eta ≤ ofPartition top ∧ (ofPartition eta).rowLen 0 = l := by
      ext eta
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hle ↦ ⟨hle, ?_⟩, And.left⟩
      rcases longFirstRow_subOne_cases hl mu hmu_l eta hle with hrow | ⟨_, hmu1', _⟩
      · exact hrow
      · omega
    rw [hfilt_eq, hfirst_term] at hbr'
    have hzero_l1 : ⟪partVec mu, longRowElem (l - 1) (m + 1)⟫ = 0 := by
      rcases eq_or_lt_of_le hl with rfl | hl2
      · simp
      · rw [inner_partVec_longRowElem (by omega : 1 ≤ l - 1), dite_eq_right (by omega)]
    rw [inner_sub_right, inner_partVec_longRowElem hl, dite_eq_left hmu_l, hzero_l1, sub_zero]
    exact hbr'.symm

end Papers.arxiv_2609_02220.PermLIS
