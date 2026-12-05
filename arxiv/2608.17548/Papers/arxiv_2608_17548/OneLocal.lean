module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Sengoku, Haruki Watanabe, "Absence
   of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains",
   arXiv:2608.17548 (v1), https://arxiv.org/abs/2608.17548v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17548.TwoLocal

import Mathlib.Tactic

/-!
# Classification of $1$-Local Conserved Quantities for $U(1)$-Symmetric Spin-1 Chains

This module formalizes Section VII (`\label{sec:k1}`, `lines 842-1016`) of Shunsuke Sengoku and
Haruki Watanabe, *Absence of nontrivial local conserved quantities in a class of $U(1)$-symmetric
spin-1 chains* (`arXiv:2608.17548v1`) under standard Lean axioms.

## Main declarations

- `oneSiteStr`, `piKroneckerBasis_oneSiteStr`, `strictlyLocalSubmodule_one_eq_sum`,
  `spin1Len_eq_one_of_mem_strictlyLocalSubmodule_one`: single-site basis strings and expansion of
  strictly $1$-local operators on `ZMod N` for all `N ≥ 1`.
- `oneLocal_comm_twoSiteStr_coord`, `oneLocal_conserved_coeff_conditions`: length-2 commutator
  coordinate formula and the five coefficient constraints of Section VII (`\label{eq:k1-E1cond}`
  and `lines 870-1009`) for `3 ≤ N`.
- `oneLocal_conserved_eq_smul_totalSz`: characterization of $1$-local conserved quantities as
  scalar multiples of `totalSz N` under the non-resonance conditions (`3 ≤ N`).
- `oneLocal_conserved_n2_real_pattern1`, `oneLocal_conserved_frustrationFree`: specialization to
  the frustration-free spin-$1$ chain for all `2 ≤ N` (`Δ > 0`, `Δ ≠ 1`), including `N = 2`.

## Source correspondence

- `ffspin_abs_v4.tex` (`arXiv:2608.17548v1`):
  - Section VII (`\label{sec:k1}`, `lines 842-1016`): `oneLocal_comm_twoSiteStr_coord`,
    `oneLocal_conserved_coeff_conditions`, `oneLocal_conserved_eq_smul_totalSz`,
    `oneLocal_conserved_frustrationFree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section OneSiteBasisStrings

private lemma site_ne_succ_one {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := fun h ↦ by
  have h0 := periodicArc_injOn hN i (r₁ := 0) (r₂ := 1) (by omega) (by omega) (by simpa using h)
  omega

private lemma basis_repr_sum_apply' {ι R M β : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (s : Finset β) (f : β → M) (x : ι) :
    b.repr (∑ i ∈ s, f i) x = ∑ i ∈ s, b.repr (f i) x := by
  change (Finsupp.lapply x (R := R)) (b.repr (∑ i ∈ s, f i)) = _
  rw [map_sum, map_sum]; rfl

private lemma sum_lie_univ' {ι A : Type*} [Fintype ι] [Ring A] (f : ι → A) (y : A) :
    ⁅∑ i : ι, f i, y⁆ = ∑ i : ι, ⁅f i, y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_sum_univ' {ι A : Type*} [Fintype ι] [Ring A] (x : A) (f : ι → A) :
    ⁅x, ∑ i : ι, f i⁆ = ∑ i : ι, ⁅x, f i⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- Single-site product-basis string placing `a` at site `i` and `none` elsewhere. -/
def oneSiteStr {N : ℕ} (i : ZMod N) (a : Spin1Tag) : ZMod N → Option Spin1Tag :=
  fun k ↦ if k = i then some a else none

theorem oneSiteStr_def {N : ℕ} (i : ZMod N) (a : Spin1Tag) :
    oneSiteStr i a = fun k ↦ if k = i then some a else none := by rfl

theorem oneSiteStr_apply {N : ℕ} (i : ZMod N) (a : Spin1Tag) (k : ZMod N) :
    oneSiteStr i a k = if k = i then some a else none := by rfl

@[simp] theorem oneSiteStr_self {N : ℕ} (i : ZMod N) (a : Spin1Tag) :
    oneSiteStr i a i = some a := by simp [oneSiteStr_apply]

@[simp] theorem oneSiteStr_of_ne {N : ℕ} {i k : ZMod N} (hki : k ≠ i) (a : Spin1Tag) :
    oneSiteStr i a k = none := by simp [oneSiteStr_apply, hki]

theorem oneSiteStr_inj {N : ℕ} {i₁ i₂ : ZMod N} {a₁ a₂ : Spin1Tag} :
    oneSiteStr i₁ a₁ = oneSiteStr i₂ a₂ ↔ i₁ = i₂ ∧ a₁ = a₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 := congrFun h i₁
  rw [oneSiteStr_self, oneSiteStr_apply] at h1
  by_cases hi : i₁ = i₂
  · subst hi; simp only [ite_true, Option.some.injEq] at h1; exact ⟨rfl, h1⟩
  · simp [hi] at h1

theorem piKroneckerBasis_oneSiteStr {N : ℕ} [NeZero N] (i : ZMod N) (a : Spin1Tag) :
    piKroneckerBasis spin1Basis (oneSiteStr i a) =
      Matrix.subsystemLift i (spin1TagMatrix a) := by
  rw [subsystemLift_eq_piKronecker_update, piKroneckerBasis_apply]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki, spin1Basis_none]

theorem stringLen_oneSiteStr {N : ℕ} [NeZero N] (i : ZMod N) (a : Spin1Tag) :
    stringLen (oneSiteStr i a) = 1 := by
  apply le_antisymm
  · refine (stringLen_le_iff _ 1).mpr ⟨i, fun k hk ↦ ?_⟩
    rw [mem_stringSupport_iff] at hk
    by_cases hki : k = i
    · exact mem_periodicArc_iff.mpr ⟨0, by omega, by simp [hki]⟩
    · exact False.elim (hk (oneSiteStr_of_ne hki a))
  · by_contra hlt
    have h0 : stringLen (oneSiteStr i a) = 0 := by omega
    rw [stringLen_eq_zero_iff] at h0
    have h := congrFun h0 i
    simp at h

theorem isStringAt_oneSiteStr {N : ℕ} [NeZero N] (i : ZMod N) (a : Spin1Tag) :
    IsStringAt N 1 i (oneSiteStr i a) := by
  rw [isStringAt_def]
  refine ⟨le_rfl, fun k hk ↦ ?_, by simp, by simp⟩
  rw [mem_stringSupport_iff] at hk
  by_cases hki : k = i
  · exact mem_periodicArc_iff.mpr ⟨0, by omega, by simp [hki]⟩
  · exact False.elim (hk (oneSiteStr_of_ne hki a))

theorem stringLen_eq_one_iff {N : ℕ} [NeZero N] (α : ZMod N → Option Spin1Tag) :
    stringLen α = 1 ↔ ∃ (i : ZMod N) (a : Spin1Tag), α = oneSiteStr i a := by
  refine ⟨fun h ↦ ?_, by rintro ⟨i, a, rfl⟩; exact stringLen_oneSiteStr i a⟩
  obtain ⟨i, hi⟩ := (stringLen_le_iff α 1).mp h.le
  have hne : α i ≠ none := by
    intro hnone
    have h0 : stringLen α = 0 := (stringLen_eq_zero_iff α).mpr (funext fun k ↦ by
      by_contra hk
      obtain ⟨r, hr, hkr⟩ := mem_periodicArc_iff.mp (hi ((mem_stringSupport_iff α k).mpr hk))
      rcases (by omega : r = 0) with rfl
      simp only [Nat.cast_zero, add_zero] at hkr
      exact hk (hkr ▸ hnone))
    omega
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨i, a, funext fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki; simp [ha]
  · rw [oneSiteStr_of_ne hki]
    by_contra hk
    obtain ⟨r, hr, hkr⟩ := mem_periodicArc_iff.mp (hi ((mem_stringSupport_iff α k).mpr hk))
    rcases (by omega : r = 0) with rfl
    simp only [Nat.cast_zero, add_zero] at hkr
    exact hki hkr.symm

/-- Every strictly `1`-local operator `X` expands uniquely over single-site strings
`Matrix.subsystemLift i (spin1TagMatrix a)` (valid for all `N ≥ 1`). -/
theorem strictlyLocalSubmodule_one_eq_sum {N : ℕ} [NeZero N]
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 1) :
    X = ∑ i : ZMod N, ∑ a : Spin1Tag,
      (piKroneckerBasis spin1Basis).repr X (oneSiteStr i a) •
        Matrix.subsystemLift i (spin1TagMatrix a) := by
  apply (piKroneckerBasis spin1Basis).repr.injective
  ext α
  rw [basis_repr_sum_apply']
  simp_rw [basis_repr_sum_apply', map_smul, Finsupp.smul_apply, smul_eq_mul,
    ← piKroneckerBasis_oneSiteStr, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hlen : stringLen α = 1
  · obtain ⟨i, a, rfl⟩ := (stringLen_eq_one_iff α).mp hlen
    symm
    rw [Finset.sum_eq_single i _ (by simp)]
    · rw [Finset.sum_eq_single a _ (by simp)]
      · simp
      · intro b _ hba; simp [oneSiteStr_inj, hba]
    · intro j _ hji
      exact Finset.sum_eq_zero fun b _ ↦ by simp [oneSiteStr_inj, hji]
  · have hzero : (piKroneckerBasis spin1Basis).repr X α = 0 := by
      by_contra hnz
      exact hlen ((mem_strictlyLocalSubmodule_iff spin1Basis 1 X).mp hX α hnz)
    rw [hzero]; symm
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ by
      have hne : oneSiteStr i a ≠ α := fun h ↦ hlen (h ▸ stringLen_oneSiteStr i a)
      simp [hne]

/-- Any nonzero strictly `1`-local operator has `spin1Len N X = 1` (valid for all `N ≥ 1`). -/
theorem spin1Len_eq_one_of_mem_strictlyLocalSubmodule_one {N : ℕ} [NeZero N]
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 1) (hXne : X ≠ 0) :
    spin1Len N X = 1 := by
  rw [spin1Len_def]
  have hle : opLen spin1Basis X ≤ 1 := (opLen_le_iff spin1Basis X 1).mpr fun α hnz ↦
    ((mem_strictlyLocalSubmodule_iff spin1Basis 1 X).mp hX α hnz).le
  have hnz_exists : ∃ α, (piKroneckerBasis spin1Basis).repr X α ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hXne
    apply (piKroneckerBasis spin1Basis).repr.injective
    ext α; simp [hall α]
  obtain ⟨α, hα⟩ := hnz_exists
  have hlen1 : stringLen α = 1 := (mem_strictlyLocalSubmodule_iff spin1Basis 1 X).mp hX α hα
  have hge : 1 ≤ opLen spin1Basis X := by
    by_contra hlt
    have h0 : opLen spin1Basis X = 0 := by omega
    have hα0 := (opLen_le_iff spin1Basis X 0).mp h0.le α hα
    omega
  omega

end OneSiteBasisStrings

section CommutatorCoordinates

private lemma repr_subsystemLift_twoSiteStr {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j i : ZMod N)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (a b : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (Matrix.subsystemLift (α := fun _ ↦ Fin 3) j M)
      (twoSiteStr i a b) = 0 := by
  have h01 := site_ne_succ_one hN i
  rw [subsystemLift_eq_piKronecker_update, piKroneckerBasis_repr_piKronecker]
  by_cases hji : j = i
  · subst hji
    refine Finset.prod_eq_zero (Finset.mem_univ (j + 1)) ?_
    rw [Function.update_of_ne h01.symm, twoSiteStr_right hN, ← spin1Basis_none,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Function.update_of_ne (Ne.symm hji), twoSiteStr_left, ← spin1Basis_none,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp

private lemma twoSiteStr_eq_twoSiteStr_iff {N : ℕ} (hN : 3 ≤ N) (k i : ZMod N)
    (u v a b : Spin1Tag) :
    twoSiteStr k u v = twoSiteStr i a b ↔ k = i ∧ u = a ∧ v = b := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have hk0 : twoSiteStr i a b k = some u := by rw [← h, twoSiteStr_left]
  rw [twoSiteStr_apply] at hk0
  split_ifs at hk0 with hki hk1
  · subst hki; have heq := (twoSiteStr_inj (by omega) k).mp h; exact ⟨rfl, heq.1, heq.2⟩
  · have hsucc : twoSiteStr i a b (k + 1) = some v := by
      rw [← h, twoSiteStr_right (by omega)]
    rw [hk1, show i + 1 + 1 = i + 2 by ring, twoSiteStr_apply] at hsucc
    have hi20 : i + 2 ≠ i := fun he ↦ by
      have h0 := periodicArc_injOn hN i (r₁ := 0) (r₂ := 2) (by omega) (by omega)
        (by simpa using he.symm)
      omega
    have hi21 : i + 2 ≠ i + 1 := fun he ↦ by
      have h0 := periodicArc_injOn hN i (r₁ := 1) (r₂ := 2) (by omega) (by omega)
        (by simpa using he.symm)
      omega
    simp [hi20, hi21] at hsucc

private lemma commutator_subsystemLift_u1H2 {N : ℕ} [NeZero N] (hN : 2 ≤ N) (J : U1Couplings)
    (j k : ZMod N) (x : Spin1Tag) :
    ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) j (spin1TagMatrix x), u1H2 N J k⁆ =
      if j = k then
        ∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c).1) •
          piKroneckerBasis spin1Basis (twoSiteStr k (spin1Comm x c).2 c.adj)
      else if j = k + 1 then
        ∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c.adj).1) •
          piKroneckerBasis spin1Basis (twoSiteStr k c (spin1Comm x c.adj).2)
      else 0 := by
  have hkk1 := site_ne_succ_one hN k
  split_ifs with hjk hjk1
  · subst hjk
    rw [u1H2_def, lie_sum_univ']
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lie_smul, bondOp_def, Ring.lie_def,
      ← mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) j (spin1TagMatrix x)),
      mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) j (spin1TagMatrix c)),
      (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hkk1.symm
        (spin1TagMatrix c.adj) (spin1TagMatrix x)).eq,
      ← mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) j (spin1TagMatrix c)),
      ← sub_mul, ← Ring.lie_def, subsystemLift_commutator (α := fun _ ↦ Fin 3),
      commutator_spin1TagMatrix, Matrix.subsystemLift_smul, smul_mul_assoc, ← bondOp_def,
      ← piKroneckerBasis_twoSiteStr hN j, smul_smul]
  · subst hjk1
    rw [u1H2_def, lie_sum_univ']
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lie_smul, bondOp_def, Ring.lie_def, ← mul_assoc,
      (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hkk1.symm
        (spin1TagMatrix x) (spin1TagMatrix c)).eq,
      mul_assoc, mul_assoc, ← mul_sub, ← Ring.lie_def,
      subsystemLift_commutator (α := fun _ ↦ Fin 3), commutator_spin1TagMatrix,
      Matrix.subsystemLift_smul, mul_smul_comm, ← bondOp_def,
      ← piKroneckerBasis_twoSiteStr hN k, smul_smul]
  · rw [u1H2_def, lie_sum_univ']
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [lie_smul, bondOp_def, Ring.lie_def, ← mul_assoc,
      (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hjk
        (spin1TagMatrix x) (spin1TagMatrix c)).eq, mul_assoc,
      (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hjk1
        (spin1TagMatrix x) (spin1TagMatrix c.adj)).eq, ← mul_assoc, sub_self, smul_zero]

/-- Explicit length-`2` commutator coordinate formula for any strictly `1`-local operator `X` and
`u1Hamiltonian N J` when `3 ≤ N` (`\label{sec:k1}`, `lines 849-852`). -/
theorem oneLocal_comm_twoSiteStr_coord {N : ℕ} [NeZero N] (hN : 3 ≤ N) (J : U1Couplings)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 1) (i : ZMod N) (a b : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr ⁅X, u1Hamiltonian N J⁆ (twoSiteStr i a b) =
      J.coeff b.adj * (∑ x : Spin1Tag,
        (if (spin1Comm x b.adj).2 = a then (spin1Comm x b.adj).1 else 0) *
          (piKroneckerBasis spin1Basis).repr X (oneSiteStr i x)) +
      J.coeff a * (∑ y : Spin1Tag,
        (if (spin1Comm y a.adj).2 = b then (spin1Comm y a.adj).1 else 0) *
          (piKroneckerBasis spin1Basis).repr X (oneSiteStr (i + 1) y)) := by
  have h2 : 2 ≤ N := by omega
  let q (j : ZMod N) (x : Spin1Tag) : ℂ := (piKroneckerBasis spin1Basis).repr X (oneSiteStr j x)
  conv_lhs => rw [strictlyLocalSubmodule_one_eq_sum hX, u1Hamiltonian_def]
  rw [sum_lie_univ', basis_repr_sum_apply']
  simp_rw [sum_lie_univ', basis_repr_sum_apply', smul_lie, map_smul, Finsupp.smul_apply,
    smul_eq_mul, lie_sum_univ', basis_repr_sum_apply']
  have hH1 : ∀ j k : ZMod N, ∀ x : Spin1Tag,
      (piKroneckerBasis spin1Basis).repr
        ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) j (spin1TagMatrix x), u1H1 N J k⁆
        (twoSiteStr i a b) = 0 := fun j k x ↦ by
    rw [u1H1_def, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      rw [subsystemLift_commutator (α := fun _ ↦ Fin 3), repr_subsystemLift_twoSiteStr h2,
        mul_zero]
    · rw [commutator_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hjk, map_zero, Finsupp.zero_apply,
        mul_zero]
  simp_rw [Ring.lie_def, mul_add, add_mul, add_sub_add_comm, ← Ring.lie_def, map_add,
    Finsupp.add_apply, hH1, add_zero, commutator_subsystemLift_u1H2 h2]
  have hterm : ∀ (j : ZMod N) (x : Spin1Tag),
      (∑ k : ZMod N,
        (piKroneckerBasis spin1Basis).repr
          (if j = k then
            ∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c).1) •
              piKroneckerBasis spin1Basis (twoSiteStr k (spin1Comm x c).2 c.adj)
          else if j = k + 1 then
            ∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c.adj).1) •
              piKroneckerBasis spin1Basis (twoSiteStr k c (spin1Comm x c.adj).2)
          else 0) (twoSiteStr i a b)) =
        (piKroneckerBasis spin1Basis).repr
          (∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c).1) •
            piKroneckerBasis spin1Basis (twoSiteStr j (spin1Comm x c).2 c.adj))
          (twoSiteStr i a b) +
        (piKroneckerBasis spin1Basis).repr
          (∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c.adj).1) •
            piKroneckerBasis spin1Basis (twoSiteStr (j - 1) c (spin1Comm x c.adj).2))
          (twoSiteStr i a b) := fun j x ↦ by
    have hj_ne : j - 1 ≠ j := fun h ↦ site_ne_succ_one h2 (j - 1) (by linear_combination h)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ (j - 1)⟩)]
    have hrest : (∑ k ∈ (Finset.univ.erase j).erase (j - 1),
        (piKroneckerBasis spin1Basis).repr
          (if j = k then
            ∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c).1) •
              piKroneckerBasis spin1Basis (twoSiteStr k (spin1Comm x c).2 c.adj)
          else if j = k + 1 then
            ∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c.adj).1) •
              piKroneckerBasis spin1Basis (twoSiteStr k c (spin1Comm x c.adj).2)
          else 0) (twoSiteStr i a b)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hjk : j ≠ k := hk.2.1.symm
      have hjk1 : j ≠ k + 1 := fun h ↦ hk.1 (by linear_combination -h)
      simp [hjk, hjk1]
    have hadd1 : (j - 1) + 1 = j := by ring
    rw [hrest, add_zero]
    simp only [hadd1, hj_ne.symm, ↓reduceIte]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ j : ZMod N, ∑ x : Spin1Tag, q j x *
      (piKroneckerBasis spin1Basis).repr
        (∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c).1) •
          piKroneckerBasis spin1Basis (twoSiteStr j (spin1Comm x c).2 c.adj))
        (twoSiteStr i a b)) =
      J.coeff b.adj * (∑ x : Spin1Tag,
        (if (spin1Comm x b.adj).2 = a then (spin1Comm x b.adj).1 else 0) * q i x) := by
    simp_rw [basis_repr_sum_apply', map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, twoSiteStr_eq_twoSiteStr_iff hN]
    rw [Finset.sum_eq_single i _ (by simp)]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single b.adj _ (by simp)]
      · simp only [Spin1Tag.adj_adj, true_and, and_true]
        by_cases h : (spin1Comm x b.adj).2 = a <;> simp [h]; ring
      · intro c _ hc; have hcb : c.adj ≠ b := fun h ↦ hc (by simp [← h])
        simp [hcb]
    · intro j _ hji; exact Finset.sum_eq_zero fun x _ ↦ by simp [hji]
  have h2_term : (∑ j : ZMod N, ∑ x : Spin1Tag, q j x *
      (piKroneckerBasis spin1Basis).repr
        (∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c.adj).1) •
          piKroneckerBasis spin1Basis (twoSiteStr (j - 1) c (spin1Comm x c.adj).2))
        (twoSiteStr i a b)) =
      J.coeff a * (∑ y : Spin1Tag,
        (if (spin1Comm y a.adj).2 = b then (spin1Comm y a.adj).1 else 0) * q (i + 1) y) := by
    simp_rw [basis_repr_sum_apply', map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, twoSiteStr_eq_twoSiteStr_iff hN]
    rw [Finset.sum_eq_single (i + 1) _ (by simp)]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single a _ (by simp)]
      · simp only [add_sub_cancel_right, true_and]
        by_cases h : (spin1Comm y a.adj).2 = b <;> simp [h]; ring
      · intro c _ hc; simp [hc]
    · intro j _ hj; exact Finset.sum_eq_zero fun y _ ↦ by
        have hj' : j - 1 ≠ i := fun h ↦ hj (by linear_combination h)
        simp [hj']
  rw [h1, h2_term]

private lemma comm_coord_eval {N : ℕ} [NeZero N] (hN : 3 ≤ N) (J : U1Couplings)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 1)
    (hXH : ⁅X, u1Hamiltonian N J⁆ = 0) (i : ZMod N) (a b : Spin1Tag) :
    J.coeff b.adj * (∑ x : Spin1Tag,
        (if (spin1Comm x b.adj).2 = a then (spin1Comm x b.adj).1 else 0) *
          (piKroneckerBasis spin1Basis).repr X (oneSiteStr i x)) +
      J.coeff a * (∑ y : Spin1Tag,
        (if (spin1Comm y a.adj).2 = b then (spin1Comm y a.adj).1 else 0) *
          (piKroneckerBasis spin1Basis).repr X (oneSiteStr (i + 1) y)) = 0 := by
  have h := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M (twoSiteStr i a b)) hXH
  rw [map_zero, Finsupp.zero_apply, oneLocal_comm_twoSiteStr_coord hN J hX i a b] at h
  exact h

private lemma sum_spin1Tag_one {M : Type*} [AddCommMonoid M] (f : Spin1Tag → M) :
    ∑ a : Spin1Tag, f a =
      f .ep1 + f .e0 + f .em1 + f .fp2 + f .fp1 + f .f0 + f .fm1 + f .fm2 := by
  have huniv : (Finset.univ : Finset Spin1Tag) =
      {.ep1, .e0, .em1, .fp2, .fp1, .f0, .fm1, .fm2} := rfl
  rw [huniv]; simp [add_assoc]

private lemma comm_ite_int_eq (x b a : Spin1Tag) :
    (if (spin1Comm x b).2 = a then (spin1Comm x b).1 else 0) =
      ((if (spin1CommInt x b).2 == a then (spin1CommInt x b).1 else 0 : ℤ) : ℂ) := by
  rw [spin1Comm_eq_int]
  by_cases h : (spin1CommInt x b).2 = a
  · simp [h]
  · simp [h]

private lemma sum_comm_single {b a x₀ : Spin1Tag} {c : ℤ}
    (hx₀ : ∀ x : Spin1Tag, (if (spin1CommInt x b).2 == a then (spin1CommInt x b).1 else 0) =
      if x == x₀ then c else 0) (f : Spin1Tag → ℂ) :
    (∑ x : Spin1Tag, (if (spin1Comm x b).2 = a then (spin1Comm x b).1 else 0) * f x) =
      (c : ℂ) * f x₀ := by
  simp_rw [comm_ite_int_eq, hx₀]
  rw [Finset.sum_eq_single x₀]
  · simp
  · intro x _ hx; simp [beq_false_of_ne hx]
  · simp

/-- Section VII (`\label{sec:k1}`, `lines 870-1009`) necessary conditions for a strictly `1`-local
operator `X` commuting with `u1Hamiltonian N J` (`3 ≤ N`, `J.ep1 ≠ 0`). -/
theorem oneLocal_conserved_coeff_conditions {N : ℕ} [NeZero N] (hN : 3 ≤ N) {J : U1Couplings}
    (hep1 : J.ep1 ≠ 0) {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 1) (hXH : ⁅X, u1Hamiltonian N J⁆ = 0) :
    (∀ i : ZMod N, (piKroneckerBasis spin1Basis).repr X (oneSiteStr i .e0) =
        (piKroneckerBasis spin1Basis).repr X (oneSiteStr 0 .e0)) ∧
      (∀ i : ZMod N,
        (9 * (J.f0 : ℂ) ^ 2 - J.fp1 * J.fm1) *
            (piKroneckerBasis spin1Basis).repr X (oneSiteStr i .ep1) = 0 ∧
        (9 * (J.f0 : ℂ) ^ 2 - J.fp1 * J.fm1) *
            (piKroneckerBasis spin1Basis).repr X (oneSiteStr i .em1) = 0) ∧
      (∀ i : ZMod N,
        (J.ep1 ^ 2 - J.fp1 ^ 2) * (piKroneckerBasis spin1Basis).repr X (oneSiteStr i .f0) = 0 ∧
        (J.em1 ^ 2 - J.fm1 ^ 2) * (piKroneckerBasis spin1Basis).repr X (oneSiteStr i .f0) = 0) ∧
      (∀ i : ZMod N,
        ((J.e0 : ℂ) ^ 2 - J.fp1 * J.fm1) *
            (piKroneckerBasis spin1Basis).repr X (oneSiteStr i .fp1) = 0 ∧
        ((J.e0 : ℂ) ^ 2 - J.fp1 * J.fm1) *
            (piKroneckerBasis spin1Basis).repr X (oneSiteStr i .fm1) = 0) ∧
      (∀ i : ZMod N,
        (4 * (J.e0 : ℂ) ^ 2 - J.fp2 * J.fm2) *
            (piKroneckerBasis spin1Basis).repr X (oneSiteStr i .fp2) = 0 ∧
        (4 * (J.e0 : ℂ) ^ 2 - J.fp2 * J.fm2) *
            (piKroneckerBasis spin1Basis).repr X (oneSiteStr i .fm2) = 0) := by
  let q (i : ZMod N) (a : Spin1Tag) : ℂ := (piKroneckerBasis spin1Basis).repr X (oneSiteStr i a)
  have hev : ∀ i a b, J.coeff b.adj * (∑ x : Spin1Tag,
        (if (spin1Comm x b.adj).2 = a then (spin1Comm x b.adj).1 else 0) * q i x) +
      J.coeff a * (∑ y : Spin1Tag,
        (if (spin1Comm y a.adj).2 = b then (spin1Comm y a.adj).1 else 0) * q (i + 1) y) = 0 :=
    fun i a b ↦ comm_coord_eval hN J hX hXH i a b
  have he0_step : ∀ i : ZMod N, q i .e0 = q (i + 1) .e0 := fun i ↦ by
    have h := hev i .ep1 .em1
    rw [Spin1Tag.adj_em1, Spin1Tag.adj_ep1, U1Couplings.coeff_ep1,
      sum_comm_single (b := .ep1) (a := .ep1) (x₀ := .e0) (c := 1) (by decide),
      sum_comm_single (b := .em1) (a := .em1) (x₀ := .e0) (c := -1) (by decide)] at h
    push_cast at h
    have hfac : J.ep1 * (q i .e0 - q (i + 1) .e0) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hep1)
  have he0_const : ∀ i : ZMod N, q i .e0 = q 0 .e0 := fun i ↦ by
    have hn : ∀ n : ℕ, q (n : ZMod N) .e0 = q 0 .e0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_add, Nat.cast_one, ← he0_step (n : ZMod N), ih]
    simpa [ZMod.natCast_zmod_val] using hn i.val
  have hep1_cond : ∀ i : ZMod N, (9 * (J.f0 : ℂ) ^ 2 - J.fp1 * J.fm1) * q i .ep1 = 0 := fun i ↦ by
    have h1 := hev i .f0 .fp1
    rw [Spin1Tag.adj_fp1, Spin1Tag.adj_f0, U1Couplings.coeff_fm1, U1Couplings.coeff_f0,
      sum_comm_single (b := .fm1) (a := .f0) (x₀ := .ep1) (c := 1) (by decide),
      sum_comm_single (b := .f0) (a := .fp1) (x₀ := .ep1) (c := -3) (by decide)] at h1
    have h2 := hev i .fp1 .f0
    rw [Spin1Tag.adj_f0, Spin1Tag.adj_fp1, U1Couplings.coeff_f0, U1Couplings.coeff_fp1,
      sum_comm_single (b := .f0) (a := .fp1) (x₀ := .ep1) (c := -3) (by decide),
      sum_comm_single (b := .fm1) (a := .f0) (x₀ := .ep1) (c := 1) (by decide)] at h2
    push_cast at h1 h2
    rw [U1Couplings.fm1_def]
    linear_combination -J.fp1 * h1 - 3 * (J.f0 : ℂ) * h2
  have hem1_cond : ∀ i : ZMod N, (9 * (J.f0 : ℂ) ^ 2 - J.fp1 * J.fm1) * q i .em1 = 0 := fun i ↦ by
    have h1 := hev i .f0 .fm1
    rw [Spin1Tag.adj_fm1, Spin1Tag.adj_f0, U1Couplings.coeff_fp1, U1Couplings.coeff_f0,
      sum_comm_single (b := .fp1) (a := .f0) (x₀ := .em1) (c := -1) (by decide),
      sum_comm_single (b := .f0) (a := .fm1) (x₀ := .em1) (c := 3) (by decide)] at h1
    have h2 := hev i .fm1 .f0
    rw [Spin1Tag.adj_f0, Spin1Tag.adj_fm1, U1Couplings.coeff_f0, U1Couplings.coeff_fm1,
      sum_comm_single (b := .f0) (a := .fm1) (x₀ := .em1) (c := 3) (by decide),
      sum_comm_single (b := .fp1) (a := .f0) (x₀ := .em1) (c := -1) (by decide)] at h2
    push_cast at h1 h2
    rw [U1Couplings.fm1_def]
    linear_combination star J.fp1 * h1 + 3 * (J.f0 : ℂ) * h2
  have hf0_p_cond : ∀ i : ZMod N, (J.ep1 ^ 2 - J.fp1 ^ 2) * q i .f0 = 0 := fun i ↦ by
    have h1 := hev i .fp1 .em1
    rw [Spin1Tag.adj_em1, Spin1Tag.adj_fp1, U1Couplings.coeff_ep1, U1Couplings.coeff_fp1,
      sum_comm_single (b := .ep1) (a := .fp1) (x₀ := .f0) (c := 3) (by decide),
      sum_comm_single (b := .fm1) (a := .em1) (x₀ := .f0) (c := -3) (by decide)] at h1
    have h2 := hev i .ep1 .fm1
    rw [Spin1Tag.adj_fm1, Spin1Tag.adj_ep1, U1Couplings.coeff_fp1, U1Couplings.coeff_ep1,
      sum_comm_single (b := .fp1) (a := .ep1) (x₀ := .f0) (c := 3) (by decide),
      sum_comm_single (b := .em1) (a := .fm1) (x₀ := .f0) (c := -3) (by decide)] at h2
    push_cast at h1 h2
    linear_combination (J.ep1 * h1 - J.fp1 * h2) / 3
  have hf0_m_cond : ∀ i : ZMod N, (J.em1 ^ 2 - J.fm1 ^ 2) * q i .f0 = 0 := fun i ↦ by
    have h1 := hev i .fm1 .ep1
    rw [Spin1Tag.adj_ep1, Spin1Tag.adj_fm1, U1Couplings.coeff_em1, U1Couplings.coeff_fm1,
      sum_comm_single (b := .em1) (a := .fm1) (x₀ := .f0) (c := -3) (by decide),
      sum_comm_single (b := .fp1) (a := .ep1) (x₀ := .f0) (c := 3) (by decide)] at h1
    have h2 := hev i .em1 .fp1
    rw [Spin1Tag.adj_fp1, Spin1Tag.adj_em1, U1Couplings.coeff_fm1, U1Couplings.coeff_em1,
      sum_comm_single (b := .fm1) (a := .em1) (x₀ := .f0) (c := -3) (by decide),
      sum_comm_single (b := .ep1) (a := .fp1) (x₀ := .f0) (c := 3) (by decide)] at h2
    push_cast at h1 h2
    rw [U1Couplings.em1_def, U1Couplings.fm1_def]
    linear_combination (-star J.ep1 * h1 + star J.fp1 * h2) / 3
  have hfp1_cond : ∀ i : ZMod N, ((J.e0 : ℂ) ^ 2 - J.fp1 * J.fm1) * q i .fp1 = 0 := fun i ↦ by
    have h1 := hev i .fp1 .e0
    rw [Spin1Tag.adj_e0, Spin1Tag.adj_fp1, U1Couplings.coeff_e0, U1Couplings.coeff_fp1,
      sum_comm_single (b := .e0) (a := .fp1) (x₀ := .fp1) (c := -1) (by decide),
      sum_comm_single (b := .fm1) (a := .e0) (x₀ := .fp1) (c := 1) (by decide)] at h1
    have h2 := hev i .e0 .fp1
    rw [Spin1Tag.adj_fp1, Spin1Tag.adj_e0, U1Couplings.coeff_fm1, U1Couplings.coeff_e0,
      sum_comm_single (b := .fm1) (a := .e0) (x₀ := .fp1) (c := 1) (by decide),
      sum_comm_single (b := .e0) (a := .fp1) (x₀ := .fp1) (c := -1) (by decide)] at h2
    push_cast at h1 h2
    rw [U1Couplings.fm1_def]
    linear_combination -(J.e0 : ℂ) * h1 - J.fp1 * h2
  have hfm1_cond : ∀ i : ZMod N, ((J.e0 : ℂ) ^ 2 - J.fp1 * J.fm1) * q i .fm1 = 0 := fun i ↦ by
    have h1 := hev i .fm1 .e0
    rw [Spin1Tag.adj_e0, Spin1Tag.adj_fm1, U1Couplings.coeff_e0, U1Couplings.coeff_fm1,
      sum_comm_single (b := .e0) (a := .fm1) (x₀ := .fm1) (c := 1) (by decide),
      sum_comm_single (b := .fp1) (a := .e0) (x₀ := .fm1) (c := -1) (by decide)] at h1
    have h2 := hev i .e0 .fm1
    rw [Spin1Tag.adj_fm1, Spin1Tag.adj_e0, U1Couplings.coeff_fp1, U1Couplings.coeff_e0,
      sum_comm_single (b := .fp1) (a := .e0) (x₀ := .fm1) (c := -1) (by decide),
      sum_comm_single (b := .e0) (a := .fm1) (x₀ := .fm1) (c := 1) (by decide)] at h2
    push_cast at h1 h2
    rw [U1Couplings.fm1_def]
    linear_combination (J.e0 : ℂ) * h1 + star J.fp1 * h2
  have hfp2_cond : ∀ i : ZMod N, (4 * (J.e0 : ℂ) ^ 2 - J.fp2 * J.fm2) * q i .fp2 = 0 := fun i ↦ by
    have h1 := hev i .fp2 .e0
    rw [Spin1Tag.adj_e0, Spin1Tag.adj_fp2, U1Couplings.coeff_e0, U1Couplings.coeff_fp2,
      sum_comm_single (b := .e0) (a := .fp2) (x₀ := .fp2) (c := -2) (by decide),
      sum_comm_single (b := .fm2) (a := .e0) (x₀ := .fp2) (c := 1) (by decide)] at h1
    have h2 := hev i .e0 .fp2
    rw [Spin1Tag.adj_fp2, Spin1Tag.adj_e0, U1Couplings.coeff_fm2, U1Couplings.coeff_e0,
      sum_comm_single (b := .fm2) (a := .e0) (x₀ := .fp2) (c := 1) (by decide),
      sum_comm_single (b := .e0) (a := .fp2) (x₀ := .fp2) (c := -2) (by decide)] at h2
    push_cast at h1 h2
    rw [U1Couplings.fm2_def]
    linear_combination -2 * (J.e0 : ℂ) * h1 - J.fp2 * h2
  have hfm2_cond : ∀ i : ZMod N, (4 * (J.e0 : ℂ) ^ 2 - J.fp2 * J.fm2) * q i .fm2 = 0 := fun i ↦ by
    have h1 := hev i .fm2 .e0
    rw [Spin1Tag.adj_e0, Spin1Tag.adj_fm2, U1Couplings.coeff_e0, U1Couplings.coeff_fm2,
      sum_comm_single (b := .e0) (a := .fm2) (x₀ := .fm2) (c := 2) (by decide),
      sum_comm_single (b := .fp2) (a := .e0) (x₀ := .fm2) (c := -1) (by decide)] at h1
    have h2 := hev i .e0 .fm2
    rw [Spin1Tag.adj_fm2, Spin1Tag.adj_e0, U1Couplings.coeff_fp2, U1Couplings.coeff_e0,
      sum_comm_single (b := .fp2) (a := .e0) (x₀ := .fm2) (c := -1) (by decide),
      sum_comm_single (b := .e0) (a := .fm2) (x₀ := .fm2) (c := 2) (by decide)] at h2
    push_cast at h1 h2
    rw [U1Couplings.fm2_def]
    linear_combination 2 * (J.e0 : ℂ) * h1 + star J.fp2 * h2
  exact ⟨he0_const, fun i ↦ ⟨hep1_cond i, hem1_cond i⟩, fun i ↦ ⟨hf0_p_cond i, hf0_m_cond i⟩,
    fun i ↦ ⟨hfp1_cond i, hfm1_cond i⟩, fun i ↦ ⟨hfp2_cond i, hfm2_cond i⟩⟩

/-- Generic uniqueness of `totalSz N` among `1`-local conserved quantities (`3 ≤ N`, `lines
1003-1015`) whenever all four resonance polynomials are nonzero. -/
theorem oneLocal_conserved_eq_smul_totalSz {N : ℕ} [NeZero N] (hN : 3 ≤ N) {J : U1Couplings}
    (hep1 : J.ep1 ≠ 0) (hcE1 : 9 * (J.f0 : ℂ) ^ 2 - J.fp1 * J.fm1 ≠ 0)
    (hcF0 : J.ep1 ^ 2 - J.fp1 ^ 2 ≠ 0) (hcF1 : (J.e0 : ℂ) ^ 2 - J.fp1 * J.fm1 ≠ 0)
    (hcF2 : 4 * (J.e0 : ℂ) ^ 2 - J.fp2 * J.fm2 ≠ 0)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 1) (hXH : ⁅X, u1Hamiltonian N J⁆ = 0) :
    ∃ q1 : ℂ, X = q1 • totalSz N := by
  obtain ⟨he0, hE1, hF0, hF1, hF2⟩ := oneLocal_conserved_coeff_conditions hN hep1 hX hXH
  let q1 : ℂ := (piKroneckerBasis spin1Basis).repr X (oneSiteStr 0 .e0)
  refine ⟨q1, ?_⟩
  conv_lhs => rw [strictlyLocalSubmodule_one_eq_sum hX]
  rw [totalSz_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_spin1Tag_one]
  have h1 := (mul_eq_zero.mp (hE1 i).1).resolve_left hcE1
  have h2 := (mul_eq_zero.mp (hE1 i).2).resolve_left hcE1
  have h3 := (mul_eq_zero.mp (hF0 i).1).resolve_left hcF0
  have h4 := (mul_eq_zero.mp (hF1 i).1).resolve_left hcF1
  have h5 := (mul_eq_zero.mp (hF1 i).2).resolve_left hcF1
  have h6 := (mul_eq_zero.mp (hF2 i).1).resolve_left hcF2
  have h7 := (mul_eq_zero.mp (hF2 i).2).resolve_left hcF2
  rw [h1, h2, h3, h4, h5, h6, h7, he0 i]
  simp only [zero_smul, add_zero, zero_add, spin1TagMatrix_e0, q1]

end CommutatorCoordinates

section FrustrationFreeOneLocal

private lemma twoSiteStr_n2_eq_iff (k : ZMod 2) (u v a b : Spin1Tag) :
    twoSiteStr k u v = twoSiteStr (0 : ZMod 2) a b ↔
      (k = 0 ∧ u = a ∧ v = b) ∨ (k = 1 ∧ u = b ∧ v = a) := by
  fin_cases k
  · constructor
    · intro h; refine Or.inl ⟨rfl, (twoSiteStr_inj (by omega) (0 : ZMod 2)).mp h⟩
    · rintro (⟨_, rfl, rfl⟩ | ⟨hk, _, _⟩)
      · rfl
      · cases hk
  · constructor
    · intro h
      have h0 : twoSiteStr (1 : ZMod 2) u v 0 = twoSiteStr (0 : ZMod 2) a b 0 := congrFun h 0
      have h1 : twoSiteStr (1 : ZMod 2) u v 1 = twoSiteStr (0 : ZMod 2) a b 1 := congrFun h 1
      have h0_eq : twoSiteStr (1 : ZMod 2) u v ((1 : ZMod 2) + 1) = some v :=
        twoSiteStr_right (by omega) 1 u v
      have h10 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h10] at h0_eq
      rw [h0_eq, twoSiteStr_left] at h0
      rw [twoSiteStr_left, show (1 : ZMod 2) = 0 + 1 from rfl,
        twoSiteStr_right (by omega)] at h1
      simp only [Option.some.injEq] at h0 h1
      exact Or.inr ⟨rfl, h1, h0⟩
    · rintro (⟨hk, _, _⟩ | ⟨_, rfl, rfl⟩)
      · cases hk
      · funext z; fin_cases z
        · change twoSiteStr (1 : ZMod 2) u v ((1 : ZMod 2) + 1) = twoSiteStr (0 : ZMod 2) v u 0
          rw [twoSiteStr_right (by omega), twoSiteStr_left]
        · change twoSiteStr (1 : ZMod 2) u v 1 = twoSiteStr (0 : ZMod 2) v u (0 + 1)
          rw [twoSiteStr_left, twoSiteStr_right (by omega)]

private lemma n2_comm_twoSiteStr_coord (J : U1Couplings)
    {X : Matrix (ZMod 2 → Fin 3) (ZMod 2 → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 1) (a b : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr ⁅X, u1Hamiltonian 2 J⁆ (twoSiteStr 0 a b) =
      (J.coeff b.adj + star (J.coeff b.adj)) * (∑ x : Spin1Tag,
        (if (spin1Comm x b.adj).2 = a then (spin1Comm x b.adj).1 else 0) *
          (piKroneckerBasis spin1Basis).repr X (oneSiteStr 0 x)) +
      (J.coeff a + star (J.coeff a)) * (∑ y : Spin1Tag,
        (if (spin1Comm y a.adj).2 = b then (spin1Comm y a.adj).1 else 0) *
          (piKroneckerBasis spin1Basis).repr X (oneSiteStr 1 y)) := by
  let q (j : ZMod 2) (x : Spin1Tag) : ℂ := (piKroneckerBasis spin1Basis).repr X (oneSiteStr j x)
  have hH1 : ∀ j k : ZMod 2, ∀ x : Spin1Tag,
      (piKroneckerBasis spin1Basis).repr
        ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) j (spin1TagMatrix x), u1H1 2 J k⁆
        (twoSiteStr 0 a b) = 0 := fun j k x ↦ by
    rw [u1H1_def, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      rw [subsystemLift_commutator (α := fun _ ↦ Fin 3), repr_subsystemLift_twoSiteStr (by omega),
        mul_zero]
    · rw [commutator_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hjk, map_zero, Finsupp.zero_apply,
        mul_zero]
  conv_lhs => rw [strictlyLocalSubmodule_one_eq_sum hX, u1Hamiltonian_def]
  rw [sum_lie_univ', basis_repr_sum_apply']
  simp_rw [sum_lie_univ', basis_repr_sum_apply', smul_lie, map_smul, Finsupp.smul_apply,
    smul_eq_mul, lie_sum_univ', basis_repr_sum_apply', Ring.lie_def, mul_add, add_mul,
    add_sub_add_comm, ← Ring.lie_def, map_add, Finsupp.add_apply, hH1, add_zero,
    commutator_subsystemLift_u1H2 (N := 2) (by decide)]
  have hZ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum_repr : ∀ j : ZMod 2, ∀ x : Spin1Tag,
      (∑ k : ZMod 2,
        (piKroneckerBasis spin1Basis).repr
          (if j = k then
            ∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c).1) •
              piKroneckerBasis spin1Basis (twoSiteStr k (spin1Comm x c).2 c.adj)
          else if j = k + 1 then
            ∑ c : Spin1Tag, (J.coeff c * (spin1Comm x c.adj).1) •
              piKroneckerBasis spin1Basis (twoSiteStr k c (spin1Comm x c.adj).2)
          else 0) (twoSiteStr 0 a b)) =
        if j = 0 then
          J.coeff b.adj * (if (spin1Comm x b.adj).2 = a then (spin1Comm x b.adj).1 else 0) +
            star (J.coeff b.adj) *
              (if (spin1Comm x b.adj).2 = a then (spin1Comm x b.adj).1 else 0)
        else
          J.coeff a * (if (spin1Comm x a.adj).2 = b then (spin1Comm x a.adj).1 else 0) +
            star (J.coeff a) *
              (if (spin1Comm x a.adj).2 = b then (spin1Comm x a.adj).1 else 0) :=
    fun j x ↦ by
      rw [hZ2, Finset.sum_pair (by decide)]
      have hj01 : j = 0 ∨ j = 1 := by revert j; decide
      rcases hj01 with rfl | rfl
      · have h01 : (0 : ZMod 2) ≠ 1 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        simp only [↓reduceIte, h01, h10, h11, basis_repr_sum_apply', map_smul,
          Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
          twoSiteStr_n2_eq_iff, true_and, false_and, or_false, false_or]
        rw [Finset.sum_eq_single b.adj (fun c _ hc ↦ by
            simp [show c.adj ≠ b from fun h ↦ hc (by simp [← h])]) (by simp),
          Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc]) (by simp)]
        simp only [Spin1Tag.adj_adj, and_true, true_and]
        rw [show J.coeff b = star (J.coeff b.adj) by
          rw [← U1Couplings.coeff_adj, Spin1Tag.adj_adj]]
        split_ifs <;> ring
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        have h011 : (0 + 1 : ZMod 2) = 1 := by decide
        simp only [h10, h01, ↓reduceIte, h011, basis_repr_sum_apply', map_smul,
          Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
          twoSiteStr_n2_eq_iff, true_and, false_and, or_false, false_or]
        rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [hc]) (by simp),
          Finset.sum_eq_single a.adj (fun c _ hc ↦ by
            simp [show c.adj ≠ a from fun h ↦ hc (by simp [← h])]) (by simp)]
        simp only [Spin1Tag.adj_adj, and_true, true_and, U1Couplings.coeff_adj]
        split_ifs <;> ring
  simp_rw [hsum_repr]
  rw [hZ2, Finset.sum_pair (by decide)]
  simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Classification of `1`-local conserved quantities on the `2`-site periodic chain (`N = 2`) for
pattern-(i) real-coupling Hamiltonians (`fp1 = fp2 = 0`, `e0 ≠ 0`, `ep1 + em1 ≠ 0`, `f0 ≠ 0`). -/
theorem oneLocal_conserved_n2_real_pattern1 {J : U1Couplings} (he0 : (J.e0 : ℂ) ≠ 0)
    (hep1 : J.ep1 + J.em1 ≠ 0) (hf0 : (J.f0 : ℂ) ≠ 0) (hfp1 : J.fp1 = 0) (hfp2 : J.fp2 = 0)
    {X : Matrix (ZMod 2 → Fin 3) (ZMod 2 → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 1) (hXH : ⁅X, u1Hamiltonian 2 J⁆ = 0) :
    ∃ q1 : ℂ, X = q1 • totalSz 2 := by
  let q (i : ZMod 2) (a : Spin1Tag) : ℂ := (piKroneckerBasis spin1Basis).repr X (oneSiteStr i a)
  have he0_star : star (J.e0 : ℂ) = (J.e0 : ℂ) := by simp
  have hf0_star : star (J.f0 : ℂ) = (J.f0 : ℂ) := by simp
  have hev : ∀ a b : Spin1Tag,
      (J.coeff b.adj + star (J.coeff b.adj)) * (∑ x : Spin1Tag,
          (if (spin1Comm x b.adj).2 = a then (spin1Comm x b.adj).1 else 0) * q 0 x) +
        (J.coeff a + star (J.coeff a)) * (∑ y : Spin1Tag,
          (if (spin1Comm y a.adj).2 = b then (spin1Comm y a.adj).1 else 0) * q 1 y) = 0 :=
    fun a b ↦ by
      have h := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M (twoSiteStr 0 a b)) hXH
      rw [map_zero, Finsupp.zero_apply, n2_comm_twoSiteStr_coord J hX a b] at h
      exact h
  have he0_eq : q 1 .e0 = q 0 .e0 := by
    have h := hev .ep1 .em1
    rw [Spin1Tag.adj_em1, Spin1Tag.adj_ep1, U1Couplings.coeff_ep1,
      sum_comm_single (b := .ep1) (a := .ep1) (x₀ := .e0) (c := 1) (by decide),
      sum_comm_single (b := .em1) (a := .em1) (x₀ := .e0) (c := -1) (by decide)] at h
    push_cast at h
    have hfac : (J.ep1 + star J.ep1) * (q 0 .e0 - q 1 .e0) = 0 := by linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by simpa using hep1))).symm
  have hfp2_0 : q 0 .fp2 = 0 := by
    have h := hev .fp2 .e0
    rw [Spin1Tag.adj_e0, Spin1Tag.adj_fp2, U1Couplings.coeff_e0, U1Couplings.coeff_fp2,
      sum_comm_single (b := .e0) (a := .fp2) (x₀ := .fp2) (c := -2) (by decide)] at h
    simp only [hfp2, star_zero, add_zero, zero_mul, he0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination -h / 4 :
      (J.e0 : ℂ) * q 0 .fp2 = 0)).resolve_left he0
  have hfp2_1 : q 1 .fp2 = 0 := by
    have h := hev .e0 .fp2
    rw [Spin1Tag.adj_fp2, Spin1Tag.adj_e0, U1Couplings.coeff_fm2, U1Couplings.coeff_e0,
      sum_comm_single (b := .e0) (a := .fp2) (x₀ := .fp2) (c := -2) (by decide)] at h
    simp only [hfp2, star_zero, add_zero, zero_mul, zero_add, he0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination -h / 4 :
      (J.e0 : ℂ) * q 1 .fp2 = 0)).resolve_left he0
  have hfm2_0 : q 0 .fm2 = 0 := by
    have h := hev .fm2 .e0
    rw [Spin1Tag.adj_e0, Spin1Tag.adj_fm2, U1Couplings.coeff_e0, U1Couplings.coeff_fm2,
      sum_comm_single (b := .e0) (a := .fm2) (x₀ := .fm2) (c := 2) (by decide)] at h
    simp only [hfp2, star_zero, add_zero, zero_mul, he0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination h / 4 :
      (J.e0 : ℂ) * q 0 .fm2 = 0)).resolve_left he0
  have hfm2_1 : q 1 .fm2 = 0 := by
    have h := hev .e0 .fm2
    rw [Spin1Tag.adj_fm2, Spin1Tag.adj_e0, U1Couplings.coeff_fp2, U1Couplings.coeff_e0,
      sum_comm_single (b := .e0) (a := .fm2) (x₀ := .fm2) (c := 2) (by decide)] at h
    simp only [hfp2, star_zero, add_zero, zero_mul, zero_add, he0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination h / 4 :
      (J.e0 : ℂ) * q 1 .fm2 = 0)).resolve_left he0
  have hfp1_0 : q 0 .fp1 = 0 := by
    have h := hev .fp1 .e0
    rw [Spin1Tag.adj_e0, Spin1Tag.adj_fp1, U1Couplings.coeff_e0, U1Couplings.coeff_fp1,
      sum_comm_single (b := .e0) (a := .fp1) (x₀ := .fp1) (c := -1) (by decide)] at h
    simp only [hfp1, star_zero, add_zero, zero_mul, he0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination -h / 2 :
      (J.e0 : ℂ) * q 0 .fp1 = 0)).resolve_left he0
  have hfp1_1 : q 1 .fp1 = 0 := by
    have h := hev .e0 .fp1
    rw [Spin1Tag.adj_fp1, Spin1Tag.adj_e0, U1Couplings.coeff_fm1, U1Couplings.coeff_e0,
      sum_comm_single (b := .e0) (a := .fp1) (x₀ := .fp1) (c := -1) (by decide)] at h
    simp only [hfp1, star_zero, add_zero, zero_mul, zero_add, he0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination -h / 2 :
      (J.e0 : ℂ) * q 1 .fp1 = 0)).resolve_left he0
  have hfm1_0 : q 0 .fm1 = 0 := by
    have h := hev .fm1 .e0
    rw [Spin1Tag.adj_e0, Spin1Tag.adj_fm1, U1Couplings.coeff_e0, U1Couplings.coeff_fm1,
      sum_comm_single (b := .e0) (a := .fm1) (x₀ := .fm1) (c := 1) (by decide)] at h
    simp only [hfp1, star_zero, add_zero, zero_mul, he0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination h / 2 :
      (J.e0 : ℂ) * q 0 .fm1 = 0)).resolve_left he0
  have hfm1_1 : q 1 .fm1 = 0 := by
    have h := hev .e0 .fm1
    rw [Spin1Tag.adj_fm1, Spin1Tag.adj_e0, U1Couplings.coeff_fp1, U1Couplings.coeff_e0,
      sum_comm_single (b := .e0) (a := .fm1) (x₀ := .fm1) (c := 1) (by decide)] at h
    simp only [hfp1, star_zero, add_zero, zero_mul, zero_add, he0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination h / 2 :
      (J.e0 : ℂ) * q 1 .fm1 = 0)).resolve_left he0
  have hep1_0 : q 0 .ep1 = 0 := by
    have h := hev .fp1 .f0
    rw [Spin1Tag.adj_f0, Spin1Tag.adj_fp1, U1Couplings.coeff_f0, U1Couplings.coeff_fp1,
      sum_comm_single (b := .f0) (a := .fp1) (x₀ := .ep1) (c := -3) (by decide)] at h
    simp only [hfp1, star_zero, add_zero, zero_mul, hf0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination -h / 6 :
      (J.f0 : ℂ) * q 0 .ep1 = 0)).resolve_left hf0
  have hep1_1 : q 1 .ep1 = 0 := by
    have h := hev .f0 .fp1
    rw [Spin1Tag.adj_fp1, Spin1Tag.adj_f0, U1Couplings.coeff_fm1, U1Couplings.coeff_f0,
      sum_comm_single (b := .f0) (a := .fp1) (x₀ := .ep1) (c := -3) (by decide)] at h
    simp only [hfp1, star_zero, add_zero, zero_mul, zero_add, hf0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination -h / 6 :
      (J.f0 : ℂ) * q 1 .ep1 = 0)).resolve_left hf0
  have hem1_0 : q 0 .em1 = 0 := by
    have h := hev .fm1 .f0
    rw [Spin1Tag.adj_f0, Spin1Tag.adj_fm1, U1Couplings.coeff_f0, U1Couplings.coeff_fm1,
      sum_comm_single (b := .f0) (a := .fm1) (x₀ := .em1) (c := 3) (by decide)] at h
    simp only [hfp1, star_zero, add_zero, zero_mul, hf0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination h / 6 :
      (J.f0 : ℂ) * q 0 .em1 = 0)).resolve_left hf0
  have hem1_1 : q 1 .em1 = 0 := by
    have h := hev .f0 .fm1
    rw [Spin1Tag.adj_fm1, Spin1Tag.adj_f0, U1Couplings.coeff_fp1, U1Couplings.coeff_f0,
      sum_comm_single (b := .f0) (a := .fm1) (x₀ := .em1) (c := 3) (by decide)] at h
    simp only [hfp1, star_zero, add_zero, zero_mul, zero_add, hf0_star] at h
    push_cast at h
    exact (mul_eq_zero.mp (by linear_combination h / 6 :
      (J.f0 : ℂ) * q 1 .em1 = 0)).resolve_left hf0
  have hf0_0 : q 0 .f0 = 0 := by
    have h := hev .fp1 .em1
    rw [Spin1Tag.adj_em1, Spin1Tag.adj_fp1, U1Couplings.coeff_ep1, U1Couplings.coeff_fp1,
      sum_comm_single (b := .ep1) (a := .fp1) (x₀ := .f0) (c := 3) (by decide)] at h
    simp only [hfp1, star_zero, add_zero, zero_mul] at h
    push_cast at h
    have hfac : (J.ep1 + star J.ep1) * q 0 .f0 = 0 := by linear_combination h / 3
    exact (mul_eq_zero.mp hfac).resolve_left (by simpa using hep1)
  have hf0_1 : q 1 .f0 = 0 := by
    have h := hev .ep1 .fm1
    rw [Spin1Tag.adj_fm1, Spin1Tag.adj_ep1, U1Couplings.coeff_fp1, U1Couplings.coeff_ep1,
      sum_comm_single (b := .em1) (a := .fm1) (x₀ := .f0) (c := -3) (by decide)] at h
    simp only [hfp1, star_zero, add_zero, zero_mul, zero_add] at h
    push_cast at h
    have hfac : (J.ep1 + star J.ep1) * q 1 .f0 = 0 := by linear_combination -h / 3
    exact (mul_eq_zero.mp hfac).resolve_left (by simpa using hep1)
  refine ⟨q 0 .e0, ?_⟩
  conv_lhs => rw [strictlyLocalSubmodule_one_eq_sum hX]
  rw [totalSz_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  fin_cases i
  · change (∑ a : Spin1Tag, q 0 a • Matrix.subsystemLift (α := fun _ ↦ Fin 3) (0 : ZMod 2)
        (spin1TagMatrix a)) = q 0 .e0 • Matrix.subsystemLift (α := fun _ ↦ Fin 3) (0 : ZMod 2) opE0
    rw [sum_spin1Tag_one, hfp2_0, hfm2_0, hfp1_0, hfm1_0, hep1_0, hem1_0, hf0_0]
    simp only [zero_smul, add_zero, zero_add, spin1TagMatrix_e0]
  · change (∑ a : Spin1Tag, q 1 a • Matrix.subsystemLift (α := fun _ ↦ Fin 3) (1 : ZMod 2)
        (spin1TagMatrix a)) = q 0 .e0 • Matrix.subsystemLift (α := fun _ ↦ Fin 3) (1 : ZMod 2) opE0
    rw [sum_spin1Tag_one, hfp2_1, hfm2_1, hfp1_1, hfm1_1, hep1_1, hem1_1, hf0_1, he0_eq]
    simp only [zero_smul, add_zero, zero_add, spin1TagMatrix_e0]

/-- Section VII (`\label{sec:k1}`, `lines 1010-1015`): for all `2 ≤ N`, `0 < Δ`, `Δ ≠ 1`, every
strictly `1`-local operator commuting with `frustrationFreeHamiltonian N Δ` is a scalar multiple
of `totalSz N`. -/
theorem oneLocal_conserved_frustrationFree {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ1 : Δ ≠ 1) {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 1)
    (hXH : ⁅X, frustrationFreeHamiltonian N Δ⁆ = 0) :
    ∃ q1 : ℂ, X = q1 • totalSz N := by
  let J := frustrationFreeCouplings Δ
  have hcomm : ⁅X, u1Hamiltonian N J⁆ = 0 := by
    rw [frustrationFreeHamiltonian_eq_u1Hamiltonian N (ne_of_gt hΔ0)] at hXH
    simpa [Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] using hXH
  obtain ⟨he0R, hep1, hp1⟩ := vanishingPattern_p1_frustrationFreeCouplings hΔ0 hΔ1
  rw [VanishingPattern.holds_p1] at hp1
  rcases hp1 with ⟨hfp1, hfp2, hf0R⟩
  have he0 : (J.e0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he0R
  have hf0 : (J.f0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf0R
  rcases eq_or_lt_of_le hN with rfl | hN3
  · refine oneLocal_conserved_n2_real_pattern1 he0 ?_ hf0 hfp1 hfp2 hX hcomm
    rw [U1Couplings.em1_def]; simp [J]
  · have hfm1 : J.fm1 = 0 := by rw [U1Couplings.fm1_def, hfp1, star_zero]
    have hfm2 : J.fm2 = 0 := by rw [U1Couplings.fm2_def, hfp2, star_zero]
    refine oneLocal_conserved_eq_smul_totalSz hN3 hep1 ?_ ?_ ?_ ?_ hX hcomm
    · rw [hfp1, hfm1, mul_zero, sub_zero]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hf0)
    · rw [hfp1]; simp
    · rw [hfp1, hfm1, mul_zero, sub_zero]; exact pow_ne_zero 2 he0
    · rw [hfp2, hfm2, mul_zero, sub_zero]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 he0)

end FrustrationFreeOneLocal

end Papers.arxiv_2608_17548

end
