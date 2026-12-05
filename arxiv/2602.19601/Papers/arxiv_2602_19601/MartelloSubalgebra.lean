module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Chapovskyi and A. Petravchuk, "A family of maximal subalgebras of the Lie algebra $W_n(K)$",
arXiv:2602.19601 (arXiv:2602.19601v1), https://arxiv.org/abs/2602.19601v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Lie.Solvable
public import Papers.arxiv_2602_19601.WittAlgebra

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Martello's Solvable Subalgebra $s_n(K) \le W_n(K)$

This module constructs Martello's triangular solvable Lie subalgebra
$$s_n(K) = \sum_{i=1}^n (P_{i-1} + x_i P_{i-1}) \frac{\partial}{\partial x_i} \le W_n(K)$$
(using $0$-based indexing `Fin n`, where $P_i = K[x_0, \dots, x_{i-1}]$), together with its
filtering ideals `martelloTail` and `martelloMid`, proves the exact derived-series formulas over
any characteristic-zero field $K$, and deduces that $s_n(K)$ is solvable of derived length $2n$
and each tail ideal $s_n(K)_{\ge s}$ is solvable of derived length $2(n - s)$.

## Main declarations

- `Papers.arxiv_2602_19601.martelloSubalgebra`: the Lie subalgebra $s_n(K) \le W_n(K)$.
- `Papers.arxiv_2602_19601.martelloTail`, `Papers.arxiv_2602_19601.martelloMid`: the
  filtration Lie ideals $T_r$ and $M_r$ of $s_n(K)$.
- `Papers.arxiv_2602_19601.bracket_martelloTail_self`,
  `Papers.arxiv_2602_19601.bracket_martelloMid_self`: exact commutator ideals $[T_r, T_r] = M_r$
  and $[M_r, M_r] = T_{r+1}$ for $r < n$.
- `Papers.arxiv_2602_19601.derivedSeries_two_mul_martelloSubalgebra`,
  `Papers.arxiv_2602_19601.derivedSeries_two_mul_add_one_martelloSubalgebra`: exact terms of the
  derived series of $s_n(K)$.
- `Papers.arxiv_2602_19601.martelloSubalgebra_isSolvable`,
  `Papers.arxiv_2602_19601.derivedLength_martelloSubalgebra`,
  `Papers.arxiv_2602_19601.martelloTail_isSolvable`,
  `Papers.arxiv_2602_19601.derivedLength_martelloTail`: solvability and exact derived lengths
  of $s_n(K)$ and its tail ideals.

## Source correspondence

- Martello subalgebra $s_n(K)$ cited from Martello–Ribón (2014) and Efimov–Sydorov–Sysak (2023)
  in `arXiv:2602.19601v1`: `martelloSubalgebra`, `martelloSubalgebra_isSolvable`,
  `derivedLength_martelloSubalgebra`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_19601

open MvPolynomial

section SupportedHelpers

variable {K : Type*} [CommRing K] {n : ℕ}

private lemma derivation_mem_supported {s : Set (Fin n)} {D : Witt K n}
    (hD : ∀ j ∈ s, D (X j) ∈ MvPolynomial.supported K s)
    {f : Poly K n} (hf : f ∈ MvPolynomial.supported K s) :
    D f ∈ MvPolynomial.supported K s := by
  rw [MvPolynomial.supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    exact hD j hj
  | algebraMap r =>
    rw [D.map_algebraMap]
    exact Subalgebra.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy
  | mul x y hx_mem hy_mem hx hy =>
    rw [D.leibniz x y, smul_eq_mul, smul_eq_mul]
    have hx' : x ∈ MvPolynomial.supported K s := by
      rwa [MvPolynomial.supported_eq_adjoin_X]
    have hy' : y ∈ MvPolynomial.supported K s := by
      rwa [MvPolynomial.supported_eq_adjoin_X]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

private lemma derivation_eq_zero_on_supported {s : Set (Fin n)} {D : Witt K n}
    (hD : ∀ j ∈ s, D (X j) = 0)
    {f : Poly K n} (hf : f ∈ MvPolynomial.supported K s) :
    D f = 0 := by
  rw [MvPolynomial.supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    exact hD j hj
  | algebraMap r =>
    exact D.map_algebraMap r
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy =>
    rw [D.leibniz x y, smul_eq_mul, smul_eq_mul, hx, hy, mul_zero, mul_zero, add_zero]

private lemma X_mem_supported_of_mem {s : Set (Fin n)} {i : Fin n} (hi : i ∈ s) :
    (X i : Poly K n) ∈ MvPolynomial.supported K s := by
  rw [MvPolynomial.supported_eq_adjoin_X]
  exact Algebra.subset_adjoin (Set.mem_image_of_mem X hi)

end SupportedHelpers

section Defs

/-- Martello's triangular Lie subalgebra $s_n(K) \le W_n(K)$: derivations $D$ such that for
each coordinate $i : \mathrm{Fin}\,n$, $D(x_i) = a + x_i b$ with $a, b \in K[x_j : j < i]$. -/
def martelloSubalgebra (K : Type*) (n : ℕ) [CommRing K] : LieSubalgebra K (Witt K n) where
  carrier := {D : Witt K n | ∀ i : Fin n, ∃ a b : Poly K n,
    a ∈ MvPolynomial.supported K {j : Fin n | j.1 < i.1} ∧
    b ∈ MvPolynomial.supported K {j : Fin n | j.1 < i.1} ∧
    D (X i) = a + X i * b}
  zero_mem' i := ⟨0, 0, Subalgebra.zero_mem _, Subalgebra.zero_mem _, by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ i := by
    obtain ⟨a₁, b₁, ha₁, hb₁, hD₁⟩ := h₁ i
    obtain ⟨a₂, b₂, ha₂, hb₂, hD₂⟩ := h₂ i
    refine ⟨a₁ + a₂, b₁ + b₂, Subalgebra.add_mem _ ha₁ ha₂, Subalgebra.add_mem _ hb₁ hb₂, ?_⟩
    rw [add_apply, hD₁, hD₂]
    ring
  smul_mem' c {D} hD i := by
    obtain ⟨a, b, ha, hb, hi⟩ := hD i
    refine ⟨c • a, c • b, Subalgebra.smul_mem _ ha c, Subalgebra.smul_mem _ hb c, ?_⟩
    rw [smul_apply, hi, smul_add, mul_smul_comm]
  lie_mem' {D₁ D₂} h₁ h₂ i := by
    let s : Set (Fin n) := {j : Fin n | j.1 < i.1}
    have hD₁_supp : ∀ j ∈ s, D₁ (X j) ∈ MvPolynomial.supported K s := by
      intro j hj
      obtain ⟨aj, bj, haj, hbj, hDj⟩ := h₁ j
      have hsub : {m : Fin n | m.1 < j.1} ⊆ s := fun _ hm => Set.mem_ofPred.mpr (lt_trans hm hj)
      rw [hDj]
      exact Subalgebra.add_mem _ (MvPolynomial.supported_mono hsub haj)
        (Subalgebra.mul_mem _ (X_mem_supported_of_mem hj) (MvPolynomial.supported_mono hsub hbj))
    have hD₂_supp : ∀ j ∈ s, D₂ (X j) ∈ MvPolynomial.supported K s := by
      intro j hj
      obtain ⟨aj, bj, haj, hbj, hDj⟩ := h₂ j
      have hsub : {m : Fin n | m.1 < j.1} ⊆ s := fun _ hm => Set.mem_ofPred.mpr (lt_trans hm hj)
      rw [hDj]
      exact Subalgebra.add_mem _ (MvPolynomial.supported_mono hsub haj)
        (Subalgebra.mul_mem _ (X_mem_supported_of_mem hj) (MvPolynomial.supported_mono hsub hbj))
    obtain ⟨a₁, b₁, ha₁, hb₁, hD₁i⟩ := h₁ i
    obtain ⟨a₂, b₂, ha₂, hb₂, hD₂i⟩ := h₂ i
    refine ⟨D₁ a₂ - D₂ a₁ + a₁ * b₂ - a₂ * b₁, D₁ b₂ - D₂ b₁, ?_, ?_, ?_⟩
    · exact Subalgebra.sub_mem _
        (Subalgebra.add_mem _
          (Subalgebra.sub_mem _ (derivation_mem_supported hD₁_supp ha₂)
            (derivation_mem_supported hD₂_supp ha₁))
          (Subalgebra.mul_mem _ ha₁ hb₂))
        (Subalgebra.mul_mem _ ha₂ hb₁)
    · exact Subalgebra.sub_mem _
        (derivation_mem_supported hD₁_supp hb₂)
        (derivation_mem_supported hD₂_supp hb₁)
    · rw [Derivation.commutator_apply, hD₁i, hD₂i, map_add, map_add, D₁.leibniz, D₂.leibniz,
        hD₁i, hD₂i, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring

/-- Membership criterion for `martelloSubalgebra K n`. -/
@[simp]
lemma mem_martelloSubalgebra_iff {K : Type*} [CommRing K] {n : ℕ} {D : Witt K n} :
    D ∈ martelloSubalgebra K n ↔ ∀ i : Fin n, ∃ a b : Poly K n,
      a ∈ MvPolynomial.supported K {j : Fin n | j.1 < i.1} ∧
      b ∈ MvPolynomial.supported K {j : Fin n | j.1 < i.1} ∧
      D (X i) = a + X i * b :=
  Iff.rfl

private lemma martelloSubalgebra_apply_mem_supported {K : Type*} [CommRing K] {n : ℕ}
    {D : Witt K n} (hD : D ∈ martelloSubalgebra K n) {r : ℕ} {f : Poly K n}
    (hf : f ∈ MvPolynomial.supported K {j : Fin n | j.1 < r}) :
    D f ∈ MvPolynomial.supported K {j : Fin n | j.1 < r} := by
  refine derivation_mem_supported ?_ hf
  intro j hj
  obtain ⟨aj, bj, haj, hbj, hDj⟩ := (mem_martelloSubalgebra_iff.mp hD) j
  have hsub : {m : Fin n | m.1 < j.1} ⊆ {m : Fin n | m.1 < r} :=
    fun _ hm => Set.mem_ofPred.mpr (lt_trans hm hj)
  rw [hDj]
  exact Subalgebra.add_mem _ (MvPolynomial.supported_mono hsub haj)
    (Subalgebra.mul_mem _ (X_mem_supported_of_mem hj) (MvPolynomial.supported_mono hsub hbj))

/-- The $r$-th tail ideal of `martelloSubalgebra K n`, consisting of derivations $D \in s_n(K)$
annihilating $x_i$ for all $i < r$. -/
def martelloTail (K : Type*) (n : ℕ) [CommRing K] (r : ℕ) :
    LieIdeal K (martelloSubalgebra K n) where
  carrier := {D | ∀ i : Fin n, i.1 < r → (D : Witt K n) (X i) = 0}
  zero_mem' i _ := by simp
  add_mem' {D₁ D₂} h₁ h₂ i hi := by
    rw [AddMemClass.coe_add, add_apply, h₁ i hi, h₂ i hi, add_zero]
  smul_mem' c {D} hD i hi := by
    rw [SetLike.val_smul, smul_apply, hD i hi, smul_zero]
  lie_mem {D E} hE i hi := by
    rw [LieSubalgebra.coe_bracket]
    change ⁅(D : Witt K n), (E : Witt K n)⁆ (X i) = 0
    rw [Derivation.commutator_apply, hE i hi, map_zero, zero_sub, neg_eq_zero]
    obtain ⟨a, b, ha, hb, hDi⟩ := (mem_martelloSubalgebra_iff.mp (SetLike.coe_mem D)) i
    have hsub : {j : Fin n | j.1 < i.1} ⊆ {j : Fin n | j.1 < r} :=
      fun _ hm => Set.mem_ofPred.mpr (lt_trans hm hi)
    have hDXi : (D : Witt K n) (X i) ∈ MvPolynomial.supported K {j : Fin n | j.1 < r} := by
      rw [hDi]
      exact Subalgebra.add_mem _ (MvPolynomial.supported_mono hsub ha)
        (Subalgebra.mul_mem _ (X_mem_supported_of_mem hi) (MvPolynomial.supported_mono hsub hb))
    exact derivation_eq_zero_on_supported hE hDXi

/-- Membership criterion for `martelloTail K n r`. -/
@[simp]
lemma mem_martelloTail_iff {K : Type*} [CommRing K] {n : ℕ} {D : martelloSubalgebra K n}
    {r : ℕ} :
    D ∈ martelloTail K n r ↔ ∀ i : Fin n, i.1 < r → (D : Witt K n) (X i) = 0 :=
  Iff.rfl

/-- Any element of `martelloTail K n s` vanishes on $x_i$ for $i < s$. -/
lemma martelloTail_vanish {K : Type*} [CommRing K] {n : ℕ} (s : ℕ)
    {D : martelloSubalgebra K n} (hD : D ∈ martelloTail K n s) {i : Fin n} (hi : i.1 < s) :
    (D : Witt K n) (X i) = 0 :=
  (mem_martelloTail_iff.mp hD) i hi

/-- The $0$-th tail ideal `martelloTail K n 0` is the entire algebra `martelloSubalgebra K n`. -/
@[simp]
lemma martelloTail_zero {K : Type*} [CommRing K] {n : ℕ} :
    martelloTail K n 0 = ⊤ := by
  ext D
  simp [mem_martelloTail_iff]

/-- For $n \le r$, the tail ideal `martelloTail K n r` vanishes identically. -/
lemma martelloTail_of_le {K : Type*} [CommRing K] {n r : ℕ} (hr : n ≤ r) :
    martelloTail K n r = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [LieSubmodule.mem_bot]
  apply Subtype.ext
  apply MvPolynomial.derivation_ext
  intro i
  rw [ZeroMemClass.coe_zero, zero_apply]
  exact (mem_martelloTail_iff.mp hD) i (lt_of_lt_of_le i.isLt hr)

/-- The $r$-th intermediate ideal of `martelloSubalgebra K n`, consisting of derivations
$D \in T_r$ whose $x_r$-coefficient lies in $K[x_0, \dots, x_{r-1}]$ (whenever $r < n$). -/
def martelloMid (K : Type*) (n : ℕ) [CommRing K] (r : ℕ) :
    LieIdeal K (martelloSubalgebra K n) where
  carrier := {D | (∀ i : Fin n, i.1 < r → (D : Witt K n) (X i) = 0) ∧
    (∀ hr : r < n, (D : Witt K n) (X ⟨r, hr⟩) ∈
      MvPolynomial.supported K {j : Fin n | j.1 < r})}
  zero_mem' := ⟨fun _ _ => by simp, fun _ => by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ := by
    refine ⟨fun i hi => by rw [AddMemClass.coe_add, add_apply, h₁.1 i hi,
      h₂.1 i hi, add_zero], fun hr => ?_⟩
    rw [AddMemClass.coe_add, add_apply]
    exact Subalgebra.add_mem _ (h₁.2 hr) (h₂.2 hr)
  smul_mem' c {D} hD := by
    refine ⟨fun i hi => by rw [SetLike.val_smul, smul_apply, hD.1 i hi,
      smul_zero], fun hr => ?_⟩
    rw [SetLike.val_smul, smul_apply]
    exact Subalgebra.smul_mem _ (hD.2 hr) c
  lie_mem {D E} hE := by
    refine ⟨fun i hi => ?_, fun hr => ?_⟩
    · rw [LieSubalgebra.coe_bracket]
      change ⁅(D : Witt K n), (E : Witt K n)⁆ (X i) = 0
      rw [Derivation.commutator_apply, hE.1 i hi, map_zero, zero_sub, neg_eq_zero]
      obtain ⟨a, b, ha, hb, hDi⟩ := (mem_martelloSubalgebra_iff.mp (SetLike.coe_mem D)) i
      have hsub : {j : Fin n | j.1 < i.1} ⊆ {j : Fin n | j.1 < r} :=
        fun _ hm => Set.mem_ofPred.mpr (lt_trans hm hi)
      have hDXi : (D : Witt K n) (X i) ∈ MvPolynomial.supported K {j : Fin n | j.1 < r} := by
        rw [hDi]
        exact Subalgebra.add_mem _ (MvPolynomial.supported_mono hsub ha)
          (Subalgebra.mul_mem _ (X_mem_supported_of_mem hi) (MvPolynomial.supported_mono hsub hb))
      exact derivation_eq_zero_on_supported hE.1 hDXi
    · rw [LieSubalgebra.coe_bracket]
      change ⁅(D : Witt K n), (E : Witt K n)⁆ (X ⟨r, hr⟩) ∈
        MvPolynomial.supported K {j : Fin n | j.1 < r}
      rw [Derivation.commutator_apply]
      refine Subalgebra.sub_mem _ ?_ ?_
      · exact martelloSubalgebra_apply_mem_supported (SetLike.coe_mem D) (hE.2 hr)
      · obtain ⟨a, b, ha, hb, hDr⟩ := (mem_martelloSubalgebra_iff.mp (SetLike.coe_mem D)) ⟨r, hr⟩
        rw [hDr, map_add, (E : Witt K n).leibniz, smul_eq_mul, smul_eq_mul,
          derivation_eq_zero_on_supported hE.1 ha,
          derivation_eq_zero_on_supported hE.1 hb, mul_zero, zero_add, zero_add]
        exact Subalgebra.mul_mem _ hb (hE.2 hr)

/-- Membership criterion for `martelloMid K n r`. -/
@[simp]
lemma mem_martelloMid_iff {K : Type*} [CommRing K] {n : ℕ} {D : martelloSubalgebra K n}
    {r : ℕ} :
    D ∈ martelloMid K n r ↔
      (∀ i : Fin n, i.1 < r → (D : Witt K n) (X i) = 0) ∧
      (∀ hr : r < n, (D : Witt K n) (X ⟨r, hr⟩) ∈
        MvPolynomial.supported K {j : Fin n | j.1 < r}) :=
  Iff.rfl

private lemma martelloTail_succ_le_martelloMid {K : Type*} [CommRing K] {n r : ℕ} :
    martelloTail K n (r + 1) ≤ martelloMid K n r := by
  intro D hD
  rw [mem_martelloTail_iff] at hD
  refine mem_martelloMid_iff.mpr ⟨fun i hi => hD i (Nat.lt_succ_of_lt hi), fun hr => ?_⟩
  rw [hD ⟨r, hr⟩ (Nat.lt_succ_self r)]
  exact Subalgebra.zero_mem _

private lemma martelloMid_le_martelloTail {K : Type*} [CommRing K] {n r : ℕ} :
    martelloMid K n r ≤ martelloTail K n r :=
  fun _ hD => (mem_martelloMid_iff.mp hD).1

end Defs

section CommRingBracketHelpers

variable {K : Type*} [CommRing K] {n : ℕ}

private lemma pderiv_mem_martelloSubalgebra (r : Fin n) :
    (MvPolynomial.pderiv r : Witt K n) ∈ martelloSubalgebra K n := by
  rw [mem_martelloSubalgebra_iff]
  intro i
  classical
  by_cases hir : i = r
  · subst hir
    refine ⟨1, 0, Subalgebra.one_mem _, Subalgebra.zero_mem _, ?_⟩
    simp
  · refine ⟨0, 0, Subalgebra.zero_mem _, Subalgebra.zero_mem _, ?_⟩
    simp [pderiv_X_of_ne hir]

private lemma pderiv_mem_martelloMid {r : ℕ} (hr : r < n) :
    (⟨(MvPolynomial.pderiv ⟨r, hr⟩ : Witt K n),
      pderiv_mem_martelloSubalgebra ⟨r, hr⟩⟩ : martelloSubalgebra K n) ∈
      martelloMid K n r := by
  rw [mem_martelloMid_iff]
  refine ⟨fun i hi => ?_, fun hr' => ?_⟩
  · have hne : i ≠ ⟨r, hr⟩ := fun h => by
      have : i.1 = r := congrArg Fin.val h
      omega
    exact pderiv_X_of_ne hne
  · simp

private lemma martelloMid_ne_bot [Nontrivial K] {r : ℕ} (hr : r < n) :
    martelloMid K n r ≠ ⊥ := by
  intro hbot
  have hmem := pderiv_mem_martelloMid (K := K) hr
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have h0 := congrArg (fun E : martelloSubalgebra K n => (E : Witt K n) (X ⟨r, hr⟩)) hmem
  simp only [pderiv_X, Pi.single_eq_same, ZeroMemClass.coe_zero, zero_apply, one_ne_zero] at h0

private lemma term_mem_bracket_mid_eq {r : ℕ} (hr : r < n)
    {D : martelloSubalgebra K n} (hD : D ∈ martelloMid K n r) :
    ∃ T : martelloSubalgebra K n,
      (T : Witt K n) =
        (D : Witt K n) (X ⟨r, hr⟩) • (MvPolynomial.pderiv ⟨r, hr⟩ : Witt K n) ∧
      T ∈ ⁅martelloTail K n r, martelloTail K n r⁆ := by
  let i₀ : Fin n := ⟨r, hr⟩
  let f : Poly K n := (D : Witt K n) (X i₀)
  have hf : f ∈ MvPolynomial.supported K {j : Fin n | j.1 < r} :=
    (mem_martelloMid_iff.mp hD).2 hr
  have hA_mem : f • (MvPolynomial.pderiv i₀ : Witt K n) ∈ martelloSubalgebra K n := by
    rw [mem_martelloSubalgebra_iff]
    intro j
    by_cases hj : j = i₀
    · subst hj
      exact ⟨f, 0, hf, Subalgebra.zero_mem _, by simp⟩
    · refine ⟨0, 0, Subalgebra.zero_mem _, Subalgebra.zero_mem _, ?_⟩
      simp [pderiv_X_of_ne hj]
  have hB_mem : (X i₀ : Poly K n) • (MvPolynomial.pderiv i₀ : Witt K n) ∈
      martelloSubalgebra K n := by
    rw [mem_martelloSubalgebra_iff]
    intro j
    by_cases hj : j = i₀
    · subst hj
      exact ⟨0, 1, Subalgebra.zero_mem _, Subalgebra.one_mem _, by simp⟩
    · refine ⟨0, 0, Subalgebra.zero_mem _, Subalgebra.zero_mem _, ?_⟩
      simp [pderiv_X_of_ne hj]
  let A : martelloSubalgebra K n := ⟨f • (MvPolynomial.pderiv i₀ : Witt K n), hA_mem⟩
  let B : martelloSubalgebra K n :=
    ⟨(X i₀ : Poly K n) • (MvPolynomial.pderiv i₀ : Witt K n), hB_mem⟩
  have hA_tail : A ∈ martelloTail K n r := by
    rw [mem_martelloTail_iff]
    intro j hj
    have hne : j ≠ i₀ := fun h => by
      have : j.1 = r := congrArg Fin.val h
      omega
    simp [A, pderiv_X_of_ne hne]
  have hB_tail : B ∈ martelloTail K n r := by
    rw [mem_martelloTail_iff]
    intro j hj
    have hne : j ≠ i₀ := fun h => by
      have : j.1 = r := congrArg Fin.val h
      omega
    simp [B, pderiv_X_of_ne hne]
  have hbr : (⁅A, B⁆ : Witt K n) = f • (MvPolynomial.pderiv i₀ : Witt K n) := by
    change ⁅(A : Witt K n), (B : Witt K n)⁆ = _
    have h1 := bracket_smul_pderiv f (X i₀) i₀ i₀
    have hi₀_not : i₀ ∉ f.vars := fun hmem => by
      have hsub : ↑f.vars ⊆ {j : Fin n | j.1 < r} := MvPolynomial.mem_supported.mp hf
      have : i₀.1 < r := hsub hmem
      exact Nat.lt_irrefl r this
    rw [pderiv_X_self, mul_one, pderiv_eq_zero_of_notMem_vars hi₀_not, mul_zero, zero_smul,
      sub_zero] at h1
    exact h1
  exact ⟨⁅A, B⁆, hbr, LieSubmodule.lie_mem_lie hA_tail hB_tail⟩

end CommRingBracketHelpers

section DerivedSeries

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

private lemma term_mem_bracket_of_gt {r : ℕ} (hr : r < n)
    {D : martelloSubalgebra K n} {i : Fin n} (hi : r < i.1)
    {I : LieIdeal K (martelloSubalgebra K n)}
    (hP : (⟨(MvPolynomial.pderiv ⟨r, hr⟩ : Witt K n),
      pderiv_mem_martelloSubalgebra ⟨r, hr⟩⟩ : martelloSubalgebra K n) ∈ I)
    (hQ : martelloTail K n (r + 1) ≤ I) :
    ∃ T : martelloSubalgebra K n,
      (T : Witt K n) = (D : Witt K n) (X i) • (MvPolynomial.pderiv i : Witt K n) ∧
      T ∈ ⁅I, I⁆ := by
  obtain ⟨a, b, ha, hb, hDi⟩ := (mem_martelloSubalgebra_iff.mp (SetLike.coe_mem D)) i
  let i₀ : Fin n := ⟨r, hr⟩
  have hi₀_mem : i₀ ∈ {j : Fin n | j.1 < i.1} := hi
  let q : Poly K n := polyIntegral i₀ a + X i * polyIntegral i₀ b
  have hqa : polyIntegral i₀ a ∈ MvPolynomial.supported K {j : Fin n | j.1 < i.1} :=
    polyIntegral_mem_supported hi₀_mem ha
  have hqb : polyIntegral i₀ b ∈ MvPolynomial.supported K {j : Fin n | j.1 < i.1} :=
    polyIntegral_mem_supported hi₀_mem hb
  have hQ_mem : q • (MvPolynomial.pderiv i : Witt K n) ∈ martelloSubalgebra K n := by
    rw [mem_martelloSubalgebra_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      exact ⟨polyIntegral i₀ a, polyIntegral i₀ b, hqa, hqb, by simp [q]⟩
    · refine ⟨0, 0, Subalgebra.zero_mem _, Subalgebra.zero_mem _, ?_⟩
      simp [pderiv_X_of_ne hji]
  let P : martelloSubalgebra K n :=
    ⟨(MvPolynomial.pderiv i₀ : Witt K n), pderiv_mem_martelloSubalgebra i₀⟩
  let Q : martelloSubalgebra K n := ⟨q • (MvPolynomial.pderiv i : Witt K n), hQ_mem⟩
  have hQ_tail : Q ∈ martelloTail K n (r + 1) := by
    rw [mem_martelloTail_iff]
    intro j hj
    have hne : j ≠ i := fun h => by
      have : j.1 = i.1 := congrArg Fin.val h
      omega
    simp [Q, pderiv_X_of_ne hne]
  have hbr : (⁅P, Q⁆ : Witt K n) =
      (D : Witt K n) (X i) • (MvPolynomial.pderiv i : Witt K n) := by
    change ⁅(P : Witt K n), (Q : Witt K n)⁆ = _
    have h1 := bracket_smul_pderiv (1 : Poly K n) q i₀ i
    rw [one_smul, one_mul, Derivation.map_one_eq_zero, mul_zero, zero_smul, sub_zero] at h1
    have hne_i₀i : i ≠ i₀ := fun h => by
      have : i.1 = r := congrArg Fin.val h
      omega
    have hderiv_q : MvPolynomial.pderiv i₀ q = (D : Witt K n) (X i) := by
      dsimp [q]
      rw [map_add, pderiv_mul, pderiv_polyIntegral, pderiv_polyIntegral,
        pderiv_X_of_ne hne_i₀i, zero_mul, zero_add, hDi]
    rw [← hderiv_q]
    exact h1
  exact ⟨⁅P, Q⁆, hbr, LieSubmodule.lie_mem_lie hP (hQ hQ_tail)⟩

/-- For $r < n$, the commutator ideal $[T_r, T_r]$ of `martelloTail K n r` equals
`martelloMid K n r`. -/
theorem bracket_martelloTail_self {r : ℕ} (hr : r < n) :
    ⁅martelloTail K n r, martelloTail K n r⁆ = martelloMid K n r := by
  apply le_antisymm
  · rw [LieSubmodule.lie_le_iff]
    intro D₁ h₁ D₂ h₂
    rw [mem_martelloMid_iff]
    refine ⟨fun i hi => ((martelloTail K n r).lie_mem h₂ i hi), fun hr' => ?_⟩
    rw [LieSubalgebra.coe_bracket]
    change ⁅(D₁ : Witt K n), (D₂ : Witt K n)⁆ (X ⟨r, hr'⟩) ∈
      MvPolynomial.supported K {j : Fin n | j.1 < r}
    obtain ⟨a₁, b₁, ha₁, hb₁, hD₁⟩ :=
      (mem_martelloSubalgebra_iff.mp (SetLike.coe_mem D₁)) ⟨r, hr'⟩
    obtain ⟨a₂, b₂, ha₂, hb₂, hD₂⟩ :=
      (mem_martelloSubalgebra_iff.mp (SetLike.coe_mem D₂)) ⟨r, hr'⟩
    have hvan₁ {f : Poly K n} (hf : f ∈ MvPolynomial.supported K {j : Fin n | j.1 < r}) :
        (D₁ : Witt K n) f = 0 :=
      derivation_eq_zero_on_supported (fun j hj => martelloTail_vanish r h₁ hj) hf
    have hvan₂ {f : Poly K n} (hf : f ∈ MvPolynomial.supported K {j : Fin n | j.1 < r}) :
        (D₂ : Witt K n) f = 0 :=
      derivation_eq_zero_on_supported (fun j hj => martelloTail_vanish r h₂ hj) hf
    rw [Derivation.commutator_apply, hD₁, hD₂, map_add, map_add,
      (D₁ : Witt K n).leibniz, (D₂ : Witt K n).leibniz, hD₁, hD₂,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hvan₁ ha₂, hvan₁ hb₂, hvan₂ ha₁, hvan₂ hb₁]
    have heq : (0 + (X ⟨r, hr'⟩ * 0 + b₂ * (a₁ + X ⟨r, hr'⟩ * b₁))) -
        (0 + (X ⟨r, hr'⟩ * 0 + b₁ * (a₂ + X ⟨r, hr'⟩ * b₂))) =
        a₁ * b₂ - a₂ * b₁ := by ring
    rw [heq]
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ ha₁ hb₂) (Subalgebra.mul_mem _ ha₂ hb₁)
  · intro D hD
    have hP : (⟨(MvPolynomial.pderiv ⟨r, hr⟩ : Witt K n),
        pderiv_mem_martelloSubalgebra ⟨r, hr⟩⟩ : martelloSubalgebra K n) ∈
        martelloTail K n r :=
      martelloMid_le_martelloTail (pderiv_mem_martelloMid hr)
    have hterm : ∀ i : Fin n, ∃ T : martelloSubalgebra K n,
        (T : Witt K n) = (D : Witt K n) (X i) • (MvPolynomial.pderiv i : Witt K n) ∧
        T ∈ ⁅martelloTail K n r, martelloTail K n r⁆ := by
      intro i
      rcases lt_trichotomy i.1 r with hlt | heq | hgt
      · refine ⟨0, ?_, LieSubmodule.zero_mem _⟩
        rw [ZeroMemClass.coe_zero, (mem_martelloMid_iff.mp hD).1 i hlt, zero_smul]
      · have hir : i = ⟨r, hr⟩ := Fin.ext heq
        subst hir
        exact term_mem_bracket_mid_eq hr hD
      · exact term_mem_bracket_of_gt hr hgt hP
          (martelloTail_succ_le_martelloMid.trans martelloMid_le_martelloTail)
    choose T hT_coe hT_mem using hterm
    have hsum : D = ∑ i : Fin n, T i := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum]
      conv_lhs => rw [← sum_smul_pderiv (D : Witt K n)]
      exact Finset.sum_congr rfl fun i _ => (hT_coe i).symm
    rw [hsum]
    exact sum_mem fun i _ => hT_mem i

/-- For $r < n$, the commutator ideal $[M_r, M_r]$ of `martelloMid K n r` equals
`martelloTail K n (r + 1)`. -/
theorem bracket_martelloMid_self {r : ℕ} (hr : r < n) :
    ⁅martelloMid K n r, martelloMid K n r⁆ = martelloTail K n (r + 1) := by
  apply le_antisymm
  · rw [LieSubmodule.lie_le_iff]
    intro D₁ h₁ D₂ h₂
    rw [mem_martelloTail_iff]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ((martelloMid K n r).lie_mem h₂).1 i hlt
    · have hir : i = ⟨r, hr⟩ := Fin.ext heq
      subst hir
      rw [LieSubalgebra.coe_bracket]
      change ⁅(D₁ : Witt K n), (D₂ : Witt K n)⁆ (X ⟨r, hr⟩) = 0
      rw [Derivation.commutator_apply,
        derivation_eq_zero_on_supported (mem_martelloMid_iff.mp h₁).1
          ((mem_martelloMid_iff.mp h₂).2 hr),
        derivation_eq_zero_on_supported (mem_martelloMid_iff.mp h₂).1
          ((mem_martelloMid_iff.mp h₁).2 hr),
        sub_self]
  · intro D hD
    have hterm : ∀ i : Fin n, ∃ T : martelloSubalgebra K n,
        (T : Witt K n) = (D : Witt K n) (X i) • (MvPolynomial.pderiv i : Witt K n) ∧
        T ∈ ⁅martelloMid K n r, martelloMid K n r⁆ := by
      intro i
      by_cases hi : i.1 < r + 1
      · refine ⟨0, ?_, LieSubmodule.zero_mem _⟩
        rw [ZeroMemClass.coe_zero, (mem_martelloTail_iff.mp hD) i hi, zero_smul]
      · exact term_mem_bracket_of_gt hr (by omega) (pderiv_mem_martelloMid hr)
          martelloTail_succ_le_martelloMid
    choose T hT_coe hT_mem using hterm
    have hsum : D = ∑ i : Fin n, T i := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum]
      conv_lhs => rw [← sum_smul_pderiv (D : Witt K n)]
      exact Finset.sum_congr rfl fun i _ => (hT_coe i).symm
    rw [hsum]
    exact sum_mem fun i _ => hT_mem i

/-- For $r \le n$, the $(2r)$-th term of the derived series of `martelloSubalgebra K n` is
`martelloTail K n r`. -/
theorem derivedSeries_two_mul_martelloSubalgebra {r : ℕ} (hr : r ≤ n) :
    LieAlgebra.derivedSeries K (martelloSubalgebra K n) (2 * r) = martelloTail K n r := by
  induction r with
  | zero =>
    simp [LieAlgebra.derivedSeries_def]
  | succ r ih =>
    have hlt : r < n := Nat.lt_of_succ_le hr
    have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h2, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_succ, ← LieAlgebra.derivedSeries_def, ih hlt.le,
      bracket_martelloTail_self hlt, bracket_martelloMid_self hlt]

/-- For $r < n$, the $(2r + 1)$-th term of the derived series of `martelloSubalgebra K n` is
`martelloMid K n r`. -/
theorem derivedSeries_two_mul_add_one_martelloSubalgebra {r : ℕ} (hr : r < n) :
    LieAlgebra.derivedSeries K (martelloSubalgebra K n) (2 * r + 1) = martelloMid K n r := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, derivedSeries_two_mul_martelloSubalgebra hr.le,
    bracket_martelloTail_self hr]

end DerivedSeries

section Solvability

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Over a characteristic-zero field, Martello's subalgebra $s_n(K)$ is solvable. -/
theorem martelloSubalgebra_isSolvable :
    LieAlgebra.IsSolvable (martelloSubalgebra K n) :=
  LieAlgebra.IsSolvable.mk (k := 2 * n) (by
    rw [derivedSeries_two_mul_martelloSubalgebra le_rfl, martelloTail_of_le le_rfl])

/-- Over a characteristic-zero field, Martello's subalgebra $s_n(K)$ has exact derived length
$2 n$. -/
theorem derivedLength_martelloSubalgebra :
    LieAlgebra.derivedLength K (martelloSubalgebra K n) = 2 * n := by
  have hsolv : LieAlgebra.IsSolvable (martelloSubalgebra K n) := martelloSubalgebra_isSolvable
  cases n with
  | zero =>
    simp only [mul_zero]
    rw [LieAlgebra.derivedLength, LieAlgebra.derivedLength_zero]
    rw [← martelloTail_zero (K := K) (n := 0)]
    exact martelloTail_of_le le_rfl
  | succ m =>
    have hsucc : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hsucc, LieAlgebra.derivedLength, LieAlgebra.derivedSeries_of_derivedLength_succ,
      LieAlgebra.abelian_iff_derived_succ_eq_bot]
    refine ⟨?_, ?_⟩
    · rw [← hsucc, ← LieAlgebra.derivedSeries_def,
        derivedSeries_two_mul_martelloSubalgebra le_rfl, martelloTail_of_le le_rfl]
    · rw [← LieAlgebra.derivedSeries_def,
        derivedSeries_two_mul_add_one_martelloSubalgebra (Nat.lt_succ_self m)]
      exact martelloMid_ne_bot (Nat.lt_succ_self m)

/-- Every tail ideal `martelloTail K n s` is a solvable Lie algebra. -/
theorem martelloTail_isSolvable (s : ℕ) :
    LieAlgebra.IsSolvable (martelloTail K n s) := by
  have hsolv : LieAlgebra.IsSolvable (martelloSubalgebra K n) := martelloSubalgebra_isSolvable
  exact (martelloTail K n s).incl_injective.lieAlgebra_isSolvable

/-- For $s \le n$, the tail ideal `martelloTail K n s` has exact derived length $2(n - s)$. -/
theorem derivedLength_martelloTail {s : ℕ} (hs : s ≤ n) :
    LieAlgebra.derivedLength K (martelloTail K n s) = 2 * (n - s) := by
  have hsolv : LieAlgebra.IsSolvable (martelloTail K n s) := martelloTail_isSolvable s
  rw [LieAlgebra.derivedLength_eq_derivedLengthOfIdeal]
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp only [Nat.sub_self, mul_zero]
    rw [LieAlgebra.derivedLength_zero]
    exact martelloTail_of_le le_rfl
  · have hadd : ∀ k : ℕ,
        LieAlgebra.derivedSeriesOfIdeal K (martelloSubalgebra K n) k (martelloTail K n s) =
          LieAlgebra.derivedSeries K (martelloSubalgebra K n) (k + 2 * s) := fun k => by
      rw [← derivedSeries_two_mul_martelloSubalgebra hs, LieAlgebra.derivedSeries_def,
        ← LieAlgebra.derivedSeriesOfIdeal_add]
    let m : ℕ := n - s - 1
    have hns : 2 * (n - s) = (2 * m + 1) + 1 := by omega
    rw [hns, LieAlgebra.derivedSeries_of_derivedLength_succ,
      LieAlgebra.abelian_iff_derived_succ_eq_bot]
    refine ⟨?_, ?_⟩
    · rw [hadd (2 * m + 1 + 1)]
      have heq : 2 * m + 1 + 1 + 2 * s = 2 * n := by omega
      rw [heq, derivedSeries_two_mul_martelloSubalgebra le_rfl, martelloTail_of_le le_rfl]
    · rw [hadd (2 * m + 1)]
      have heq : 2 * m + 1 + 2 * s = 2 * (n - 1) + 1 := by omega
      have hn1 : n - 1 < n := by omega
      rw [heq, derivedSeries_two_mul_add_one_martelloSubalgebra hn1]
      exact martelloMid_ne_bot hn1

end Solvability

end Papers.arxiv_2602_19601
