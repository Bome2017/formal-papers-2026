module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Chapovskyi and A. Petravchuk, "A family of maximal subalgebras of the Lie algebra $W_n(K)$",
arXiv:2602.19601 (arXiv:2602.19601v1), https://arxiv.org/abs/2602.19601v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Order.Atoms
public import Papers.arxiv_2602_19601.MartelloSubalgebra
public import Papers.arxiv_2602_19601.SolvableBound
public import Papers.arxiv_2602_19601.WittRank

import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Tactic.Ring

/-!
# Maximal Subalgebras $m_s(K)$ of the Witt Algebra $W_n(K)$

This module formalizes Section 2 of `arXiv:2602.19601v1`: the family of Lie subalgebras
$m_s(K) = \{ \sum_{i=1}^s f_i \partial_{x_i} + \sum_{j=s+1}^n g_j \partial_{x_j} \mid
f_i \in P_s,\ g_j \in P_n \} \le W_n(K)$ for $1 \le s \le n - 1$, their polynomial ideals
$I_s \trianglelefteq m_s(K)$, maximality, quotient/tensor decompositions, ideal uniqueness,
pairwise non-isomorphism, coordinate-partition conjugates $m_I(K)$, and non-maximality of
$m_{s_1, s_2}$.

## Main declarations

- `Papers.arxiv_2602_19601.maxSubalgebra`, `Papers.arxiv_2602_19601.idealS`,
  `Papers.arxiv_2602_19601.maxSubalgebra_isCoatom`: $m_s(K)$, $I_s$, and maximality of $m_s(K)$.
- `Papers.arxiv_2602_19601.isPolynomialIdeal_idealS`,
  `Papers.arxiv_2602_19601.idealSEquivTensor`,
  `Papers.arxiv_2602_19601.maxSubalgebraQuotEquivWitt`: $I_s \simeq P_s \otimes_K W_{n-s}(K)$
  and $m_s(K) / I_s \simeq W_s(K)$.
- `Papers.arxiv_2602_19601.idealS_isCoatom`,
  `Papers.arxiv_2602_19601.idealS_le_of_inf_ne_bot`,
  `Papers.arxiv_2602_19601.idealS_unique_nontrivial`,
  `Papers.arxiv_2602_19601.isEmpty_lieEquiv_maxSubalgebra_of_ne`,
  `Papers.arxiv_2602_19601.nonempty_lieEquiv_maxSubalgebra_iff`: ideal uniqueness and
  pairwise non-isomorphism of $m_s(K)$.
- `Papers.arxiv_2602_19601.partitionMaxSubalgebra`, `Papers.arxiv_2602_19601.wittPermAut`,
  `Papers.arxiv_2602_19601.partitionMaxSubalgebra_isCoatom`,
  `Papers.arxiv_2602_19601.twoStepSubalgebra`,
  `Papers.arxiv_2602_19601.mem_twoStepSubalgebra_iff_exists_sum`,
  `Papers.arxiv_2602_19601.twoStepSubalgebra_lt_maxSubalgebra`,
  `Papers.arxiv_2602_19601.not_isCoatom_twoStepSubalgebra`: $m_I(K)$ and $m_{s_1, s_2}$.

## Source correspondence

- `th_1` (1)–(4) (`arXiv:2602.19601v1`): `maxSubalgebra`, `maxSubalgebra_isCoatom`, `idealS`,
  `isPolynomialIdeal_idealS`, `idealSEquivTensor`, `maxSubalgebraQuotEquivWitt`,
  `idealS_isCoatom`, `idealS_le_of_inf_ne_bot`, `idealS_unique_nontrivial`,
  `isEmpty_lieEquiv_maxSubalgebra_of_ne`, `nonempty_lieEquiv_maxSubalgebra_iff`.
- Section 2, Remarks (`arXiv:2602.19601v1`): `partitionMaxSubalgebra`, `wittPermAut`,
  `partitionMaxSubalgebra_isCoatom`, `twoStepSubalgebra`,
  `mem_twoStepSubalgebra_iff_exists_sum`, `twoStepSubalgebra_lt_maxSubalgebra`,
  `not_isCoatom_twoStepSubalgebra`.

## Formalization Notes

In the proof of `th_1` (1) (`arXiv:2602.19601v1`, p. 4):
1. In $[x_{i_0} \partial_{x_{i_0}}, D_1]$, the $\partial_{x_{i_0}}$-component is
   $-\sum_{m \ne i_0} a_{i_0, m} x_m \in m_s(K)$ ($i_0 > s$); subtracting the $> s$ tail gives
   the same $D_2' \in S$.
2. In $[x_{j_0} \partial_{x_{i_0}}, x_{i_0} \sum_{i=1}^s c_i \partial_{x_i}]$, the second term is
   $-c_{j_0} x_{i_0} \partial_{x_{i_0}} \in m_s(K)$ instead of
   $-c_{j_0} x_{i_0} \partial_{x_{j_0}}$; bracketing $D_2'$ with
   $x_{j_0} \partial_{x_{j_0}} \in m_s(K)$ yields $-c_{j_0} x_{i_0} \partial_{x_{j_0}} \in S$.
-/

public section

namespace Papers.arxiv_2602_19601

open MvPolynomial
open scoped TensorProduct

section SupportedHelpers
variable {K : Type*} [CommRing K] {n : ℕ}
private lemma X_mem_supported_of_mem {A : Set (Fin n)} {i : Fin n} (hi : i ∈ A) :
    (X i : Poly K n) ∈ MvPolynomial.supported K A := by
  rw [MvPolynomial.supported_eq_adjoin_X]; exact Algebra.subset_adjoin (Set.mem_image_of_mem X hi)
private lemma C_mem_supported {A : Set (Fin n)} (r : K) :
    (C r : Poly K n) ∈ MvPolynomial.supported K A :=
  algebraMap_mem (MvPolynomial.supported K A) r
private lemma C_eq_zero_imp {r : K} (h : (C r : Poly K n) = 0) : r = 0 := by
  simpa using congrArg (fun p : Poly K n => p.coeff 0) h
private lemma derivation_mem_supported {A : Set (Fin n)} {D : Witt K n}
    (hD : ∀ j ∈ A, D (X j) ∈ MvPolynomial.supported K A)
    {f : Poly K n} (hf : f ∈ MvPolynomial.supported K A) :
    D f ∈ MvPolynomial.supported K A := by
  rw [MvPolynomial.supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => rcases hx with ⟨j, hj, rfl⟩; exact hD j hj
  | algebraMap r => rw [D.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx_mem hy_mem hx hy =>
    rw [D.leibniz x y, smul_eq_mul, smul_eq_mul]
    have hx' : x ∈ MvPolynomial.supported K A := by rwa [MvPolynomial.supported_eq_adjoin_X]
    have hy' : y ∈ MvPolynomial.supported K A := by rwa [MvPolynomial.supported_eq_adjoin_X]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)
private lemma derivation_eq_zero_on_supported {A : Set (Fin n)} {D : Witt K n}
    (hD : ∀ j ∈ A, D (X j) = 0) {f : Poly K n} (hf : f ∈ MvPolynomial.supported K A) :
    D f = 0 := by
  rw [MvPolynomial.supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => rcases hx with ⟨j, hj, rfl⟩; exact hD j hj
  | algebraMap r => exact D.map_algebraMap r
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy =>
    rw [D.leibniz x y, smul_eq_mul, smul_eq_mul, hx, hy, mul_zero, mul_zero, add_zero]
private lemma pderiv_eq_zero_of_mem_supported {A : Set (Fin n)} {i : Fin n} (hi : i ∉ A)
    {f : Poly K n} (hf : f ∈ MvPolynomial.supported K A) : MvPolynomial.pderiv i f = 0 :=
  derivation_eq_zero_on_supported (fun j hj => pderiv_X_of_ne fun h => hi (by rwa [← h])) hf
private lemma rename_castLE_mem_supported {s : ℕ} (hs : s ≤ n) (g : Poly K s) :
    MvPolynomial.rename (Fin.castLE hs) g ∈ MvPolynomial.supported K {j : Fin n | j.1 < s} := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [algHom_C]; exact C_mem_supported a
  | add g₁ g₂ hg₁ hg₂ => rw [map_add]; exact Subalgebra.add_mem _ hg₁ hg₂
  | mul_X g₁ i hg₁ =>
    rw [map_mul, rename_X]
    exact Subalgebra.mul_mem _ hg₁
      (X_mem_supported_of_mem (show (Fin.castLE hs i).1 < s from i.isLt))
private lemma sum_smul_pderiv_mem_apply_X {S : Finset (Fin n)} {f : Fin n → Poly K n}
    {i : Fin n} (hi : i ∈ S) :
    (∑ k ∈ S, f k • (MvPolynomial.pderiv k : Witt K n)) (X i) = f i := by
  classical rw [sum_derivation_apply, Finset.sum_eq_single i]
  · simp [smul_apply, smul_eq_mul]
  · intro k _ hki; simp [smul_apply, smul_eq_mul, pderiv_X_of_ne hki.symm]
  · intro hnot; exact (hnot hi).elim
private lemma sum_smul_pderiv_notMem_apply_X {S : Finset (Fin n)} {f : Fin n → Poly K n}
    {i : Fin n} (hi : i ∉ S) :
    (∑ k ∈ S, f k • (MvPolynomial.pderiv k : Witt K n)) (X i) = 0 := by
  rw [sum_derivation_apply]; refine Finset.sum_eq_zero fun k hk => ?_
  have hik : i ≠ k := fun h => hi (h ▸ hk)
  simp [smul_apply, smul_eq_mul, pderiv_X_of_ne hik]
end SupportedHelpers

section DefsAndBasicAPI
/-- The Lie subalgebra $m_s(K) \le W_n(K)$ consisting of derivations $D$ whose first $s$
coordinate polynomials $D(x_i)$ ($i < s$) depend only on variables $x_j$ with $j < s$. -/
def maxSubalgebra (K : Type*) (n s : ℕ) [CommRing K] : LieSubalgebra K (Witt K n) where
  carrier := {D : Witt K n |
    ∀ i : Fin n, i.1 < s → D (X i) ∈ MvPolynomial.supported K {j : Fin n | j.1 < s}}
  zero_mem' _ _ := by simp
  add_mem' {D₁ D₂} h₁ h₂ i hi := by rw [add_apply]; exact Subalgebra.add_mem _ (h₁ i hi) (h₂ i hi)
  smul_mem' c {D} hD i hi := by rw [smul_apply]; exact Subalgebra.smul_mem _ (hD i hi) c
  lie_mem' {D₁ D₂} h₁ h₂ i hi := by
    rw [Derivation.commutator_apply]; exact Subalgebra.sub_mem _
      (derivation_mem_supported (fun j hj => h₁ j hj) (h₂ i hi))
      (derivation_mem_supported (fun j hj => h₂ j hj) (h₁ i hi))
/-- Membership criterion for `maxSubalgebra K n s`. -/
@[simp] theorem mem_maxSubalgebra_iff {K : Type*} [CommRing K] {n s : ℕ} {D : Witt K n} :
    D ∈ maxSubalgebra K n s ↔
      ∀ i : Fin n, i.1 < s → D (X i) ∈ MvPolynomial.supported K {j : Fin n | j.1 < s} := Iff.rfl
/-- Explicit coordinate-sum characterization of $D \in m_s(K)$ as
$\sum_{i < s} f_i \partial_{x_i} + \sum_{j \ge s} g_j \partial_{x_j}$ with $f_i \in P_s$. -/
theorem mem_maxSubalgebra_iff_exists_sum {K : Type*} [CommRing K] {n s : ℕ} {D : Witt K n} :
    D ∈ maxSubalgebra K n s ↔
      ∃ (f g : Fin n → Poly K n),
        (∀ i : Fin n, i.1 < s → f i ∈ MvPolynomial.supported K {j : Fin n | j.1 < s}) ∧
        D = (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < s),
              f i • (MvPolynomial.pderiv i : Witt K n)) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => s ≤ j.1),
              g j • (MvPolynomial.pderiv j : Witt K n)) := by
  refine ⟨fun hD => ⟨fun i => D (X i), fun j => D (X j), hD, ?_⟩, ?_⟩
  · have hnot : Finset.univ.filter (fun j : Fin n => s ≤ j.1) =
        Finset.univ.filter (fun j : Fin n => ¬ j.1 < s) := by ext j; simp [not_lt]
    rw [hnot, Finset.sum_filter_add_sum_filter_not, sum_smul_pderiv]
  · rintro ⟨f, g, hf, rfl⟩; rw [mem_maxSubalgebra_iff]; intro i hi
    rw [add_apply, sum_smul_pderiv_mem_apply_X (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
      sum_smul_pderiv_notMem_apply_X (by simp [not_le.mpr hi]), add_zero]
    exact hf i hi
/-- The Euler derivation $E_n$ belongs to `maxSubalgebra K n s` for all $n, s$. -/
theorem eulerDerivation_mem_maxSubalgebra (K : Type*) (n s : ℕ) [CommRing K] :
    eulerDerivation K n ∈ maxSubalgebra K n s := by
  rw [mem_maxSubalgebra_iff]; intro i hi; rw [eulerDerivation_X]; exact X_mem_supported_of_mem hi
/-- Every coordinate partial derivative $\partial_{x_i}$ belongs to `maxSubalgebra K n s`. -/
theorem pderiv_mem_maxSubalgebra {K : Type*} [CommRing K] {n s : ℕ} (i : Fin n) :
    (MvPolynomial.pderiv i : Witt K n) ∈ maxSubalgebra K n s := by
  rw [mem_maxSubalgebra_iff]; intro k _; classical
  by_cases hki : k = i
  · subst hki; simp
  · rw [pderiv_X_of_ne hki]; exact Subalgebra.zero_mem _
/-- If $f \in P_s$, then $f \partial_{x_i} \in m_s(K)$ for any coordinate $i$. -/
theorem smul_pderiv_mem_maxSubalgebra_of_supported {K : Type*} [CommRing K] {n s : ℕ} (i : Fin n)
    {f : Poly K n} (hf : f ∈ MvPolynomial.supported K {j : Fin n | j.1 < s}) :
    f • (MvPolynomial.pderiv i : Witt K n) ∈ maxSubalgebra K n s := by
  rw [mem_maxSubalgebra_iff]; intro k _; classical
  by_cases hki : k = i
  · subst hki; simpa [smul_apply, smul_eq_mul] using hf
  · simp [smul_apply, smul_eq_mul, pderiv_X_of_ne hki]
/-- If $s \le j$, then $g \partial_{x_j} \in m_s(K)$ for every $g \in P_n$. -/
theorem smul_pderiv_mem_maxSubalgebra_of_le {K : Type*} [CommRing K] {n s : ℕ} {j : Fin n}
    (hj : s ≤ j.1) (g : Poly K n) :
    g • (MvPolynomial.pderiv j : Witt K n) ∈ maxSubalgebra K n s := by
  rw [mem_maxSubalgebra_iff]; intro i hi
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  simp [smul_apply, smul_eq_mul, pderiv_X_of_ne hij]
/-- Martello's solvable subalgebra $s_n(K)$ is contained in $m_s(K)$ for all $n, s$. -/
theorem martelloSubalgebra_le_maxSubalgebra (K : Type*) (n s : ℕ) [CommRing K] :
    martelloSubalgebra K n ≤ maxSubalgebra K n s := by
  intro D hD; rw [mem_maxSubalgebra_iff]; intro i hi
  obtain ⟨a, b, ha, hb, hDi⟩ := (mem_martelloSubalgebra_iff.mp hD) i
  have hsub : {j : Fin n | j.1 < i.1} ⊆ {j : Fin n | j.1 < s} := fun _ hm => lt_trans hm hi
  rw [hDi]; exact Subalgebra.add_mem _ (MvPolynomial.supported_mono hsub ha)
    (Subalgebra.mul_mem _ (X_mem_supported_of_mem hi) (MvPolynomial.supported_mono hsub hb))
/-- The Lie ideal $I_s \trianglelefteq m_s(K)$ consisting of derivations $D \in m_s(K)$
annihilating $x_i$ for all $i < s$. -/
def idealS (K : Type*) (n s : ℕ) [CommRing K] : LieIdeal K (maxSubalgebra K n s) where
  carrier := {D | ∀ i : Fin n, i.1 < s → (D : Witt K n) (X i) = 0}
  zero_mem' _ _ := by simp
  add_mem' {D₁ D₂} h₁ h₂ i hi := by
    rw [AddMemClass.coe_add, add_apply, h₁ i hi, h₂ i hi, add_zero]
  smul_mem' c {D} hD i hi := by rw [SetLike.val_smul, smul_apply, hD i hi, smul_zero]
  lie_mem {M D} hD i hi := by
    rw [LieSubalgebra.coe_bracket]; change ⁅(M : Witt K n), (D : Witt K n)⁆ (X i) = 0
    rw [Derivation.commutator_apply, hD i hi, map_zero, zero_sub, neg_eq_zero]
    exact derivation_eq_zero_on_supported hD ((mem_maxSubalgebra_iff.mp M.2) i hi)
/-- Membership criterion for `idealS K n s`. -/
@[simp] theorem mem_idealS_iff {K : Type*} [CommRing K] {n s : ℕ} {D : maxSubalgebra K n s} :
    D ∈ idealS K n s ↔ ∀ i : Fin n, i.1 < s → (D : Witt K n) (X i) = 0 := Iff.rfl
/-- Explicit coordinate-sum characterization of $D \in I_s$ as $\sum_{j \ge s} g_j \partial_{x_j}$
with $g_j \in P_n$. -/
theorem mem_idealS_iff_exists_sum {K : Type*} [CommRing K] {n s : ℕ} {D : maxSubalgebra K n s} :
    D ∈ idealS K n s ↔
      ∃ g : Fin n → Poly K n,
        (D : Witt K n) = ∑ j ∈ Finset.univ.filter (fun j : Fin n => s ≤ j.1),
          g j • (MvPolynomial.pderiv j : Witt K n) := by
  refine ⟨fun hD => ⟨fun j => (D : Witt K n) (X j), ?_⟩, ?_⟩
  · conv_lhs => rw [← sum_smul_pderiv (D : Witt K n)]
    have hnot : Finset.univ.filter (fun j : Fin n => s ≤ j.1) =
        Finset.univ.filter (fun j : Fin n => ¬ j.1 < s) := by ext j; simp [not_lt]
    rw [hnot, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < s)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.1 < s),
        (D : Witt K n) (X i) • (MvPolynomial.pderiv i : Witt K n) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hD i (Finset.mem_filter.mp hi).2, zero_smul]
    rw [h0, zero_add]
  · rintro ⟨g, hg⟩; rw [mem_idealS_iff]; intro i hi
    rw [hg, sum_smul_pderiv_notMem_apply_X (by simp [not_le.mpr hi])]
/-- For $1 \le s < n$ over a nontrivial commutative ring $K$, $m_s(K) \ne \top$. -/
theorem maxSubalgebra_ne_top {K : Type*} [CommRing K] [Nontrivial K] {n s : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s < n) : maxSubalgebra K n s ≠ ⊤ := by
  intro htop
  let j₀ : Fin n := ⟨0, by omega⟩; let i₀ : Fin n := ⟨s, hs₂⟩
  let E : Witt K n := (X i₀ : Poly K n) • (MvPolynomial.pderiv j₀ : Witt K n)
  have hsupp := (mem_maxSubalgebra_iff.mp (htop ▸ trivial : E ∈ maxSubalgebra K n s))
    j₀ (by change 0 < s; omega)
  rw [show E (X j₀) = X i₀ by simp [E, smul_apply, smul_eq_mul]] at hsupp
  have hp0 := pderiv_eq_zero_of_mem_supported (i := i₀) (by change ¬ s < s; omega) hsupp
  rw [pderiv_X_self] at hp0; exact one_ne_zero hp0
end DefsAndBasicAPI

section Maximality
variable {K : Type*} [Field K] [CharZero K] {n s : ℕ}
private lemma mem_supported_lt_iff_forall_pderiv_eq_zero {f : Poly K n} :
    f ∈ MvPolynomial.supported K {j : Fin n | j.1 < s} ↔
      ∀ i : Fin n, s ≤ i.1 → MvPolynomial.pderiv i f = 0 := by
  refine ⟨fun hf i hi => pderiv_eq_zero_of_mem_supported (by change ¬ i.1 < s; omega) hf,
    fun hp => ?_⟩
  rw [MvPolynomial.mem_supported]; intro i hi; change i.1 < s
  by_contra hnot; exact (pderiv_eq_zero_iff_notMem_vars.mp (hp i (not_lt.mp hnot))) hi
omit [CharZero K] in
private lemma isHomogeneous_zero_eq_C {f : Poly K n} (hf : f.IsHomogeneous 0) :
    f = C (f.coeff 0) := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  · exact totalDegree_eq_zero_iff_eq_C.mp (hf.totalDegree hf0)

omit [CharZero K] in
private lemma reduce_to_linear_in_var {S : LieSubalgebra K (Witt K n)}
    (hmax : maxSubalgebra K n s ≤ S) {j₀ i₀ : Fin n} {k : ℤ} {D : Witt K n}
    (hDS : D ∈ S) (hDhom : D ∈ wittHomogeneousSubmodule K n k)
    (hne : MvPolynomial.pderiv i₀ (D (X j₀)) ≠ 0) :
    ∃ (k₁ : ℤ) (D₁ : Witt K n), D₁ ∈ S ∧ D₁ ∈ wittHomogeneousSubmodule K n k₁ ∧
      MvPolynomial.pderiv i₀ (D₁ (X j₀)) ≠ 0 ∧
      MvPolynomial.pderiv i₀ (MvPolynomial.pderiv i₀ (D₁ (X j₀))) = 0 := by
  have hind : ∀ (d : ℕ) (k : ℤ) (D : Witt K n), D ∈ S → D ∈ wittHomogeneousSubmodule K n k →
      MvPolynomial.pderiv i₀ (D (X j₀)) ≠ 0 →
      (MvPolynomial.pderiv i₀ (D (X j₀))).totalDegree ≤ d →
      ∃ (k₁ : ℤ) (D₁ : Witt K n), D₁ ∈ S ∧ D₁ ∈ wittHomogeneousSubmodule K n k₁ ∧
        MvPolynomial.pderiv i₀ (D₁ (X j₀)) ≠ 0 ∧
        MvPolynomial.pderiv i₀ (MvPolynomial.pderiv i₀ (D₁ (X j₀))) = 0 := by
    intro d; induction d with
    | zero =>
      intro k D hDS hDhom hne hdeg0; refine ⟨k, D, hDS, hDhom, hne, ?_⟩
      rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg0), pderiv_C]
    | succ d ih =>
      intro k D hDS hDhom hne hdeg
      by_cases h2 : MvPolynomial.pderiv i₀ (MvPolynomial.pderiv i₀ (D (X j₀))) = 0
      · exact ⟨k, D, hDS, hDhom, hne, h2⟩
      · let D' : Witt K n := ⁅(MvPolynomial.pderiv i₀ : Witt K n), D⁆
        have hD'S : D' ∈ S := S.lie_mem (hmax (pderiv_mem_maxSubalgebra i₀)) hDS
        have hD'hom : D' ∈ wittHomogeneousSubmodule K n (-1 + k) :=
          bracket_mem_wittHomogeneousSubmodule (pderiv_mem_wittHomogeneousSubmodule i₀) hDhom
        have hD'X : D' (X j₀) = MvPolynomial.pderiv i₀ (D (X j₀)) := bracket_pderiv_left_X i₀ j₀ D
        have hlt : (MvPolynomial.pderiv i₀ (D' (X j₀))).totalDegree <
            (MvPolynomial.pderiv i₀ (D (X j₀))).totalDegree := by
          rw [hD'X]; exact totalDegree_pderiv_lt h2
        exact ih (-1 + k) D' hD'S hD'hom (by rwa [hD'X]) (Nat.lt_succ_iff.mp (hlt.trans_le hdeg))
  exact hind (MvPolynomial.pderiv i₀ (D (X j₀))).totalDegree k D hDS hDhom hne le_rfl

private lemma reduce_to_const_pderiv {S : LieSubalgebra K (Witt K n)}
    (hmax : maxSubalgebra K n s ≤ S) {j₀ i₀ : Fin n} {k₁ : ℤ} {D₁ : Witt K n}
    (hDS : D₁ ∈ S) (hDhom : D₁ ∈ wittHomogeneousSubmodule K n k₁)
    (hne : MvPolynomial.pderiv i₀ (D₁ (X j₀)) ≠ 0) :
    ∃ (k₂ : ℤ) (E : Witt K n) (c₀ : K), E ∈ S ∧ E ∈ wittHomogeneousSubmodule K n k₂ ∧
      c₀ ≠ 0 ∧ MvPolynomial.pderiv i₀ (E (X j₀)) = C c₀ := by
  have hind : ∀ (d : ℕ) (k₁ : ℤ) (D₁ : Witt K n), D₁ ∈ S → D₁ ∈ wittHomogeneousSubmodule K n k₁ →
      MvPolynomial.pderiv i₀ (D₁ (X j₀)) ≠ 0 →
      (MvPolynomial.pderiv i₀ (D₁ (X j₀))).totalDegree ≤ d →
      ∃ (k₂ : ℤ) (E : Witt K n) (c₀ : K), E ∈ S ∧ E ∈ wittHomogeneousSubmodule K n k₂ ∧
        c₀ ≠ 0 ∧ MvPolynomial.pderiv i₀ (E (X j₀)) = C c₀ := by
    intro d; induction d with
    | zero =>
      intro k₁ D₁ hDS hDhom hne hdeg0
      let v := MvPolynomial.pderiv i₀ (D₁ (X j₀))
      have hv : v = C (v.coeff 0) :=
        totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg0)
      have hc0 : v.coeff 0 ≠ 0 := fun hz => hne (by change v = 0; rw [hv, hz, map_zero])
      exact ⟨k₁, D₁, v.coeff 0, hDS, hDhom, hc0, hv⟩
    | succ d ih =>
      intro k₁ D₁ hDS hDhom hne hdeg
      let v := MvPolynomial.pderiv i₀ (D₁ (X j₀))
      by_cases hv0 : v.totalDegree = 0
      · exact ih k₁ D₁ hDS hDhom hne (hv0 ▸ Nat.zero_le d)
      · have hvars : v.vars.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          exact hv0 (by rw [vars_eq_empty_iff_eq_C.mp hempty, totalDegree_C])
        obtain ⟨r, hr⟩ := hvars
        have hpr : MvPolynomial.pderiv r v ≠ 0 :=
          fun h0 => (pderiv_eq_zero_iff_notMem_vars.mp h0) hr
        let D₁' : Witt K n := ⁅(MvPolynomial.pderiv r : Witt K n), D₁⁆
        have hD₁'S : D₁' ∈ S := S.lie_mem (hmax (pderiv_mem_maxSubalgebra r)) hDS
        have hD₁'hom : D₁' ∈ wittHomogeneousSubmodule K n (-1 + k₁) :=
          bracket_mem_wittHomogeneousSubmodule (pderiv_mem_wittHomogeneousSubmodule r) hDhom
        have hpcomm : MvPolynomial.pderiv i₀ (D₁' (X j₀)) = MvPolynomial.pderiv r v := by
          rw [bracket_pderiv_left_X r j₀ D₁, pderiv_comm i₀ r]
        have hlt : (MvPolynomial.pderiv i₀ (D₁' (X j₀))).totalDegree < v.totalDegree := by
          rw [hpcomm]; exact totalDegree_pderiv_lt hpr
        exact ih (-1 + k₁) D₁' hD₁'S hD₁'hom (by rwa [hpcomm])
          (Nat.lt_succ_iff.mp (hlt.trans_le hdeg))
  exact hind (MvPolynomial.pderiv i₀ (D₁ (X j₀))).totalDegree k₁ D₁ hDS hDhom hne le_rfl

/-- For $1 \le s < n$ over any field $K$ of characteristic zero, $m_s(K)$ is a maximal Lie
subalgebra of $W_n(K)$. -/
theorem maxSubalgebra_isCoatom (hs₁ : 1 ≤ s) (hs₂ : s < n) : IsCoatom (maxSubalgebra K n s) := by
  refine ⟨maxSubalgebra_ne_top hs₁ hs₂, fun S hlt => ?_⟩
  have hmax : maxSubalgebra K n s ≤ S := hlt.le
  have hgrad : DirectSum.SetLike.IsHomogeneous (MvPolynomial.wittPiece K (Fin n)) S :=
    isGradedSubalgebra_of_eulerDerivation_mem (hmax (eulerDerivation_mem_maxSubalgebra K n s))
  obtain ⟨D₀, hD₀S, hD₀not⟩ : ∃ D₀ ∈ S, D₀ ∉ maxSubalgebra K n s :=
    Set.not_subset.mp fun hsub => hlt.not_ge hsub
  obtain ⟨k₀, D, hDS, hDhom, hDnot⟩ :
      ∃ (k₀ : ℤ) (D : Witt K n), D ∈ S ∧ D ∈ wittHomogeneousSubmodule K n k₀ ∧
        D ∉ maxSubalgebra K n s := by
    by_contra hnone; push Not at hnone; apply hD₀not; rw [← sum_wittComponent D₀]
    exact (maxSubalgebra K n s).sum_mem fun m _ =>
      hnone ((m : ℤ) - 1) (wittComponent K n ((m : ℤ) - 1) D₀)
        (by rw [wittComponent_apply]; exact hgrad ((m : ℤ) - 1) hD₀S)
        (wittComponent_mem D₀ ((m : ℤ) - 1))
  obtain ⟨j₀, hj₀, i₀, hi₀, hpne⟩ : ∃ j₀ : Fin n, j₀.1 < s ∧ ∃ i₀ : Fin n, s ≤ i₀.1 ∧
      MvPolynomial.pderiv i₀ (D (X j₀)) ≠ 0 := by
    by_contra hall; push Not at hall; apply hDnot; rw [mem_maxSubalgebra_iff]; intro j hj
    exact mem_supported_lt_iff_forall_pderiv_eq_zero.mpr (hall j hj)
  obtain ⟨k₁, D₁₀, hD₁₀S, hD₁₀hom, hpne₁, _⟩ := reduce_to_linear_in_var hmax hDS hDhom hpne
  obtain ⟨k₂, D₁, c₀, hD₁S, hD₁hom, hc₀, hpc₀⟩ :=
    reduce_to_const_pderiv hmax hD₁₀S hD₁₀hom hpne₁
  have hD₁_deg1 : ∀ i : Fin n, (D₁ (X i)).IsHomogeneous 1 := by
    have hhom := isHomogeneous_coeff_of_mem_wittPiece hD₁hom
    let m := (k₂ + 1).toNat
    have hm_ne0 : m ≠ 0 := fun hm0 => by
      have h0 : (D₁ (X j₀)).IsHomogeneous 0 := hm0 ▸ hhom j₀
      rw [isHomogeneous_zero_eq_C h0, pderiv_C] at hpc₀; exact hc₀ (C_eq_zero_imp hpc₀.symm)
    have hp_hom : (MvPolynomial.pderiv i₀ (D₁ (X j₀))).IsHomogeneous (m - 1) := (hhom j₀).pderiv
    rw [hpc₀] at hp_hom
    have hm1 : m - 1 = 0 := by
      have htd := hp_hom.totalDegree (fun h0 => hc₀ (C_eq_zero_imp h0))
      rwa [totalDegree_C, eq_comm] at htd
    have hm_eq : m = 1 := by omega
    exact fun i => hm_eq ▸ hhom i
  let c : Fin n → K := fun i => (MvPolynomial.pderiv i₀ (D₁ (X i))).coeff 0
  have hcj₀ : c j₀ = c₀ := by dsimp [c]; rw [hpc₀, coeff_C]; simp
  have hpc_eq : ∀ i : Fin n, MvPolynomial.pderiv i₀ (D₁ (X i)) = C (c i) := fun i =>
    isHomogeneous_zero_eq_C (hD₁_deg1 i).pderiv
  let E_i₀ : Witt K n := (X i₀ : Poly K n) • (MvPolynomial.pderiv i₀ : Witt K n)
  let D₂ : Witt K n := ⁅E_i₀, D₁⁆
  have hD₂S : D₂ ∈ S := S.lie_mem (hmax (smul_pderiv_mem_maxSubalgebra_of_le hi₀ (X i₀))) hD₁S
  have hD₂_lt : ∀ i : Fin n, i.1 < s → D₂ (X i) = C (c i) * X i₀ := by
    intro i hi
    have hii₀ : i ≠ i₀ := fun h => by have := congrArg Fin.val h; omega
    have hEX : E_i₀ (X i) = 0 := by simp [E_i₀, smul_apply, smul_eq_mul, pderiv_X_of_ne hii₀]
    rw [Derivation.commutator_apply, hEX, map_zero, sub_zero]
    change (X i₀ : Poly K n) * MvPolynomial.pderiv i₀ (D₁ (X i)) = C (c i) * X i₀
    rw [hpc_eq i, mul_comm]
  let tailD₂ : Witt K n := ∑ i ∈ Finset.univ.filter (fun i : Fin n => s ≤ i.1),
    D₂ (X i) • (MvPolynomial.pderiv i : Witt K n)
  have htailS : tailD₂ ∈ S := S.sum_mem fun i hi =>
    hmax (smul_pderiv_mem_maxSubalgebra_of_le (Finset.mem_filter.mp hi).2 (D₂ (X i)))
  let D₂' : Witt K n := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < s),
    (C (c i) * X i₀ : Poly K n) • (MvPolynomial.pderiv i : Witt K n)
  have hD₂'eq : D₂ - tailD₂ = D₂' := by
    have hnot : Finset.univ.filter (fun i : Fin n => s ≤ i.1) =
        Finset.univ.filter (fun i : Fin n => ¬ i.1 < s) := by ext i; simp [not_lt]
    have hsplit : D₂ = (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < s),
        D₂ (X i) • (MvPolynomial.pderiv i : Witt K n)) + tailD₂ := by
      dsimp [tailD₂]; rw [hnot, Finset.sum_filter_add_sum_filter_not, sum_smul_pderiv]
    rw [hsplit, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun i hi => by rw [hD₂_lt i (Finset.mem_filter.mp hi).2]
  have hD₂'S : D₂' ∈ S := hD₂'eq ▸ S.sub_mem hD₂S htailS
  have hXi₀_j₀ : (X i₀ : Poly K n) • (MvPolynomial.pderiv j₀ : Witt K n) ∈ S := by
    let M₁ : Witt K n := (X j₀ : Poly K n) • (MvPolynomial.pderiv j₀ : Witt K n)
    have hbrS : ⁅M₁, D₂'⁆ ∈ S := S.lie_mem
      (hmax (smul_pderiv_mem_maxSubalgebra_of_supported j₀ (X_mem_supported_of_mem hj₀))) hD₂'S
    have hj₀i₀ : i₀ ≠ j₀ := fun h => by have := congrArg Fin.val h; omega
    have hbr_eq : ⁅M₁, D₂'⁆ = -((c₀ : K) •
        ((X i₀ : Poly K n) • (MvPolynomial.pderiv j₀ : Witt K n))) := by
      dsimp only [M₁, D₂']; rw [lie_sum (L := Witt K n) (M := Witt K n)]
      rw [Finset.sum_eq_single j₀]
      · rw [bracket_smul_pderiv, pderiv_mul, pderiv_C, zero_mul, pderiv_X_of_ne hj₀i₀,
          mul_zero, add_zero, mul_zero, zero_smul, zero_sub, pderiv_X_self, mul_one, hcj₀,
          ← smul_eq_C_mul, smul_assoc]
      · intro i _ hij₀
        rw [bracket_smul_pderiv, pderiv_mul, pderiv_C, zero_mul, pderiv_X_of_ne hj₀i₀,
          mul_zero, add_zero, mul_zero, zero_smul, zero_sub, pderiv_X_of_ne hij₀.symm,
          mul_zero, zero_smul, neg_zero]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)).elim
    rw [hbr_eq] at hbrS
    have hinv := S.smul_mem c₀⁻¹ (S.neg_mem_iff.mp hbrS)
    rwa [smul_smul, inv_mul_cancel₀ hc₀, one_smul] at hinv
  have hXi₀_all : ∀ p : Fin n, p.1 < s →
      (X i₀ : Poly K n) • (MvPolynomial.pderiv p : Witt K n) ∈ S := by
    intro p _
    let M_p : Witt K n := (X j₀ : Poly K n) • (MvPolynomial.pderiv p : Witt K n)
    have hbrS : ⁅M_p, (X i₀ : Poly K n) • (MvPolynomial.pderiv j₀ : Witt K n)⁆ ∈ S := S.lie_mem
      (hmax (smul_pderiv_mem_maxSubalgebra_of_supported p (X_mem_supported_of_mem hj₀))) hXi₀_j₀
    have hpi₀ : i₀ ≠ p := fun h => by have := congrArg Fin.val h; omega
    have hbr_eq : ⁅M_p, (X i₀ : Poly K n) • (MvPolynomial.pderiv j₀ : Witt K n)⁆ =
        -((X i₀ : Poly K n) • (MvPolynomial.pderiv p : Witt K n)) := by
      dsimp only [M_p]; rw [bracket_smul_pderiv, pderiv_X_of_ne hpi₀, mul_zero, zero_smul,
        zero_sub, pderiv_X_self, mul_one]
    rw [hbr_eq] at hbrS; exact S.neg_mem_iff.mp hbrS
  have hsmul_lt : ∀ (f : Poly K n) (j : Fin n), j.1 < s →
      f • (MvPolynomial.pderiv j : Witt K n) ∈ S := by
    intro f j hj
    have hbrS : ⁅f • (MvPolynomial.pderiv i₀ : Witt K n),
        (X i₀ : Poly K n) • (MvPolynomial.pderiv j : Witt K n)⁆ ∈ S :=
      S.lie_mem (hmax (smul_pderiv_mem_maxSubalgebra_of_le hi₀ f)) (hXi₀_all j hj)
    rw [bracket_smul_pderiv, pderiv_X_self, mul_one] at hbrS
    have hremS : (X i₀ * MvPolynomial.pderiv j f) • (MvPolynomial.pderiv i₀ : Witt K n) ∈ S :=
      hmax (smul_pderiv_mem_maxSubalgebra_of_le hi₀ _)
    simpa [sub_add_cancel] using S.add_mem hbrS hremS
  rw [eq_top_iff]; intro E _; rw [← sum_smul_pderiv E]; refine S.sum_mem fun j _ => ?_
  by_cases hj : j.1 < s
  · exact hsmul_lt (E (X j)) j hj
  · exact hmax (smul_pderiv_mem_maxSubalgebra_of_le (not_lt.mp hj) (E (X j)))

end Maximality

section IdealAndQuotientDecompositions

private def splitIdxEquiv {n s : ℕ} (hs : s ≤ n) : Fin s ⊕ Fin (n - s) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))
private lemma splitIdxEquiv_inl {n s : ℕ} (hs : s ≤ n) (i : Fin s) :
    splitIdxEquiv hs (Sum.inl i) = Fin.castLE hs i := by ext; simp [splitIdxEquiv]
private lemma splitIdxEquiv_inr {n s : ℕ} (hs : s ≤ n) (j : Fin (n - s)) :
    splitIdxEquiv hs (Sum.inr j) = ⟨s + j.1, by omega⟩ := by ext; simp [splitIdxEquiv]

/-- The Lie ideal $I_s$ is a polynomial ideal of $m_s(K)$. -/
theorem isPolynomialIdeal_idealS (K : Type*) (n s : ℕ) [CommRing K] :
    IsPolynomialIdeal (idealS K n s) := by
  rw [isPolynomialIdeal_iff]; intro f D hD
  have hfD_max : f • (D : Witt K n) ∈ maxSubalgebra K n s := by
    rw [mem_maxSubalgebra_iff]; intro i hi
    rw [smul_apply, smul_eq_mul, (mem_idealS_iff.mp hD) i hi, mul_zero]; exact zero_mem _
  refine ⟨⟨f • (D : Witt K n), hfD_max⟩, ?_, rfl⟩
  rw [mem_idealS_iff]; intro i hi; change (f • (D : Witt K n)) (X i) = 0
  rw [smul_apply, smul_eq_mul, (mem_idealS_iff.mp hD) i hi, mul_zero]
private noncomputable def polySplitAlgEquiv (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n) :
    (Poly K s ⊗[K] Poly K (n - s)) ≃ₐ[K] Poly K n :=
  (MvPolynomial.tensorEquivSum K (Fin s) (Fin (n - s)) K).trans
    (MvPolynomial.renameEquiv K (splitIdxEquiv hs))
private lemma polySplitAlgEquiv_tmul (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n)
    (f : Poly K s) (g : Poly K (n - s)) :
    polySplitAlgEquiv K hs (f ⊗ₜ[K] g) =
      MvPolynomial.rename (Fin.castLE hs) f *
        MvPolynomial.rename (fun j : Fin (n - s) => (⟨s + j.1, by omega⟩ : Fin n)) g := by
  have h1 : ∀ p : Poly K s, polySplitAlgEquiv K hs (p ⊗ₜ[K] 1) =
      MvPolynomial.rename (Fin.castLE hs) p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp [polySplitAlgEquiv]
    | add p₁ p₂ hp₁ hp₂ => rw [TensorProduct.add_tmul, map_add, map_add, hp₁, hp₂]
    | mul_X p₁ i hp₁ =>
      have hmul : (p₁ * X i) ⊗ₜ[K] (1 : Poly K (n - s)) = (p₁ ⊗ₜ[K] 1) * (X i ⊗ₜ[K] 1) := by simp
      rw [hmul, map_mul, map_mul, hp₁]; simp [polySplitAlgEquiv, splitIdxEquiv_inl]
  have h2 : ∀ q : Poly K (n - s), polySplitAlgEquiv K hs (1 ⊗ₜ[K] q) =
      MvPolynomial.rename (fun j : Fin (n - s) => (⟨s + j.1, by omega⟩ : Fin n)) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => simp [polySplitAlgEquiv]
    | add q₁ q₂ hq₁ hq₂ => rw [TensorProduct.tmul_add, map_add, map_add, hq₁, hq₂]
    | mul_X q₁ j hq₁ =>
      have hmul : (1 : Poly K s) ⊗ₜ[K] (q₁ * X j) = (1 ⊗ₜ[K] q₁) * (1 ⊗ₜ[K] X j) := by simp
      rw [hmul, map_mul, map_mul, hq₁]; simp [polySplitAlgEquiv, splitIdxEquiv_inr]
  have hfg : f ⊗ₜ[K] g = (f ⊗ₜ[K] (1 : Poly K (n - s))) * ((1 : Poly K s) ⊗ₜ[K] g) := by simp
  rw [hfg, map_mul, h1, h2]
private noncomputable def idealSCoordsEquiv (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n) :
    idealS K n s ≃ₗ[K] (Fin (n - s) → Poly K n) where
  toFun D j := ((D : maxSubalgebra K n s) : Witt K n) (X ⟨s + j.1, by omega⟩)
  map_add' _ _ := by funext j; simp
  map_smul' _ _ := by funext j; simp
  invFun g :=
    ⟨⟨∑ j : Fin (n - s), g j • (MvPolynomial.pderiv ⟨s + j.1, by omega⟩ : Witt K n),
        (maxSubalgebra K n s).sum_mem fun j _ =>
          smul_pderiv_mem_maxSubalgebra_of_le (by change s ≤ s + j.1; omega) (g j)⟩, by
      rw [mem_idealS_iff]; intro i hi
      change (∑ j : Fin (n - s),
        g j • (MvPolynomial.pderiv ⟨s + j.1, by omega⟩ : Witt K n)) (X i) = 0
      rw [sum_derivation_apply]; refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i ≠ ⟨s + j.1, by omega⟩ := fun h => by
        have : i.1 = s + j.1 := congrArg Fin.val h; omega
      simp [smul_apply, smul_eq_mul, pderiv_X_of_ne hne]⟩
  left_inv D := by
    apply Subtype.ext; apply Subtype.ext; apply MvPolynomial.derivation_ext; intro i
    change (∑ j : Fin (n - s), (((D : maxSubalgebra K n s) : Witt K n) (X ⟨s + j.1, by omega⟩)) •
      (MvPolynomial.pderiv ⟨s + j.1, by omega⟩ : Witt K n)) (X i) =
      ((D : maxSubalgebra K n s) : Witt K n) (X i)
    rw [sum_derivation_apply]
    by_cases hi : i.1 < s
    · rw [(mem_idealS_iff.mp D.2) i hi]; refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i ≠ ⟨s + j.1, by omega⟩ := fun h => by
        have : i.1 = s + j.1 := congrArg Fin.val h; omega
      simp [smul_apply, smul_eq_mul, pderiv_X_of_ne hne]
    · let j₀ : Fin (n - s) := ⟨i.1 - s, by omega⟩
      have hj₀ : (⟨s + j₀.1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j₀]; omega)
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀, smul_apply, smul_eq_mul]
      · intro j _ hjj₀
        have hne : i ≠ ⟨s + j.1, by omega⟩ := fun h =>
          hjj₀ (Fin.ext (by have : i.1 = s + j.1 := congrArg Fin.val h; dsimp [j₀]; omega))
        simp [smul_apply, smul_eq_mul, pderiv_X_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
  right_inv g := by
    funext j; change (∑ k : Fin (n - s),
      g k • (MvPolynomial.pderiv ⟨s + k.1, by omega⟩ : Witt K n)) (X ⟨s + j.1, by omega⟩) = g j
    rw [sum_derivation_apply, Finset.sum_eq_single j]
    · simp [smul_apply, smul_eq_mul]
    · intro k _ hkj
      have hne : (⟨s + j.1, by omega⟩ : Fin n) ≠ ⟨s + k.1, by omega⟩ := fun h =>
        hkj (Fin.ext (by have : s + j.1 = s + k.1 := congrArg Fin.val h; omega))
      simp [smul_apply, smul_eq_mul, pderiv_X_of_ne hne]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim
private noncomputable def tensorToIdealSLin (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n) :
    (Poly K s ⊗[K] Witt K (n - s)) ≃ₗ[K] idealS K n s :=
  (((wittFunEquiv K (n - s)).symm.restrictScalars K).lTensor (Poly K s)).trans
    ((TensorProduct.piRight K K (Poly K s) (fun _ : Fin (n - s) => Poly K (n - s))).trans
      ((LinearEquiv.piCongrRight fun _ => (polySplitAlgEquiv K hs).toLinearEquiv).trans
        (idealSCoordsEquiv K hs).symm))
private lemma tensorToIdealSLin_tmul_X (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n)
    (f : Poly K s) (D : Witt K (n - s)) (j : Fin (n - s)) :
    (((tensorToIdealSLin K hs (f ⊗ₜ[K] D) : idealS K n s) : maxSubalgebra K n s) : Witt K n)
      (X ⟨s + j.1, by omega⟩) = MvPolynomial.rename (Fin.castLE hs) f *
        MvPolynomial.rename (fun k : Fin (n - s) => (⟨s + k.1, by omega⟩ : Fin n)) (D (X j)) := by
  change idealSCoordsEquiv K hs (tensorToIdealSLin K hs (f ⊗ₜ[K] D)) j = _
  dsimp only [tensorToIdealSLin, LinearEquiv.trans_apply]
  rw [(idealSCoordsEquiv K hs).apply_symm_apply]; simp [polySplitAlgEquiv_tmul]
private lemma tensorToIdealSLin_apply_rename_inl {K : Type*} [CommRing K] {n s : ℕ} (hs : s ≤ n)
    (f g : Poly K s) (D : Witt K (n - s)) :
    (((tensorToIdealSLin K hs (f ⊗ₜ[K] D) : idealS K n s) : maxSubalgebra K n s) : Witt K n)
      (MvPolynomial.rename (Fin.castLE hs) g) = 0 :=
  derivation_eq_zero_on_supported
    (mem_idealS_iff.mp (tensorToIdealSLin K hs (f ⊗ₜ[K] D)).2) (rename_castLE_mem_supported hs g)
private lemma tensorToIdealSLin_apply_rename_inr {K : Type*} [CommRing K] {n s : ℕ} (hs : s ≤ n)
    (f : Poly K s) (D : Witt K (n - s)) (g : Poly K (n - s)) :
    (((tensorToIdealSLin K hs (f ⊗ₜ[K] D) : idealS K n s) : maxSubalgebra K n s) : Witt K n)
      (MvPolynomial.rename (fun k : Fin (n - s) => (⟨s + k.1, by omega⟩ : Fin n)) g) =
      MvPolynomial.rename (Fin.castLE hs) f *
        MvPolynomial.rename (fun k : Fin (n - s) => (⟨s + k.1, by omega⟩ : Fin n)) (D g) := by
  let E : Witt K n := ((tensorToIdealSLin K hs (f ⊗ₜ[K] D) : idealS K n s) : maxSubalgebra K n s)
  change E (MvPolynomial.rename (fun k : Fin (n - s) => (⟨s + k.1, by omega⟩ : Fin n)) g) = _
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add g₁ g₂ hg₁ hg₂ => rw [map_add, map_add, map_add, map_add, hg₁, hg₂, mul_add]
  | mul_X g₁ k hg₁ =>
    rw [map_mul, rename_X, E.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, rename_X, hg₁,
      tensorToIdealSLin_tmul_X K hs f D k]; ring
private lemma tensorToIdealSLin_map_lie (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n)
    (x y : Poly K s ⊗[K] Witt K (n - s)) :
    tensorToIdealSLin K hs ⁅x, y⁆ = ⁅tensorToIdealSLin K hs x, tensorToIdealSLin K hs y⁆ := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    rw [LieRing.add_lie x₁ x₂ y, map_add, hx₁, hx₂, map_add, LieRing.add_lie]
  | tmul f₁ D₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      rw [LieRing.lie_add (f₁ ⊗ₜ[K] D₁) y₁ y₂, map_add, hy₁, hy₂, map_add, LieRing.lie_add]
    | tmul f₂ D₂ =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul]
      apply Subtype.ext; apply Subtype.ext; apply MvPolynomial.derivation_ext; intro i
      by_cases hi : i.1 < s
      · have hLHS := (mem_idealS_iff.mp
          (tensorToIdealSLin K hs ((f₁ * f₂) ⊗ₜ[K] ⁅D₁, D₂⁆)).2) i hi
        exact hLHS.trans ((mem_idealS_iff.mp ⁅tensorToIdealSLin K hs (f₁ ⊗ₜ[K] D₁),
          tensorToIdealSLin K hs (f₂ ⊗ₜ[K] D₂)⁆.2) i hi).symm
      · let j : Fin (n - s) := ⟨i.1 - s, by omega⟩
        rw [show i = ⟨s + j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega)]
        let E₁ : Witt K n :=
          ((tensorToIdealSLin K hs (f₁ ⊗ₜ[K] D₁) : idealS K n s) : maxSubalgebra K n s)
        let E₂ : Witt K n :=
          ((tensorToIdealSLin K hs (f₂ ⊗ₜ[K] D₂) : idealS K n s) : maxSubalgebra K n s)
        change (((tensorToIdealSLin K hs ((f₁ * f₂) ⊗ₜ[K] ⁅D₁, D₂⁆) : idealS K n s) :
          maxSubalgebra K n s) : Witt K n) (X ⟨s + j.1, by omega⟩) =
          ⁅E₁, E₂⁆ (X ⟨s + j.1, by omega⟩)
        rw [tensorToIdealSLin_tmul_X K hs (f₁ * f₂) ⁅D₁, D₂⁆ j,
          Derivation.commutator_apply, Derivation.commutator_apply]
        have hE₂X := tensorToIdealSLin_tmul_X K hs f₂ D₂ j
        have hE₁X := tensorToIdealSLin_tmul_X K hs f₁ D₁ j
        change E₂ (X ⟨s + j.1, by omega⟩) = _ at hE₂X
        change E₁ (X ⟨s + j.1, by omega⟩) = _ at hE₁X
        rw [hE₂X, hE₁X, E₁.leibniz, E₂.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, tensorToIdealSLin_apply_rename_inl hs f₁ f₂ D₁,
          tensorToIdealSLin_apply_rename_inl hs f₂ f₁ D₂,
          tensorToIdealSLin_apply_rename_inr hs f₁ D₁ (D₂ (X j)),
          tensorToIdealSLin_apply_rename_inr hs f₂ D₂ (D₁ (X j)), map_mul, map_sub]; ring

/-- For $s \le n$, the ideal $I_s \trianglelefteq m_s(K)$ is isomorphic as a $K$-Lie algebra
to $P_s \otimes_K W_{n-s}(K)$. -/
noncomputable def idealSEquivTensor (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n) :
    idealS K n s ≃ₗ⁅K⁆ (Poly K s ⊗[K] Witt K (n - s)) :=
  ({ toLinearMap := (tensorToIdealSLin K hs).toLinearMap, invFun := (tensorToIdealSLin K hs).symm
     left_inv := (tensorToIdealSLin K hs).left_inv
     right_inv := (tensorToIdealSLin K hs).right_inv
     map_lie' := fun {x y} => tensorToIdealSLin_map_lie K hs x y } :
    (Poly K s ⊗[K] Witt K (n - s)) ≃ₗ⁅K⁆ idealS K n s).symm

/-- Action of `(idealSEquivTensor K hs).symm` on pure tensors $f \otimes D$ evaluated at
$x_{s + j}$. -/
theorem idealSEquivTensor_symm_tmul_X (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n)
    (f : Poly K s) (D : Witt K (n - s)) (j : Fin (n - s)) :
    ((((idealSEquivTensor K hs).symm (f ⊗ₜ[K] D) : idealS K n s) :
      maxSubalgebra K n s) : Witt K n) (X ⟨s + j.1, by omega⟩) =
      MvPolynomial.rename (Fin.castLE hs) f *
        MvPolynomial.rename (fun k : Fin (n - s) => (⟨s + k.1, by omega⟩ : Fin n)) (D (X j)) :=
  tensorToIdealSLin_tmul_X K hs f D j
private noncomputable def evalFirstPoly (K : Type*) [CommRing K] (n s : ℕ) :
    Poly K n →ₐ[K] Poly K s :=
  MvPolynomial.aeval fun j : Fin n => if hj : j.1 < s then X ⟨j.1, hj⟩ else 0
private lemma evalFirstPoly_rename_castLE {K : Type*} [CommRing K] {n s : ℕ} (hs : s ≤ n)
    (g : Poly K s) : evalFirstPoly K n s (MvPolynomial.rename (Fin.castLE hs) g) = g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [evalFirstPoly]
  | add g₁ g₂ hg₁ hg₂ => rw [map_add, map_add, hg₁, hg₂]
  | mul_X g₁ i hg₁ => rw [map_mul, rename_X, map_mul, hg₁]; simp [evalFirstPoly, i.isLt]
private lemma rename_castLE_evalFirstPoly_of_supported {K : Type*} [CommRing K] {n s : ℕ}
    (hs : s ≤ n) {f : Poly K n} (hf : f ∈ MvPolynomial.supported K {j : Fin n | j.1 < s}) :
    MvPolynomial.rename (Fin.castLE hs) (evalFirstPoly K n s f) = f := by
  rw [MvPolynomial.supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => rcases hx with ⟨j, hj, rfl⟩; have hj' : j.1 < s := hj; simp [evalFirstPoly, hj']
  | algebraMap r => simp [evalFirstPoly]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
private noncomputable def projWittS (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n) :
    maxSubalgebra K n s →ₗ⁅K⁆ Witt K s where
  toFun D := wittFunEquiv K s fun i : Fin s =>
    evalFirstPoly K n s ((D : Witt K n) (X (Fin.castLE hs i)))
  map_add' _ _ := by apply MvPolynomial.derivation_ext; intro i; simp
  map_smul' _ _ := by apply MvPolynomial.derivation_ext; intro i; simp
  map_lie' {D₁ D₂} := by
    have happly : ∀ (D : maxSubalgebra K n s) (g : Poly K s),
        wittFunEquiv K s (fun i : Fin s =>
          evalFirstPoly K n s ((D : Witt K n) (X (Fin.castLE hs i)))) g =
          evalFirstPoly K n s ((D : Witt K n) (MvPolynomial.rename (Fin.castLE hs) g)) := by
      intro D g; induction g using MvPolynomial.induction_on with
      | C a => simp [evalFirstPoly]
      | add g₁ g₂ hg₁ hg₂ => rw [map_add, map_add, map_add, map_add, hg₁, hg₂]
      | mul_X g₁ i hg₁ =>
        rw [Derivation.leibniz, map_mul, rename_X, (D : Witt K n).leibniz, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          evalFirstPoly_rename_castLE hs g₁, wittFunEquiv_apply, hg₁]
        simp [evalFirstPoly, i.isLt]
    apply MvPolynomial.derivation_ext; intro i
    rw [wittFunEquiv_apply, Derivation.commutator_apply, happly D₁, wittFunEquiv_apply,
      rename_castLE_evalFirstPoly_of_supported hs ((mem_maxSubalgebra_iff.mp D₂.2) _ i.isLt),
      happly D₂, wittFunEquiv_apply,
      rename_castLE_evalFirstPoly_of_supported hs ((mem_maxSubalgebra_iff.mp D₁.2) _ i.isLt),
      LieSubalgebra.coe_bracket, Derivation.commutator_apply, map_sub]
private lemma projWittS_surjective (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n) :
    Function.Surjective (projWittS K hs) := by
  intro E
  let D₀ : Witt K n := ∑ i : Fin s, MvPolynomial.rename (Fin.castLE hs) (E (X i)) •
    (MvPolynomial.pderiv (Fin.castLE hs i) : Witt K n)
  have hD₀_mem : D₀ ∈ maxSubalgebra K n s := (maxSubalgebra K n s).sum_mem fun i _ =>
    smul_pderiv_mem_maxSubalgebra_of_supported (Fin.castLE hs i)
      (rename_castLE_mem_supported hs (E (X i)))
  refine ⟨⟨D₀, hD₀_mem⟩, ?_⟩; apply MvPolynomial.derivation_ext; intro i
  change wittFunEquiv K s (fun k : Fin s =>
    evalFirstPoly K n s (D₀ (X (Fin.castLE hs k)))) (X i) = E (X i)
  rw [wittFunEquiv_apply]
  have hD₀i : D₀ (X (Fin.castLE hs i)) = MvPolynomial.rename (Fin.castLE hs) (E (X i)) := by
    dsimp [D₀]; rw [sum_derivation_apply, Finset.sum_eq_single i]
    · simp [smul_apply, smul_eq_mul]
    · intro k _ hki
      have hne : Fin.castLE hs i ≠ Fin.castLE hs k :=
        fun h => hki (Fin.ext (congrArg Fin.val h).symm)
      simp [smul_apply, smul_eq_mul, pderiv_X_of_ne hne]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  rw [hD₀i, evalFirstPoly_rename_castLE hs]
private lemma projWittS_ker (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n) :
    (projWittS K hs).ker = idealS K n s := by
  ext D; rw [LieHom.mem_ker, mem_idealS_iff]; refine ⟨fun h0 j hj => ?_, fun hvan => ?_⟩
  · let i : Fin s := ⟨j.1, hj⟩
    have hval : projWittS K hs D (X i) = 0 := by rw [h0, zero_apply]
    change wittFunEquiv K s _ (X i) = 0 at hval
    rw [wittFunEquiv_apply, show Fin.castLE hs i = j from Fin.ext rfl] at hval
    have hren := rename_castLE_evalFirstPoly_of_supported hs ((mem_maxSubalgebra_iff.mp D.2) j hj)
    rw [hval, map_zero] at hren; exact hren.symm
  · apply MvPolynomial.derivation_ext; intro i; change wittFunEquiv K s _ (X i) = 0
    rw [wittFunEquiv_apply, hvan (Fin.castLE hs i) i.isLt, map_zero]

/-- For $s \le n$, the quotient Lie algebra $m_s(K) / I_s$ is isomorphic to the Witt Lie
algebra $W_s(K)$. -/
noncomputable def maxSubalgebraQuotEquivWitt (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n) :
    (maxSubalgebra K n s ⧸ idealS K n s) ≃ₗ⁅K⁆ Witt K s := by
  let f := projWittS K hs
  let eLin : (maxSubalgebra K n s ⧸ idealS K n s) ≃ₗ[K] Witt K s :=
    (Submodule.quotEquivOfEq (idealS K n s).toSubmodule f.ker.toSubmodule
      (congrArg LieSubmodule.toSubmodule (projWittS_ker K hs).symm)).trans
      (f.toLinearMap.quotKerEquivOfSurjective (projWittS_surjective K hs))
  exact
    { toLinearMap := eLin.toLinearMap, invFun := eLin.symm
      left_inv := eLin.left_inv, right_inv := eLin.right_inv
      map_lie' := fun {x y} => by
        induction x using Submodule.Quotient.induction_on with | _ a =>
        induction y using Submodule.Quotient.induction_on with | _ b =>
        change eLin ⁅LieSubmodule.Quotient.mk a, LieSubmodule.Quotient.mk b⁆ =
          ⁅eLin (LieSubmodule.Quotient.mk a), eLin (LieSubmodule.Quotient.mk b)⁆
        have heval : ∀ z : maxSubalgebra K n s,
            eLin (LieSubmodule.Quotient.mk (N := idealS K n s) z) = f z := fun z =>
          LinearMap.quotKerEquivOfSurjective_apply_mk f.toLinearMap (projWittS_surjective K hs) z
        rw [← LieSubmodule.Quotient.mk_bracket, heval, heval, heval, f.map_lie] }
/-- Evaluating `maxSubalgebraQuotEquivWitt` on `Submodule.Quotient.mk D` at $x_i$ ($i < s$). -/
@[simp] theorem maxSubalgebraQuotEquivWitt_mk_X (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n)
    (D : maxSubalgebra K n s) (i : Fin s) :
    maxSubalgebraQuotEquivWitt K hs (Submodule.Quotient.mk D) (X i) =
      MvPolynomial.aeval (fun j : Fin n => if hj : j.1 < s then X ⟨j.1, hj⟩ else 0)
        ((D : Witt K n) (X (Fin.castLE hs i))) := by
  change (projWittS K hs).toLinearMap.quotKerEquivOfSurjective
    (projWittS_surjective K hs) (Submodule.Quotient.mk D) (X i) = _
  rw [LinearMap.quotKerEquivOfSurjective_apply_mk]; exact wittFunEquiv_apply _ i
/-- Evaluating `maxSubalgebraQuotEquivWitt` on `(idealS K n s).mkQ D` at $x_i$ ($i < s$). -/
theorem maxSubalgebraQuotEquivWitt_mkQ_X (K : Type*) [CommRing K] {n s : ℕ} (hs : s ≤ n)
    (D : maxSubalgebra K n s) (i : Fin s) :
    maxSubalgebraQuotEquivWitt K hs ((idealS K n s).mkQ D) (X i) =
      MvPolynomial.aeval (fun j : Fin n => if hj : j.1 < s then X ⟨j.1, hj⟩ else 0)
        ((D : Witt K n) (X (Fin.castLE hs i))) := by simp
end IdealAndQuotientDecompositions

section IdealUniquenessAndNonIsomorphism

private def lieHomRangeRestrict {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ⁅R⁆ L₂) : L₁ →ₗ⁅R⁆ f.range where
  toFun x := ⟨f x, f.mem_range_self x⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smul f _ _)
  map_lie' {_ _} := Subtype.ext (f.map_lie _ _)
private lemma lieHomRangeRestrict_surjective {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁]
    [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ⁅R⁆ L₂) :
    Function.Surjective (lieHomRangeRestrict f) := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
private lemma exists_mem_lieIdeal_ne_zero {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {J : LieIdeal R L} (hJ : J ≠ ⊥) : ∃ x ∈ J, x ≠ 0 := by
  by_contra hnone; push Not at hnone; apply hJ; ext x
  simp only [LieSubmodule.mem_bot]; exact ⟨fun hx => hnone x hx, fun hx => hx ▸ J.zero_mem⟩

variable {K : Type*} [Field K] [CharZero K]

/-- For $1 \le s \le n$ over a characteristic-zero field $K$, $I_s$ is a maximal Lie ideal of
$m_s(K)$. -/
theorem idealS_isCoatom {n s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ n) : IsCoatom (idealS K n s) := by
  let q : maxSubalgebra K n s →ₗ⁅K⁆ Witt K s :=
    (maxSubalgebraQuotEquivWitt K hs₂).toLieHom.comp (idealS K n s).mkQ
  have hq_surj : Function.Surjective q :=
    (maxSubalgebraQuotEquivWitt K hs₂).surjective.comp (idealS K n s).surjective_mkQ
  have hq_ker : ∀ x : maxSubalgebra K n s, q x = 0 ↔ x ∈ idealS K n s := fun x => by
    change (maxSubalgebraQuotEquivWitt K hs₂).toLinearEquiv ((idealS K n s).mkQ x) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, LieIdeal.mkQ_eq_zero]
  refine ⟨?_, fun J hlt => ?_⟩
  · intro htop; obtain ⟨x, hx⟩ := hq_surj (MvPolynomial.pderiv ⟨0, hs₁⟩ : Witt K s)
    have h0 : (MvPolynomial.pderiv ⟨0, hs₁⟩ : Witt K s) = 0 := by
      rw [← hx, (hq_ker x).mpr (htop ▸ trivial)]
    have h1 := congrArg (fun E : Witt K s => E (X ⟨0, hs₁⟩)) h0
    simp only [pderiv_X_self, zero_apply, one_ne_zero] at h1
  · obtain ⟨x₀, hx₀J, hx₀not⟩ : ∃ x₀ ∈ J, x₀ ∉ idealS K n s :=
      Set.not_subset.mp fun hsub => hlt.not_ge hsub
    let KJ : LieIdeal K (Witt K s) :=
      { carrier := {y | ∃ x ∈ J, q x = y}, zero_mem' := ⟨0, J.zero_mem, map_zero q⟩
        add_mem' := fun ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ =>
          ⟨x₁ + x₂, J.add_mem hx₁ hx₂, by rw [map_add, h₁, h₂]⟩
        smul_mem' := fun c _ ⟨x, hx, h⟩ => ⟨c • x, J.smul_mem c hx, by rw [map_smul, h]⟩
        lie_mem := fun {w _} ⟨x, hx, h⟩ => by
          obtain ⟨u, rfl⟩ := hq_surj w; exact ⟨⁅u, x⁆, J.lie_mem hx, by rw [q.map_lie, h]⟩ }
    have hKJ_ne_bot : KJ ≠ ⊥ := fun hbot => by
      have hmem : q x₀ ∈ KJ := ⟨x₀, hx₀J, rfl⟩
      rw [hbot, LieSubmodule.mem_bot, hq_ker] at hmem; exact hx₀not hmem
    have hKJ_top : KJ = ⊤ :=
      ((isSimple_witt (K := K) hs₁).eq_bot_or_eq_top KJ).resolve_left hKJ_ne_bot
    rw [eq_top_iff]; intro z _; obtain ⟨x, hxJ, hqx⟩ : q z ∈ KJ := hKJ_top ▸ trivial
    have hdiff : z - x ∈ idealS K n s := by rw [← hq_ker, map_sub, hqx, sub_self]
    simpa [sub_add_cancel] using J.add_mem (hlt.le hdiff) hxJ

/-- Any Lie ideal $J \trianglelefteq m_s(K)$ intersecting $I_s$ nontrivially contains $I_s$
(so $I_s$ is a minimal ideal of $m_s(K)$ when $s < n$). -/
theorem idealS_le_of_inf_ne_bot {n s : ℕ} {J : LieIdeal K (maxSubalgebra K n s)}
    (hJ : J ⊓ idealS K n s ≠ ⊥) : idealS K n s ≤ J := by
  let J₀ : LieIdeal K (maxSubalgebra K n s) := J ⊓ idealS K n s
  obtain ⟨D₀, hD₀, hD₀_ne⟩ := exists_mem_lieIdeal_ne_zero hJ
  have hind : ∀ (m : ℕ) (D : maxSubalgebra K n s), D ∈ J₀ → D ≠ 0 →
      (∑ i : Fin n, ((D : Witt K n) (X i)).totalDegree) ≤ m →
      ∃ (c : Fin n → K) (k : Fin n) (Dbar : maxSubalgebra K n s), s ≤ k.1 ∧ c k ≠ 0 ∧ Dbar ∈ J₀ ∧
        (Dbar : Witt K n) =
          ∑ i : Fin n, (C (c i) : Poly K n) • (MvPolynomial.pderiv i : Witt K n) := by
    intro m; induction m with
    | zero =>
      intro D hDJ hDne hdeg0
      have hi0 : ∀ i : Fin n, ((D : Witt K n) (X i)).totalDegree = 0 := fun i => by
        have hle := Finset.single_le_sum
          (fun j _ => Nat.zero_le ((D : Witt K n) (X j)).totalDegree) (Finset.mem_univ i)
        omega
      let c : Fin n → K := fun i => ((D : Witt K n) (X i)).coeff 0
      have hc_eq : ∀ i : Fin n, (D : Witt K n) (X i) = C (c i) :=
        fun i => totalDegree_eq_zero_iff_eq_C.mp (hi0 i)
      obtain ⟨k, hck⟩ : ∃ k : Fin n, c k ≠ 0 := by
        by_contra hnone; push Not at hnone; apply hDne; apply Subtype.ext
        apply MvPolynomial.derivation_ext; intro i
        rw [hc_eq i, hnone i, map_zero, ZeroMemClass.coe_zero, zero_apply]
      have hsk : s ≤ k.1 := by
        by_contra hlt; have hvan := (mem_idealS_iff.mp hDJ.2) k (not_le.mp hlt)
        rw [hc_eq k] at hvan; exact hck (C_eq_zero_imp hvan)
      refine ⟨c, k, D, hsk, hck, hDJ, ?_⟩; conv_lhs => rw [← sum_smul_pderiv (D : Witt K n)]
      exact Finset.sum_congr rfl fun i _ => by rw [hc_eq i]
    | succ m ih =>
      intro D hDJ hDne hdeg
      by_cases hsum0 : (∑ i : Fin n, ((D : Witt K n) (X i)).totalDegree) = 0
      · exact ih D hDJ hDne (hsum0 ▸ Nat.zero_le m)
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, 0 < ((D : Witt K n) (X i₀)).totalDegree := by
          by_contra hnone; push Not at hnone; apply hsum0
          exact Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hnone i)
        have hvars : ((D : Witt K n) (X i₀)).vars.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [vars_eq_empty_iff_eq_C.mp hempty, totalDegree_C] at hi₀; exact Nat.lt_irrefl 0 hi₀
        obtain ⟨r, hr⟩ := hvars
        have hpne : MvPolynomial.pderiv r ((D : Witt K n) (X i₀)) ≠ 0 :=
          fun h0 => (pderiv_eq_zero_iff_notMem_vars.mp h0) hr
        let P_r : maxSubalgebra K n s :=
          ⟨(MvPolynomial.pderiv r : Witt K n), pderiv_mem_maxSubalgebra r⟩
        let D' : maxSubalgebra K n s := ⁅P_r, D⁆
        have hD'X : ∀ i : Fin n,
            (D' : Witt K n) (X i) = MvPolynomial.pderiv r ((D : Witt K n) (X i)) :=
          fun i => bracket_pderiv_left_X r i (D : Witt K n)
        have hD'ne : D' ≠ 0 :=
          fun h0 => hpne (by rw [← hD'X i₀, h0, ZeroMemClass.coe_zero, zero_apply])
        have hsum_lt : (∑ i : Fin n, ((D' : Witt K n) (X i)).totalDegree) <
            ∑ i : Fin n, ((D : Witt K n) (X i)).totalDegree :=
          Finset.sum_lt_sum (fun i _ => by rw [hD'X i]; exact totalDegree_pderiv_le r _)
            ⟨i₀, Finset.mem_univ i₀, by rw [hD'X i₀]; exact totalDegree_pderiv_lt hpne⟩
        exact ih D' (J₀.lie_mem hDJ) hD'ne (Nat.lt_succ_iff.mp (hsum_lt.trans_le hdeg))
  obtain ⟨c, k, Dbar, hsk, hck, hDbarJ₀, hDbar_eq⟩ :=
    hind (∑ i : Fin n, ((D₀ : Witt K n) (X i)).totalDegree) D₀ hD₀ hD₀_ne le_rfl
  have hDbarX : ∀ i : Fin n, (Dbar : Witt K n) (X i) = C (c i) := fun i => by
    classical rw [hDbar_eq, sum_derivation_apply]
    simp [smul_apply, smul_eq_mul, pderiv_X, Pi.single_apply]
  let P_k : maxSubalgebra K n s :=
    ⟨(MvPolynomial.pderiv k : Witt K n), pderiv_mem_maxSubalgebra k⟩
  have hPkJ : P_k ∈ J := by
    let Y : maxSubalgebra K n s :=
      ⟨((c k)⁻¹ : K) • ((X k : Poly K n) • (MvPolynomial.pderiv k : Witt K n)),
        (maxSubalgebra K n s).smul_mem _ (smul_pderiv_mem_maxSubalgebra_of_le hsk (X k))⟩
    have hbrJ : ⁅Dbar, Y⁆ ∈ J := by
      rw [← lie_skew Dbar Y]; exact J.neg_mem (J.lie_mem (x := Y) hDbarJ₀.1)
    have hbr_eq : ⁅Dbar, Y⁆ = P_k := by
      apply Subtype.ext; change ⁅(Dbar : Witt K n),
        ((c k)⁻¹ : K) • ((X k : Poly K n) • (MvPolynomial.pderiv k : Witt K n))⁆ = pderiv k
      rw [lie_smul (R := K) (L := Witt K n) (M := Witt K n)]
      have hcomm : ⁅(Dbar : Witt K n), (MvPolynomial.pderiv k : Witt K n)⁆ = 0 := by
        apply MvPolynomial.derivation_ext; intro j
        rw [← lie_skew (Dbar : Witt K n) (MvPolynomial.pderiv k : Witt K n), neg_apply,
          bracket_pderiv_left_X, hDbarX j, pderiv_C, neg_zero, zero_apply]
      have h1 := bracket_smul_smul (1 : Poly K n) (X k) (Dbar : Witt K n) (MvPolynomial.pderiv k)
      rw [one_smul, one_mul, one_mul, Derivation.map_one_eq_zero, mul_zero, zero_smul,
        sub_zero, hcomm, smul_zero, add_zero, hDbarX k] at h1
      rw [h1]; apply MvPolynomial.derivation_ext; intro j
      simp only [smul_apply, smul_eq_mul, smul_eq_C_mul, ← mul_assoc, ← C_mul]
      rw [inv_mul_cancel₀ hck, C_1, one_mul]
    rwa [hbr_eq] at hbrJ
  have hsmulJ : ∀ (f : Poly K n) (j : Fin n) (hj : s ≤ j.1),
      (⟨f • (MvPolynomial.pderiv j : Witt K n),
        smul_pderiv_mem_maxSubalgebra_of_le hj f⟩ : maxSubalgebra K n s) ∈ J := by
    intro f j hj
    let Q : maxSubalgebra K n s :=
      ⟨(polyIntegral k f) • (MvPolynomial.pderiv j : Witt K n),
        smul_pderiv_mem_maxSubalgebra_of_le hj _⟩
    have hbrJ : ⁅P_k, Q⁆ ∈ J := by rw [← lie_skew P_k Q]; exact J.neg_mem (J.lie_mem hPkJ)
    have hbr_eq : ⁅P_k, Q⁆ =
        ⟨f • (MvPolynomial.pderiv j : Witt K n), smul_pderiv_mem_maxSubalgebra_of_le hj f⟩ := by
      apply Subtype.ext; change ⁅(MvPolynomial.pderiv k : Witt K n),
        (polyIntegral k f) • (MvPolynomial.pderiv j : Witt K n)⁆ = f • pderiv j
      have h := bracket_smul_pderiv 1 (polyIntegral k f) k j
      rwa [one_smul, one_mul, pderiv_polyIntegral, Derivation.map_one_eq_zero, mul_zero,
        zero_smul, sub_zero] at h
    rwa [hbr_eq] at hbrJ
  intro E hE; obtain ⟨g, hg⟩ := mem_idealS_iff_exists_sum.mp hE
  let idx := Finset.univ.filter (fun j : Fin n => s ≤ j.1)
  have hE_eq : E = ∑ j ∈ idx.attach,
      (⟨g j.1 • (MvPolynomial.pderiv j.1 : Witt K n),
        smul_pderiv_mem_maxSubalgebra_of_le (Finset.mem_filter.mp j.2).2 (g j.1)⟩ :
          maxSubalgebra K n s) := by
    apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum, hg]
    exact (Finset.sum_attach idx fun j => g j • (MvPolynomial.pderiv j : Witt K n)).symm
  rw [hE_eq]; exact J.sum_mem fun j _ => hsmulJ (g j.1) j.1 (Finset.mem_filter.mp j.2).2
private lemma derivedLength_idealS_subalgebra_le {n s : ℕ} (hs : s ≤ n)
    (L : LieSubalgebra K (idealS K n s)) [LieAlgebra.IsSolvable L] :
    LieAlgebra.derivedLength K L ≤ 2 * (n - s) := by
  let g : L →ₗ⁅K⁆ Witt K n := ((maxSubalgebra K n s).incl.comp (idealS K n s).incl).comp L.incl
  have hg : Function.Injective g :=
    (Subtype.val_injective.comp Subtype.val_injective).comp Subtype.val_injective
  have hg_inj : Function.Injective (lieHomRangeRestrict g) :=
    fun _ _ h => hg (congrArg (Subtype.val : g.range → Witt K n) h)
  have : LieAlgebra.IsSolvable g.range := (lieHomRangeRestrict_surjective g).lieAlgebra_isSolvable
  have hvan : ∀ D ∈ g.range, ∀ i : Fin n, i.1 < s → (D : Witt K n) (X i) = 0 := by
    rintro _ ⟨y, rfl⟩ i hi; exact (mem_idealS_iff.mp y.1.2) i hi
  exact (derivedLength_le_of_lieHom_injective (lieHomRangeRestrict g) hg_inj).trans
    (derivedLength_le_two_mul_sub_of_vanish hs g.range hvan)

/-- For $1 \le s < n$ over a characteristic-zero field $K$, $I_s$ is the unique nontrivial Lie
ideal of $m_s(K)$. -/
theorem idealS_unique_nontrivial {n s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s < n) :
    idealS K n s ≠ ⊥ ∧ idealS K n s ≠ ⊤ ∧
      ∀ J : LieIdeal K (maxSubalgebra K n s), J ≠ ⊥ → J ≠ ⊤ → J = idealS K n s := by
  have hcoatom := idealS_isCoatom (K := K) hs₁ hs₂.le
  have hne_bot : idealS K n s ≠ ⊥ := by
    intro hbot
    let P_s : maxSubalgebra K n s :=
      ⟨(MvPolynomial.pderiv ⟨s, hs₂⟩ : Witt K n), pderiv_mem_maxSubalgebra ⟨s, hs₂⟩⟩
    have hmem : P_s ∈ idealS K n s := by
      rw [mem_idealS_iff]; intro i hi
      exact pderiv_X_of_ne fun h => by have hval : i.1 = s := congrArg Fin.val h; omega
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have h1 := congrArg (fun E : maxSubalgebra K n s => (E : Witt K n) (X ⟨s, hs₂⟩)) hmem
    simp only [P_s, pderiv_X_self, ZeroMemClass.coe_zero, zero_apply, one_ne_zero] at h1
  refine ⟨hne_bot, hcoatom.1, fun J hJ_bot hJ_top => ?_⟩
  by_cases hinf : J ⊓ idealS K n s ≠ ⊥
  · rcases eq_or_lt_of_le (idealS_le_of_inf_ne_bot hinf) with rfl | hlt
    · rfl
    · exact (hJ_top (hcoatom.2 J hlt)).elim
  · push Not at hinf
    obtain ⟨x₀, hx₀J, hx₀_ne⟩ := exists_mem_lieIdeal_ne_zero hJ_bot
    have hx₀_not : x₀ ∉ idealS K n s := fun hx₀I => by
      have hx₀_inf : x₀ ∈ J ⊓ idealS K n s := ⟨hx₀J, hx₀I⟩
      rw [hinf, LieSubmodule.mem_bot] at hx₀_inf; exact hx₀_ne hx₀_inf
    have hsup_top : J ⊔ idealS K n s = ⊤ := hcoatom.2 (J ⊔ idealS K n s)
      (lt_of_le_of_ne le_sup_right fun heq =>
        hx₀_not (heq ▸ (le_sup_left : J ≤ J ⊔ idealS K n s) hx₀J))
    let resJ : idealS K n s →ₗ⁅K⁆ (maxSubalgebra K n s ⧸ J) := J.mkQ.comp (idealS K n s).incl
    have hresJ_inj : Function.Injective resJ := by
      intro a b hab
      have hsub : J.mkQ (a - b : idealS K n s).1 = 0 := by
        change resJ (a - b) = 0; rw [map_sub, hab, sub_self]
      rw [LieIdeal.mkQ_eq_zero] at hsub
      have hmem_inf : (a - b : idealS K n s).1 ∈ J ⊓ idealS K n s :=
        ⟨hsub, (a - b : idealS K n s).2⟩
      rw [hinf, LieSubmodule.mem_bot] at hmem_inf; exact sub_eq_zero.mp (Subtype.ext hmem_inf)
    have hresJ_surj : Function.Surjective resJ := by
      intro q; obtain ⟨z, rfl⟩ := J.surjective_mkQ q
      have hz : z ∈ (J ⊔ idealS K n s).toSubmodule := by rw [hsup_top]; trivial
      rw [LieSubmodule.sup_toSubmodule] at hz
      obtain ⟨a, haJ, b, hbI, rfl⟩ := Submodule.mem_sup.mp hz
      have ha0 : J.mkQ a = 0 := by rwa [LieIdeal.mkQ_eq_zero]
      refine ⟨⟨b, hbI⟩, ?_⟩; change J.mkQ b = J.mkQ (a + b); rw [map_add, ha0, zero_add]
    let linJ := LinearEquiv.ofBijective resJ.toLinearMap ⟨hresJ_inj, hresJ_surj⟩
    let eJ : (maxSubalgebra K n s ⧸ J) ≃ₗ⁅K⁆ idealS K n s :=
      ({ toLinearMap := linJ.toLinearMap, invFun := linJ.symm
         left_inv := linJ.left_inv, right_inv := linJ.right_inv
         map_lie' := fun {x y} => resJ.map_lie x y } :
        idealS K n s ≃ₗ⁅K⁆ (maxSubalgebra K n s ⧸ J)).symm
    let ιM : martelloSubalgebra K n →ₗ⁅K⁆ maxSubalgebra K n s :=
      LieSubalgebra.inclusion (martelloSubalgebra_le_maxSubalgebra K n s)
    let f₁ : martelloSubalgebra K n →ₗ⁅K⁆ Witt K s :=
      ((maxSubalgebraQuotEquivWitt K hs₂.le).toLieHom.comp (idealS K n s).mkQ).comp ιM
    let f₂ : martelloSubalgebra K n →ₗ⁅K⁆ idealS K n s := (eJ.toLieHom.comp J.mkQ).comp ιM
    have hpair_inj : ∀ x : martelloSubalgebra K n, f₁ x = 0 → f₂ x = 0 → x = 0 := by
      intro x hf₁ hf₂
      have hm₁ : ιM x ∈ idealS K n s := by
        change (maxSubalgebraQuotEquivWitt K hs₂.le).toLinearEquiv
          ((idealS K n s).mkQ (ιM x)) = 0 at hf₁
        rwa [LinearEquiv.map_eq_zero_iff, LieIdeal.mkQ_eq_zero] at hf₁
      have hm₂ : ιM x ∈ J := by
        change eJ.toLinearEquiv (J.mkQ (ιM x)) = 0 at hf₂
        rwa [LinearEquiv.map_eq_zero_iff, LieIdeal.mkQ_eq_zero] at hf₂
      have hminf : ιM x ∈ J ⊓ idealS K n s := ⟨hm₂, hm₁⟩
      rw [hinf, LieSubmodule.mem_bot] at hminf; exact LieSubalgebra.inclusion_injective _ hminf
    have : LieAlgebra.IsSolvable (martelloSubalgebra K n) := martelloSubalgebra_isSolvable
    have : LieAlgebra.IsSolvable f₁.range :=
      (lieHomRangeRestrict_surjective f₁).lieAlgebra_isSolvable
    have : LieAlgebra.IsSolvable f₂.range :=
      (lieHomRangeRestrict_surjective f₂).lieAlgebra_isSolvable
    have hdl₁ := derivedLength_le_two_mul_of_isSolvable_witt f₁.range
    have hdl₂ := derivedLength_idealS_subalgebra_le hs₂.le f₂.range
    let N : ℕ := max (2 * s) (2 * (n - s))
    have hdsM : LieAlgebra.derivedSeries K (martelloSubalgebra K n) N = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [LieSubmodule.mem_bot]
      have hx₁ : lieHomRangeRestrict f₁ x ∈ LieAlgebra.derivedSeries K f₁.range N :=
        LieIdeal.derivedSeries_map_le N (LieIdeal.mem_map hx)
      rw [derivedSeries_eq_bot_of_le_derivedLength (hdl₁.trans (le_max_left _ _)),
        LieSubmodule.mem_bot] at hx₁
      have hx₂ : lieHomRangeRestrict f₂ x ∈ LieAlgebra.derivedSeries K f₂.range N :=
        LieIdeal.derivedSeries_map_le N (LieIdeal.mem_map hx)
      rw [derivedSeries_eq_bot_of_le_derivedLength (hdl₂.trans (le_max_right _ _)),
        LieSubmodule.mem_bot] at hx₂
      exact hpair_inj x (congrArg Subtype.val hx₁) (congrArg Subtype.val hx₂)
    have hdlM_le := (derivedLength_le_iff_derivedSeries_eq_bot N).mpr hdsM
    rw [derivedLength_martelloSubalgebra] at hdlM_le; dsimp [N] at hdlM_le; omega
private lemma two_mul_sub_le_of_idealS_equiv {n s t : ℕ} (hs : s ≤ n) (ht : t ≤ n)
    (e : idealS K n s ≃ₗ⁅K⁆ idealS K n t) : 2 * (n - s) ≤ 2 * (n - t) := by
  let embS : martelloTail K n s →ₗ⁅K⁆ idealS K n s :=
    { toFun := fun D =>
        ⟨⟨(D.1 : Witt K n), martelloSubalgebra_le_maxSubalgebra K n s D.1.2⟩,
          fun i hi => martelloTail_vanish s D.2 hi⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, map_lie' := fun {_ _} => rfl }
  let ψ : martelloTail K n s →ₗ⁅K⁆ idealS K n t := e.toLieHom.comp embS
  have hψ_inj : Function.Injective ψ := fun a b hab =>
    Subtype.ext (Subtype.ext (congrArg
      (fun z : idealS K n s => ((z : maxSubalgebra K n s) : Witt K n)) (e.injective hab)))
  have : LieAlgebra.IsSolvable (martelloTail K n s) := martelloTail_isSolvable s
  have : LieAlgebra.IsSolvable ψ.range := (lieHomRangeRestrict_surjective ψ).lieAlgebra_isSolvable
  have hg_inj : Function.Injective (lieHomRangeRestrict ψ) :=
    fun _ _ h => hψ_inj (congrArg Subtype.val h)
  have h1 := derivedLength_le_of_lieHom_injective (lieHomRangeRestrict ψ) hg_inj
  rw [derivedLength_martelloTail hs] at h1
  exact h1.trans (derivedLength_idealS_subalgebra_le ht ψ.range)

/-- For $1 \le s, t < n$ with $s \ne t$ over a characteristic-zero field $K$, the maximal Lie
subalgebras $m_s(K)$ and $m_t(K)$ are non-isomorphic. -/
theorem isEmpty_lieEquiv_maxSubalgebra_of_ne {n s t : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s < n) (ht₁ : 1 ≤ t) (ht₂ : t < n) (hst : s ≠ t) :
    IsEmpty (maxSubalgebra K n s ≃ₗ⁅K⁆ maxSubalgebra K n t) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨_, _, huniq_s⟩ := idealS_unique_nontrivial (K := K) hs₁ hs₂
  obtain ⟨ht_bot, ht_top, _⟩ := idealS_unique_nontrivial (K := K) ht₁ ht₂
  let J : LieIdeal K (maxSubalgebra K n s) := (idealS K n t).comap φ.toLieHom
  have hJ_bot : J ≠ ⊥ := by
    intro hbot; apply ht_bot; rw [eq_bot_iff]; intro y hy; rw [LieSubmodule.mem_bot]
    have hmem : φ.symm y ∈ J := by change φ (φ.symm y) ∈ idealS K n t; simp [hy]
    rw [hbot, LieSubmodule.mem_bot] at hmem; simpa [hmem] using (φ.apply_symm_apply y).symm
  have hJ_top : J ≠ ⊤ := by
    intro htop; apply ht_top; rw [eq_top_iff]; intro y _
    have hmem : φ.symm y ∈ J := htop ▸ trivial
    change φ (φ.symm y) ∈ idealS K n t at hmem; simpa using hmem
  have hJ_eq : J = idealS K n s := huniq_s J hJ_bot hJ_top
  have hmem_iff : ∀ x : maxSubalgebra K n s, x ∈ idealS K n s ↔ φ x ∈ idealS K n t :=
    fun x => by rw [← hJ_eq]; rfl
  let φI : idealS K n s ≃ₗ⁅K⁆ idealS K n t :=
    { toFun := fun x => ⟨φ x.1, (hmem_iff x.1).mp x.2⟩
      invFun := fun y => ⟨φ.symm y.1, (hmem_iff (φ.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ => Subtype.ext (map_add φ x₁.1 x₂.1)
      map_smul' := fun c x => Subtype.ext (map_smul φ c x.1)
      map_lie' := fun {x₁ x₂} => Subtype.ext (φ.map_lie x₁.1 x₂.1) }
  have hle₁ := two_mul_sub_le_of_idealS_equiv hs₂.le ht₂.le φI
  have hle₂ := two_mul_sub_le_of_idealS_equiv ht₂.le hs₂.le φI.symm
  omega

/-- Isomorphism classification within the family $\{m_s(K) \mid 1 \le s < n\}$:
$m_s(K) \simeq m_t(K)$ as $K$-Lie algebras if and only if $s = t$. -/
theorem nonempty_lieEquiv_maxSubalgebra_iff {n s t : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s < n) (ht₁ : 1 ≤ t) (ht₂ : t < n) :
    Nonempty (maxSubalgebra K n s ≃ₗ⁅K⁆ maxSubalgebra K n t) ↔ s = t :=
  ⟨fun ⟨φ⟩ => by
    by_contra hne; exact (isEmpty_lieEquiv_maxSubalgebra_of_ne hs₁ hs₂ ht₁ ht₂ hne).false φ,
   fun h => h ▸ ⟨LieEquiv.refl⟩⟩

end IdealUniquenessAndNonIsomorphism

section Remarks

/-- For any subset $I \subseteq \{0, \dots, n - 1\}$, the Lie subalgebra $m_I(K) \le W_n(K)$ of
derivations sending $x_i$ ($i \in I$) into $K[x_j : j \in I]$. -/
def partitionMaxSubalgebra (K : Type*) [CommRing K] {n : ℕ} (I : Finset (Fin n)) :
    LieSubalgebra K (Witt K n) where
  carrier := {D : Witt K n | ∀ i ∈ I, D (X i) ∈ MvPolynomial.supported K (I : Set (Fin n))}
  zero_mem' _ _ := by simp
  add_mem' {D₁ D₂} h₁ h₂ i hi := by rw [add_apply]; exact Subalgebra.add_mem _ (h₁ i hi) (h₂ i hi)
  smul_mem' c {D} hD i hi := by rw [smul_apply]; exact Subalgebra.smul_mem _ (hD i hi) c
  lie_mem' {D₁ D₂} h₁ h₂ i hi := by
    rw [Derivation.commutator_apply]; exact Subalgebra.sub_mem _
      (derivation_mem_supported (fun j hj => h₁ j hj) (h₂ i hi))
      (derivation_mem_supported (fun j hj => h₂ j hj) (h₁ i hi))

/-- Membership criterion for `partitionMaxSubalgebra K I`. -/
@[simp] theorem mem_partitionMaxSubalgebra_iff {K : Type*} [CommRing K] {n : ℕ}
    {I : Finset (Fin n)} {D : Witt K n} :
    D ∈ partitionMaxSubalgebra K I ↔
      ∀ i ∈ I, D (X i) ∈ MvPolynomial.supported K (I : Set (Fin n)) := Iff.rfl

/-- Explicit sum characterization of $D \in m_I(K)$ along the partition $I \sqcup I^c$. -/
theorem mem_partitionMaxSubalgebra_iff_exists_sum {K : Type*} [CommRing K] {n : ℕ}
    {I : Finset (Fin n)} {D : Witt K n} :
    D ∈ partitionMaxSubalgebra K I ↔
      ∃ (f g : Fin n → Poly K n),
        (∀ i ∈ I, f i ∈ MvPolynomial.supported K (I : Set (Fin n))) ∧
        D = (∑ i ∈ I, f i • (MvPolynomial.pderiv i : Witt K n)) +
            (∑ j ∈ Iᶜ, g j • (MvPolynomial.pderiv j : Witt K n)) := by
  refine ⟨fun hD => ⟨fun i => D (X i), fun j => D (X j), hD, ?_⟩, ?_⟩
  · have h1 : ∑ i ∈ I, D (X i) • (MvPolynomial.pderiv i : Witt K n) =
        ∑ i ∈ Finset.univ.filter (· ∈ I), D (X i) • (MvPolynomial.pderiv i : Witt K n) := by
      congr 1; ext x; simp
    have h2 : ∑ j ∈ Iᶜ, D (X j) • (MvPolynomial.pderiv j : Witt K n) =
        ∑ j ∈ Finset.univ.filter (fun x => ¬ x ∈ I),
          D (X j) • (MvPolynomial.pderiv j : Witt K n) := by congr 1; ext x; simp
    rw [h1, h2, Finset.sum_filter_add_sum_filter_not, sum_smul_pderiv]
  · rintro ⟨f, g, hf, rfl⟩; rw [mem_partitionMaxSubalgebra_iff]; intro i hi
    rw [add_apply, sum_smul_pderiv_mem_apply_X hi,
      sum_smul_pderiv_notMem_apply_X (by simp [hi]), add_zero]
    exact hf i hi
private noncomputable def wittPermDer (K : Type*) [CommRing K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (D : Witt K n) : Witt K n :=
  Derivation.mk'
    ((MvPolynomial.rename σ).toLinearMap.comp
      (D.toLinearMap.comp (MvPolynomial.rename σ.symm).toLinearMap))
    fun f g => by
      dsimp; rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      have hren : ∀ p : Poly K n, MvPolynomial.rename σ (MvPolynomial.rename σ.symm p) = p :=
        fun p => by rw [rename_rename, σ.self_comp_symm, rename_id_apply]
      rw [hren f, hren g]

/-- Lie algebra automorphism of $W_n(K)$ induced by a coordinate permutation $\sigma \in S_n$. -/
noncomputable def wittPermAut (K : Type*) [CommRing K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : Witt K n ≃ₗ⁅K⁆ Witt K n where
  toFun := wittPermDer K σ
  invFun := wittPermDer K σ.symm
  left_inv D := by
    apply Derivation.ext; intro f; change MvPolynomial.rename σ.symm
      (MvPolynomial.rename σ (D (MvPolynomial.rename σ.symm (MvPolynomial.rename σ f)))) = D f
    simp [rename_rename]
  right_inv D := by
    apply Derivation.ext; intro f; change MvPolynomial.rename σ (MvPolynomial.rename σ.symm
      (D (MvPolynomial.rename σ (MvPolynomial.rename σ.symm f)))) = D f
    simp [rename_rename]
  map_add' D₁ D₂ := by
    apply Derivation.ext; intro f; change MvPolynomial.rename σ ((D₁ + D₂) _) = _
    rw [add_apply, map_add]; rfl
  map_smul' c D := by
    apply Derivation.ext; intro f; change MvPolynomial.rename σ ((c • D) _) = _
    rw [smul_apply, map_smul]; rfl
  map_lie' {D₁ D₂} := by
    apply Derivation.ext; intro f
    change MvPolynomial.rename σ (⁅D₁, D₂⁆ (MvPolynomial.rename σ.symm f)) =
      ⁅wittPermDer K σ D₁, wittPermDer K σ D₂⁆ f
    rw [Derivation.commutator_apply, Derivation.commutator_apply, map_sub]
    change _ = MvPolynomial.rename σ (D₁ (MvPolynomial.rename σ.symm
      (MvPolynomial.rename σ (D₂ (MvPolynomial.rename σ.symm f))))) -
      MvPolynomial.rename σ (D₂ (MvPolynomial.rename σ.symm
        (MvPolynomial.rename σ (D₁ (MvPolynomial.rename σ.symm f)))))
    simp [rename_rename]
/-- Evaluation of `wittPermAut K σ D` on a polynomial $f \in P_n$. -/
theorem wittPermAut_apply (K : Type*) [CommRing K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (D : Witt K n) (f : Poly K n) :
    wittPermAut K σ D f = MvPolynomial.rename σ (D (MvPolynomial.rename σ.symm f)) := by rfl
/-- The inverse of `wittPermAut K σ` is `wittPermAut K σ.symm`. -/
@[simp] theorem wittPermAut_symm (K : Type*) [CommRing K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (wittPermAut K σ).symm = wittPermAut K σ.symm := by rfl
/-- Evaluation of `wittPermAut K σ D` at a coordinate variable $x_i$. -/
@[simp] theorem wittPermAut_apply_X (K : Type*) [CommRing K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (D : Witt K n) (i : Fin n) :
    wittPermAut K σ D (X i) = MvPolynomial.rename σ (D (X (σ.symm i))) := by
  rw [wittPermAut_apply, rename_X]
private lemma rename_mem_supported_perm {K : Type*} [CommRing K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {A : Set (Fin n)} {f : Poly K n}
    (hf : f ∈ MvPolynomial.supported K A) :
    MvPolynomial.rename σ f ∈ MvPolynomial.supported K (σ '' A) := by
  rw [MvPolynomial.supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩; rw [rename_X]; exact X_mem_supported_of_mem ⟨j, hj, rfl⟩
  | algebraMap r => rw [(MvPolynomial.rename σ).commutes r]; exact algebraMap_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

/-- Conjugation by a permutation $\sigma \in S_n$ sending $\{j \mid j < |I|\}$ onto $I$ maps
`maxSubalgebra K n I.card` onto `partitionMaxSubalgebra K I`. -/
theorem map_wittPermAut_maxSubalgebra_eq {K : Type*} [CommRing K] {n : ℕ}
    {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} (hσ : ∀ j : Fin n, σ j ∈ I ↔ j.1 < I.card) :
    (maxSubalgebra K n I.card).map (wittPermAut K σ).toLieHom = partitionMaxSubalgebra K I := by
  have himg : σ '' {j : Fin n | j.1 < I.card} = (I : Set (Fin n)) := by
    ext i; refine ⟨fun ⟨j, hj, h⟩ => h ▸ (hσ j).mpr hj,
      fun hi => ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩⟩
    change (σ.symm i).1 < I.card; rwa [← hσ (σ.symm i), σ.apply_symm_apply]
  have himg_symm : ⇑σ.symm '' (I : Set (Fin n)) = {j : Fin n | j.1 < I.card} := by
    ext j; refine ⟨fun ⟨i, hi, h⟩ => ?_, fun hj => ⟨σ j, (hσ j).mpr hj, σ.symm_apply_apply j⟩⟩
    rw [← h]; change (σ.symm i).1 < I.card; rwa [← hσ (σ.symm i), σ.apply_symm_apply]
  ext E; rw [LieSubalgebra.mem_map, mem_partitionMaxSubalgebra_iff]
  refine ⟨?_, fun hE => ⟨(wittPermAut K σ).symm E, ?_, (wittPermAut K σ).apply_symm_apply E⟩⟩
  · rintro ⟨D, hD, rfl⟩ i hi; rw [LieEquiv.coe_toLieHom, wittPermAut_apply_X]
    have hj : (σ.symm i).1 < I.card := by rwa [← hσ (σ.symm i), σ.apply_symm_apply]
    rw [← himg]; exact rename_mem_supported_perm σ ((mem_maxSubalgebra_iff.mp hD) (σ.symm i) hj)
  · rw [mem_maxSubalgebra_iff]; intro j hj
    rw [wittPermAut_symm, wittPermAut_apply_X, Equiv.symm_symm, ← himg_symm]
    exact rename_mem_supported_perm σ.symm (hE (σ j) ((hσ j).mpr hj))

/-- For any subset $I \subseteq \{0, \dots, n - 1\}$ with $1 \le |I| < n$ over a
characteristic-zero field $K$, $m_I(K)$ is a maximal Lie subalgebra of $W_n(K)$. -/
theorem partitionMaxSubalgebra_isCoatom {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {I : Finset (Fin n)} (hI₁ : 1 ≤ I.card) (hI₂ : I.card < n) :
    IsCoatom (partitionMaxSubalgebra K I) := by
  classical
  let S₀ : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.1 < I.card
  have hS₀_card : S₀.card = I.card := by
    let emb : Fin I.card ↪ Fin n :=
      ⟨fun k => ⟨k.1, lt_trans k.2 hI₂⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hS₀_eq : S₀ = Finset.map emb Finset.univ := by
      ext j; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
    rw [hS₀_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard₁ : Fintype.card {x : Fin n // x ∈ S₀} = Fintype.card {x : Fin n // x ∈ I} := by
    rw [Fintype.card_coe, Fintype.card_coe, hS₀_card]
  have hcard₂ : Fintype.card {x : Fin n // x ∉ S₀} = Fintype.card {x : Fin n // x ∉ I} := by
    simp_rw [← Finset.mem_compl]
    rw [Fintype.card_coe S₀ᶜ, Fintype.card_coe Iᶜ, Finset.card_compl, Finset.card_compl, hS₀_card]
  let e₁ : {x : Fin n // x ∈ S₀} ≃ {x : Fin n // x ∈ I} := Fintype.equivOfCardEq hcard₁
  let e₂ : {x : Fin n // x ∉ S₀} ≃ {x : Fin n // x ∉ I} := Fintype.equivOfCardEq hcard₂
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S₀)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ I)))
  have hσ : ∀ j : Fin n, σ j ∈ I ↔ j.1 < I.card := fun j => by
    by_cases hj : j ∈ S₀
    · rw [show σ j = (e₁ ⟨j, hj⟩).1 by simp [σ, hj]]
      exact ⟨fun _ => (Finset.mem_filter.mp hj).2, fun _ => (e₁ ⟨j, hj⟩).2⟩
    · rw [show σ j = (e₂ ⟨j, hj⟩).1 by simp [σ, hj]]
      exact ⟨fun hmem => ((e₂ ⟨j, hj⟩).2 hmem).elim,
        fun hlt => (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)).elim⟩
  rw [← map_wittPermAut_maxSubalgebra_eq (K := K) hσ]
  have hco := maxSubalgebra_isCoatom (K := K) hI₁ hI₂; let α := wittPermAut K σ
  refine ⟨?_, fun H hlt => ?_⟩
  · intro htop; apply hco.1; rw [eq_top_iff]; intro D _
    have hmem : α D ∈ (maxSubalgebra K n I.card).map α.toLieHom := htop ▸ trivial
    rw [LieSubalgebra.mem_map] at hmem; obtain ⟨D', hD', hEq⟩ := hmem; rwa [← α.injective hEq]
  · let H' : LieSubalgebra K (Witt K n) := H.map α.symm.toLieHom
    have hle' : maxSubalgebra K n I.card ≤ H' := fun D hD => by
      have hαD : α D ∈ H := hlt.le (by rw [LieSubalgebra.mem_map]; exact ⟨D, hD, rfl⟩)
      rw [LieSubalgebra.mem_map]; exact ⟨α D, hαD, α.symm_apply_apply D⟩
    obtain ⟨E₀, hE₀H, hE₀not⟩ : ∃ E₀ ∈ H, E₀ ∉ (maxSubalgebra K n I.card).map α.toLieHom :=
      Set.not_subset.mp fun hsub => hlt.not_ge hsub
    have hlt' : maxSubalgebra K n I.card < H' := by
      refine lt_of_le_of_ne hle' fun heq => hE₀not ?_
      have hmem' : α.symm E₀ ∈ H' := by rw [LieSubalgebra.mem_map]; exact ⟨E₀, hE₀H, rfl⟩
      rw [← heq] at hmem'; rw [LieSubalgebra.mem_map]
      exact ⟨α.symm E₀, hmem', α.apply_symm_apply E₀⟩
    have hH'_top : H' = ⊤ := hco.2 H' hlt'; rw [eq_top_iff]; intro E _
    have hmem' : α.symm E ∈ H' := hH'_top ▸ trivial
    rw [LieSubalgebra.mem_map] at hmem'; obtain ⟨E₁, hE₁H, hEq⟩ := hmem'
    rwa [← α.symm.injective hEq]

/-- The two-step Lie subalgebra $m_{s_1, s_2} \le W_n(K)$ sending $x_i$ ($i < s_1$) into
$P_{s_1}$ and $x_i$ ($s_1 \le i < s_2$) into $P_{s_2}$. -/
def twoStepSubalgebra (K : Type*) (n s₁ s₂ : ℕ) [CommRing K] : LieSubalgebra K (Witt K n) where
  carrier := {D : Witt K n |
    (∀ i : Fin n, i.1 < s₁ → D (X i) ∈ MvPolynomial.supported K {j : Fin n | j.1 < s₁}) ∧
    (∀ i : Fin n, s₁ ≤ i.1 → i.1 < s₂ →
      D (X i) ∈ MvPolynomial.supported K {j : Fin n | j.1 < s₂})}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨fun i hi => by rw [add_apply]; exact Subalgebra.add_mem _ (h₁.1 i hi) (h₂.1 i hi),
     fun i hi₁ hi₂ => by
       rw [add_apply]; exact Subalgebra.add_mem _ (h₁.2 i hi₁ hi₂) (h₂.2 i hi₁ hi₂)⟩
  smul_mem' c {D} hD :=
    ⟨fun i hi => by rw [smul_apply]; exact Subalgebra.smul_mem _ (hD.1 i hi) c,
     fun i hi₁ hi₂ => by rw [smul_apply]; exact Subalgebra.smul_mem _ (hD.2 i hi₁ hi₂) c⟩
  lie_mem' {D₁ D₂} h₁ h₂ := by
    refine ⟨fun i hi => ?_, fun i hi₁ hi₂ => ?_⟩
    · rw [Derivation.commutator_apply]; exact Subalgebra.sub_mem _
        (derivation_mem_supported (fun j hj => h₁.1 j hj) (h₂.1 i hi))
        (derivation_mem_supported (fun j hj => h₂.1 j hj) (h₁.1 i hi))
    · have hsub : {j : Fin n | j.1 < s₁} ⊆ {j : Fin n | j.1 < s₂} :=
        fun _ hm => lt_of_lt_of_le hm (le_of_lt (lt_of_le_of_lt hi₁ hi₂))
      have hD₁_s₂ : ∀ j : Fin n, j.1 < s₂ →
          D₁ (X j) ∈ MvPolynomial.supported K {k : Fin n | k.1 < s₂} := fun j hj =>
        if hj₁ : j.1 < s₁ then MvPolynomial.supported_mono hsub (h₁.1 j hj₁)
        else h₁.2 j (not_lt.mp hj₁) hj
      have hD₂_s₂ : ∀ j : Fin n, j.1 < s₂ →
          D₂ (X j) ∈ MvPolynomial.supported K {k : Fin n | k.1 < s₂} := fun j hj =>
        if hj₁ : j.1 < s₁ then MvPolynomial.supported_mono hsub (h₂.1 j hj₁)
        else h₂.2 j (not_lt.mp hj₁) hj
      rw [Derivation.commutator_apply]; exact Subalgebra.sub_mem _
        (derivation_mem_supported hD₁_s₂ (h₂.2 i hi₁ hi₂))
        (derivation_mem_supported hD₂_s₂ (h₁.2 i hi₁ hi₂))
/-- Membership criterion for `twoStepSubalgebra K n s₁ s₂`. -/
@[simp] theorem mem_twoStepSubalgebra_iff {K : Type*} [CommRing K] {n s₁ s₂ : ℕ} {D : Witt K n} :
    D ∈ twoStepSubalgebra K n s₁ s₂ ↔
      (∀ i : Fin n, i.1 < s₁ → D (X i) ∈ MvPolynomial.supported K {j : Fin n | j.1 < s₁}) ∧
      (∀ i : Fin n, s₁ ≤ i.1 → i.1 < s₂ →
        D (X i) ∈ MvPolynomial.supported K {j : Fin n | j.1 < s₂}) := Iff.rfl
/-- Explicit three-part coordinate-sum characterization of $D \in m_{s_1, s_2}$ ($s_1 \le s_2$) as
$\sum_{i < s_1} f_i \partial_{x_i} + \sum_{s_1 \le j < s_2} g_j \partial_{x_j} +
\sum_{s_2 \le k} h_k \partial_{x_k}$ with $f_i \in P_{s_1}$ and $g_j \in P_{s_2}$. -/
theorem mem_twoStepSubalgebra_iff_exists_sum {K : Type*} [CommRing K] {n s₁ s₂ : ℕ}
    (hs₁₂ : s₁ ≤ s₂) {D : Witt K n} :
    D ∈ twoStepSubalgebra K n s₁ s₂ ↔
      ∃ f g h : Fin n → Poly K n,
        (∀ i : Fin n, i.1 < s₁ → f i ∈ MvPolynomial.supported K {j : Fin n | j.1 < s₁}) ∧
        (∀ j : Fin n, s₁ ≤ j.1 → j.1 < s₂ →
          g j ∈ MvPolynomial.supported K {k : Fin n | k.1 < s₂}) ∧
        D = (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < s₁),
              f i • (MvPolynomial.pderiv i : Witt K n)) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => s₁ ≤ j.1 ∧ j.1 < s₂),
              g j • (MvPolynomial.pderiv j : Witt K n)) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => s₂ ≤ k.1),
              h k • (MvPolynomial.pderiv k : Witt K n)) := by
  refine ⟨fun hD => ⟨fun i => D (X i), fun j => D (X j), fun k => D (X k), hD.1, hD.2, ?_⟩, ?_⟩
  · have hunion :
        Finset.univ.filter (fun i : Fin n => i.1 < s₁) ∪
          Finset.univ.filter (fun j : Fin n => s₁ ≤ j.1 ∧ j.1 < s₂) =
        Finset.univ.filter (fun i : Fin n => i.1 < s₂) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin n => i.1 < s₁))
        (Finset.univ.filter (fun j : Fin n => s₁ ≤ j.1 ∧ j.1 < s₂)) :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ => by omega
    have hnot : Finset.univ.filter (fun k : Fin n => s₂ ≤ k.1) =
        Finset.univ.filter (fun k : Fin n => ¬ k.1 < s₂) := by ext k; simp [not_lt]
    rw [← Finset.sum_union hdisj, hunion, hnot, Finset.sum_filter_add_sum_filter_not,
      sum_smul_pderiv]
  · rintro ⟨f, g, h, hf, hg, rfl⟩
    rw [mem_twoStepSubalgebra_iff]
    refine ⟨fun i hi => ?_, fun j hj₁ hj₂ => ?_⟩
    · rw [add_apply, add_apply,
        sum_smul_pderiv_mem_apply_X (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
        sum_smul_pderiv_notMem_apply_X (by simp; omega),
        sum_smul_pderiv_notMem_apply_X (by simp; omega), add_zero, add_zero]
      exact hf i hi
    · rw [add_apply, add_apply,
        sum_smul_pderiv_notMem_apply_X (by simp; omega),
        sum_smul_pderiv_mem_apply_X (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj₁, hj₂⟩),
        sum_smul_pderiv_notMem_apply_X (by simp; omega), zero_add, add_zero]
      exact hg j hj₁ hj₂
/-- For $s_1 < s_2 < n$ over any nontrivial commutative ring $K$, $m_{s_1, s_2}$ is strictly
contained in $m_{s_1}(K)$. -/
theorem twoStepSubalgebra_lt_maxSubalgebra {K : Type*} [CommRing K] [Nontrivial K]
    {n s₁ s₂ : ℕ} (hs₁₂ : s₁ < s₂) (hs₂ : s₂ < n) :
    twoStepSubalgebra K n s₁ s₂ < maxSubalgebra K n s₁ := by
  refine lt_of_le_of_ne (fun _ hD => (mem_twoStepSubalgebra_iff.mp hD).1) fun heq => ?_
  let j₀ : Fin n := ⟨s₁, lt_trans hs₁₂ hs₂⟩; let i₀ : Fin n := ⟨s₂, hs₂⟩
  let E : Witt K n := (X i₀ : Poly K n) • (MvPolynomial.pderiv j₀ : Witt K n)
  have hE_max : E ∈ maxSubalgebra K n s₁ :=
    smul_pderiv_mem_maxSubalgebra_of_le (le_rfl : s₁ ≤ j₀.1) (X i₀)
  rw [← heq, mem_twoStepSubalgebra_iff] at hE_max
  have hsupp := hE_max.2 j₀ le_rfl hs₁₂
  rw [show E (X j₀) = X i₀ by simp [E, smul_apply, smul_eq_mul]] at hsupp
  have hp0 := pderiv_eq_zero_of_mem_supported (i := i₀) (by change ¬ s₂ < s₂; omega) hsupp
  rw [pderiv_X_self] at hp0; exact one_ne_zero hp0
/-- For $1 \le s_1 < s_2 < n$ over any nontrivial commutative ring $K$, the two-step Lie
subalgebra $m_{s_1, s_2}$ is not maximal in $W_n(K)$. -/
theorem not_isCoatom_twoStepSubalgebra {K : Type*} [CommRing K] [Nontrivial K]
    {n s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ < s₂) (hs₂ : s₂ < n) :
    ¬ IsCoatom (twoStepSubalgebra K n s₁ s₂) := fun hco =>
  maxSubalgebra_ne_top hs₁ (lt_trans hs₁₂ hs₂)
    (hco.2 (maxSubalgebra K n s₁) (twoStepSubalgebra_lt_maxSubalgebra (K := K) hs₁₂ hs₂))
end Remarks
end Papers.arxiv_2602_19601
