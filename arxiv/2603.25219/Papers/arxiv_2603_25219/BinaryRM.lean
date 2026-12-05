module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Binary Reed–Muller Codes: Duality, Plotkin Recursion, and Minimum-Weight Flats

This module develops a self-contained binary Reed–Muller code API on `Fin m → ZMod 2`
using `TauCeti.LinearCode` and `Submodule.euclideanDual`, covering:

* `rmIndicator`: binary set indicator words and symmetric-difference addition;
* `rmCode r m`: the binary Reed–Muller code $\mathcal{R}_2(r, m)$ spanned by multilinear
  monomials of degree $\le r$;
* `rmCode_mul_mem` and `comp_affine_mem_rmCode`: multiplicative grading and affine invariance;
* `euclideanDual_rmCode`: duality $\mathcal{R}_2(r, m)^\perp = \mathcal{R}_2(m - 1 - r, m)$;
* `mem_rmCode_succ_iff`: binary Plotkin $(u \mid u + v)$ recursion;
* `le_hammingNorm_of_mem_rmCode` and `mem_rmCode_and_hammingNorm_eq_iff`: minimum weight
  $2^{m - r}$ and classification of minimum-weight codewords as $(m - r)$-flat indicators;
* `discreteDeriv` and `exists_quotient_of_discreteDeriv_eq_zero`: discrete directional
  derivatives and quotienting out nonzero periods.
-/

public section

noncomputable section

open Finset Matrix Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2603_25219

/-! ### 1. `ZMod 2` arithmetic and binary set indicators -/

theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

theorem zmod2_vec_add_self {m : ℕ} (x : Fin m → ZMod 2) : x + x = 0 := by
  ext i; exact zmod2_add_self (x i)

theorem zmod2_vec_sub_eq_add {m : ℕ} (x y : Fin m → ZMod 2) : x - y = x + y := by
  ext i; exact zmod2_sub_eq_add (x i) (y i)

theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

theorem zmod2_vec_add_eq_zero_iff {m : ℕ} (x y : Fin m → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h; ext i; exact (zmod2_add_eq_zero_iff _ _).mp (congrFun h i)
  · rintro rfl; exact zmod2_vec_add_self x

theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- Binary indicator word of a set `S : Set ι`. -/
def rmIndicator {ι : Type*} (S : Set ι) : ι → ZMod 2 :=
  Set.indicator S fun _ ↦ 1

@[simp] theorem rmIndicator_of_mem {ι : Type*} {S : Set ι} {x : ι} (hx : x ∈ S) :
    rmIndicator S x = 1 :=
  Set.indicator_of_mem hx _

@[simp] theorem rmIndicator_of_notMem {ι : Type*} {S : Set ι} {x : ι} (hx : x ∉ S) :
    rmIndicator S x = 0 :=
  Set.indicator_of_notMem hx _

theorem rmIndicator_apply {ι : Type*} (S : Set ι) (x : ι) [Decidable (x ∈ S)] :
    rmIndicator S x = if x ∈ S then 1 else 0 :=
  Set.indicator_apply S _ x

@[simp] theorem rmIndicator_univ (ι : Type*) : rmIndicator (Set.univ : Set ι) = 1 := by
  ext x; simp [rmIndicator]

@[simp] theorem rmIndicator_eq_one_iff {ι : Type*} {S : Set ι} {x : ι} :
    rmIndicator S x = 1 ↔ x ∈ S := by
  classical
  rw [rmIndicator_apply]; split_ifs with hx <;> simp [hx]

@[simp] theorem rmIndicator_eq_zero_iff {ι : Type*} {S : Set ι} {x : ι} :
    rmIndicator S x = 0 ↔ x ∉ S := by
  classical
  rw [rmIndicator_apply]; split_ifs with hx <;> simp [hx]

theorem rmIndicator_injective (ι : Type*) :
    Function.Injective (rmIndicator : Set ι → ι → ZMod 2) := by
  intro S T h
  ext x
  rw [← rmIndicator_eq_one_iff, ← rmIndicator_eq_one_iff, h]

theorem rmIndicator_add {ι : Type*} (S T : Set ι) :
    rmIndicator S + rmIndicator T = rmIndicator (symmDiff S T) := by
  classical
  ext x
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;>
    simp [hxS, hxT, Set.mem_symmDiff, zmod2_add_self]

theorem rmIndicator_support_eq {ι : Type*} (f : ι → ZMod 2) :
    rmIndicator {x | f x ≠ 0} = f := by
  classical
  ext x; rw [rmIndicator_apply]
  rcases zmod2_eq_zero_or_one (f x) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem hammingNorm_rmIndicator {ι : Type*} [Fintype ι] (S : Set ι) :
    hammingNorm (rmIndicator S) = S.ncard := by
  classical
  rw [hammingNorm, ← Set.ncard_coe_finset]
  congr 1; ext x; simp

private lemma hammingNorm_eq_ncard_support {ι : Type*} [Fintype ι] (f : ι → ZMod 2) :
    hammingNorm f = ({x | f x ≠ 0} : Set ι).ncard := by
  rw [← hammingNorm_rmIndicator, rmIndicator_support_eq]

theorem dotProduct_rmIndicator {ι : Type*} [Fintype ι] (S T : Set ι) :
    rmIndicator S ⬝ᵥ rmIndicator T = ((S ∩ T).ncard : ZMod 2) := by
  classical
  have hmul : rmIndicator S ⬝ᵥ rmIndicator T = ∑ x : ι, rmIndicator (S ∩ T) x := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [h1, h2]
  rw [hmul, Set.ncard_eq_toFinset_card']
  have hsum : ∑ x : ι, rmIndicator (S ∩ T) x = ∑ _x ∈ (S ∩ T).toFinset, (1 : ZMod 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S ∩ T)]
    have hf : Finset.univ.filter (· ∈ S ∩ T) = (S ∩ T).toFinset := by ext x; simp
    have hleft : ∑ x ∈ Finset.univ.filter (· ∈ S ∩ T), rmIndicator (S ∩ T) x =
        ∑ _x ∈ (S ∩ T).toFinset, (1 : ZMod 2) := by
      rw [hf]; exact Finset.sum_congr rfl fun x hx ↦ by simp [(Set.mem_toFinset).mp hx]
    have hright : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ S ∩ T), rmIndicator (S ∩ T) x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [hleft, hright, add_zero]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem hammingNorm_add_compl_one {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) :
    hammingNorm f + hammingNorm ((1 : (Fin m → ZMod 2) → ZMod 2) + f) = 2 ^ m := by
  have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
  rw [← hcard, hammingNorm, hammingNorm]
  have hcompl : (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ (1 + f) x ≠ 0) =
      Finset.univ.filter fun x : Fin m → ZMod 2 ↦ ¬ (f x ≠ 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.one_apply, not_not]
    rcases zmod2_eq_zero_or_one (f x) with h0 | h1
    · simp [h0]
    · simp [h1, zmod2_add_self]
  rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem hammingNorm_le_two_pow {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) :
    hammingNorm f ≤ 2 ^ m := by
  have := hammingNorm_add_compl_one f; omega

theorem hammingNorm_add_le_add {ι : Type*} [Fintype ι] (f g : ι → ZMod 2) :
    hammingNorm (f + g) ≤ hammingNorm f + hammingNorm g := by
  have h := hammingNorm_add_add_two_mul_card_support_inter f g; omega

/-! ### 2. Binary Reed–Muller codes, multiplication, affine invariance, and duality -/

/-- Multilinear binary monomial $x \mapsto \prod_{j \in S} x_j$ on `Fin m → ZMod 2`. -/
def rmMonomial {m : ℕ} (S : Finset (Fin m)) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x ↦ ∏ j ∈ S, x j

theorem rmMonomial_apply {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    rmMonomial S x = ∏ j ∈ S, x j := by rfl

@[simp] theorem rmMonomial_empty (m : ℕ) : rmMonomial (∅ : Finset (Fin m)) = 1 := by
  ext x; simp [rmMonomial]

theorem rmMonomial_mul {m : ℕ} (S T : Finset (Fin m)) :
    rmMonomial S * rmMonomial T = rmMonomial (S ∪ T) := by
  ext x
  simp only [Pi.mul_apply, rmMonomial_apply]
  have hS : (∏ j ∈ S ∩ T, x j) * (∏ j ∈ S \ T, x j) = ∏ j ∈ S, x j :=
    Finset.prod_inter_mul_prod_sdiff S T _
  have hT : (∏ j ∈ S ∩ T, x j) * (∏ j ∈ T \ S, x j) = ∏ j ∈ T, x j := by
    rw [Finset.inter_comm]; exact Finset.prod_inter_mul_prod_sdiff T S _
  rw [← hS, ← hT]
  have hsq : (∏ j ∈ S ∩ T, x j) * (∏ j ∈ S ∩ T, x j) = ∏ j ∈ S ∩ T, x j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ zmod2_mul_self (x j)
  have hrearr : (∏ j ∈ S ∩ T, x j) * (∏ j ∈ S \ T, x j) *
      ((∏ j ∈ S ∩ T, x j) * (∏ j ∈ T \ S, x j)) =
      ((∏ j ∈ S ∩ T, x j) * (∏ j ∈ S ∩ T, x j)) *
        ((∏ j ∈ S \ T, x j) * (∏ j ∈ T \ S, x j)) := by ring
  rw [hrearr, hsq]
  have hunion : S ∪ T = (S ∩ T) ∪ (S \ T) ∪ (T \ S) := by ext j; simp
  have hd1 : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun j h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd2 : Disjoint ((S ∩ T) ∪ (S \ T)) (T \ S) := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have hns := (Finset.mem_sdiff.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · exact hns (Finset.mem_inter.mp h).1
    · exact hns (Finset.mem_sdiff.mp h).1
  rw [hunion, Finset.prod_union hd2, Finset.prod_union hd1, mul_assoc]

/-- The binary Reed–Muller code $\mathcal{R}_2(r, m)$ spanned over `ZMod 2` by multilinear
monomials `rmMonomial S` with `S.card ≤ r`. -/
def rmCode (r : ℤ) (m : ℕ) : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2) {f | ∃ S : Finset (Fin m), (S.card : ℤ) ≤ r ∧ f = rmMonomial S}

theorem rmCode_def (r : ℤ) (m : ℕ) :
    rmCode r m =
      Submodule.span (ZMod 2) {f | ∃ S : Finset (Fin m), (S.card : ℤ) ≤ r ∧ f = rmMonomial S} := by
  rfl

theorem rmCode_of_neg {r : ℤ} (hr : r < 0) (m : ℕ) : rmCode r m = ⊥ := by
  rw [rmCode_def, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨S, hS, _⟩; omega

theorem rmCode_mono {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂) (m : ℕ) : rmCode r₁ m ≤ rmCode r₂ m := by
  rw [rmCode_def, rmCode_def]
  exact Submodule.span_mono fun _ ⟨S, hS, h⟩ ↦ ⟨S, hS.trans hr, h⟩

theorem rmMonomial_mem_rmCode {r : ℤ} {m : ℕ} {S : Finset (Fin m)} (hS : (S.card : ℤ) ≤ r) :
    rmMonomial S ∈ rmCode r m :=
  Submodule.subset_span ⟨S, hS, rfl⟩

theorem one_mem_rmCode {r : ℤ} (hr : 0 ≤ r) (m : ℕ) :
    (1 : (Fin m → ZMod 2) → ZMod 2) ∈ rmCode r m := by
  rw [← rmMonomial_empty m]; exact rmMonomial_mem_rmCode (by simpa using hr)

theorem coord_mem_rmCode_one {m : ℕ} (j : Fin m) :
    (fun x : Fin m → ZMod 2 ↦ x j) ∈ rmCode 1 m := by
  have heq : (fun x : Fin m → ZMod 2 ↦ x j) = rmMonomial {j} := by
    ext x; simp [rmMonomial]
  rw [heq]; exact rmMonomial_mem_rmCode (by simp)

/-- Pointwise multiplication respects Reed–Muller degree grading. -/
theorem rmCode_mul_mem {r₁ r₂ : ℤ} {m : ℕ} {f g : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ rmCode r₁ m) (hg : g ∈ rmCode r₂ m) : f * g ∈ rmCode (r₁ + r₂) m := by
  rw [rmCode_def] at hf
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hf
  rintro _ ⟨S, hS, rfl⟩
  rw [rmCode_def] at hg
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hg
  rintro _ ⟨T, hT, rfl⟩
  rw [rmMonomial_mul]
  refine rmMonomial_mem_rmCode ?_
  have hle : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
  omega

/-- Every binary Reed–Muller code is invariant under arbitrary affine substitutions
`x ↦ x ᵥ* A + t`. -/
theorem comp_affine_mem_rmCode {r : ℤ} {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (t : Fin m → ZMod 2) {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ rmCode r m) :
    (fun x : Fin m → ZMod 2 ↦ f (x ᵥ* A + t)) ∈ rmCode r m := by
  rw [rmCode_def] at hf
  refine Submodule.span_induction ?_ (Submodule.zero_mem (rmCode r m))
    (fun a b _ _ ha hb ↦ Submodule.add_mem (rmCode r m) ha hb)
    (fun c a _ ha ↦ Submodule.smul_mem (rmCode r m) c ha) hf
  rintro _ ⟨S, hS, rfl⟩
  have hprod : ∀ T : Finset (Fin m),
      (fun x : Fin m → ZMod 2 ↦ rmMonomial T (x ᵥ* A + t)) ∈ rmCode (T.card : ℤ) m := by
    intro T
    induction T using Finset.cons_induction with
    | empty => exact one_mem_rmCode le_rfl m
    | cons j T hj ih =>
      have heq : (fun x : Fin m → ZMod 2 ↦ rmMonomial (Finset.cons j T hj) (x ᵥ* A + t)) =
          (fun x ↦ (x ᵥ* A + t) j) * (fun x ↦ rmMonomial T (x ᵥ* A + t)) := by
        ext x; rw [Pi.mul_apply, rmMonomial_apply, rmMonomial_apply, Finset.prod_cons]
      rw [heq, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]
      have hlin : (fun x : Fin m → ZMod 2 ↦ (x ᵥ* A + t) j) ∈ rmCode 1 m := by
        have hlin_eq : (fun x : Fin m → ZMod 2 ↦ (x ᵥ* A + t) j) =
            t j • (1 : (Fin m → ZMod 2) → ZMod 2) +
              ∑ k : Fin m, A k j • (fun x : Fin m → ZMod 2 ↦ x k) := by
          ext x
          simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply, smul_eq_mul,
            mul_one, Matrix.vecMul, dotProduct]
          rw [add_comm]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        rw [hlin_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem_rmCode (by omega) m))
          (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (coord_mem_rmCode_one k))
      exact rmCode_mul_mem hlin ih
  exact rmCode_mono hS m (hprod S)

private lemma sum_rmMonomial {m : ℕ} (S : Finset (Fin m)) :
    ∑ x : Fin m → ZMod 2, rmMonomial S x = if S = Finset.univ then 1 else 0 := by
  have hprod : ∑ x : Fin m → ZMod 2, rmMonomial S x =
      ∏ j : Fin m, ∑ a : ZMod 2, (if j ∈ S then a else 1) := by
    have hrew : ∀ x : Fin m → ZMod 2, rmMonomial S x = ∏ j : Fin m, if j ∈ S then x j else 1 := by
      intro x; rw [rmMonomial_apply, Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1; ext j; simp
    simp_rw [hrew]
    exact (Fintype.prod_sum fun (j : Fin m) (a : ZMod 2) ↦ if j ∈ S then a else 1).symm
  rw [hprod]
  by_cases hU : S = Finset.univ
  · subst hU
    simp only [Finset.mem_univ, ↓reduceIte]
    refine Finset.prod_eq_one fun _ _ ↦ by decide
  · rw [ite_eq_right hU]
    have hex : ∃ k : Fin m, k ∉ S := by
      by_contra hall; push Not at hall
      exact hU (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨k, hk⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp only [hk, ↓reduceIte]; decide

private lemma dotProduct_rmMonomial_eq_zero_of_lt {m : ℕ} {S T : Finset (Fin m)}
    (hlt : S.card + T.card < m) : rmMonomial S ⬝ᵥ rmMonomial T = 0 := by
  have hdot : rmMonomial S ⬝ᵥ rmMonomial T = ∑ x : Fin m → ZMod 2, rmMonomial (S ∪ T) x := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun x _ ↦ congrFun (rmMonomial_mul S T) x
  rw [hdot, sum_rmMonomial]
  have hne : S ∪ T ≠ Finset.univ := fun h ↦ by
    have h1 := Finset.card_union_le S T
    rw [h, Finset.card_univ, Fintype.card_fin] at h1; omega
  simp [hne]

private lemma rmMonomial_linearIndependent (m : ℕ) :
    LinearIndependent (ZMod 2) (rmMonomial (m := m)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let nz := Finset.univ.filter fun S : Finset (Fin m) ↦ c S ≠ 0
  have hnz : nz.Nonempty := by
    rcases hne with ⟨S, hS⟩; exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := nz.exists_max_image Finset.card hnz
  have hS₀_ne : c S₀ ≠ 0 := (Finset.mem_filter.mp hS₀_mem).2
  have hdot : (∑ S : Finset (Fin m), c S • rmMonomial S) ⬝ᵥ rmMonomial S₀ᶜ = 0 := by
    rw [hc, zero_dotProduct]
  have hsum : (∑ S : Finset (Fin m), c S • rmMonomial S) ⬝ᵥ rmMonomial S₀ᶜ =
      ∑ S : Finset (Fin m), c S * (rmMonomial S ⬝ᵥ rmMonomial S₀ᶜ) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [← Finset.mul_sum]
  rw [hsum] at hdot
  have hsingle : ∑ S : Finset (Fin m), c S * (rmMonomial S ⬝ᵥ rmMonomial S₀ᶜ) = c S₀ := by
    rw [Finset.sum_eq_single S₀]
    · have h1 : rmMonomial S₀ ⬝ᵥ rmMonomial S₀ᶜ = 1 := by
        have hmul : rmMonomial S₀ ⬝ᵥ rmMonomial S₀ᶜ =
            ∑ x : Fin m → ZMod 2, rmMonomial (S₀ ∪ S₀ᶜ) x :=
          Finset.sum_congr rfl fun x _ ↦ congrFun (rmMonomial_mul S₀ S₀ᶜ) x
        rw [hmul, Finset.union_compl, sum_rmMonomial, ite_eq_left rfl]
      rw [h1, mul_one]
    · intro S _ hneS
      by_cases hcS : c S = 0
      · rw [hcS, zero_mul]
      · have hS_le : S.card ≤ S₀.card := hS₀_max S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcS⟩)
        have hnot : S ∪ S₀ᶜ ≠ Finset.univ := by
          intro huniv
          have hsub : S₀ ⊆ S := by
            intro j hj
            have hjU : j ∈ S ∪ S₀ᶜ := huniv ▸ Finset.mem_univ j
            rcases Finset.mem_union.mp hjU with h | h
            · exact h
            · exact False.elim ((Finset.mem_compl.mp h) hj)
          exact hneS (Finset.eq_of_subset_of_card_le hsub hS_le).symm
        have h0 : rmMonomial S ⬝ᵥ rmMonomial S₀ᶜ = 0 := by
          have hmul : rmMonomial S ⬝ᵥ rmMonomial S₀ᶜ =
              ∑ x : Fin m → ZMod 2, rmMonomial (S ∪ S₀ᶜ) x :=
            Finset.sum_congr rfl fun x _ ↦ congrFun (rmMonomial_mul S S₀ᶜ) x
          rw [hmul, sum_rmMonomial, ite_eq_right hnot]
        rw [h0, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  exact hS₀_ne (hsingle.symm.trans hdot)

theorem finrank_rmCode (r : ℤ) (m : ℕ) :
    Module.finrank (ZMod 2) (rmCode r m) =
      (Finset.univ.filter fun S : Finset (Fin m) ↦ (S.card : ℤ) ≤ r).card := by
  let idx := {S : Finset (Fin m) // (S.card : ℤ) ≤ r}
  have hlin : LinearIndependent (ZMod 2) (fun S : idx ↦ rmMonomial S.1) :=
    (rmMonomial_linearIndependent m).comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun S : idx ↦ rmMonomial S.1) =
      {f | ∃ S : Finset (Fin m), (S.card : ℤ) ≤ r ∧ f = rmMonomial S} := by
    ext f
    exact ⟨fun ⟨⟨S, hS⟩, hf⟩ ↦ ⟨S, hS, hf.symm⟩, fun ⟨S, hS, hf⟩ ↦ ⟨⟨S, hS⟩, hf.symm⟩⟩
  rw [rmCode_def, ← hrange, finrank_span_eq_card hlin]
  rw [Fintype.card_subtype]

/-- **Euclidean duality of binary Reed–Muller codes**:
$\mathcal{R}_2(r, m)^\perp = \mathcal{R}_2(m - 1 - r, m)$. -/
theorem euclideanDual_rmCode (r : ℤ) (m : ℕ) :
    Submodule.euclideanDual (rmCode r m) = rmCode ((m : ℤ) - 1 - r) m := by
  have hle : rmCode ((m : ℤ) - 1 - r) m ≤ Submodule.euclideanDual (rmCode r m) := by
    rw [rmCode_def, Submodule.span_le]
    rintro _ ⟨T, hT, rfl⟩
    rw [SetLike.mem_coe, rmCode_def, Submodule.mem_euclideanDual_span]
    rintro _ ⟨S, hS, rfl⟩
    exact dotProduct_rmMonomial_eq_zero_of_lt (by omega)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdual := Submodule.finrank_add_finrank_euclideanDual (rmCode r m)
  rw [finrank_rmCode] at hdual
  rw [finrank_rmCode]
  have hcard : Fintype.card (Fin m → ZMod 2) = (Finset.univ : Finset (Finset (Fin m))).card := by
    simp [ZMod.card]
  have hcompl_card :
      (Finset.univ.filter fun S : Finset (Fin m) ↦ (S.card : ℤ) ≤ (m : ℤ) - 1 - r).card =
      (Finset.univ.filter fun S : Finset (Fin m) ↦ ¬ (S.card : ℤ) ≤ r).card := by
    refine Finset.card_bij (fun S _ ↦ Sᶜ) (fun S hS ↦ ?_)
      (fun S₁ _ S₂ _ h ↦ by simpa using congrArg Compl.compl h)
      (fun S hS ↦ ⟨Sᶜ, ?_, compl_compl S⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have hc := Finset.card_compl S
      have hle_m : S.card ≤ m := by simpa using Finset.card_le_univ S
      rw [Fintype.card_fin] at hc; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have hc := Finset.card_compl S
      have hle_m : S.card ≤ m := by simpa using Finset.card_le_univ S
      rw [Fintype.card_fin] at hc; omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin m)))) (p := fun S ↦ (S.card : ℤ) ≤ r)
  omega

theorem even_hammingNorm_of_mem_rmCode {m r : ℕ} (hrm : r < m)
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ rmCode (r : ℤ) m) : Even (hammingNorm f) := by
  have h1 : (1 : (Fin m → ZMod 2) → ZMod 2) ∈ Submodule.euclideanDual (rmCode (r : ℤ) m) := by
    rw [euclideanDual_rmCode]
    exact one_mem_rmCode (by omega) m
  have hdot : f ⬝ᵥ (1 : (Fin m → ZMod 2) → ZMod 2) = 0 := by
    rw [dotProduct_comm]; exact Submodule.mem_euclideanDual'.mp h1 f hf
  have hdot_eq : f ⬝ᵥ (1 : (Fin m → ZMod 2) → ZMod 2) = (hammingNorm f : ZMod 2) := by
    rw [← rmIndicator_support_eq f, ← rmIndicator_univ (Fin m → ZMod 2), dotProduct_rmIndicator,
      Set.inter_univ, ← hammingNorm_rmIndicator, rmIndicator_support_eq]
  rw [hdot_eq] at hdot
  exact (ZMod.natCast_eq_zero_iff_even).mp hdot

/-! ### 3. Affine subspaces, flat indicators, and Plotkin recursion -/

theorem ncard_affineSubspace_eq_pow_finrank_direction {m : ℕ}
    {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)} (hL : (L : Set (Fin m → ZMod 2)).Nonempty) :
    (L : Set (Fin m → ZMod 2)).ncard = 2 ^ Module.finrank (ZMod 2) L.direction := by
  classical
  rcases hL with ⟨p₀, hp₀⟩
  let e : L.direction ≃ (L : Set (Fin m → ZMod 2)) :=
    { toFun := fun v ↦ ⟨v.1 + p₀, by
        simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction v.2 hp₀⟩
      invFun := fun x ↦ ⟨x.1 - p₀, AffineSubspace.vsub_mem_direction x.2 hp₀⟩
      left_inv := fun v ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_congr e,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- Every nonempty `(m - r)`-flat indicator lies in `rmCode r m`. -/
theorem rmIndicator_mem_rmCode_of_finrank {r m : ℕ} (hrm : r ≤ m)
    {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)} (hL : (L : Set (Fin m → ZMod 2)).Nonempty)
    (hdim : Module.finrank (ZMod 2) L.direction = m - r) :
    rmIndicator (L : Set (Fin m → ZMod 2)) ∈ rmCode (r : ℤ) m := by
  rcases hL with ⟨p₀, hp₀⟩
  let W := L.direction
  have hdual_dim : Module.finrank (ZMod 2) (Submodule.euclideanDual W) = r := by
    have h := Submodule.finrank_add_finrank_euclideanDual W
    rw [Fintype.card_fin] at h
    have hW : Module.finrank (ZMod 2) W = m - r := hdim
    omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) (Submodule.euclideanDual W) hdual_dim
  have hmem_W : ∀ v : Fin m → ZMod 2, v ∈ W ↔ ∀ i : Fin r, (b i : Fin m → ZMod 2) ⬝ᵥ v = 0 := by
    intro v
    refine ⟨fun hv i ↦ Submodule.mem_euclideanDual'.mp (b i).2 v hv, fun hv ↦ ?_⟩
    rw [← Submodule.euclideanDual_euclideanDual W, Submodule.mem_euclideanDual']
    intro w hw
    have hw' : w = ∑ i : Fin r, b.repr ⟨w, hw⟩ i • (b i : Fin m → ZMod 2) := by
      have h := congrArg (Subtype.val : Submodule.euclideanDual W → Fin m → ZMod 2)
        (b.sum_repr ⟨w, hw⟩).symm
      rwa [Submodule.coe_sum] at h
    rw [hw']
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmul : ∀ j : Fin m, v j * ((b.repr ⟨w, hw⟩) i * (b i : Fin m → ZMod 2) j) =
        (b.repr ⟨w, hw⟩) i * (v j * (b i : Fin m → ZMod 2) j) := fun j ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum]
    have hvi : v ⬝ᵥ (b i : Fin m → ZMod 2) = 0 := by simpa [dotProduct_comm] using hv i
    rw [show (∑ j : Fin m, v j * (b i : Fin m → ZMod 2) j) = v ⬝ᵥ (b i : Fin m → ZMod 2) from rfl,
      hvi, mul_zero]
  let fac : Fin r → (Fin m → ZMod 2) → ZMod 2 := fun i x ↦
    1 + (b i : Fin m → ZMod 2) ⬝ᵥ (x + p₀)
  have hfac_mem : ∀ i : Fin r, fac i ∈ rmCode 1 m := fun i ↦ by
    have heq : fac i = (1 + (b i : Fin m → ZMod 2) ⬝ᵥ p₀) • (1 : (Fin m → ZMod 2) → ZMod 2) +
        ∑ j : Fin m, (b i : Fin m → ZMod 2) j • (fun x : Fin m → ZMod 2 ↦ x j) := by
      ext x
      simp only [fac, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
        smul_eq_mul, mul_one, mul_add, Finset.sum_add_distrib]
      ring
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem_rmCode (by omega) m))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (coord_mem_rmCode_one j))
  have hprod_eq : rmIndicator (L : Set (Fin m → ZMod 2)) = ∏ i : Fin r, fac i := by
    ext x; classical
    rw [rmIndicator_apply, Finset.prod_apply]
    by_cases hx : x ∈ (L : Set (Fin m → ZMod 2))
    · rw [ite_eq_left hx]
      have hv : x + p₀ ∈ W := by
        simpa [vsub_eq_sub, zmod2_vec_sub_eq_add] using AffineSubspace.vsub_mem_direction hx hp₀
      refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
      rw [show fac i x = 1 + (b i : Fin m → ZMod 2) ⬝ᵥ (x + p₀) from rfl,
        (hmem_W (x + p₀)).mp hv i, add_zero]
    · rw [ite_eq_right hx]
      have hv : x + p₀ ∉ W := fun hmem ↦ hx (by
        have h1 := AffineSubspace.vadd_mem_of_mem_direction hmem hp₀
        simpa [vadd_eq_add, add_assoc, zmod2_vec_add_self] using h1)
      have hex : ∃ i : Fin r, (b i : Fin m → ZMod 2) ⬝ᵥ (x + p₀) ≠ 0 := by
        by_contra hall; push Not at hall; exact hv ((hmem_W (x + p₀)).mpr hall)
      rcases hex with ⟨i₀, hi₀⟩
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
      rcases zmod2_eq_zero_or_one ((b i₀ : Fin m → ZMod 2) ⬝ᵥ (x + p₀)) with h0 | h1
      · exact False.elim (hi₀ h0)
      · change 1 + (b i₀ : Fin m → ZMod 2) ⬝ᵥ (x + p₀) = 0
        rw [h1, zmod2_add_self]
  rw [hprod_eq]
  have hprod_mem : ∀ s : Finset (Fin r), (∏ i ∈ s, fac i) ∈ rmCode (s.card : ℤ) m := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using one_mem_rmCode le_rfl m
    | cons i s hi ih =>
      rw [Finset.prod_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact rmCode_mul_mem (hfac_mem i) ih
  simpa using hprod_mem Finset.univ

/-- Left half `x ↦ f (Fin.cons 0 x)` of a binary word on `Fin (m + 1) → ZMod 2`. -/
def rmSplit₀ {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x ↦ f (Fin.cons 0 x)

/-- Right half `x ↦ f (Fin.cons 1 x)` of a binary word on `Fin (m + 1) → ZMod 2`. -/
def rmSplit₁ {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x ↦ f (Fin.cons 1 x)

@[simp] theorem rmSplit₀_apply {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    rmSplit₀ f x = f (Fin.cons 0 x) := by rfl

@[simp] theorem rmSplit₁_apply {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    rmSplit₁ f x = f (Fin.cons 1 x) := by rfl

@[simp] theorem rmSplit₀_add {m : ℕ} (f g : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    rmSplit₀ (f + g) = rmSplit₀ f + rmSplit₀ g := by rfl

@[simp] theorem rmSplit₁_add {m : ℕ} (f g : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    rmSplit₁ (f + g) = rmSplit₁ f + rmSplit₁ g := by rfl

private lemma split_reconstruct {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (x : Fin (m + 1) → ZMod 2) :
    f x = rmSplit₀ f (Fin.tail x) + x 0 * (rmSplit₀ f + rmSplit₁ f) (Fin.tail x) := by
  have hx := Fin.cons_self_tail x
  rcases zmod2_eq_zero_or_one (x 0) with h0 | h1
  · conv_lhs => rw [← hx, h0]
    simp [h0]
  · conv_lhs => rw [← hx, h1]
    simp only [h1, one_mul, Pi.add_apply, rmSplit₀_apply, rmSplit₁_apply]
    rw [← add_assoc, zmod2_add_self, zero_add]

private lemma split_reconstruct_ite {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (x : Fin (m + 1) → ZMod 2) :
    f x = if x 0 = 0 then rmSplit₀ f (Fin.tail x) else rmSplit₁ f (Fin.tail x) := by
  rw [split_reconstruct f x]
  rcases zmod2_eq_zero_or_one (x 0) with h0 | h1
  · simp [h0]
  · simp only [h1, one_ne_zero, ↓reduceIte, one_mul, Pi.add_apply]
    rw [← add_assoc, zmod2_add_self, zero_add]

/-- **Binary Plotkin $(u \mid u + v)$ recursion** for `rmCode`. -/
theorem mem_rmCode_succ_iff {m : ℕ} (r : ℤ) (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    f ∈ rmCode r (m + 1) ↔
      rmSplit₀ f ∈ rmCode r m ∧ rmSplit₀ f + rmSplit₁ f ∈ rmCode (r - 1) m := by
  constructor
  · intro hf
    rw [rmCode_def] at hf
    refine Submodule.span_induction ?_ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      (fun g₁ g₂ _ _ ⟨h0₁, h1₁⟩ ⟨h0₂, h1₂⟩ ↦ ⟨by simpa using Submodule.add_mem _ h0₁ h0₂, by
        have heq : rmSplit₀ (g₁ + g₂) + rmSplit₁ (g₁ + g₂) =
            (rmSplit₀ g₁ + rmSplit₁ g₁) + (rmSplit₀ g₂ + rmSplit₁ g₂) := by ext x; simp; ring
        rw [heq]; exact Submodule.add_mem _ h1₁ h1₂⟩)
      (fun c g _ ⟨h0, h1⟩ ↦ by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul]
          exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
        · simpa using And.intro h0 h1) hf
    rintro _ ⟨S, hS, rfl⟩
    let T : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.succ ∈ S
    have hT_card_not : (0 : Fin (m + 1)) ∉ S → T.card = S.card := fun h0 ↦ by
      refine Finset.card_bij (fun j _ ↦ j.succ) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun i hi ↦ ?_)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (fun h ↦ h0 (h ▸ hi))
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    have hT_card_mem : (0 : Fin (m + 1)) ∈ S → T.card + 1 = S.card := fun h0 ↦ by
      have hcard_erase : T.card = (S.erase 0).card := by
        refine Finset.card_bij (fun j _ ↦ j.succ)
          (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun i hi ↦ ?_)
        rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩
      have := Finset.card_erase_add_one h0; omega
    have hprod_rest : ∀ (b : ZMod 2) (x : Fin m → ZMod 2),
        ∏ i ∈ S.erase 0, (Fin.cons b x) i = rmMonomial T x := fun b x ↦ by
      rw [rmMonomial_apply]
      refine (Finset.prod_bij (fun j _ ↦ j.succ)
        (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun i hi ↦ by
          rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩)
        (fun j _ ↦ by simp)).symm
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · have hs0 : rmSplit₀ (rmMonomial S) = 0 := by
        ext x; rw [rmSplit₀_apply, rmMonomial_apply, ← Finset.mul_prod_erase S _ h0]; simp
      have hs1 : rmSplit₁ (rmMonomial S) = rmMonomial T := by
        ext x; rw [rmSplit₁_apply, rmMonomial_apply, ← Finset.mul_prod_erase S _ h0]
        simp [hprod_rest]
      rw [hs0, hs1, zero_add]
      refine ⟨Submodule.zero_mem _, rmMonomial_mem_rmCode ?_⟩
      have := hT_card_mem h0; omega
    · have herase : S.erase 0 = S := Finset.erase_eq_of_notMem h0
      have hs0 : rmSplit₀ (rmMonomial S) = rmMonomial T := by
        ext x; rw [rmSplit₀_apply, rmMonomial_apply, ← herase, hprod_rest]
      have hs1 : rmSplit₁ (rmMonomial S) = rmMonomial T := by
        ext x; rw [rmSplit₁_apply, rmMonomial_apply, ← herase, hprod_rest]
      rw [hs0, hs1]
      refine ⟨rmMonomial_mem_rmCode (by have := hT_card_not h0; omega), ?_⟩
      have hzero : rmMonomial T + rmMonomial T = 0 := by ext x; exact zmod2_add_self _
      rw [hzero]; exact Submodule.zero_mem _
  · rintro ⟨hu, hv⟩
    let lift₀ : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin (m + 1) → ZMod 2) → ZMod 2) :=
      { toFun := fun g x ↦ g (Fin.tail x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let lift₁ : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin (m + 1) → ZMod 2) → ZMod 2) :=
      { toFun := fun g x ↦ x 0 * g (Fin.tail x)
        map_add' := fun _ _ ↦ by ext x; simp [mul_add]
        map_smul' := fun _ _ ↦ by ext x; simp [mul_left_comm] }
    have hmem₀ : lift₀ (rmSplit₀ f) ∈ rmCode r (m + 1) := by
      rw [rmCode_def] at hu
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hu
      rintro _ ⟨T, hT, rfl⟩
      have heq : lift₀ (rmMonomial T) = rmMonomial (T.image Fin.succ) := by
        ext x
        simp [lift₀, rmMonomial, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h),
          Fin.tail]
      rw [heq]
      exact rmMonomial_mem_rmCode (by
        rw [Finset.card_image_of_injective _ (Fin.succ_injective _)]; exact hT)
    have hmem₁ : lift₁ (rmSplit₀ f + rmSplit₁ f) ∈ rmCode r (m + 1) := by
      rw [rmCode_def] at hv
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv
      rintro _ ⟨T, hT, rfl⟩
      have h0not : (0 : Fin (m + 1)) ∉ T.image Fin.succ := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j _ h; exact Fin.succ_ne_zero j h
      have heq : lift₁ (rmMonomial T) = rmMonomial (insert 0 (T.image Fin.succ)) := by
        ext x
        simp [lift₁, rmMonomial, Finset.prod_insert h0not,
          Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h), Fin.tail]
      rw [heq]
      refine rmMonomial_mem_rmCode ?_
      rw [Finset.card_insert_of_notMem h0not,
        Finset.card_image_of_injective _ (Fin.succ_injective _)]
      omega
    have hf_eq : f = lift₀ (rmSplit₀ f) + lift₁ (rmSplit₀ f + rmSplit₁ f) :=
      funext (split_reconstruct f)
    rw [hf_eq]; exact Submodule.add_mem _ hmem₀ hmem₁

theorem hammingNorm_eq_add_split {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    hammingNorm f = hammingNorm (rmSplit₀ f) + hammingNorm (rmSplit₁ f) := by
  let e : (ZMod 2 × (Fin m → ZMod 2)) ≃ (Fin (m + 1) → ZMod 2) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun x ↦ (x 0, Fin.tail x)
      left_inv := fun p ↦ Prod.ext (by simp) (by ext k; simp [Fin.tail])
      right_inv := fun x ↦ Fin.cons_self_tail x }
  simp only [hammingNorm, Finset.card_filter]
  rw [← Fintype.sum_equiv e (fun p ↦ if f (e p) ≠ 0 then 1 else 0)
    (fun x ↦ if f x ≠ 0 then 1 else 0) (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hz2 : ∀ g : ZMod 2 → ℕ, (∑ b : ZMod 2, g b) = g 0 + g 1 := fun g ↦ by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  rw [hz2]
  simp only [e, Equiv.coe_fn_mk, rmSplit₀_apply, rmSplit₁_apply]

/-! ### 4. Minimum weight and classification of minimum-weight codewords -/

theorem le_hammingNorm_of_mem_rmCode {r m : ℕ} (hrm : r ≤ m)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ rmCode (r : ℤ) m) (hc0 : c ≠ 0) :
    2 ^ (m - r) ≤ hammingNorm c := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simpa using Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hc0)
  | succ m ih =>
    by_cases htop : r = m + 1
    · subst htop; simpa using Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hc0)
    · have hrm' : r ≤ m := by omega
      obtain ⟨hu, hv⟩ := (mem_rmCode_succ_iff (r : ℤ) c).mp hc
      have hwt := hammingNorm_eq_add_split c
      set u := rmSplit₀ c
      set w := rmSplit₁ c
      set v := u + w
      by_cases hv0 : v = 0
      · have hwu : w = u := by
          ext x; exact ((zmod2_add_eq_zero_iff (u x) (w x)).mp (congrFun hv0 x)).symm
        have hu0 : u ≠ 0 := fun h ↦ hc0 (funext fun x ↦ by
          rw [split_reconstruct_ite c x, show rmSplit₀ c = u from rfl,
            show rmSplit₁ c = w from rfl, hwu, h]; simp)
        have ihu := ih hrm' hu hu0
        have hpow : 2 ^ (m + 1 - r) = 2 * 2 ^ (m - r) := by
          rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ']
        rw [hpow, hwt, hwu, ← two_mul]
        exact Nat.mul_le_mul_left 2 ihu
      · have hr_pos : 0 < r := by
          by_contra hr0
          have hr0' : r = 0 := by omega
          subst hr0'
          rw [Nat.cast_zero, zero_sub, rmCode_of_neg (by omega)] at hv
          exact hv0 ((Submodule.mem_bot _).mp hv)
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hv' : v ∈ rmCode (r' : ℤ) m := by simpa [Nat.cast_add, Nat.cast_one] using hv
        have ihv := ih (by omega) hv' hv0
        have htri := hammingNorm_add_add_two_mul_card_support_inter u w
        have hpow : 2 ^ (m + 1 - (r' + 1)) = 2 ^ (m - r') := by congr 1; omega
        rw [hpow]; change hammingNorm v + _ = _ at htri; omega

private lemma exists_flat_combine_parallel {m : ℕ}
    {L₀ L₁ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hL₀ : (L₀ : Set (Fin m → ZMod 2)).Nonempty)
    (hL₁ : (L₁ : Set (Fin m → ZMod 2)).Nonempty) (hdir : L₀.direction = L₁.direction) :
    ∃ L : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2),
      (L : Set (Fin (m + 1) → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) L.direction = Module.finrank (ZMod 2) L₀.direction + 1 ∧
      ∀ x : Fin (m + 1) → ZMod 2, rmIndicator (L : Set (Fin (m + 1) → ZMod 2)) x =
        if x 0 = 0 then rmIndicator (L₀ : Set (Fin m → ZMod 2)) (Fin.tail x)
        else rmIndicator (L₁ : Set (Fin m → ZMod 2)) (Fin.tail x) := by
  rcases hL₀ with ⟨p₀, hp₀⟩
  rcases hL₁ with ⟨p₁, hp₁⟩
  let a : Fin m → ZMod 2 := p₁ - p₀
  let φ : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun z ↦ Fin.tail z - z 0 • a
      map_add' := fun z₁ z₂ ↦ by
        ext j; simp only [Fin.tail, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun c z ↦ by
        ext j; simp only [Fin.tail, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let D : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2) := L₀.direction.comap φ
  let L : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2) := AffineSubspace.mk' (Fin.cons 0 p₀) D
  refine ⟨L, AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · let e : D ≃ₗ[ZMod 2] (ZMod 2 × L₀.direction) :=
      { toFun := fun z ↦ (z.1 0, ⟨φ z.1, z.2⟩)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp
        invFun := fun p ↦ ⟨Fin.cons p.1 (p.2.1 + p.1 • a), by
          change φ (Fin.cons p.1 (p.2.1 + p.1 • a)) ∈ L₀.direction
          have hφ : φ (Fin.cons p.1 (p.2.1 + p.1 • a)) = p.2.1 := by ext j; simp [φ]
          rw [hφ]; exact p.2.2⟩
        left_inv := fun z ↦ by
          ext j; refine Fin.cases (by simp) (fun k ↦ by simp [φ, Fin.tail]) j
        right_inv := fun p ↦ by ext <;> simp [φ] }
    rw [AffineSubspace.direction_mk', LinearEquiv.finrank_eq e, Module.finrank_prod,
      Module.finrank_self, add_comm]
  · intro x; classical
    have hmem : x ∈ L ↔ (if x 0 = 0 then Fin.tail x ∈ L₀ else Fin.tail x ∈ L₁) := by
      change φ (x - Fin.cons 0 p₀) ∈ L₀.direction ↔ _
      have hφ : φ (x - Fin.cons 0 p₀) = Fin.tail x - p₀ - x 0 • a := by ext j; simp [φ, Fin.tail]
      rw [hφ]
      rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx1
      · simp only [hx0, ↓reduceIte, zero_smul, sub_zero]
        simpa [vsub_eq_sub] using AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ (Fin.tail x)
      · simp only [hx1, one_ne_zero, ↓reduceIte, one_smul]
        have hsub : Fin.tail x - p₀ - a = Fin.tail x - p₁ := by simp [a]
        rw [hsub, hdir]
        simpa [vsub_eq_sub] using AffineSubspace.vsub_right_mem_direction_iff_mem hp₁ (Fin.tail x)
    by_cases hx0 : x 0 = 0
    · by_cases hxL : Fin.tail x ∈ L₀
      · have hx_in : x ∈ L := hmem.mpr (by simp [hx0, hxL])
        simp [hx0, hxL, hx_in]
      · have hx_not : x ∉ L := fun h ↦ hxL (by simpa [hx0] using hmem.mp h)
        simp [hx0, hxL, hx_not]
    · by_cases hxL : Fin.tail x ∈ L₁
      · have hx_in : x ∈ L := hmem.mpr (by simp [hx0, hxL])
        simp [hx0, hxL, hx_in]
      · have hx_not : x ∉ L := fun h ↦ hxL (by simpa [hx0] using hmem.mp h)
        simp [hx0, hxL, hx_not]

private lemma exists_flat_embed_slice {m : ℕ} (b : ZMod 2)
    {L' : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hL' : (L' : Set (Fin m → ZMod 2)).Nonempty) :
    ∃ L : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2),
      (L : Set (Fin (m + 1) → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) L.direction = Module.finrank (ZMod 2) L'.direction ∧
      ∀ x : Fin (m + 1) → ZMod 2, rmIndicator (L : Set (Fin (m + 1) → ZMod 2)) x =
        if x 0 = b then rmIndicator (L' : Set (Fin m → ZMod 2)) (Fin.tail x) else 0 := by
  rcases hL' with ⟨p', hp'⟩
  let ι₀ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
    { toFun := fun v ↦ Fin.cons 0 v
      map_add' := fun _ _ ↦ by ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j
      map_smul' := fun _ _ ↦ by ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j }
  have hi₀_inj : Function.Injective ι₀ := fun _ _ h ↦ by
    ext k; simpa [ι₀] using congrFun h k.succ
  let L : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2) :=
    AffineSubspace.mk' (Fin.cons b p') (L'.direction.map ι₀)
  refine ⟨L, AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact (Submodule.equivMapOfInjective ι₀ hi₀_inj L'.direction).symm.finrank_eq
  · intro x; classical
    have hmem : x ∈ L ↔ x 0 = b ∧ Fin.tail x ∈ L' := by
      change x -ᵥ Fin.cons b p' ∈ L'.direction.map ι₀ ↔ _
      constructor
      · rintro ⟨v, hv, hvx⟩
        have hx0 : x 0 = b := by
          have h0 := congrFun hvx 0
          simp only [ι₀, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, vsub_eq_sub, Pi.sub_apply]
            at h0
          exact sub_eq_zero.mp h0.symm
        refine ⟨hx0, (AffineSubspace.vsub_right_mem_direction_iff_mem hp' (Fin.tail x)).mp ?_⟩
        have htail : v = Fin.tail x -ᵥ p' := by
          ext k; have hk := congrFun hvx k.succ; simpa [ι₀, Fin.tail, vsub_eq_sub] using hk
        exact htail ▸ hv
      · rintro ⟨hx0, hxt⟩
        refine ⟨Fin.tail x - p', AffineSubspace.vsub_mem_direction hxt hp', ?_⟩
        ext j; refine Fin.cases (by simp [ι₀, hx0]) (fun k ↦ by simp [ι₀, Fin.tail]) j
    by_cases hxb : x 0 = b
    · by_cases hxt : Fin.tail x ∈ L'
      · have hx_in : x ∈ L := hmem.mpr ⟨hxb, hxt⟩
        simp [hxb, hxt, hx_in]
      · have hx_not : x ∉ L := fun h ↦ hxt (hmem.mp h).2
        simp [hxb, hxt, hx_not]
    · have hx_not : x ∉ L := fun h ↦ hxb (hmem.mp h).1
      simp [hxb, hx_not]

private lemma direction_eq_of_disjoint_union_eq {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {L₀ L₁ L₂ : AffineSubspace (ZMod 2) V}
    (hL₀ : (L₀ : Set V).Nonempty) (hL₁ : (L₁ : Set V).Nonempty)
    (hdisj : (L₀ : Set V) ∩ L₁ = ∅) (hunion : (L₀ : Set V) ∪ L₁ = L₂) :
    L₀.direction = L₁.direction := by
  rcases hL₀ with ⟨p₀, hp₀⟩
  rcases hL₁ with ⟨p₁, hp₁⟩
  have hle₀ : L₀ ≤ L₂ := fun x hx ↦ by rw [← SetLike.mem_coe, ← hunion]; exact Or.inl hx
  have hle₁ : L₁ ≤ L₂ := fun x hx ↦ by rw [← SetLike.mem_coe, ← hunion]; exact Or.inr hx
  have hsub₀ : L₀.direction ≤ L₂.direction := AffineSubspace.direction_le hle₀
  have hsub₁ : L₁.direction ≤ L₂.direction := AffineSubspace.direction_le hle₁
  have hnot₀ : p₁ - p₀ ∉ L₀.direction := fun hmem ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj p₁
      ⟨by simpa using AffineSubspace.vadd_mem_of_mem_direction hmem hp₀, hp₁⟩
  have hnot₁ : p₀ - p₁ ∉ L₁.direction := fun hmem ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj p₀
      ⟨hp₀, by simpa using AffineSubspace.vadd_mem_of_mem_direction hmem hp₁⟩
  refine le_antisymm ?_ ?_
  · intro v hv
    have hv₂ : v +ᵥ p₁ ∈ (L₂ : Set V) :=
      AffineSubspace.vadd_mem_of_mem_direction (hsub₀ hv) (hle₁ hp₁)
    rw [← hunion] at hv₂
    rcases hv₂ with hp₁v₀ | hp₁v₁
    · exact False.elim (hnot₀ (by
        simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hp₁v₀
          (AffineSubspace.vadd_mem_of_mem_direction hv hp₀)))
    · simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hp₁v₁ hp₁
  · intro v hv
    have hv₂ : v +ᵥ p₀ ∈ (L₂ : Set V) :=
      AffineSubspace.vadd_mem_of_mem_direction (hsub₁ hv) (hle₀ hp₀)
    rw [← hunion] at hv₂
    rcases hv₂ with hp₀v₀ | hp₀v₁
    · simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hp₀v₀ hp₀
    · exact False.elim (hnot₁ (by
        simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hp₀v₁
          (AffineSubspace.vadd_mem_of_mem_direction hv hp₁)))

private lemma mem_rmCode_and_hammingNorm_eq_imp :
    ∀ {m r : ℕ}, r ≤ m → ∀ c : (Fin m → ZMod 2) → ZMod 2,
      c ∈ rmCode (r : ℤ) m → hammingNorm c = 2 ^ (m - r) →
        ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
          (L : Set (Fin m → ZMod 2)).Nonempty ∧
            Module.finrank (ZMod 2) L.direction = m - r ∧
            c = rmIndicator (L : Set (Fin m → ZMod 2))
  | 0, r, hrm, c, _, hwt => by
    have hr0 : r = 0 := by omega
    subst hr0; simp only [Nat.sub_self, pow_zero] at hwt
    have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hwt
    have hval : c Fin.elim0 = 1 := by
      rcases zmod2_eq_zero_or_one (c Fin.elim0) with h0 | h1
      · exact False.elim (hc0 (funext fun x ↦ Subsingleton.elim x Fin.elim0 ▸ h0))
      · exact h1
    refine ⟨⊤, ⟨Fin.elim0, Set.mem_univ _⟩, ?_, ?_⟩
    · rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    · ext x; rw [Subsingleton.elim x Fin.elim0, hval]; simp
  | m + 1, r, hrm, c, hc, hwt => by
    by_cases htop : r = m + 1
    · subst htop; rw [Nat.sub_self, pow_zero] at hwt
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hwt
      have hcp : c p = 1 := by
        have hmem : p ∈ Finset.univ.filter fun x ↦ c x ≠ 0 := by rw [hp]; simp
        rcases zmod2_eq_zero_or_one (c p) with h0 | h1
        · exact False.elim ((Finset.mem_filter.mp hmem).2 h0)
        · exact h1
      refine ⟨({p} : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2)),
        ⟨p, AffineSubspace.mem_singleton p⟩, by simp, ?_⟩
      ext x; classical
      rw [AffineSubspace.coe_singleton, rmIndicator_apply]
      by_cases hxp : x = p
      · subst hxp; simp [hcp]
      · have hnot : x ∉ Finset.univ.filter fun y ↦ c y ≠ 0 := by
          rw [hp, Finset.mem_singleton]; exact hxp
        have hcx : c x = 0 := by simpa using hnot
        simp [hxp, hcx]
    · have hrm' : r ≤ m := by omega
      obtain ⟨hu, hv⟩ := (mem_rmCode_succ_iff (r : ℤ) c).mp hc
      have hwt_split := hammingNorm_eq_add_split c
      set u := rmSplit₀ c
      set w := rmSplit₁ c
      set v := u + w
      have hpow : 2 ^ (m + 1 - r) = 2 * 2 ^ (m - r) := by
        rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ']
      rw [hpow] at hwt
      by_cases hv0 : v = 0
      · have hwu : w = u := by
          ext x; exact ((zmod2_add_eq_zero_iff (u x) (w x)).mp (congrFun hv0 x)).symm
        have hu_wt : hammingNorm u = 2 ^ (m - r) := by
          have : hammingNorm u + hammingNorm u = 2 * 2 ^ (m - r) := by rw [← hwt, hwt_split, hwu]
          omega
        obtain ⟨L₀, hL₀, hdim₀, hu_eq⟩ := mem_rmCode_and_hammingNorm_eq_imp hrm' u hu hu_wt
        obtain ⟨L, hL, hdim, hL_eq⟩ := exists_flat_combine_parallel hL₀ hL₀ rfl
        refine ⟨L, hL, by rw [hdim, hdim₀]; omega, funext fun x ↦ ?_⟩
        rw [hL_eq x, split_reconstruct_ite c x, show rmSplit₀ c = u from rfl,
          show rmSplit₁ c = w from rfl, hwu, hu_eq]
      · have hr_pos : 0 < r := by
          by_contra hr0
          have hr0' : r = 0 := by omega
          subst hr0'
          rw [Nat.cast_zero, zero_sub, rmCode_of_neg (by omega)] at hv
          exact hv0 ((Submodule.mem_bot _).mp hv)
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hv_mem : v ∈ rmCode (r' : ℤ) m := by simpa [Nat.cast_add, Nat.cast_one] using hv
        have hpow' : 2 * 2 ^ (m - (r' + 1)) = 2 ^ (m - r') := by
          rw [← pow_succ', show m - (r' + 1) + 1 = m - r' by omega]
        by_cases hu0 : u = 0
        · have hvw : v = w := by simp [v, hu0]
          have hw_wt : hammingNorm w = 2 ^ (m - r') := by
            have : hammingNorm u = 0 := by simp [hu0]
            rw [← hpow']; omega
          obtain ⟨L₁, hL₁, hdim₁, hw_eq⟩ :=
            mem_rmCode_and_hammingNorm_eq_imp (by omega) w (hvw ▸ hv_mem) hw_wt
          obtain ⟨L, hL, hdim, hL_eq⟩ := exists_flat_embed_slice 1 hL₁
          refine ⟨L, hL, by rw [hdim, hdim₁]; omega, funext fun x ↦ ?_⟩
          rw [hL_eq x, split_reconstruct_ite c x, show rmSplit₀ c = u from rfl,
            show rmSplit₁ c = w from rfl, hu0, hw_eq]
          rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;> simp [hx0]
        · by_cases hw0 : w = 0
          · have hvu : v = u := by simp [v, hw0]
            have hu_wt : hammingNorm u = 2 ^ (m - r') := by
              have : hammingNorm w = 0 := by simp [hw0]
              rw [← hpow']; omega
            obtain ⟨L₀, hL₀, hdim₀, hu_eq⟩ :=
              mem_rmCode_and_hammingNorm_eq_imp (by omega) u (hvu ▸ hv_mem) hu_wt
            obtain ⟨L, hL, hdim, hL_eq⟩ := exists_flat_embed_slice 0 hL₀
            refine ⟨L, hL, by rw [hdim, hdim₀]; omega, funext fun x ↦ ?_⟩
            rw [hL_eq x, split_reconstruct_ite c x, show rmSplit₀ c = u from rfl,
              show rmSplit₁ c = w from rfl, hw0, hu_eq]
            simp
          · have hw_mem : w ∈ rmCode ((r' + 1 : ℕ) : ℤ) m := by
              have hv_le : v ∈ rmCode ((r' + 1 : ℕ) : ℤ) m := rmCode_mono (by omega) m hv_mem
              have hadd : w = u + v := by
                ext x; simp only [v, Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]
              rw [hadd]; exact Submodule.add_mem _ hu hv_le
            have hu_ge := le_hammingNorm_of_mem_rmCode hrm' hu hu0
            have hw_ge := le_hammingNorm_of_mem_rmCode hrm' hw_mem hw0
            have hu_wt : hammingNorm u = 2 ^ (m - (r' + 1)) := by omega
            have hw_wt : hammingNorm w = 2 ^ (m - (r' + 1)) := by omega
            obtain ⟨L₀, hL₀, hdim₀, hu_eq⟩ := mem_rmCode_and_hammingNorm_eq_imp hrm' u hu hu_wt
            obtain ⟨L₁, hL₁, hdim₁, hw_eq⟩ := mem_rmCode_and_hammingNorm_eq_imp hrm' w hw_mem hw_wt
            have htri := hammingNorm_add_add_two_mul_card_support_inter u w
            have hv_ge := le_hammingNorm_of_mem_rmCode (by omega) hv_mem hv0
            have hv_wt : hammingNorm v = 2 ^ (m - r') := by
              change hammingNorm v + _ = _ at htri; rw [← hpow'] at hv_ge ⊢; omega
            have hinter_card : (Finset.univ.filter fun y ↦ u y ≠ 0 ∧ w y ≠ 0).card = 0 := by
              change hammingNorm v + _ = _ at htri; rw [← hpow'] at hv_wt; omega
            have hdisj : (L₀ : Set (Fin m → ZMod 2)) ∩ L₁ = ∅ := by
              rw [Set.eq_empty_iff_forall_notMem]
              rintro y ⟨hy₀, hy₁⟩
              have hmem_f : y ∈ Finset.univ.filter fun y ↦ u y ≠ 0 ∧ w y ≠ 0 := by
                rw [Finset.mem_filter, hu_eq, hw_eq]; simp [hy₀, hy₁]
              rw [Finset.card_eq_zero.mp hinter_card] at hmem_f
              exact Finset.notMem_empty y hmem_f
            obtain ⟨L₂, _, _, hv_eq⟩ := mem_rmCode_and_hammingNorm_eq_imp (by omega) v hv_mem hv_wt
            have hunion : (L₀ : Set (Fin m → ZMod 2)) ∪ L₁ = L₂ := by
              have hsymm : symmDiff (L₀ : Set (Fin m → ZMod 2)) L₁ = L₂ := by
                apply rmIndicator_injective (Fin m → ZMod 2)
                rw [← rmIndicator_add, ← hu_eq, ← hw_eq, ← hv_eq]
              rw [← hsymm]; ext y; simp only [Set.mem_union, Set.mem_symmDiff]
              exact ⟨fun h ↦ h.elim (fun hy₀ ↦ Or.inl ⟨hy₀, fun hy₁ ↦
                Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hy₀, hy₁⟩⟩) (fun hy₁ ↦
                Or.inr ⟨hy₁, fun hy₀ ↦ Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hy₀, hy₁⟩⟩),
                fun h ↦ h.elim (fun hy ↦ Or.inl hy.1) (fun hy ↦ Or.inr hy.1)⟩
            have hdir := direction_eq_of_disjoint_union_eq hL₀ hL₁ hdisj hunion
            obtain ⟨L, hL, hdim, hL_eq⟩ := exists_flat_combine_parallel hL₀ hL₁ hdir
            refine ⟨L, hL, by rw [hdim, hdim₀]; omega, funext fun x ↦ ?_⟩
            rw [hL_eq x, split_reconstruct_ite c x, show rmSplit₀ c = u from rfl,
              show rmSplit₁ c = w from rfl, hu_eq, hw_eq]

/-- **Classification of minimum-weight codewords** in `rmCode (r : ℤ) m`. -/
theorem mem_rmCode_and_hammingNorm_eq_iff {r m : ℕ} (hrm : r ≤ m)
    (c : (Fin m → ZMod 2) → ZMod 2) :
    (c ∈ rmCode (r : ℤ) m ∧ hammingNorm c = 2 ^ (m - r)) ↔
      ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
        (L : Set (Fin m → ZMod 2)).Nonempty ∧
          Module.finrank (ZMod 2) L.direction = m - r ∧
          c = rmIndicator (L : Set (Fin m → ZMod 2)) := by
  refine ⟨fun ⟨hc, hwt⟩ ↦ mem_rmCode_and_hammingNorm_eq_imp hrm c hc hwt, ?_⟩
  rintro ⟨L, hL, hdim, rfl⟩
  refine ⟨rmIndicator_mem_rmCode_of_finrank hrm hL hdim, ?_⟩
  rw [hammingNorm_rmIndicator, ncard_affineSubspace_eq_pow_finrank_direction hL, hdim]

/-! ### 5. Affine transformations, discrete derivatives, and period quotients -/

/-- Construct an invertible binary matrix whose `0`-th row equals a given nonzero vector `v`. -/
theorem exists_gl_first_row_eq {m : ℕ} {v : Fin (m + 1) → ZMod 2} (hv : v ≠ 0) :
    ∃ A : GL (Fin (m + 1)) (ZMod 2),
      (Pi.single (0 : Fin (m + 1)) (1 : ZMod 2)) ᵥ* A.val = v := by
  have hex : ∃ k : Fin (m + 1), v k = 1 := by
    by_contra hall; push Not at hall; apply hv; ext j
    rcases zmod2_eq_zero_or_one (v j) with h0 | h1
    · exact h0
    · exact False.elim (hall j h1)
  rcases hex with ⟨k, hk⟩
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 k
  let v' : Fin (m + 1) → ZMod 2 := fun j ↦ v (τ j)
  have hv'0 : v' 0 = 1 := by simp [v', τ, hk]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = 0 then v' j else if i = j then 1 else 0
  have hMM : M * M = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = 0
    · subst hi; rw [Fin.sum_univ_succ]
      simp only [M, Matrix.of_apply, ↓reduceIte, hv'0, one_mul, Fin.succ_ne_zero]
      by_cases hj : j = 0
      · subst hj; simp [hv'0]
      · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
        simp only [Fin.succ_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, zmod2_add_self, (Fin.succ_ne_zero j').symm]
    · simp only [M, Matrix.of_apply, hi, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) :=
    Matrix.of fun i j ↦ if τ i = j then 1 else 0
  have hSS : S * S = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [S, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, τ, Equiv.swap_apply_self]
  let A : GL (Fin (m + 1)) (ZMod 2) :=
    ⟨M * S, S * M,
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc S S M, hSS, Matrix.one_mul, hMM],
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc M M S, hMM, Matrix.one_mul, hSS]⟩
  refine ⟨A, ?_⟩
  ext j
  simp only [A, Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, M, S, Matrix.of_apply]
  have hsum : (∑ x : Fin (m + 1), v' x * if τ x = j then 1 else 0) = v' (τ j) := by
    rw [Finset.sum_eq_single (τ j)]
    · simp [τ]
    · intro x _ hne
      have hne' : τ x ≠ j := fun h ↦ hne (by simpa [τ] using congrArg τ h)
      simp [hne']
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsum]; simp [v', τ]

/-- Affine equivalence on `Fin m → ZMod 2` given by `x ↦ x ᵥ* A.val + t`. -/
def rmAffineEquiv {m : ℕ} (A : GL (Fin m) (ZMod 2)) (t : Fin m → ZMod 2) :
    (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2) :=
  let L : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofLinearMap
      (Matrix.vecMulLinear A.val)
      (Matrix.vecMulLinear (A⁻¹).val)
      (LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, LinearMap.id_apply,
          Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one])
      (LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, LinearMap.id_apply,
          Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one])
  L.toAffineEquiv.trans (AffineEquiv.constVAdd (ZMod 2) (Fin m → ZMod 2) t)

theorem rmAffineEquiv_apply {m : ℕ} (A : GL (Fin m) (ZMod 2)) (t x : Fin m → ZMod 2) :
    rmAffineEquiv A t x = x ᵥ* A.val + t := by
  change t +ᵥ (x ᵥ* A.val) = x ᵥ* A.val + t
  rw [vadd_eq_add, add_comm]

theorem hammingNorm_comp_equiv {m : ℕ} (e : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) :
    hammingNorm (fun x ↦ f (e x)) = hammingNorm f := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; simpa using hy

/-- Discrete directional derivative $D_v f(x) = f(x) + f(x + v)$ over $\mathbb{F}_2^m$. -/
def discreteDeriv {m : ℕ} (v : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2) :
    (Fin m → ZMod 2) → ZMod 2 :=
  fun x ↦ f x + f (x + v)

theorem discreteDeriv_apply {m : ℕ} (v : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) : discreteDeriv v f x = f x + f (x + v) := by rfl

theorem discreteDeriv_add {m : ℕ} (v : Fin m → ZMod 2) (f g : (Fin m → ZMod 2) → ZMod 2) :
    discreteDeriv v (f + g) = discreteDeriv v f + discreteDeriv v g := by
  ext x; simp only [discreteDeriv_apply, Pi.add_apply]; ring

theorem discreteDeriv_rmIndicator_eq_zero {m : ℕ}
    {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)} {v : Fin m → ZMod 2}
    (hv : v ∈ L.direction) :
    discreteDeriv v (rmIndicator (L : Set (Fin m → ZMod 2))) = 0 := by
  ext x; rw [discreteDeriv_apply, Pi.zero_apply]
  have hiff : x + v ∈ (L : Set (Fin m → ZMod 2)) ↔ x ∈ (L : Set (Fin m → ZMod 2)) := by
    constructor
    · intro hxv
      have h1 := AffineSubspace.vadd_mem_of_mem_direction hv hxv
      have heq : v +ᵥ (x + v) = x := by
        simp only [vadd_eq_add]; rw [add_left_comm, zmod2_vec_add_self, add_zero]
      rwa [heq] at h1
    · intro hx
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv hx
  by_cases hx : x ∈ (L : Set (Fin m → ZMod 2))
  · have hxv : x + v ∈ (L : Set (Fin m → ZMod 2)) := hiff.mpr hx
    simp [hx, hxv, zmod2_add_self]
  · have hxv : x + v ∉ (L : Set (Fin m → ZMod 2)) := fun h ↦ hx (hiff.mp h)
    simp [hx, hxv]

/-- Taking a discrete derivative drops Reed–Muller order by at least `1`. -/
theorem discreteDeriv_mem_rmCode {m : ℕ} {r : ℤ} (v : Fin m → ZMod 2)
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ rmCode r m) :
    discreteDeriv v f ∈ rmCode (r - 1) m := by
  by_cases hv : v = 0
  · subst hv
    have h0 : discreteDeriv (0 : Fin m → ZMod 2) f = 0 := by
      ext x; simp [discreteDeriv_apply, zmod2_add_self]
    rw [h0]; exact Submodule.zero_mem _
  · cases m with
    | zero => exact False.elim (hv (Subsingleton.elim _ _))
    | succ m' =>
      obtain ⟨A, hA⟩ := exists_gl_first_row_eq hv
      let g : (Fin (m' + 1) → ZMod 2) → ZMod 2 := fun x ↦ f (x ᵥ* A.val)
      have hg : g ∈ rmCode r (m' + 1) := by
        simpa [g] using comp_affine_mem_rmCode A.val 0 hf
      have hsum : rmSplit₀ g + rmSplit₁ g ∈ rmCode (r - 1) m' :=
        ((mem_rmCode_succ_iff r g).mp hg).2
      let h : (Fin (m' + 1) → ZMod 2) → ZMod 2 := fun x ↦ (rmSplit₀ g + rmSplit₁ g) (Fin.tail x)
      have hh_mem : h ∈ rmCode (r - 1) (m' + 1) := by
        rw [mem_rmCode_succ_iff]
        have hs0 : rmSplit₀ h = rmSplit₀ g + rmSplit₁ g := by ext x; simp [h]
        have hs1 : rmSplit₁ h = rmSplit₀ g + rmSplit₁ g := by ext x; simp [h]
        refine ⟨by rwa [hs0], ?_⟩
        have h0 : rmSplit₀ h + rmSplit₁ h = 0 := by
          rw [hs0, hs1]; ext x; exact zmod2_add_self _
        rw [h0]; exact Submodule.zero_mem _
      have heq : (fun x ↦ h (x ᵥ* (A⁻¹).val)) = discreteDeriv v f := by
        ext x
        set y := x ᵥ* (A⁻¹).val
        have hyA : y ᵥ* A.val = x := by simp [y, Matrix.vecMul_vecMul]
        have hpair :
            ((Fin.cons (0 : ZMod 2) (Fin.tail y) : Fin (m' + 1) → ZMod 2) = y ∧
              (Fin.cons (1 : ZMod 2) (Fin.tail y) : Fin (m' + 1) → ZMod 2) =
                y + Pi.single 0 1) ∨
            ((Fin.cons (1 : ZMod 2) (Fin.tail y) : Fin (m' + 1) → ZMod 2) = y ∧
              (Fin.cons (0 : ZMod 2) (Fin.tail y) : Fin (m' + 1) → ZMod 2) =
                y + Pi.single 0 1) := by
          rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy1
          · left
            refine ⟨by rw [← hy0]; exact Fin.cons_self_tail y, ?_⟩
            ext j
            refine Fin.cases (by simp [hy0]) (fun k ↦ by simp [Fin.tail, Fin.succ_ne_zero]) j
          · right
            refine ⟨by rw [← hy1]; exact Fin.cons_self_tail y, ?_⟩
            ext j
            refine Fin.cases (by simp [hy1, zmod2_add_self])
              (fun k ↦ by simp [Fin.tail, Fin.succ_ne_zero]) j
        simp only [h, Pi.add_apply, rmSplit₀_apply, rmSplit₁_apply, g, discreteDeriv_apply]
        rcases hpair with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
        · rw [h0, h1', Matrix.add_vecMul, hyA, hA]
        · rw [h0, h1', Matrix.add_vecMul, hyA, hA, add_comm]
      rw [← heq]
      simpa using comp_affine_mem_rmCode (A⁻¹).val 0 hh_mem

theorem hammingNorm_discreteDeriv_add_two_mul {m : ℕ} (v : Fin m → ZMod 2)
    (f : (Fin m → ZMod 2) → ZMod 2) :
    hammingNorm (discreteDeriv v f) +
      2 * (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ f x ≠ 0 ∧ f (x + v) ≠ 0).card =
      2 * hammingNorm f := by
  let g : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ f (x + v)
  have hfg : discreteDeriv v f = f + g := rfl
  let e : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
    { toFun := (· + v), invFun := (· + v)
      left_inv := fun x ↦ by simp [add_assoc, zmod2_vec_add_self]
      right_inv := fun x ↦ by simp [add_assoc, zmod2_vec_add_self] }
  have hg_norm : hammingNorm g = hammingNorm f := hammingNorm_comp_equiv e f
  have h := hammingNorm_add_add_two_mul_card_support_inter f g
  rw [← hfg, hg_norm] at h
  simpa [g, two_mul] using h

theorem hammingNorm_discreteDeriv_le {m : ℕ} (v : Fin m → ZMod 2)
    (f : (Fin m → ZMod 2) → ZMod 2) :
    hammingNorm (discreteDeriv v f) ≤ 2 * hammingNorm f := by
  have := hammingNorm_discreteDeriv_add_two_mul v f; omega

theorem exists_agl_split_pos_le {m : ℕ} {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hge : 2 ≤ hammingNorm f) :
    ∃ (A : GL (Fin (m + 1)) (ZMod 2)) (t : Fin (m + 1) → ZMod 2),
      0 < hammingNorm (rmSplit₀ (fun x ↦ f (x ᵥ* A.val + t))) ∧
      hammingNorm (rmSplit₀ (fun x ↦ f (x ᵥ* A.val + t))) ≤
        hammingNorm (rmSplit₁ (fun x ↦ f (x ᵥ* A.val + t))) := by
  have h1lt : 1 < (Finset.univ.filter fun x : Fin (m + 1) → ZMod 2 ↦ f x ≠ 0).card := by
    rw [hammingNorm] at hge; omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1lt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have hqp : q + p ≠ 0 := fun h ↦ hpq ((zmod2_vec_add_eq_zero_iff q p).mp h).symm
  obtain ⟨A, hA⟩ := exists_gl_first_row_eq hqp
  let g : (Fin (m + 1) → ZMod 2) → ZMod 2 := fun x ↦ f (x ᵥ* A.val + p)
  have hg₀_pos : 0 < hammingNorm (rmSplit₀ g) := by
    refine hammingNorm_pos_iff.mpr fun h0 ↦ hp ?_
    have hz := congrFun h0 0
    have hact : (Fin.cons (0 : ZMod 2) (0 : Fin m → ZMod 2) : Fin (m + 1) → ZMod 2) = 0 := by
      ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    simpa [g, hact] using hz
  have hg₁_pos : 0 < hammingNorm (rmSplit₁ g) := by
    refine hammingNorm_pos_iff.mpr fun h0 ↦ hq ?_
    have hz := congrFun h0 0
    have hcons : (Fin.cons (1 : ZMod 2) (0 : Fin m → ZMod 2) : Fin (m + 1) → ZMod 2) =
        Pi.single 0 1 := by
      ext j; refine Fin.cases (by simp) (fun k ↦ by simp [Fin.succ_ne_zero]) j
    have hact : (Fin.cons (1 : ZMod 2) (0 : Fin m → ZMod 2) : Fin (m + 1) → ZMod 2) ᵥ* A.val + p =
        q := by
      rw [hcons, hA, add_assoc, zmod2_vec_add_self, add_zero]
    simpa [g, hact] using hz
  by_cases hle : hammingNorm (rmSplit₀ g) ≤ hammingNorm (rmSplit₁ g)
  · exact ⟨A, p, hg₀_pos, hle⟩
  · let t' : Fin (m + 1) → ZMod 2 := (Pi.single 0 1) ᵥ* A.val + p
    have hswap₀ : rmSplit₀ (fun x ↦ f (x ᵥ* A.val + t')) = rmSplit₁ g := by
      ext x
      have hcons : (Fin.cons (0 : ZMod 2) x : Fin (m + 1) → ZMod 2) + Pi.single 0 1 =
          Fin.cons 1 x := by
        ext j; refine Fin.cases (by simp) (fun k ↦ by simp [Fin.succ_ne_zero]) j
      simp only [rmSplit₀_apply, rmSplit₁_apply, g, t']
      rw [← add_assoc, ← Matrix.add_vecMul, hcons]
    have hswap₁ : rmSplit₁ (fun x ↦ f (x ᵥ* A.val + t')) = rmSplit₀ g := by
      ext x
      have hcons : (Fin.cons (1 : ZMod 2) x : Fin (m + 1) → ZMod 2) + Pi.single 0 1 =
          Fin.cons 0 x := by
        ext j; refine Fin.cases (by simp [zmod2_add_self]) (fun k ↦ by simp [Fin.succ_ne_zero]) j
      simp only [rmSplit₀_apply, rmSplit₁_apply, g, t']
      rw [← add_assoc, ← Matrix.add_vecMul, hcons]
    exact ⟨A, t', by rw [hswap₀]; exact hg₁_pos, by rw [hswap₀, hswap₁]; omega⟩

/-- If `f ∈ rmCode r (m + 1)` has a nonzero period `v`, then `f` pulls back to a word in
`rmCode r m` of half the Hamming weight. -/
theorem exists_quotient_of_discreteDeriv_eq_zero {m : ℕ} {r : ℤ}
    {v : Fin (m + 1) → ZMod 2} (hv : v ≠ 0) {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf : f ∈ rmCode r (m + 1)) (hderiv : discreteDeriv v f = 0) :
    ∃ (A : GL (Fin (m + 1)) (ZMod 2)) (g : (Fin m → ZMod 2) → ZMod 2),
      g ∈ rmCode r m ∧
      hammingNorm f = 2 * hammingNorm g ∧
      ∀ x : Fin (m + 1) → ZMod 2, f (x ᵥ* A.val) = g (Fin.tail x) := by
  obtain ⟨A, hA⟩ := exists_gl_first_row_eq hv
  let h : (Fin (m + 1) → ZMod 2) → ZMod 2 := fun x ↦ f (x ᵥ* A.val)
  have hh_mem : h ∈ rmCode r (m + 1) := by simpa [h] using comp_affine_mem_rmCode A.val 0 hf
  have hsplit := (mem_rmCode_succ_iff r h).mp hh_mem
  have hsame : rmSplit₁ h = rmSplit₀ h := by
    ext y
    have hdiff : (Fin.cons (1 : ZMod 2) y : Fin (m + 1) → ZMod 2) =
        (Fin.cons (0 : ZMod 2) y : Fin (m + 1) → ZMod 2) + Pi.single 0 1 := by
      ext j; refine Fin.cases (by simp) (fun k ↦ by simp [Fin.succ_ne_zero]) j
    have h0 := congrFun hderiv ((Fin.cons (0 : ZMod 2) y : Fin (m + 1) → ZMod 2) ᵥ* A.val)
    simp only [discreteDeriv_apply, Pi.zero_apply] at h0
    have h1 : (Fin.cons (1 : ZMod 2) y : Fin (m + 1) → ZMod 2) ᵥ* A.val =
        (Fin.cons (0 : ZMod 2) y : Fin (m + 1) → ZMod 2) ᵥ* A.val + v := by
      rw [hdiff, Matrix.add_vecMul, hA]
    simp only [rmSplit₁_apply, rmSplit₀_apply, h, h1]
    exact ((zmod2_add_eq_zero_iff _ _).mp h0).symm
  refine ⟨A, rmSplit₀ h, hsplit.1, ?_, fun x ↦ ?_⟩
  · have hnorm : hammingNorm h = hammingNorm f := by
      have heq : h = fun x ↦ f ((rmAffineEquiv A 0).toEquiv x) := by
        ext x; simp [h, rmAffineEquiv_apply]
      rw [heq, hammingNorm_comp_equiv]
    rw [← hnorm, hammingNorm_eq_add_split, hsame, two_mul]
  · change h x = rmSplit₀ h (Fin.tail x)
    rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx1
    · conv_lhs => rw [← Fin.cons_self_tail x, hx0]
      rfl
    · conv_lhs => rw [← Fin.cons_self_tail x, hx1]
      exact congrFun hsame (Fin.tail x)

/-- Projection `Fin.tail` as a linear map `(Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)`. -/
def tailLinearMap (m : ℕ) : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem tailLinearMap_apply (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    tailLinearMap m x = Fin.tail x := by rfl

theorem finrank_direction_comap_tail {m : ℕ}
    {L' : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hL' : (L' : Set (Fin m → ZMod 2)).Nonempty) :
    Module.finrank (ZMod 2) (L'.comap (tailLinearMap m).toAffineMap).direction =
      Module.finrank (ZMod 2) L'.direction + 1 := by
  rcases hL' with ⟨p', hp'⟩
  let q : Fin (m + 1) → ZMod 2 := Fin.cons (α := fun _ ↦ ZMod 2) 0 p'
  have hq : q ∈ L'.comap (tailLinearMap m).toAffineMap := by
    change Fin.tail (Fin.cons (α := fun _ ↦ ZMod 2) 0 p') ∈ L'
    simpa [Fin.tail_cons] using hp'
  have hdir : (L'.comap (tailLinearMap m).toAffineMap).direction =
      L'.direction.comap (tailLinearMap m) := by
    ext v
    rw [Submodule.mem_comap, ← AffineSubspace.vadd_mem_iff_mem_direction _ hp',
      ← AffineSubspace.vadd_mem_iff_mem_direction _ hq]
    simp only [AffineSubspace.mem_comap, LinearMap.coe_toAffineMap, vadd_eq_add, map_add]
    have hqt : tailLinearMap m q = p' := by
      change Fin.tail (Fin.cons (α := fun _ ↦ ZMod 2) 0 p') = p'; simp [Fin.tail_cons]
    rw [hqt]
  rw [hdir]
  let e : (L'.direction.comap (tailLinearMap m)) ≃ₗ[ZMod 2] (ZMod 2 × L'.direction) :=
    { toFun := fun v ↦ (v.1 0, ⟨Fin.tail v.1, v.2⟩)
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      invFun := fun p ↦ ⟨Fin.cons (α := fun _ ↦ ZMod 2) p.1 p.2.1, by
        change Fin.tail (Fin.cons (α := fun _ ↦ ZMod 2) p.1 p.2.1) ∈ L'.direction
        simp [Fin.tail_cons]⟩
      left_inv := fun v ↦ Subtype.ext (Fin.cons_self_tail v.1)
      right_inv := fun p ↦ by ext <;> simp [Fin.tail_cons] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self, add_comm]

end Papers.arxiv_2603_25219

end
