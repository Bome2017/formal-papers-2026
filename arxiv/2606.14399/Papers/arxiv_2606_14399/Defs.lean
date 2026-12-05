module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DrinfeldModular.TModuleExt
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Mul

/-!
# Core Definitions, Double-Dual Conjugation, and Dual Block Carriers for Triangular $t$-Modules

This module establishes the shared paper-level definitions and foundational carriers for
two-dimensional triangular Anderson $t$-modules $\Upsilon(\psi_1, \psi_2, \delta)$ studied in
`arXiv:2606.14399` (*Duality for $t$-modules: The Difficult Cases*):

1. **Evaluation faithfulness and base-change bridges**: over any algebraically closed (or
   infinite) field extension $L$ of $K$, skew polynomials and skew-polynomial matrices are
   uniquely determined by their $F$-linear operators on $L^d$
   (`eq_zero_of_evalLinearHom_eq_zero`, `matrixApply_eq_iff_of_isAlgClosed`).
2. **Triangular $t$-modules and duality conjectures**: higher-dimensional triangular $t$-modules
   (`IsTriangularTModule`), Cartier--Nishi / Weil--Barsotti duality (`CartierNishi`), and the
   conjectures (`ConjectureOne`, `ConjectureOneRaw`, `ConjectureTwo`), together with `DegreeRange`,
   `IsMonicTriangular`, `IsReduced`, and `IsALD`.
3. **Double-dual conjugation and isomorphism criterion**: the double-dual Drinfeld module
   `dblDualDrinfeld`, the diagonal conjugate `dblDualConj`, the unitriangular extension
   equivalence `ExtensionEquiv`, and the equivalence between `ExtensionEquiv` and the inner
   biderivation criterion $a_{r_1} {\delta^\vee}^\vee b_{r_2}^{-1} - \delta \in
   \mathrm{Der}_{\mathrm{in}}(\psi_2, \psi_1)$ (`extensionEquiv_dblDualConj_iff`).
4. **Canonical dual Drinfeld and upper-block dual $t$-module carriers**: the explicit matrix
   `dualDrinfeldMatrix` and $t$-module `dualDrinfeld` ($\psi^\vee$) of a Drinfeld module, the
   index-block constructor `finBlockMatrix`, and the upper-triangular block dual $t$-module
   `upperBlockDualTModule`.

## Main declarations

* `Papers.arxiv_2606_14399.eq_zero_of_evalLinearHom_eq_zero`
* `Papers.arxiv_2606_14399.matrixApply_eq_iff_of_isAlgClosed`
* `Papers.arxiv_2606_14399.IsTriangularTModule`, `Papers.arxiv_2606_14399.CartierNishi`
* `Papers.arxiv_2606_14399.ConjectureOneRaw`, `Papers.arxiv_2606_14399.ConjectureOne`,
  `Papers.arxiv_2606_14399.ConjectureTwo`
* `Papers.arxiv_2606_14399.ExtensionEquiv`, `Papers.arxiv_2606_14399.extensionEquiv_iff_inDerIn`
* `Papers.arxiv_2606_14399.finBlockMatrix`, `Papers.arxiv_2606_14399.dualDrinfeld`,
  `Papers.arxiv_2606_14399.upperBlockDualTModule`

## Source correspondence

* `DDC.tex:290-405` (Section 3): `IsTriangularTModule`, `ConjectureOne`, `ExtensionEquiv`,
  `DegreeRange`, `upperBlockDualTModule`.
* `DDC.tex:466-524` (Algorithm 2): `dualDrinfeldMatrix`, `dualDrinfeld`.
* `DDC.tex:923-926, 1010-1020`: `ConjectureTwo`, `IsReduced`, `IsALD`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

/-! ### 1. Skew-Polynomial Evaluation Faithfulness & Base-Change Bridges -/

section EvalFaithfulness

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Every algebraically closed field is infinite. -/
theorem infinite_of_isAlgClosed (L : Type w) [Field L] [IsAlgClosed L] : Infinite L := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  classical
  have hfinL : Fintype L := Fintype.ofFinite L
  let P : Polynomial L := (∏ x : L, (Polynomial.X - Polynomial.C x)) + 1
  have hdeg : 0 < P.degree := by
    have hnat : (∏ x : L, (Polynomial.X - Polynomial.C x)).natDegree = Fintype.card L := by
      rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ)
        (f := fun x : L ↦ Polynomial.X - Polynomial.C x)
        (fun x _ ↦ Polynomial.monic_X_sub_C x)]
      simp
    have hlt1 : (1 : Polynomial L).natDegree <
        (∏ x : L, (Polynomial.X - Polynomial.C x)).natDegree := by
      rw [Polynomial.natDegree_one, hnat]
      exact Nat.zero_lt_of_lt (Fintype.one_lt_card (α := L))
    have hP_deg : P.natDegree = Fintype.card L := by
      dsimp [P]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt1, hnat]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hP_deg]; exact Fintype.card_pos)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (ne_of_gt hdeg)
  have hprod0 : (∏ x : L, (r - x)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r)
  have hval : Polynomial.eval r P = (∏ x : L, (r - x)) + 1 := by
    simp [P, Polynomial.eval_prod]
  rw [hr, hprod0, zero_add] at hval
  exact zero_ne_one hval

private lemma sum_range_C_mul_X_pow (p : FrobeniusSkewPoly F K) :
    (∑ j ∈ Finset.range (p.natDegree + 1), C (p.coeff j) * X ^ j) = p := by
  refine TauCeti.OreExtension.ext fun n ↦ ?_
  rw [TauCeti.OreExtension.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (p.natDegree + 1),
      coeff (C (p.coeff j) * (X : FrobeniusSkewPoly F K) ^ j) n =
        if j = n then p.coeff n else 0 := by
    intro j _
    rw [TauCeti.OreExtension.X_pow_eq_monomial, TauCeti.OreExtension.C_mul_monomial,
      TauCeti.OreExtension.coeff_monomial]
    split_ifs with hjn
    · subst hjn; exact mul_one _
    · rfl
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hn
  · rfl
  · rw [not_lt] at hn
    exact (TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hn).symm

private lemma evalLinearHom_X_pow (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (n : ℕ) (x : L) :
    evalLinearHom F K L (X ^ n) x = x ^ (Nat.card F ^ n) := by
  induction n with
  | zero => simp
  | succ k ihk =>
    rw [pow_succ', map_mul]
    change evalLinearHom F K L X (evalLinearHom F K L (X ^ k) x) = x ^ (Nat.card F ^ (k + 1))
    rw [evalLinearHom_X, ihk, pow_succ, pow_mul]

private lemma polynomial_eval_finset_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    Polynomial.eval x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma polynomial_coeff_finset_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private def toOrdinaryPoly (L : Type w) [CommRing L] [Algebra K L]
    (p : FrobeniusSkewPoly F K) : Polynomial L :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (algebraMap K L (p.coeff j)) * Polynomial.X ^ (Nat.card F ^ j)

private lemma eval_toOrdinaryPoly (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (p : FrobeniusSkewPoly F K) (x : L) :
    Polynomial.eval x (toOrdinaryPoly (F := F) (K := K) L p) =
      evalLinearHom F K L p x := by
  conv_rhs => rw [← sum_range_C_mul_X_pow p]
  rw [map_sum, LinearMap.sum_apply]
  dsimp [toOrdinaryPoly]
  rw [polynomial_eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul]
  change algebraMap K L (p.coeff j) * x ^ Nat.card F ^ j =
    evalLinearHom F K L (C (p.coeff j)) (evalLinearHom F K L (X ^ j) x)
  rw [evalLinearHom_C, evalLinearHom_X_pow]

/-- If `evalLinearHom F K L p = 0` for an infinite `K`-field `L`, then `p = 0`. -/
theorem eq_zero_of_evalLinearHom_eq_zero (L : Type w) [Field L] [Infinite L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] {p : FrobeniusSkewPoly F K}
    (hp : ∀ x : L, evalLinearHom F K L p x = 0) : p = 0 := by
  classical
  let P := toOrdinaryPoly (F := F) (K := K) L p
  have hP0 : ∀ x : L, Polynomial.eval x P = 0 := fun x ↦ by
    dsimp [P]
    rw [eval_toOrdinaryPoly, hp x]
  have hP_eq_zero : P = 0 := by
    by_contra hne
    have hinf : (Set.univ : Set L).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set L) ⊆ (P.roots.toFinset : Set L) := by
      intro x _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hP0 x
    exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hpow_inj : Function.Injective (fun j : ℕ ↦ Nat.card F ^ j) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Nat.pow_lt_pow_right hq hlt).ne hab
    · exact (Nat.pow_lt_pow_right hq hgt).ne' hab
  refine TauCeti.OreExtension.ext fun j ↦ ?_
  rw [TauCeti.OreExtension.coeff_zero]
  by_cases hj : j < p.natDegree + 1
  · have hcoeff : P.coeff (Nat.card F ^ j) = algebraMap K L (p.coeff j) := by
      dsimp [P, toOrdinaryPoly]
      rw [polynomial_coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        by_cases h : Fintype.card F ^ j = Fintype.card F ^ b
        · rw [← Nat.card_eq_fintype_card] at h
          exact absurd (hpow_inj h) hbj.symm
        · simp [h]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hj))
    have h0 : algebraMap K L (p.coeff j) = 0 := by
      rw [← hcoeff, hP_eq_zero, Polynomial.coeff_zero]
    exact (map_eq_zero_iff (algebraMap K L) (RingHom.injective _)).mp h0
  · rw [not_lt] at hj
    exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hj

/-- Over an infinite `K`-field `L`, two matrices over `FrobeniusSkewPoly F K` agree iff they induce
the same `F`-linear map `L^n → L^m`. -/
theorem matrix_eq_of_matrixApply_eq (L : Type w) [Field L] [Infinite L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] {m n : ℕ}
    {M N : Matrix (Fin m) (Fin n) (FrobeniusSkewPoly F K)}
    (h : ∀ v : Fin n → L, TModule.matrixApply L M v = TModule.matrixApply L N v) :
    M = N := by
  classical
  refine Matrix.ext fun i j ↦ ?_
  rw [← sub_eq_zero]
  refine eq_zero_of_evalLinearHom_eq_zero (F := F) (K := K) L fun x ↦ ?_
  let v : Fin n → L := fun k ↦ if k = j then x else 0
  have hi := congrFun (h v) i
  simp only [TModule.matrixApply_apply] at hi
  have hvM : (∑ k : Fin n, evalLinearHom F K L (M i k) (v k)) =
      evalLinearHom F K L (M i j) x := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro k _ hk
      simp [v, hk]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  have hvN : (∑ k : Fin n, evalLinearHom F K L (N i k) (v k)) =
      evalLinearHom F K L (N i j) x := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro k _ hk
      simp [v, hk]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  rw [hvM, hvN] at hi
  simp [map_sub, hi]

/-- Over an algebraically closed extension `L` of `K`, `matrixApply L M = matrixApply L N` implies
`M = N`. -/
theorem matrixApply_eq_iff_of_isAlgClosed (L : Type w) [Field L] [IsAlgClosed L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] {m n : ℕ}
    (M N : Matrix (Fin m) (Fin n) (FrobeniusSkewPoly F K)) :
    (∀ v : Fin n → L, TModule.matrixApply L M v = TModule.matrixApply L N v) ↔ M = N := by
  have _ : Infinite L := infinite_of_isAlgClosed L
  exact ⟨matrix_eq_of_matrixApply_eq (F := F) (K := K) L, fun h v ↦ by rw [h]⟩

/-- Evaluating a base-changed skew polynomial over `L` equals evaluating the original skew
polynomial via the tower structure `K → L`. -/
@[simp]
theorem evalLinearHom_baseChangeAlgHom (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (p : FrobeniusSkewPoly F K) (x : L) :
    evalLinearHom F L L (baseChangeAlgHom F K (Algebra.algHom F K L) p) x =
      evalLinearHom F K L p x := by
  conv_lhs => rw [← sum_range_C_mul_X_pow p]
  conv_rhs => rw [← sum_range_C_mul_X_pow p]
  rw [map_sum, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, baseChangeAlgHom_C, baseChangeAlgHom_X, map_mul, map_mul]
  change evalLinearHom F L L (C (algebraMap K L (p.coeff j)))
      (evalLinearHom F L L (X ^ j) x) =
    evalLinearHom F K L (C (p.coeff j)) (evalLinearHom F K L (X ^ j) x)
  rw [evalLinearHom_C, evalLinearHom_C, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  exact (evalLinearHom_X_pow (F := F) (K := L) L j x).trans
    (evalLinearHom_X_pow (F := F) (K := K) L j x).symm

/-- Base change of a `TModule` preserves `pointAction` on `L`-points. -/
theorem TModule.baseChange_pointAction {θ : K} {d : ℕ} (Φ : TModule F K θ d) (L : Type w)
    [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (a : Polynomial F)
    (v : Fin d → L) :
    (Φ.baseChange (Algebra.algHom F K L)).pointAction L a v = Φ.pointAction L a v := by
  have heval : ∀ b : Polynomial F,
      (Φ.baseChange (Algebra.algHom F K L)).eval b =
        (Φ.eval b).map (baseChangeAlgHom F K (Algebra.algHom F K L)) := by
    intro b
    induction b using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
      refine Matrix.ext fun i j ↦ by simp
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
        map_pow, map_pow, TModule.eval_X, TModule.eval_X, TModule.baseChange_atT]
      have hpow : ∀ k : ℕ,
          (Φ.atT.map (baseChangeAlgHom F K (Algebra.algHom F K L))) ^ k =
            (Φ.atT ^ k).map (baseChangeAlgHom F K (Algebra.algHom F K L)) := by
        intro k
        induction k with
        | zero =>
          refine Matrix.ext fun i j ↦ ?_
          simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
          split_ifs <;> simp
        | succ m ihm =>
          rw [pow_succ, pow_succ, ihm]
          refine Matrix.ext fun i j ↦ ?_
          simp [Matrix.mul_apply, map_sum, map_mul]
      rw [hpow n]
      refine Matrix.ext fun i j ↦ by simp [Matrix.smul_apply]
  ext i
  simp only [TModule.pointAction_apply, TModule.matrixApply_apply, heval, Matrix.map_apply,
    evalLinearHom_baseChangeAlgHom]

end EvalFaithfulness

/-! ### 2. Triangular $t$-Modules, Double-Dual Conjugation, and Conjectures -/

section TriangularAndConjectures

/-- Helper predicate: `δ` lies in `derInSubmodule ψ₂.toTModule ψ₁.toTModule`. -/
def InDerIn {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]
    {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K) : Prop :=
  Biderivation.ofMatrix (Φ := ψ₂.toTModule) (Ψ := ψ₁.toTModule) (Matrix.of fun _ _ ↦ δ) ∈
    derInSubmodule ψ₂.toTModule ψ₁.toTModule

theorem inDerIn_iff {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]
    {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K) :
    InDerIn ψ₁ ψ₂ δ ↔ ∃ u : FrobeniusSkewPoly F K, δ = u * ψ₂.atT - ψ₁.atT * u := by
  rw [InDerIn, mem_derInSubmodule_iff_atX]
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U 0 0, ?_⟩
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (FrobeniusSkewPoly F K) ↦ M 0 0) hU
    simpa [Biderivation.ofMatrix_X, Matrix.mul_apply] using h00
  · rintro ⟨u, hu⟩
    refine ⟨Matrix.of fun _ _ ↦ u, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simpa [Biderivation.ofMatrix_X, Matrix.mul_apply] using hu

variable (F : Type u) (K : Type v) [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Leading coefficient of a Drinfeld module `ψ` is nonzero. -/
theorem DrinfeldModule.leadCoeff_ne_zero {θ : K} (ψ : DrinfeldModule F K θ) :
    ψ.leadCoeff ≠ 0 := by
  rw [DrinfeldModule.leadCoeff_def]
  exact TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr ψ.atT_ne_zero

/-- The degree condition `rk ψ₁ > deg_τ δ ≥ rk ψ₂` defining the difficult range of
two-dimensional triangular $t$-modules (`DDC.tex:387-390`). -/
def DegreeRange {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K) : Prop :=
  ψ₂.rank ≤ δ.natDegree ∧ δ.natDegree < ψ₁.rank

theorem degreeRange_iff {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) :
    DegreeRange F K ψ₁ ψ₂ δ ↔ ψ₂.rank ≤ δ.natDegree ∧ δ.natDegree < ψ₁.rank :=
  Iff.rfl

/-- Predicate expressing that both Drinfeld subquotients $\psi_1, \psi_2$ are monic. -/
def IsMonicTriangular {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) : Prop :=
  ψ₁.IsMonic ∧ ψ₂.IsMonic

@[simp, grind =]
theorem isMonicTriangular_iff {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) :
    IsMonicTriangular F K ψ₁ ψ₂ ↔ ψ₁.IsMonic ∧ ψ₂.IsMonic :=
  Iff.rfl

/-- A triangular $t$-module $\Upsilon(\psi_1, \psi_2, \delta)$ is *reduced* when
$\deg_\tau \delta < \max\{\mathrm{rk}\,\psi_1, \mathrm{rk}\,\psi_2\}$. -/
def IsReduced {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K) : Prop :=
  δ.natDegree < max ψ₁.rank ψ₂.rank

@[simp, grind =]
theorem isReduced_iff {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) :
    IsReduced F K ψ₁ ψ₂ δ ↔ δ.natDegree < max ψ₁.rank ψ₂.rank :=
  Iff.rfl

/-- A two-dimensional triangular $t$-module $\Upsilon(\psi_1, \psi_2, \delta)$ allows for
*Almost Low Degree* (`ALD`) biderivations when over some finite field extension $L$ of $K$,
$\Upsilon_L$ admits a reduced form $\Upsilon(\psi_{1,L}, \psi_{2,L}, \delta^{\mathrm{red}})$
with $\deg_\tau \delta^{\mathrm{red}} \le 3(\mathrm{rk}\,\psi_2 - 1)$ (`DDC.tex:1010-1020`). -/
def IsALD {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K) : Prop :=
  ∃ (L : Type v) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower F K L)
    (_ : FiniteDimensional K L) (δred : FrobeniusSkewPoly F L),
    have h₁ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₁.atT).natDegree := by
      rw [natDegree_baseChangeAlgHom]; exact ψ₁.pos_rank
    have h₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT).natDegree := by
      rw [natDegree_baseChangeAlgHom]; exact ψ₂.pos_rank
    InDerIn (ψ₁.baseChange (Algebra.algHom F K L) h₁)
      (ψ₂.baseChange (Algebra.algHom F K L) h₂)
      (baseChangeAlgHom F K (Algebra.algHom F K L) δ - δred) ∧
    δred.natDegree < max ψ₁.rank ψ₂.rank ∧
    δred.natDegree ≤ 3 * (ψ₂.rank - 1)

theorem isALD_iff {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K) :
    IsALD F K ψ₁ ψ₂ δ ↔
      ∃ (L : Type v) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower F K L)
        (_ : FiniteDimensional K L) (δred : FrobeniusSkewPoly F L),
        have h₁ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₁.atT).natDegree := by
          rw [natDegree_baseChangeAlgHom]; exact ψ₁.pos_rank
        have h₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT).natDegree := by
          rw [natDegree_baseChangeAlgHom]; exact ψ₂.pos_rank
        InDerIn (ψ₁.baseChange (Algebra.algHom F K L) h₁)
          (ψ₂.baseChange (Algebra.algHom F K L) h₂)
          (baseChangeAlgHom F K (Algebra.algHom F K L) δ - δred) ∧
        δred.natDegree < max ψ₁.rank ψ₂.rank ∧
        δred.natDegree ≤ 3 * (ψ₂.rank - 1) :=
  Iff.rfl

/-- A $d$-dimensional $t$-module $\Phi$ is in *lower-triangular Drinfeld coordinates* when all
entries strictly above the diagonal vanish and each diagonal entry is a Drinfeld module
(`DDC.tex:299-306`). -/
def IsLowerTriangularDrinfeld {θ : K} {d : ℕ} (Φ : TModule F K θ d) : Prop :=
  (∀ i j : Fin d, i < j → Φ.atT i j = 0) ∧
    (∀ i : Fin d, diffConstAlgHom F K (Φ.atT i i) = θ ∧ 0 < (Φ.atT i i).natDegree)

theorem isLowerTriangularDrinfeld_iff {θ : K} {d : ℕ} (Φ : TModule F K θ d) :
    IsLowerTriangularDrinfeld F K Φ ↔
      (∀ i j : Fin d, i < j → Φ.atT i j = 0) ∧
        (∀ i : Fin d, diffConstAlgHom F K (Φ.atT i i) = θ ∧ 0 < (Φ.atT i i).natDegree) :=
  Iff.rfl

/-- An arbitrary-dimension $t$-module $\Phi$ of dimension $d$ is *triangular* if, up to
$t$-module isomorphism over $K$, it admits lower-triangular coordinates whose diagonal $1\times 1$
subquotients are Drinfeld modules (`DDC.tex:293-306`). -/
def IsTriangularTModule {θ : K} {d : ℕ} (Φ : TModule F K θ d) : Prop :=
  ∃ Ψ : TModule F K θ d, Nonempty (TModule.Equiv Φ Ψ) ∧ IsLowerTriangularDrinfeld F K Ψ

theorem isTriangularTModule_iff {θ : K} {d : ℕ} (Φ : TModule F K θ d) :
    IsTriangularTModule F K Φ ↔
      ∃ Ψ : TModule F K θ d, Nonempty (TModule.Equiv Φ Ψ) ∧ IsLowerTriangularDrinfeld F K Ψ :=
  Iff.rfl

/-- Two-dimensional triangular $t$-modules satisfy `IsLowerTriangularDrinfeld`. -/
theorem triangularTModule_isLowerTriangular {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) :
    IsLowerTriangularDrinfeld F K (triangularTModule F K ψ₁ ψ₂ δ) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · rw [triangularTModule_atT]
      exact ⟨ψ₂.diffConst_eq, ψ₂.pos_rank⟩
    · rw [triangularTModule_atT]
      exact ⟨ψ₁.diffConst_eq, ψ₁.pos_rank⟩

/-- Two-dimensional triangular $t$-modules satisfy `IsTriangularTModule`. -/
theorem triangularTModule_isTriangular {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) :
    IsTriangularTModule F K (triangularTModule F K ψ₁ ψ₂ δ) :=
  ⟨triangularTModule F K ψ₁ ψ₂ δ, ⟨TModule.Equiv.refl _⟩,
    triangularTModule_isLowerTriangular F K ψ₁ ψ₂ δ⟩

/-- Full Cartier--Nishi and Weil--Barsotti property for a $t$-module $\Phi$: $\Phi$ admits a
dual $\Phi^\vee$, a double dual $(\Phi^\vee)^\vee \cong \Phi$, and a $t$-module $E$
representing $\mathrm{Ext}^1_\tau(\Phi^\vee, C)$ fitting into a short exact sequence
$0 \to \Phi \to E \to \mathbb{G}_{a,K}^s \to 0$. -/
def CartierNishi {θ : K} {d : ℕ} (Φ : TModule F K θ d) : Prop :=
  ∃ (m₁ m₂ mE s : ℕ) (Φdual : TModule F K θ m₁) (ΦdblDual : TModule F K θ m₂)
    (E : TModule F K θ mE) (ι : TModule.Hom Φ E) (π : TModule.Hom E (trivialTModule F K θ s)),
    RepresentsDual Φ Φdual ∧
    RepresentsDual Φdual ΦdblDual ∧
    Nonempty (TModule.Equiv ΦdblDual Φ) ∧
    RepresentsExtOne Φdual E ∧
    TModule.IsShortExact ι π

theorem cartierNishi_iff {θ : K} {d : ℕ} (Φ : TModule F K θ d) :
    CartierNishi F K Φ ↔
      ∃ (m₁ m₂ mE s : ℕ) (Φdual : TModule F K θ m₁) (ΦdblDual : TModule F K θ m₂)
        (E : TModule F K θ mE) (ι : TModule.Hom Φ E)
        (π : TModule.Hom E (trivialTModule F K θ s)),
        RepresentsDual Φ Φdual ∧
        RepresentsDual Φdual ΦdblDual ∧
        Nonempty (TModule.Equiv ΦdblDual Φ) ∧
        RepresentsExtOne Φdual E ∧
        TModule.IsShortExact ι π :=
  Iff.rfl

/-- Unconditional version of Conjecture 1 as literally printed at `DDC.tex:312-324` (omitting
non-nilpotence and rank $\ge 2$ assumptions). -/
def ConjectureOneRaw (θ : K) : Prop :=
  ∀ (d : ℕ) (Φ : TModule F K θ d), IsTriangularTModule F K Φ → CartierNishi F K Φ

theorem conjectureOneRaw_iff (θ : K) :
    ConjectureOneRaw F K θ ↔
      ∀ (d : ℕ) (Φ : TModule F K θ d), IsTriangularTModule F K Φ → CartierNishi F K Φ :=
  Iff.rfl

/-- Conjecture 1 (`DDC.tex:312-328`) for non-nilpotent triangular $t$-modules whose Drinfeld
subquotients have rank $\ge 2$. -/
def ConjectureOne (θ : K) : Prop :=
  ∀ (d : ℕ) (Φ : TModule F K θ d),
    Φ.NoNilpotence →
    (∃ Ψ : TModule F K θ d, Nonempty (TModule.Equiv Φ Ψ) ∧
      IsLowerTriangularDrinfeld F K Ψ ∧
      ∀ i : Fin d, 2 ≤ (Ψ.atT i i).natDegree) →
    CartierNishi F K Φ

theorem conjectureOne_iff (θ : K) :
    ConjectureOne F K θ ↔
      ∀ (d : ℕ) (Φ : TModule F K θ d),
        Φ.NoNilpotence →
        (∃ Ψ : TModule F K θ d, Nonempty (TModule.Equiv Φ Ψ) ∧
          IsLowerTriangularDrinfeld F K Ψ ∧
          ∀ i : Fin d, 2 ≤ (Ψ.atT i i).natDegree) →
        CartierNishi F K Φ :=
  Iff.rfl

/-- Conjecture 2 (`DDC.tex:923-926`): Cartier--Nishi duality for all two-dimensional
non-nilpotent triangular $t$-modules with $\mathrm{rk}\,\psi_1 > \mathrm{rk}\,\psi_2 > 1$. -/
def ConjectureTwo (θ : K) : Prop :=
  ∀ (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K),
    diffConstAlgHom F K δ = 0 →
    1 < ψ₂.rank →
    ψ₂.rank < ψ₁.rank →
    CartierNishi F K (triangularTModule F K ψ₁ ψ₂ δ)

theorem conjectureTwo_iff (θ : K) :
    ConjectureTwo F K θ ↔
      ∀ (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K),
        diffConstAlgHom F K δ = 0 →
        1 < ψ₂.rank →
        ψ₂.rank < ψ₁.rank →
        CartierNishi F K (triangularTModule F K ψ₁ ψ₂ δ) :=
  Iff.rfl

end TriangularAndConjectures

/-! ### 3. Unitriangular Extension Equivalence -/

section ExtensionEquiv

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Unitriangular extension equivalence between $\Upsilon(\psi_1, \psi_2, \delta_1)$ and
$\Upsilon(\psi_1, \psi_2, \delta_2)$ (i.e., isomorphism commuting with the exact sequence
$0 \to \psi_1 \to \Upsilon \to \psi_2 \to 0$). -/
def ExtensionEquiv {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ₁ δ₂ : FrobeniusSkewPoly F K) : Prop :=
  ∃ u : FrobeniusSkewPoly F K,
    (Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 : FrobeniusSkewPoly F K) else if i = 1 ∧ j = 0 then -u else 0) *
      (triangularTModule F K ψ₁ ψ₂ δ₁).atT =
      (triangularTModule F K ψ₁ ψ₂ δ₂).atT *
      (Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : FrobeniusSkewPoly F K) else if i = 1 ∧ j = 0 then -u else 0)

private lemma unitri_comm_of_eq {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    {δ₁ δ₂ : FrobeniusSkewPoly F K} (u : FrobeniusSkewPoly F K)
    (hu : δ₁ - δ₂ = u * ψ₂.atT - ψ₁.atT * u) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 : FrobeniusSkewPoly F K) else if i = 1 ∧ j = 0 then -u else 0) *
      (triangularTModule F K ψ₁ ψ₂ δ₁).atT =
      (triangularTModule F K ψ₁ ψ₂ δ₂).atT *
      (Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : FrobeniusSkewPoly F K) else if i = 1 ∧ j = 0 then -u else 0) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · dsimp
    have hL : ((Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : FrobeniusSkewPoly F K) else if i = 1 ∧ j = 0 then -u else 0) *
        (triangularTModule F K ψ₁ ψ₂ δ₁).atT) 1 0 = -(u * ψ₂.atT) + δ₁ := by
      simp [Matrix.mul_apply, triangularTModule_atT]
    have hR : ((triangularTModule F K ψ₁ ψ₂ δ₂).atT *
        (Matrix.of fun i j : Fin 2 ↦
          if i = j then (1 : FrobeniusSkewPoly F K) else if i = 1 ∧ j = 0 then -u else 0)) 1 0 =
        δ₂ + -(ψ₁.atT * u) := by
      simp [Matrix.mul_apply, triangularTModule_atT]
    rw [hL, hR]
    calc
      -(u * ψ₂.atT) + δ₁ = -(u * ψ₂.atT) + (δ₁ - δ₂) + δ₂ := by abel
      _ = -(u * ψ₂.atT) + (u * ψ₂.atT - ψ₁.atT * u) + δ₂ := by rw [hu]
      _ = δ₂ + -(ψ₁.atT * u) := by abel
  · simp [Matrix.mul_apply]

/-- Build an explicit `TModule.Equiv` from a witness `u` with `δ₁ - δ₂ = u * ψ₂ - ψ₁ * u`. -/
def extensionEquivToTModuleEquiv {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    {δ₁ δ₂ : FrobeniusSkewPoly F K} (u : FrobeniusSkewPoly F K)
    (hu : δ₁ - δ₂ = u * ψ₂.atT - ψ₁.atT * u) :
    TModule.Equiv (triangularTModule F K ψ₁ ψ₂ δ₁) (triangularTModule F K ψ₁ ψ₂ δ₂) :=
  let P : Matrix (Fin 2) (Fin 2) (FrobeniusSkewPoly F K) := Matrix.of fun i j ↦
    if i = j then 1 else if i = 1 ∧ j = 0 then -u else 0
  let Q : Matrix (Fin 2) (Fin 2) (FrobeniusSkewPoly F K) := Matrix.of fun i j ↦
    if i = j then 1 else if i = 1 ∧ j = 0 then u else 0
  have hPQ : P * Q = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply]
  have hQP : Q * P = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply]
  have hcomm : P * (triangularTModule F K ψ₁ ψ₂ δ₁).atT =
      (triangularTModule F K ψ₁ ψ₂ δ₂).atT * P := unitri_comm_of_eq u hu
  TModule.Equiv.ofConj P Q hPQ hQP
    (by rw [hcomm, Matrix.mul_assoc, hPQ, Matrix.mul_one])

theorem extensionEquiv_iff_inDerIn {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ₁ δ₂ : FrobeniusSkewPoly F K) :
    ExtensionEquiv ψ₁ ψ₂ δ₁ δ₂ ↔ InDerIn ψ₁ ψ₂ (δ₁ - δ₂) := by
  rw [ExtensionEquiv, inDerIn_iff]
  constructor
  · rintro ⟨u, hu⟩
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (FrobeniusSkewPoly F K) ↦ M 1 0) hu
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      triangularTModule_atT] at h10
    refine ⟨u, ?_⟩
    have hu' : -(u * ψ₂.atT) + δ₁ = δ₂ + -(ψ₁.atT * u) := by
      simpa [neg_mul, mul_neg] using h10
    rw [sub_eq_sub_iff_add_eq_add]
    calc
      δ₁ + ψ₁.atT * u = u * ψ₂.atT + (-(u * ψ₂.atT) + δ₁) + ψ₁.atT * u := by abel
      _ = u * ψ₂.atT + (δ₂ + -(ψ₁.atT * u)) + ψ₁.atT * u := by rw [hu']
      _ = u * ψ₂.atT + δ₂ := by abel
  · rintro ⟨u, hu⟩
    exact ⟨u, unitri_comm_of_eq u hu⟩

end ExtensionEquiv

/-! ### 4. Canonical Dual Drinfeld and Upper-Block Dual $t$-Module Carriers -/

section DualCarriers

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Assemble a $2 \times 2$ block matrix indexed by `Fin (m₁ + m₂)` from four blocks on `Fin m₁`
and `Fin m₂`. -/
def finBlockMatrix {R : Type*} {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₁) (Fin m₂) R)
    (C' : Matrix (Fin m₂) (Fin m₁) R) (D : Matrix (Fin m₂) (Fin m₂) R) :
    Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) R :=
  Matrix.of fun i j ↦
    Fin.addCases
      (fun i₁ ↦ Fin.addCases (fun j₁ ↦ A i₁ j₁) (fun j₂ ↦ B i₁ j₂) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ C' i₂ j₁) (fun j₂ ↦ D i₂ j₂) j)
      i

@[simp, grind =]
theorem finBlockMatrix_castAdd_castAdd {R : Type*} {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₁) (Fin m₂) R)
    (C' : Matrix (Fin m₂) (Fin m₁) R) (D : Matrix (Fin m₂) (Fin m₂) R)
    (i₁ j₁ : Fin m₁) :
    finBlockMatrix A B C' D (Fin.castAdd m₂ i₁) (Fin.castAdd m₂ j₁) = A i₁ j₁ := by
  simp [finBlockMatrix]

@[simp, grind =]
theorem finBlockMatrix_castAdd_natAdd {R : Type*} {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₁) (Fin m₂) R)
    (C' : Matrix (Fin m₂) (Fin m₁) R) (D : Matrix (Fin m₂) (Fin m₂) R)
    (i₁ : Fin m₁) (j₂ : Fin m₂) :
    finBlockMatrix A B C' D (Fin.castAdd m₂ i₁) (Fin.natAdd m₁ j₂) = B i₁ j₂ := by
  simp [finBlockMatrix]

@[simp, grind =]
theorem finBlockMatrix_natAdd_castAdd {R : Type*} {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₁) (Fin m₂) R)
    (C' : Matrix (Fin m₂) (Fin m₁) R) (D : Matrix (Fin m₂) (Fin m₂) R)
    (i₂ : Fin m₂) (j₁ : Fin m₁) :
    finBlockMatrix A B C' D (Fin.natAdd m₁ i₂) (Fin.castAdd m₂ j₁) = C' i₂ j₁ := by
  simp [finBlockMatrix]

@[simp, grind =]
theorem finBlockMatrix_natAdd_natAdd {R : Type*} {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₁) (Fin m₂) R)
    (C' : Matrix (Fin m₂) (Fin m₁) R) (D : Matrix (Fin m₂) (Fin m₂) R)
    (i₂ j₂ : Fin m₂) :
    finBlockMatrix A B C' D (Fin.natAdd m₁ i₂) (Fin.natAdd m₁ j₂) = D i₂ j₂ := by
  simp [finBlockMatrix]

/-- Explicit matrix of the dual $t$-module $\psi^\vee$ of a Drinfeld module $\psi$ of rank $r$
in the canonical basis $\{\tau, \tau^2, \dots, \tau^{r-1}\}$ (`DDC.tex:466-524`). -/
def dualDrinfeldMatrix {θ : K} (ψ : DrinfeldModule F K θ) :
    Matrix (Fin (ψ.rank - 1)) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F K) :=
  Matrix.of fun i m ↦
    if m.1 + 1 < ψ.rank - 1 then
      (if i.1 = m.1 then C θ else 0) + (if i.1 = m.1 + 1 then X else 0)
    else
      (if i.1 = ψ.rank - 2 then C θ else 0) -
        C (ψ.atT.coeff (i.1 + 1) / ψ.leadCoeff) * X +
        (if i.1 = 0 then C ((frobPow F K 1 ψ.leadCoeff)⁻¹) * X ^ 2 else 0)

theorem dualDrinfeldMatrix_apply {θ : K} (ψ : DrinfeldModule F K θ)
    (i m : Fin (ψ.rank - 1)) :
    dualDrinfeldMatrix ψ i m =
      if m.1 + 1 < ψ.rank - 1 then
        (if i.1 = m.1 then C θ else 0) + (if i.1 = m.1 + 1 then X else 0)
      else
        (if i.1 = ψ.rank - 2 then C θ else 0) -
          C (ψ.atT.coeff (i.1 + 1) / ψ.leadCoeff) * X +
          (if i.1 = 0 then C ((frobPow F K 1 ψ.leadCoeff)⁻¹) * X ^ 2 else 0) := by
  rfl

theorem dualDrinfeldMatrix_diffConst {θ : K} (ψ : DrinfeldModule F K θ) :
    (dualDrinfeldMatrix ψ).map (diffConstAlgHom F K) =
      θ • (1 : Matrix (Fin (ψ.rank - 1)) (Fin (ψ.rank - 1)) K) := by
  refine Matrix.ext fun i m ↦ ?_
  have hm_lt := m.isLt
  simp only [Matrix.map_apply, dualDrinfeldMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fin.ext_iff]
  by_cases hcol : m.1 + 1 < ψ.rank - 1
  · simp only [hcol, ↓reduceIte, map_add]
    split_ifs <;> simp
  · simp only [hcol, ↓reduceIte]
    have hm_eq : m.1 = ψ.rank - 2 := by omega
    rw [hm_eq]
    split_ifs <;> simp

/-- The dual Anderson $t$-module $\psi^\vee$ of dimension $\mathrm{rk}\,\psi - 1$ associated to a
Drinfeld module $\psi$ (`DDC.tex:466-524`). -/
def dualDrinfeld {θ : K} (ψ : DrinfeldModule F K θ) : TModule F K θ (ψ.rank - 1) :=
  TModule.mkOfNoNilpotence (dualDrinfeldMatrix ψ) (dualDrinfeldMatrix_diffConst ψ)

@[simp, grind =]
theorem dualDrinfeld_atT {θ : K} (ψ : DrinfeldModule F K θ) :
    (dualDrinfeld ψ).atT = dualDrinfeldMatrix ψ := by
  simp [dualDrinfeld]

theorem dualDrinfeld_noNilpotence {θ : K} (ψ : DrinfeldModule F K θ) :
    (dualDrinfeld ψ).NoNilpotence :=
  TModule.noNilpotence_mkOfNoNilpotence _ _

/-- Upper-triangular block $t$-module $\begin{pmatrix} \psi_2^\vee & \Delta \\ 0 & \psi_1^\vee
\end{pmatrix}$ of dimension $(\mathrm{rk}\,\psi_2 - 1) + (\mathrm{rk}\,\psi_1 - 1)$ associated to
any off-diagonal block $\Delta$ with $\partial\Delta = 0$ (`DDC.tex:399-405`). -/
def upperBlockDualTModule {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) :
    TModule F K θ ((ψ₂.rank - 1) + (ψ₁.rank - 1)) :=
  TModule.mkOfNoNilpotence
    (finBlockMatrix (dualDrinfeld ψ₂).atT Δ 0 (dualDrinfeld ψ₁).atT)
    (by
      refine Matrix.ext fun i j ↦ ?_
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · have h := congrArg (fun M ↦ M i₁ j₁) (dualDrinfeldMatrix_diffConst ψ₂)
          simpa [Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff] using h
        · have hij : (Fin.castAdd (ψ₁.rank - 1) i₁) ≠ (Fin.natAdd (ψ₂.rank - 1) j₂) := by
            have := i₁.isLt; simp [Fin.ext_iff]; omega
          simp [hij, hΔ]
      · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · have hij : (Fin.natAdd (ψ₂.rank - 1) i₂) ≠ (Fin.castAdd (ψ₁.rank - 1) j₁) := by
            have := j₁.isLt; simp [Fin.ext_iff]; omega
          simp [hij]
        · have h := congrArg (fun M ↦ M i₂ j₂) (dualDrinfeldMatrix_diffConst ψ₁)
          simpa [Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff] using h)

@[simp, grind =]
theorem upperBlockDualTModule_atT {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) :
    (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ).atT =
      finBlockMatrix (dualDrinfeld ψ₂).atT Δ 0 (dualDrinfeld ψ₁).atT := by
  simp [upperBlockDualTModule]

theorem upperBlockDualTModule_noNilpotence {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) :
    (upperBlockDualTModule ψ₁ ψ₂ Δ hΔ).NoNilpotence :=
  TModule.noNilpotence_mkOfNoNilpotence _ _

end DualCarriers

end Papers.arxiv_2606_14399

end
