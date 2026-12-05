module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Akil Narayan, John Turnage,
   "Constructive Tchakaloff results and well-conditioned quadrature through randomized least
   squares", arXiv:2609.09506, https://arxiv.org/abs/2609.09506. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09506.Functional
public import Papers.arxiv_2609_09506.Quadrature
public import PaperLib.Optimization.Conic.SparseNNLS

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Carathéodory–Steinitz Pruning and Variants for Exact Quadrature Rules

This module formalizes Section 5 (`subsec:reduced`, and the conjugate-symmetry remark) and
Appendix B.3 of Filip Bělík, Akil Narayan, and John Turnage, *"Constructive
Tchakaloff results and well-conditioned quadrature through randomized least squares"*
(`arXiv:2609.09506`).

## Main declarations

- `vandermondeMatrix`, `exactOnSubmodule_iff_mulVec_eq`,
  `exactOnSubmodule_iff_transpose_vandermonde`, `isExactOnV_iff_transpose_vandermonde`:
  equivalence between exactness of a quadrature rule on a finite-dimensional subspace `V` and
  the moment linear system `Vᵀ w = ℓ`.
- `positive_caratheodory_pruning` (`thm:caratheodory`),
  `positive_caratheodory_pruning_conjClosed`, `positive_caratheodory_pruning_trialSubmodule`:
  positive Carathéodory–Steinitz pruning to at most `N` nodes with strictly positive weights.
- `positive_pruned_quadCondNum_one`, `positive_pruned_quadCondNum_one_integralFunctional`
  (`rem:positive-pruned-stability`): sharp unweighted condition number `κ_1 = L(1).re` (and `= 1`
  for `integralFunctional` on a probability measure) when `1 ∈ V`.
- `algebraic_pruning`, `algebraic_pruning_trialSubmodule` (`lem:algebraic-pruning`): generic
  algebraic pruning over any field `𝕜` to at most `N` nonzero weights.
- `complex_nonnegative_pruning`, `complex_nonnegative_pruning_trialSubmodule`
  (`cor:caratheodory_complex`), `finrank_conjClosureSubmodule_le_of_conjPairs`,
  `conjugate_symmetry_pruning`: complex nonnegative pruning to at most `2 * N` nodes, sharpened
  to `2 * N - 2 * J` when `2 * J` basis elements appear in conjugate pairs.

## Source correspondence

- `caratheodory.tex` (`\label{subsec:reduced}`–
  `\label{cor:caratheodory_complex}`, lines 1–213).
- `lemmas.tex` (`\label{app:caratheodory}`, lines 401–465).

## Formalization Notes

None for the declarations in this file.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09506

open MeasureTheory Complex
open scoped BigOperators Matrix

/-! ### 1. Moment-System Equivalence and Vandermonde Evaluation Matrix -/

section MomentSystem

/-- Pointwise evaluation (Vandermonde) matrix `V_{m,n} = φ_n(x_m)` (`caratheodory.tex:19-20`). -/
def vandermondeMatrix {D : Type*} {𝕜 : Type*} {M N : ℕ}
    (φ : Fin N → D → 𝕜) (x : Fin M → D) : Matrix (Fin M) (Fin N) 𝕜 :=
  Matrix.of fun m n ↦ φ n (x m)

lemma vandermondeMatrix_def {D : Type*} {𝕜 : Type*} {M N : ℕ}
    (φ : Fin N → D → 𝕜) (x : Fin M → D) :
    vandermondeMatrix φ x = Matrix.of fun m n ↦ φ n (x m) := by rfl

@[simp]
lemma vandermondeMatrix_apply {D : Type*} {𝕜 : Type*} {M N : ℕ}
    (φ : Fin N → D → 𝕜) (x : Fin M → D) (m : Fin M) (n : Fin N) :
    vandermondeMatrix φ x m n = φ n (x m) := by rfl

/-- Exactness of `(x, w)` for `L` on `V` is equivalent to the moment system
`(Matrix.of fun i m ↦ (b i).1 (x m)) *ᵥ w = fun i ↦ L (b i)` for any basis `b` of `V`
(`caratheodory.tex:16-30`). -/
theorem exactOnSubmodule_iff_mulVec_eq {D : Type*} {𝕜 : Type*} [CommRing 𝕜]
    {V : Submodule 𝕜 (D → 𝕜)} {ι : Type*} [Finite ι] (b : Module.Basis ι 𝕜 V)
    (L : V →ₗ[𝕜] 𝕜) {M : ℕ} (x : Fin M → D) (w : Fin M → 𝕜) :
    (∀ v : V, ∑ m : Fin M, w m * v.1 (x m) = L v) ↔
      (Matrix.of fun i m ↦ (b i).1 (x m)) *ᵥ w = fun i ↦ L (b i) := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro hex
    ext i
    rw [Matrix.mulVec, dotProduct]
    simpa only [Matrix.of_apply, mul_comm] using hex (b i)
  · intro hmul v
    have hv : v = ∑ i : ι, b.repr v i • b i := (b.sum_repr v).symm
    have hcoeff : ∀ i : ι, ∑ m : Fin M, w m * (b i).1 (x m) = L (b i) := fun i ↦ by
      have hi := congrFun hmul i
      rw [Matrix.mulVec, dotProduct] at hi
      simpa only [Matrix.of_apply, mul_comm] using hi
    calc
      ∑ m : Fin M, w m * v.1 (x m)
          = ∑ m : Fin M, w m * (∑ i : ι, b.repr v i • (b i).1 (x m)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            conv_lhs => rw [hv]
            simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply]
      _ = ∑ i : ι, b.repr v i * (∑ m : Fin M, w m * (b i).1 (x m)) := by
            simp_rw [smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ i : ι, b.repr v i * L (b i) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]
      _ = L (∑ i : ι, b.repr v i • b i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ = L v := by rw [← hv]

/-- Transpose-Vandermonde formulation of `exactOnSubmodule_iff_mulVec_eq` on `Fin d`. -/
theorem exactOnSubmodule_iff_transpose_vandermonde {D : Type*} {𝕜 : Type*} [CommRing 𝕜]
    {V : Submodule 𝕜 (D → 𝕜)} {d : ℕ} (b : Module.Basis (Fin d) 𝕜 V)
    (L : V →ₗ[𝕜] 𝕜) {M : ℕ} (x : Fin M → D) (w : Fin M → 𝕜) :
    (∀ v : V, ∑ m : Fin M, w m * v.1 (x m) = L v) ↔
      (vandermondeMatrix (fun i ↦ (b i).1) x)ᵀ *ᵥ w = fun i ↦ L (b i) := by
  have hmat : (vandermondeMatrix (fun i ↦ (b i).1) x)ᵀ =
      Matrix.of fun i m ↦ (b i).1 (x m) := by
    ext i m
    simp [vandermondeMatrix_apply]
  rw [hmat]
  exact exactOnSubmodule_iff_mulVec_eq b L x w

/-- Exactness on `trialSubmodule φ` is equivalent to
`(vandermondeMatrix φ x)ᵀ *ᵥ w = momentVector φ L` (`caratheodory.tex:23-29`). -/
theorem isExactOnV_iff_transpose_vandermonde {D : Type*} {N : ℕ} (φ : Fin N → D → ℂ)
    (L : trialSubmodule φ →ₗ[ℂ] ℂ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ) :
    IsExactOnV φ L x w ↔ (vandermondeMatrix φ x)ᵀ *ᵥ w = momentVector φ L := by
  rw [isExactOnV_def]
  constructor
  · intro hex
    ext n
    rw [Matrix.mulVec, dotProduct, momentVector_def]
    have hn := hex ⟨φ n, basis_mem_trialSubmodule φ n⟩
    rw [quadEval_def] at hn
    simpa only [Matrix.transpose_apply, vandermondeMatrix_apply, mul_comm] using hn
  · intro hmul v
    have hv_mem : v.1 ∈ Submodule.span ℂ (Set.range φ) := by
      rw [← trialSubmodule_def]
      exact v.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
    obtain ⟨c, hc⟩ := hv_mem
    have hv_eq : v = ∑ n : Fin N, c n • ⟨φ n, basis_mem_trialSubmodule φ n⟩ := by
      ext y
      rw [← hc]
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hcoeff : ∀ n : Fin N, ∑ m : Fin M, w m * φ n (x m) = momentVector φ L n := fun n ↦ by
      have hn := congrFun hmul n
      rw [Matrix.mulVec, dotProduct] at hn
      simpa only [Matrix.transpose_apply, vandermondeMatrix_apply, mul_comm] using hn
    rw [quadEval_def]
    calc
      ∑ m : Fin M, w m * v.1 (x m)
          = ∑ m : Fin M, w m * (∑ n : Fin N, c n * φ n (x m)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← hc]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = ∑ n : Fin N, c n * (∑ m : Fin M, w m * φ n (x m)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ n : Fin N, c n * momentVector φ L n := by
            refine Finset.sum_congr rfl fun n _ ↦ by rw [hcoeff n]
      _ = L v := by
            conv_rhs => rw [hv_eq, map_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [map_smul, smul_eq_mul, momentVector_def]

end MomentSystem

/-! ### 2. Positive Carathéodory–Steinitz Pruning -/

section PositivePruning

/-- **Positive Carathéodory–Steinitz pruning** (`thm:caratheodory`): any nonnegative exact
quadrature rule `(x, w)` on an `ℝ`-subspace `V ⊆ D → ℝ` with `dim_ℝ V ≤ N` can be pruned to a
nested exact rule of size `Mtilde ≤ N` with strictly positive weights. -/
theorem positive_caratheodory_pruning {D : Type*} {V : Submodule ℝ (D → ℝ)}
    [FiniteDimensional ℝ V] {N : ℕ} (hdim : Module.finrank ℝ V ≤ N)
    (L : V →ₗ[ℝ] ℝ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hex : ∀ v : V, ∑ m : Fin M, w m * v.1 (x m) = L v) :
    ∃ (Mtilde : ℕ) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → ℝ),
      Mtilde ≤ N ∧
      Function.Injective idx ∧
      (∀ n, 0 < what n) ∧
      (∀ v : V, ∑ n : Fin Mtilde, what n * v.1 (x (idx n)) = L v) := by
  let S₀ : Finset (Fin M) := Finset.univ.filter fun m ↦ 0 < w m
  let d : ℕ := Module.finrank ℝ V
  let b : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  let A : Matrix (Fin d) S₀ ℝ := Matrix.of fun i m ↦ (b i).1 (x m.1)
  let x₀ : EuclideanSpace ℝ S₀ := WithLp.toLp 2 fun m : S₀ ↦ w m.1
  have hx₀ : x₀ ∈ ProperCone.nonnegOrthant S₀ :=
    ProperCone.mem_nonnegOrthant_iff.mpr fun m ↦ hw m.1
  obtain ⟨T, u, _, hT_card, hu_pos, hT_eq⟩ := NNLS.exists_conicCaratheodory A x₀ hx₀
  let e : T ≃ Fin T.card := T.equivFin
  let idx : Fin T.card → Fin M := fun n ↦ (e.symm n).1.1
  let what : Fin T.card → ℝ := fun n ↦ u.ofLp (e.symm n)
  have hMtilde_le : T.card ≤ N :=
    Nat.le_trans (by simpa [d] using hT_card) hdim
  have hidx_inj : Function.Injective idx :=
    Subtype.val_injective.comp (Subtype.val_injective.comp e.symm.injective)
  have hwhat_pos : ∀ n : Fin T.card, 0 < what n := fun n ↦ hu_pos (e.symm n)
  have hmul : (Matrix.of fun i n ↦ (b i).1 (x (idx n))) *ᵥ what = fun i ↦ L (b i) := by
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hT_eq
    have hlhs : ((Matrix.of fun j n ↦ (b j).1 (x (idx n))) *ᵥ what) i =
        ((NNLS.reducedMatrix A T) *ᵥ u.ofLp) i := by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      calc
        ∑ n : Fin T.card, (b i).1 (x (idx n)) * what n
            = ∑ j : T, (b i).1 (x j.1.1) * u.ofLp j :=
              e.symm.sum_comp fun j : T ↦ (b i).1 (x j.1.1) * u.ofLp j
        _ = ∑ j : T, NNLS.reducedMatrix A T i j * u.ofLp j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [NNLS.reducedMatrix_apply]
              simp [A]
    have hrhs : (A *ᵥ x₀.ofLp) i = L (b i) := by
      rw [Matrix.mulVec, dotProduct]
      calc
        ∑ m : S₀, A i m * x₀.ofLp m
            = ∑ m : S₀, w m.1 * (b i).1 (x m.1) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp [A, x₀, mul_comm]
        _ = ∑ m ∈ S₀, w m * (b i).1 (x m) :=
              Finset.sum_coe_sort S₀ fun m ↦ w m * (b i).1 (x m)
        _ = ∑ m ∈ (Finset.univ : Finset (Fin M)), w m * (b i).1 (x m) := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hmS ↦ ?_
              have hnot : ¬ (0 < w m) := fun hpos ↦
                hmS (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpos⟩)
              have hw0 : w m = 0 := le_antisymm (not_lt.mp hnot) (hw m)
              rw [hw0, zero_mul]
        _ = L (b i) := hex (b i)
    exact hlhs.trans (hi.trans hrhs)
  exact ⟨T.card, idx, what, hMtilde_le, hidx_inj, hwhat_pos,
    (exactOnSubmodule_iff_mulVec_eq b L (fun n ↦ x (idx n)) what).mpr hmul⟩

/-- Finite dimensionality of `realValuedSubmodule V` when `V` is finite-dimensional over `ℂ` and
closed under complex conjugation. -/
theorem finiteDimensional_realValuedSubmodule {D : Type*} (V : Submodule ℂ (D → ℂ))
    [FiniteDimensional ℂ V] (hconj : IsConjClosed V) :
    FiniteDimensional ℝ (realValuedSubmodule V) := by
  have hfin_r : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hfin_prod : FiniteDimensional ℝ (realPartSubmodule V × realPartSubmodule V) :=
    Module.Finite.equiv (conjClosedEquivProdRealPart hconj)
  have hfin_rp : FiniteDimensional ℝ (realPartSubmodule V) :=
    Module.Finite.of_surjective
      (LinearMap.fst ℝ (realPartSubmodule V) (realPartSubmodule V)) Prod.fst_surjective
  exact Module.Finite.equiv (realPartEquivRealValued V)

/-- Real dimension `dim_ℝ (realValuedSubmodule V) = dim_ℂ V` for any finite-dimensional
conjugate-closed complex subspace `V`. -/
theorem finrank_realValuedSubmodule_eq_of_isConjClosed {D : Type*} (V : Submodule ℂ (D → ℂ))
    [FiniteDimensional ℂ V] (hconj : IsConjClosed V) :
    Module.finrank ℝ (realValuedSubmodule V) = Module.finrank ℂ V := by
  have : FiniteDimensional ℝ (realValuedSubmodule V) :=
    finiteDimensional_realValuedSubmodule V hconj
  have hfin_r : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hfin_prod : FiniteDimensional ℝ (realPartSubmodule V × realPartSubmodule V) :=
    Module.Finite.equiv (conjClosedEquivProdRealPart hconj)
  have hfin_rp : FiniteDimensional ℝ (realPartSubmodule V) :=
    Module.Finite.of_surjective
      (LinearMap.fst ℝ (realPartSubmodule V) (realPartSubmodule V)) Prod.fst_surjective
  have hmul := Module.finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex] at hmul
  have hrank := (conjClosedEquivProdRealPart hconj).finrank_eq
  rw [Module.finrank_prod] at hrank
  have heq := (realPartEquivRealValued V).finrank_eq
  omega

/-- Positive Carathéodory–Steinitz pruning on a conjugate-closed complex subspace
`V ⊆ D → ℂ` with `dim_ℂ V ≤ N`, reducing via `realValuedSubmodule V` (`caratheodory.tex:91`). -/
theorem positive_caratheodory_pruning_conjClosed {D : Type*} {V : Submodule ℂ (D → ℂ)}
    [FiniteDimensional ℂ V] {N : ℕ} (hdim : Module.finrank ℂ V ≤ N) (hconj : IsConjClosed V)
    (L : V →ₗ[ℂ] ℂ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℝ)
    (hw : ∀ m, 0 ≤ w m)
    (hex : ∀ v : V, quadEval x (fun m ↦ (w m : ℂ)) v.1 = L v) :
    ∃ (Mtilde : ℕ) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → ℝ),
      Mtilde ≤ N ∧
      Function.Injective idx ∧
      (∀ n, 0 < what n) ∧
      (∀ v : V, quadEval (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ)) v.1 = L v) := by
  have : FiniteDimensional ℝ (realValuedSubmodule V) :=
    finiteDimensional_realValuedSubmodule V hconj
  have hdim_r : Module.finrank ℝ (realValuedSubmodule V) ≤ N := by
    rw [finrank_realValuedSubmodule_eq_of_isConjClosed V hconj]
    exact hdim
  let liftRV (f : realValuedSubmodule V) : V :=
    ⟨fun y ↦ (f.1 y : ℂ), (mem_realValuedSubmodule_iff V).mp f.2⟩
  let LR : realValuedSubmodule V →ₗ[ℝ] ℝ :=
    { toFun f := (L (liftRV f)).re
      map_add' f g := by
        have hfg : liftRV (f + g) = liftRV f + liftRV g := by
          ext y; simp [liftRV]
        rw [hfg, map_add, Complex.add_re]
      map_smul' r f := by
        have hrf : liftRV (r • f) = (r : ℂ) • liftRV f := by
          ext y; simp [liftRV]
        rw [hrf, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul, RingHom.id_apply] }
  have hex_r : ∀ f : realValuedSubmodule V, ∑ m : Fin M, w m * f.1 (x m) = LR f := fun f ↦ by
    have hf := congrArg Complex.re (hex (liftRV f))
    rw [quadEval_def] at hf
    simpa [LR, liftRV] using hf
  obtain ⟨Mtilde, idx, what, hle, hinj, hpos, hex_tilde⟩ :=
    positive_caratheodory_pruning hdim_r LR x w hw hex_r
  have him_zero : ∀ f : realValuedSubmodule V, (L (liftRV f)).im = 0 := fun f ↦ by
    have hf := congrArg Complex.im (hex (liftRV f))
    rw [quadEval_def] at hf
    simpa [liftRV] using hf.symm
  have hex_real : ∀ f : realValuedSubmodule V,
      quadEval (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ)) (fun y ↦ (f.1 y : ℂ)) =
        L (liftRV f) := fun f ↦ by
    apply Complex.ext
    · rw [quadEval_def]
      simpa [LR] using hex_tilde f
    · rw [quadEval_def, him_zero f]
      simp
  refine ⟨Mtilde, idx, what, hle, hinj, hpos, fun v ↦ ?_⟩
  have hparts := conjClosed_real_im_parts hconj v.2
  let vre : realValuedSubmodule V :=
    ⟨fun y ↦ (v.1 y).re, (mem_realValuedSubmodule_iff V).mpr
      ((mem_realPartSubmodule_iff V).mp hparts.1).1⟩
  let vim : realValuedSubmodule V :=
    ⟨fun y ↦ (v.1 y).im, (mem_realValuedSubmodule_iff V).mpr
      ((mem_realPartSubmodule_iff V).mp hparts.2).1⟩
  have hv_eq : v = liftRV vre + Complex.I • liftRV vim := by
    ext y
    apply Complex.ext <;> simp [liftRV, vre, vim]
  have hv_fn : v.1 = (fun y ↦ (vre.1 y : ℂ)) + Complex.I • (fun y ↦ (vim.1 y : ℂ)) :=
    congrArg Subtype.val hv_eq
  rw [hv_fn, quadEval_add, quadEval_smul, hex_real vre, hex_real vim]
  conv_rhs => rw [hv_eq, map_add, map_smul, smul_eq_mul]

private lemma finiteDimensional_span_range (𝕜 : Type*) [Field 𝕜] {M : Type*}
    [AddCommGroup M] [Module 𝕜 M] {ι : Type*} [Finite ι] (g : ι → M) :
    FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range g)) :=
  FiniteDimensional.span_of_finite 𝕜 (Set.finite_range g)

private lemma finrank_span_range_le (𝕜 : Type*) [Field 𝕜] {M : Type*}
    [AddCommGroup M] [Module 𝕜 M] {ι : Type*} [Fintype ι] (g : ι → M) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range g)) ≤ Fintype.card ι := by
  let Smap : (ι → 𝕜) →ₗ[𝕜] M :=
    { toFun c := ∑ i : ι, c i • g i
      map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' c x := by simp [mul_smul, Finset.smul_sum] }
  have hrange : LinearMap.range Smap = Submodule.span 𝕜 (Set.range g) := by
    ext v
    simp [Smap, Submodule.mem_span_range_iff_exists_fun]
  calc
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range g))
        = Module.finrank 𝕜 (LinearMap.range Smap) := by rw [hrange]
    _ ≤ Module.finrank 𝕜 (ι → 𝕜) := Smap.finrank_range_le
    _ = Fintype.card ι := by simp

private lemma finiteDimensional_trialSubmodule {D : Type*} {N : ℕ} (φ : Fin N → D → ℂ) :
    FiniteDimensional ℂ (trialSubmodule φ) := by
  rw [trialSubmodule_def]
  exact finiteDimensional_span_range ℂ φ

private lemma finrank_trialSubmodule_le {D : Type*} {N : ℕ} (φ : Fin N → D → ℂ) :
    Module.finrank ℂ (trialSubmodule φ) ≤ N := by
  rw [trialSubmodule_def]
  simpa using finrank_span_range_le ℂ φ

/-- Positive Carathéodory–Steinitz pruning specialized to `trialSubmodule φ` when
`trialSubmodule φ` is closed under complex conjugation (`thm:l2-tchakaloff`). -/
theorem positive_caratheodory_pruning_trialSubmodule {D : Type*} {N : ℕ} {φ : Fin N → D → ℂ}
    (hconj : IsConjClosed (trialSubmodule φ)) (L : trialSubmodule φ →ₗ[ℂ] ℂ)
    {M : ℕ} (x : Fin M → D) (w : Fin M → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hex : IsExactOnV φ L x (fun m ↦ (w m : ℂ))) :
    ∃ (Mtilde : ℕ) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → ℝ),
      Mtilde ≤ N ∧
      Function.Injective idx ∧
      (∀ n, 0 < what n) ∧
      IsExactOnV φ L (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ)) := by
  have : FiniteDimensional ℂ (trialSubmodule φ) := finiteDimensional_trialSubmodule φ
  rw [isExactOnV_def] at hex
  simp_rw [isExactOnV_def]
  exact positive_caratheodory_pruning_conjClosed (finrank_trialSubmodule_le φ) hconj L x w hw hex

end PositivePruning

/-! ### 3. Stability of Positive Pruned Rules -/

section PositiveStability

/-- Sharp unweighted condition number `κ_1(Q_{Mtilde}) = L(1).re` for any nested positive rule
when `1 ∈ V` (`rem:positive-pruned-stability`, `caratheodory.tex:64-80`). -/
theorem positive_pruned_quadCondNum_one {D : Type*} [MeasurableSpace D] [Nonempty D]
    {N : ℕ} {φ : Fin N → D → ℂ} (L : trialSubmodule φ →ₗ[ℂ] ℂ)
    (h1 : (fun _ : D ↦ (1 : ℂ)) ∈ trialSubmodule φ)
    {M Mtilde : ℕ} (x : Fin M → D) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → ℝ)
    (hwhat : ∀ n, 0 ≤ what n)
    (hex : IsExactOnV φ L (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ))) :
    quadCondNum (fun _ ↦ (1 : ℝ)) (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ)) =
        (L ⟨fun _ ↦ 1, h1⟩).re ∧
      ∑ n : Fin Mtilde, what n = (L ⟨fun _ ↦ 1, h1⟩).re :=
  quadCondNum_one_eq_of_nonneg L h1 hwhat hex

/-- Specialization of `positive_pruned_quadCondNum_one` to `integralFunctional` on a probability
measure `μ`: `κ_1(Q_{Mtilde}) = 1` and `∑ n, what n = 1` (`caratheodory.tex:81-82`). -/
theorem positive_pruned_quadCondNum_one_integralFunctional {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ] {N : ℕ} {φ : Fin N → D → ℂ}
    (hint : ∀ v ∈ trialSubmodule φ, Integrable v μ)
    (h1 : (fun _ : D ↦ (1 : ℂ)) ∈ trialSubmodule φ)
    {M Mtilde : ℕ} (x : Fin M → D) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → ℝ)
    (hwhat : ∀ n, 0 ≤ what n)
    (hex : IsExactOnV φ (integralFunctional μ φ hint) (fun n ↦ x (idx n))
      (fun n ↦ (what n : ℂ))) :
    quadCondNum (fun _ ↦ (1 : ℝ)) (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ)) = 1 ∧
      ∑ n : Fin Mtilde, what n = 1 := by
  have hne : Nonempty D := by
    by_contra h
    rw [not_nonempty_iff] at h
    have huniv : μ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
    exact one_ne_zero (measure_univ.symm.trans huniv)
  have hL1 : (integralFunctional μ φ hint ⟨fun _ ↦ 1, h1⟩).re = 1 := by
    rw [integralFunctional_apply]
    simp
  simpa [hL1] using positive_pruned_quadCondNum_one (integralFunctional μ φ hint) h1 x idx
    what hwhat hex

end PositiveStability

/-! ### 4. Algebraic Pruning Over Any Field -/

section AlgebraicPruning

private lemma sum_filter_ne_zero_eq {𝕜 : Type*} [Semiring 𝕜] [DecidableEq 𝕜] {M : ℕ}
    (u f : Fin M → 𝕜) :
    ∑ m : Finset.univ.filter (fun m ↦ u m ≠ 0), u m.1 * f m.1 = ∑ m : Fin M, u m * f m := by
  rw [Finset.sum_coe_sort (Finset.univ.filter fun m ↦ u m ≠ 0) fun m ↦ u m * f m]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hmS ↦ ?_
  have hu0 : u m = 0 := by
    by_contra hne
    exact hmS (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩)
  rw [hu0, zero_mul]

/-- **Algebraic pruning of exact rules** (`lem:algebraic-pruning`, `caratheodory.tex:102-131`):
over any field `𝕜`, an exact rule `(x, w)` on a finite-dimensional subspace `V ⊆ D → 𝕜` with
`dim_𝕜 V ≤ N` prunes to a nested exact rule of size `Mtilde ≤ N` with nonzero weights. -/
theorem algebraic_pruning {D : Type*} {𝕜 : Type*} [Field 𝕜] {V : Submodule 𝕜 (D → 𝕜)}
    [FiniteDimensional 𝕜 V] {N : ℕ} (hdim : Module.finrank 𝕜 V ≤ N)
    (L : V →ₗ[𝕜] 𝕜) {M : ℕ} (x : Fin M → D) (w : Fin M → 𝕜)
    (hex : ∀ v : V, ∑ m : Fin M, w m * v.1 (x m) = L v) :
    ∃ (Mtilde : ℕ) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → 𝕜),
      Mtilde ≤ N ∧
      Function.Injective idx ∧
      (∀ n, what n ≠ 0) ∧
      (∀ v : V, ∑ n : Fin Mtilde, what n * v.1 (x (idx n)) = L v) := by
  classical
  let supp (u : Fin M → 𝕜) : Finset (Fin M) := Finset.univ.filter fun m ↦ u m ≠ 0
  suffices h : ∀ k : ℕ, ∀ u : Fin M → 𝕜, (supp u).card = k →
      (∀ v : V, ∑ m : Fin M, u m * v.1 (x m) = L v) →
      ∃ (Mtilde : ℕ) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → 𝕜),
        Mtilde ≤ N ∧
        Function.Injective idx ∧
        (∀ n, what n ≠ 0) ∧
        (∀ v : V, ∑ n : Fin Mtilde, what n * v.1 (x (idx n)) = L v) from
    h (supp w).card w rfl hex
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hcard hu_ex
    let S : Finset (Fin M) := supp u
    by_cases hle : S.card ≤ N
    · let e : S ≃ Fin S.card := S.equivFin
      let idx : Fin S.card → Fin M := fun n ↦ (e.symm n).1
      let what : Fin S.card → 𝕜 := fun n ↦ u (idx n)
      refine ⟨S.card, idx, what, hle, Subtype.val_injective.comp e.symm.injective,
        fun n ↦ (Finset.mem_filter.mp (e.symm n).2).2, fun v ↦ ?_⟩
      calc
        ∑ n : Fin S.card, what n * v.1 (x (idx n))
            = ∑ m : S, u m.1 * v.1 (x m.1) :=
              e.symm.sum_comp fun m : S ↦ u m.1 * v.1 (x m.1)
        _ = ∑ m : Fin M, u m * v.1 (x m) :=
              sum_filter_ne_zero_eq u (fun m ↦ v.1 (x m))
        _ = L v := hu_ex v
    · have hlt : Module.finrank 𝕜 V < S.card := lt_of_le_of_lt hdim (Nat.lt_of_not_le hle)
      let d : ℕ := Module.finrank 𝕜 V
      let b : Module.Basis (Fin d) 𝕜 V := Module.finBasis 𝕜 V
      let A : (S → 𝕜) →ₗ[𝕜] (Fin d → 𝕜) :=
        { toFun c i := ∑ m : S, c m * (b i).1 (x m.1)
          map_add' c₁ c₂ := by ext i; simp [add_mul, Finset.sum_add_distrib]
          map_smul' r c := by ext i; simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
      have hfin : Module.finrank 𝕜 (Fin d → 𝕜) < Module.finrank 𝕜 (S → 𝕜) := by
        simpa [d] using hlt
      obtain ⟨kvec, hk_ker, hk_ne⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin)
      obtain ⟨m_star, hm_star⟩ : ∃ m : S, kvec m ≠ 0 := by
        by_contra hall
        apply hk_ne
        ext m
        by_contra hne
        exact hall ⟨m, hne⟩
      let α : 𝕜 := u m_star.1 / kvec m_star
      let u' : Fin M → 𝕜 := fun m ↦ if hm : m ∈ S then u m - α * kvec ⟨m, hm⟩ else 0
      have hu'_ex : ∀ v : V, ∑ m : Fin M, u' m * v.1 (x m) = L v := by
        have hmul : (Matrix.of fun i m ↦ (b i).1 (x m)) *ᵥ u' = fun i ↦ L (b i) := by
          ext i
          rw [Matrix.mulVec, dotProduct]
          have hAk : A kvec = 0 := LinearMap.mem_ker.mp hk_ker
          have hker_i : ∑ m : S, kvec m * (b i).1 (x m.1) = 0 := congrFun hAk i
          have hS_sum : ∑ m : Fin M, u' m * (b i).1 (x m) =
              ∑ m : S, (u m.1 - α * kvec m) * (b i).1 (x m.1) := by
            have hsub : ∑ m : Fin M, u' m * (b i).1 (x m) = ∑ m ∈ S, u' m * (b i).1 (x m) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hmS ↦ ?_
              simp [u', hmS]
            rw [hsub, ← Finset.sum_coe_sort S fun m ↦ u' m * (b i).1 (x m)]
            exact Finset.sum_congr rfl fun m _ ↦ by simp [u', m.2]
          have hu_S : ∑ m : S, u m.1 * (b i).1 (x m.1) = L (b i) :=
            (sum_filter_ne_zero_eq u (fun m ↦ (b i).1 (x m))).trans (hu_ex (b i))
          calc
            ∑ m : Fin M, (Matrix.of fun j n ↦ (b j).1 (x n)) i m * u' m
                = ∑ m : Fin M, u' m * (b i).1 (x m) :=
                  Finset.sum_congr rfl fun m _ ↦ by simp [mul_comm]
            _ = (∑ m : S, u m.1 * (b i).1 (x m.1)) -
                  α * (∑ m : S, kvec m * (b i).1 (x m.1)) := by
                  rw [hS_sum]
                  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            _ = L (b i) := by rw [hu_S, hker_i, mul_zero, sub_zero]
        exact (exactOnSubmodule_iff_mulVec_eq b L x u').mpr hmul
      have hss : supp u' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun m hm ↦ ?_, fun heq ↦ ?_⟩
        · by_contra hmS
          exact (Finset.mem_filter.mp hm).2 (dite_eq_right_iff.mpr fun hm' ↦ absurd hm' hmS)
        · have hm_in : m_star.1 ∈ supp u' := by rw [heq]; exact m_star.2
          have hu'm0 : u' m_star.1 = 0 := by
            simp only [u', m_star.2, ↓reduceDIte, α]
            rw [div_mul_cancel₀ _ hm_star, sub_self]
          exact (Finset.mem_filter.mp hm_in).2 hu'm0
      exact ih (supp u').card (hcard ▸ Finset.card_lt_card hss) u' rfl hu'_ex

/-- Algebraic pruning specialized to `trialSubmodule φ` (`lem:algebraic-pruning`). -/
theorem algebraic_pruning_trialSubmodule {D : Type*} {N : ℕ} {φ : Fin N → D → ℂ}
    (L : trialSubmodule φ →ₗ[ℂ] ℂ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ)
    (hex : IsExactOnV φ L x w) :
    ∃ (Mtilde : ℕ) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → ℂ),
      Mtilde ≤ N ∧
      Function.Injective idx ∧
      (∀ n, what n ≠ 0) ∧
      IsExactOnV φ L (fun n ↦ x (idx n)) what := by
  have : FiniteDimensional ℂ (trialSubmodule φ) := finiteDimensional_trialSubmodule φ
  rw [isExactOnV_def] at hex
  simp_rw [isExactOnV_def, quadEval_def] at hex ⊢
  exact algebraic_pruning (finrank_trialSubmodule_le φ) L x w hex

end AlgebraicPruning

/-! ### 5. Complex Nonnegative Pruning and Conjugate Symmetry -/

section ComplexAndConjugatePruning

private lemma re_im_mem_submodule_of_span {D : Type*} (W : Submodule ℝ (D → ℝ))
    (G : Set (D → ℂ)) (hgen : ∀ u ∈ G, (fun y ↦ (u y).re) ∈ W ∧ (fun y ↦ (u y).im) ∈ W)
    {v : D → ℂ} (hv : v ∈ Submodule.span ℂ G) :
    (fun y ↦ (v y).re) ∈ W ∧ (fun y ↦ (v y).im) ∈ W := by
  refine Submodule.span_induction (fun u hu ↦ hgen u hu) ?_ ?_ ?_ hv
  · have h0 : (fun _ : D ↦ (0 : ℝ)) = 0 := rfl
    refine ⟨by simp [h0], by simp [h0]⟩
  · intro u₁ u₂ _ _ ih₁ ih₂
    have hre : (fun y ↦ ((u₁ + u₂) y).re) = (fun y ↦ (u₁ y).re) + fun y ↦ (u₂ y).re := by
      ext y; simp
    have him : (fun y ↦ ((u₁ + u₂) y).im) = (fun y ↦ (u₁ y).im) + fun y ↦ (u₂ y).im := by
      ext y; simp
    rw [hre, him]
    exact ⟨W.add_mem ih₁.1 ih₂.1, W.add_mem ih₁.2 ih₂.2⟩
  · intro c u _ ih
    have hre : (fun y ↦ ((c • u) y).re) =
        c.re • (fun y ↦ (u y).re) - c.im • (fun y ↦ (u y).im) := by
      ext y; simp [Complex.mul_re]
    have him : (fun y ↦ ((c • u) y).im) =
        c.re • (fun y ↦ (u y).im) + c.im • (fun y ↦ (u y).re) := by
      ext y; simp [Complex.mul_im]
    rw [hre, him]
    exact ⟨W.sub_mem (W.smul_mem c.re ih.1) (W.smul_mem c.im ih.2),
      W.add_mem (W.smul_mem c.re ih.2) (W.smul_mem c.im ih.1)⟩

private lemma positive_pruning_of_re_im_subspace {D : Type*} {V : Submodule ℂ (D → ℂ)}
    (V_reim : Submodule ℝ (D → ℝ)) [FiniteDimensional ℝ V_reim] {N : ℕ}
    (hdim : Module.finrank ℝ V_reim ≤ N)
    (hre_im : ∀ v ∈ V, (fun y ↦ (v y).re) ∈ V_reim ∧ (fun y ↦ (v y).im) ∈ V_reim)
    (L : V →ₗ[ℂ] ℂ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hex : ∀ v : V, quadEval x (fun m ↦ (w m : ℂ)) v.1 = L v) :
    ∃ (Mtilde : ℕ) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → ℝ),
      Mtilde ≤ N ∧
      Function.Injective idx ∧
      (∀ n, 0 < what n) ∧
      (∀ v : V, quadEval (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ)) v.1 = L v) := by
  let L_reim : V_reim →ₗ[ℝ] ℝ :=
    { toFun f := ∑ m : Fin M, w m * f.1 (x m)
      map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' r f := by simp [mul_left_comm, Finset.mul_sum] }
  obtain ⟨Mtilde, idx, what, hle, hinj, hpos, hex_tilde⟩ :=
    positive_caratheodory_pruning hdim L_reim x w hw (fun _ ↦ rfl)
  refine ⟨Mtilde, idx, what, hle, hinj, hpos, fun v ↦ ?_⟩
  have hparts := hre_im v.1 v.2
  let vre : V_reim := ⟨fun y ↦ (v.1 y).re, hparts.1⟩
  let vim : V_reim := ⟨fun y ↦ (v.1 y).im, hparts.2⟩
  have hv_eq : v.1 = (fun y ↦ (vre.1 y : ℂ)) + Complex.I • (fun y ↦ (vim.1 y : ℂ)) := by
    ext y
    apply Complex.ext <;> simp [vre, vim]
  have hlhs : quadEval (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ)) v.1 =
      ((∑ n : Fin Mtilde, what n * vre.1 (x (idx n)) : ℝ) : ℂ) +
        Complex.I * ((∑ n : Fin Mtilde, what n * vim.1 (x (idx n)) : ℝ) : ℂ) := by
    rw [hv_eq, quadEval_add, quadEval_smul]
    simp [quadEval_def]
  have hrhs : quadEval x (fun m ↦ (w m : ℂ)) v.1 =
      ((∑ m : Fin M, w m * vre.1 (x m) : ℝ) : ℂ) +
        Complex.I * ((∑ m : Fin M, w m * vim.1 (x m) : ℝ) : ℂ) := by
    rw [hv_eq, quadEval_add, quadEval_smul]
    simp [quadEval_def]
  rw [hlhs, hex_tilde vre, hex_tilde vim]
  exact hrhs.symm.trans (hex v)

/-- **Complex nonnegative pruning** (`cor:caratheodory_complex`, `caratheodory.tex:136-180`):
an exact nonnegative real rule `(x, w)` on an `N`-dimensional complex subspace `V ⊆ D → ℂ`
prunes to a nested strictly positive rule of size at most `2 * N`. -/
theorem complex_nonnegative_pruning {D : Type*} {V : Submodule ℂ (D → ℂ)}
    [FiniteDimensional ℂ V] {N : ℕ} (hdim : Module.finrank ℂ V ≤ N)
    (L : V →ₗ[ℂ] ℂ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hex : ∀ v : V, quadEval x (fun m ↦ (w m : ℂ)) v.1 = L v) :
    ∃ (Mtilde : ℕ) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → ℝ),
      Mtilde ≤ 2 * N ∧
      Function.Injective idx ∧
      (∀ n, 0 < what n) ∧
      (∀ v : V, quadEval (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ)) v.1 = L v) := by
  let d : ℕ := Module.finrank ℂ V
  let b : Module.Basis (Fin d) ℂ V := Module.finBasis ℂ V
  let g : Fin d ⊕ Fin d → D → ℝ :=
    Sum.elim (fun i y ↦ ((b i).1 y).re) (fun i y ↦ ((b i).1 y).im)
  let V_reim : Submodule ℝ (D → ℝ) := Submodule.span ℝ (Set.range g)
  have : FiniteDimensional ℝ V_reim := finiteDimensional_span_range ℝ g
  have hdim_r : Module.finrank ℝ V_reim ≤ 2 * N := by
    have hcard : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
    exact (finrank_span_range_le ℝ g).trans (hcard ▸ by omega)
  have hre_im : ∀ v ∈ V, (fun y ↦ (v y).re) ∈ V_reim ∧ (fun y ↦ (v y).im) ∈ V_reim := by
    intro v hv
    have hv_span : v ∈ Submodule.span ℂ (Set.range fun i : Fin d ↦ (b i).1) := by
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i ↦ b.repr ⟨v, hv⟩ i, ?_⟩
      ext y
      have hrep := congrArg (fun u : V ↦ u.1 y) (b.sum_repr ⟨v, hv⟩)
      simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply] using hrep
    refine re_im_mem_submodule_of_span V_reim _ (fun u hu ↦ ?_) hv_span
    obtain ⟨i, rfl⟩ := hu
    exact ⟨Submodule.subset_span ⟨Sum.inl i, rfl⟩, Submodule.subset_span ⟨Sum.inr i, rfl⟩⟩
  exact positive_pruning_of_re_im_subspace V_reim hdim_r hre_im L x w hw hex

/-- Complex nonnegative pruning specialized to `trialSubmodule φ` (`cor:caratheodory_complex`). -/
theorem complex_nonnegative_pruning_trialSubmodule {D : Type*} {N : ℕ} (φ : Fin N → D → ℂ)
    (L : trialSubmodule φ →ₗ[ℂ] ℂ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hex : IsExactOnV φ L x (fun m ↦ (w m : ℂ))) :
    ∃ (Mtilde : ℕ) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → ℝ),
      Mtilde ≤ 2 * N ∧
      Function.Injective idx ∧
      (∀ n, 0 < what n) ∧
      IsExactOnV φ L (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ)) := by
  have : FiniteDimensional ℂ (trialSubmodule φ) := finiteDimensional_trialSubmodule φ
  rw [isExactOnV_def] at hex
  simp_rw [isExactOnV_def]
  exact complex_nonnegative_pruning (finrank_trialSubmodule_le φ) L x w hw hex

private def reImConjGen {D : Type*} {J N : ℕ} (φ : Fin J → D → ℂ) (ψ : Fin (N - 2 * J) → D → ℂ) :
    Fin J ⊕ Fin J ⊕ Fin (N - 2 * J) ⊕ Fin (N - 2 * J) → D → ℝ
  | Sum.inl j => fun y ↦ (φ j y).re
  | Sum.inr (Sum.inl j) => fun y ↦ (φ j y).im
  | Sum.inr (Sum.inr (Sum.inl k)) => fun y ↦ (ψ k y).re
  | Sum.inr (Sum.inr (Sum.inr k)) => fun y ↦ (ψ k y).im

/-- Conjugate-closure dimension bound `dim_ℂ (conjClosureSubmodule V) ≤ 2 N - 2 J` when `V` is
spanned by `J` conjugate pairs and `N - 2 J` remaining functions (`caratheodory.tex:209-211`). -/
theorem finrank_conjClosureSubmodule_le_of_conjPairs {D : Type*} {V : Submodule ℂ (D → ℂ)}
    {J N : ℕ} (hJN : 2 * J ≤ N) (φ : Fin J → D → ℂ) (ψ : Fin (N - 2 * J) → D → ℂ)
    (hspan : V ≤ Submodule.span ℂ
      (Set.range φ ∪ Set.range (fun j x ↦ star (φ j x)) ∪ Set.range ψ)) :
    FiniteDimensional ℂ (conjClosureSubmodule V) ∧
      Module.finrank ℂ (conjClosureSubmodule V) ≤ 2 * N - 2 * J := by
  let gen : Fin J ⊕ Fin J ⊕ Fin (N - 2 * J) ⊕ Fin (N - 2 * J) → D → ℂ
    | Sum.inl j => φ j
    | Sum.inr (Sum.inl j) => fun x ↦ star (φ j x)
    | Sum.inr (Sum.inr (Sum.inl k)) => ψ k
    | Sum.inr (Sum.inr (Sum.inr k)) => fun x ↦ star (ψ k x)
  let S : Submodule ℂ (D → ℂ) := Submodule.span ℂ (Set.range gen)
  have : FiniteDimensional ℂ S := finiteDimensional_span_range ℂ gen
  have hS_conj : IsConjClosed S := by
    rw [isConjClosed_def]
    intro v hv
    refine Submodule.span_induction (fun u hu ↦ ?_) ?_ ?_ ?_ hv
    · obtain ⟨idx, rfl⟩ := hu
      rcases idx with j | j | k | k
      · exact Submodule.subset_span ⟨Sum.inr (Sum.inl j), rfl⟩
      · have hmem : gen (Sum.inl j) ∈ S := Submodule.subset_span ⟨Sum.inl j, rfl⟩
        simpa [gen, star_star] using hmem
      · exact Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr k)), rfl⟩
      · have hmem : gen (Sum.inr (Sum.inr (Sum.inl k))) ∈ S :=
          Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl k)), rfl⟩
        simpa [gen, star_star] using hmem
    · have h0 : (fun x : D ↦ star ((0 : D → ℂ) x)) = 0 := by ext; simp
      rw [h0]
      exact S.zero_mem
    · intro u₁ u₂ _ _ ih₁ ih₂
      have hadd : (fun x ↦ star ((u₁ + u₂) x)) =
          (fun x ↦ star (u₁ x)) + fun x ↦ star (u₂ x) := by ext x; simp
      rw [hadd]
      exact S.add_mem ih₁ ih₂
    · intro c u _ ih
      have hsm : (fun x ↦ star ((c • u) x)) = star c • fun x ↦ star (u x) := by
        ext x; simp [star_mul, mul_comm]
      rw [hsm]
      exact S.smul_mem (star c) ih
  have hV_le : V ≤ S := by
    refine hspan.trans (Submodule.span_le.mpr ?_)
    intro u hu
    rcases hu with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inl j, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr (Sum.inl j), rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl k)), rfl⟩
  have hconj_le : conjSubmodule V ≤ S := by
    intro w hw
    rw [mem_conjSubmodule_iff] at hw
    have hw_star := (isConjClosed_def S).mp hS_conj (fun x ↦ star (w x)) (hV_le hw)
    simpa only [star_star] using hw_star
  have htot : conjClosureSubmodule V ≤ S := by
    rw [conjClosureSubmodule_def]
    exact sup_le hV_le hconj_le
  have : FiniteDimensional ℂ (conjClosureSubmodule V) := Submodule.finiteDimensional_of_le htot
  have hrank : Module.finrank ℂ (conjClosureSubmodule V) ≤ 2 * N - 2 * J := by
    have hcard : Fintype.card (Fin J ⊕ Fin J ⊕ Fin (N - 2 * J) ⊕ Fin (N - 2 * J)) =
        2 * N - 2 * J := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    exact (Submodule.finrank_mono htot).trans ((finrank_span_range_le ℂ gen).trans_eq hcard)
  exact ⟨inferInstance, hrank⟩

/-- **Conjugate-symmetry pruning remark** (`caratheodory.tex:182-212`): when `V` is spanned by
`J` conjugate pairs `{φ_j, star ∘ φ_j}` (`2 * J ≤ N`) together with `N - 2 * J` additional
functions `{ψ_k}`, any nonnegative exact real rule `(x, w)` prunes to a nested strictly
positive rule with at most `2 * N - 2 * J` nodes. -/
theorem conjugate_symmetry_pruning {D : Type*} {V : Submodule ℂ (D → ℂ)}
    {J N : ℕ} (hJN : 2 * J ≤ N) (φ : Fin J → D → ℂ) (ψ : Fin (N - 2 * J) → D → ℂ)
    (hspan : V ≤ Submodule.span ℂ
      (Set.range φ ∪ Set.range (fun j x ↦ star (φ j x)) ∪ Set.range ψ))
    (L : V →ₗ[ℂ] ℂ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hex : ∀ v : V, quadEval x (fun m ↦ (w m : ℂ)) v.1 = L v) :
    ∃ (Mtilde : ℕ) (idx : Fin Mtilde → Fin M) (what : Fin Mtilde → ℝ),
      Mtilde ≤ 2 * N - 2 * J ∧
      Function.Injective idx ∧
      (∀ n, 0 < what n) ∧
      (∀ v : V, quadEval (fun n ↦ x (idx n)) (fun n ↦ (what n : ℂ)) v.1 = L v) := by
  let V_reim : Submodule ℝ (D → ℝ) := Submodule.span ℝ (Set.range (reImConjGen φ ψ))
  have : FiniteDimensional ℝ V_reim := finiteDimensional_span_range ℝ (reImConjGen φ ψ)
  have hdim_r : Module.finrank ℝ V_reim ≤ 2 * N - 2 * J := by
    have hcard : Fintype.card (Fin J ⊕ Fin J ⊕ Fin (N - 2 * J) ⊕ Fin (N - 2 * J)) =
        2 * N - 2 * J := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    exact (finrank_span_range_le ℝ (reImConjGen φ ψ)).trans_eq hcard
  have hre_im : ∀ v ∈ V, (fun y ↦ (v y).re) ∈ V_reim ∧ (fun y ↦ (v y).im) ∈ V_reim := by
    intro v hv
    refine re_im_mem_submodule_of_span V_reim _ (fun u hu ↦ ?_) (hspan hv)
    rcases hu with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩
    · exact ⟨Submodule.subset_span ⟨Sum.inl j, rfl⟩,
        Submodule.subset_span ⟨Sum.inr (Sum.inl j), rfl⟩⟩
    · have hre : (fun y ↦ (star (φ j y)).re) = reImConjGen φ ψ (Sum.inl j) := by
        ext y; simp [reImConjGen]
      have him : (fun y ↦ (star (φ j y)).im) = -reImConjGen φ ψ (Sum.inr (Sum.inl j)) := by
        ext y; simp [reImConjGen]
      rw [hre, him]
      exact ⟨Submodule.subset_span ⟨Sum.inl j, rfl⟩,
        V_reim.neg_mem (Submodule.subset_span ⟨Sum.inr (Sum.inl j), rfl⟩)⟩
    · exact ⟨Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl k)), rfl⟩,
        Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr k)), rfl⟩⟩
  exact positive_pruning_of_re_im_subspace V_reim hdim_r hre_im L x w hw hex

end ComplexAndConjugatePruning

end Papers.arxiv_2609_09506

end
