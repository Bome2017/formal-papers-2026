module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Beckey, Fernando Granha Jeronimo, Pei
   Wu, "An Optimal Analysis of the Product Test", arXiv:2607.21477,
   https://arxiv.org/abs/2607.21477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Preliminaries for the Product Test

Formalization of Section 2 (`sec:prelim`: SWAP test, product test, purity formula, product overlap,
and dimension-free worst-case curves) and the two-state purity / Cauchy–Schwarz identities of
Section 7 (`eq:cross-product-test-formula`, `eq:hm-cross-cs`) of *An Optimal Analysis of the
Product Test* (`arXiv:2607.21477`).

## Main definitions

* `Papers.arxiv_2607_21477.multiProdState`: `n`-partite product state `|v₁⟩ ⊗ ⋯ ⊗ |vₙ⟩`.
* `Papers.arxiv_2607_21477.swapMatrix`, `Papers.arxiv_2607_21477.symProjMatrix`,
  `Papers.arxiv_2607_21477.swapTestPOVM`, `Papers.arxiv_2607_21477.swapTestProb`:
  the SWAP test (`def:swap-test`).
* `Papers.arxiv_2607_21477.productTestProjMatrix`, `Papers.arxiv_2607_21477.productTestProj`,
  `Papers.arxiv_2607_21477.productTestPOVM`, `Papers.arxiv_2607_21477.productTestProb`,
  `Papers.arxiv_2607_21477.productTestProbTwo`: the product test (`def:product-test`).
* `Papers.arxiv_2607_21477.reducedDensityMatrix`: the reduced density matrix `ρ_S` on a subset
  of registers `S ⊆ [n]`.
* `Papers.arxiv_2607_21477.productOverlap`: closest-product-state overlap `Overlap_n(|ψ⟩)`
  (`def:overlap`).
* `Papers.arxiv_2607_21477.ptWorstCase`, `Papers.arxiv_2607_21477.ptWorstCaseLe`:
  dimension-free worst-case acceptance curves `PT_n(ω)` and `PT_n^≤(ω)` (`def:worst-case`).

## Main results

* `Papers.arxiv_2607_21477.swapTestProb_eq`: `‖Π_H(|φ⟩⊗|φ'⟩)‖² = (1 + |⟨φ|φ'⟩|²) / 2`.
* `Papers.arxiv_2607_21477.productTestProb_eq_sum_purity`: purity formula (`lem:purity-formula`).
* `Papers.arxiv_2607_21477.productTestProbTwo_eq_sum_trace`,
  `Papers.arxiv_2607_21477.productTestProbTwo_le_sqrt`,
  `Papers.arxiv_2607_21477.productTestProbTwo_le_avg`: two-state purity and Cauchy–Schwarz.
* `Papers.arxiv_2607_21477.exists_productOverlap_eq`: compactness attainment of `Overlap_n(|ψ⟩)`.
-/

public section

namespace Papers.arxiv_2607_21477

open Finset Matrix Cslib.Quantum
open scoped ComplexOrder Kronecker

/-! ### Multipartite product states -/

/-- The `n`-partite **product state** `|v₁⟩ ⊗ ⋯ ⊗ |vₙ⟩` on `ℂ^{∏ i, ι i}`, whose amplitude at
`x` is `∏ i, (v i) (x i)`. -/
noncomputable def multiProdState {n : ℕ} {ι : Fin n → Type*}
    (v : ∀ i : Fin n, EuclideanSpace ℂ (ι i)) : EuclideanSpace ℂ (∀ i : Fin n, ι i) :=
  WithLp.toLp 2 fun x => ∏ i : Fin n, (v i).ofLp (x i)

theorem multiProdState_apply {n : ℕ} {ι : Fin n → Type*}
    (v : ∀ i : Fin n, EuclideanSpace ℂ (ι i)) (x : ∀ i : Fin n, ι i) :
    (multiProdState v).ofLp x = ∏ i : Fin n, (v i).ofLp (x i) := by
  rfl

/-- Inner products of multipartite product states factor coordinatewise. -/
theorem inner_multiProdState {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (v w : ∀ i : Fin n, EuclideanSpace ℂ (ι i)) :
    inner ℂ (multiProdState v) (multiProdState w) = ∏ i : Fin n, inner ℂ (v i) (w i) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, multiProdState_apply,
    Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i x => (w i).ofLp x * star ((v i).ofLp x)).symm

/-- The norm of a multipartite product state is the product of local norms. -/
theorem norm_multiProdState {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (v : ∀ i : Fin n, EuclideanSpace ℂ (ι i)) :
    ‖multiProdState v‖ = ∏ i : Fin n, ‖v i‖ := by
  have h := inner_multiProdState v v
  have hsq : ‖multiProdState v‖ ^ 2 = (∏ i : Fin n, ‖v i‖) ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_prod, ← Finset.prod_pow]
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] using h
  exact (sq_eq_sq₀ (norm_nonneg _) (prod_nonneg fun i _ => norm_nonneg _)).mp hsq

/-- A multipartite product of unit vectors is a unit vector. -/
theorem norm_multiProdState_of_unit {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    {v : ∀ i : Fin n, EuclideanSpace ℂ (ι i)} (hv : ∀ i, ‖v i‖ = 1) :
    ‖multiProdState v‖ = 1 := by
  rw [norm_multiProdState]
  exact prod_eq_one fun i _ => hv i

/-- Reindexing an `n`-partite state along local basis equivalences `e i : ι i ≃ κ i`. -/
noncomputable def reindexMultiState {n : ℕ} {ι κ : Fin n → Type*}
    (e : ∀ i : Fin n, ι i ≃ κ i) (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    EuclideanSpace ℂ (∀ i, κ i) :=
  WithLp.toLp 2 fun y => ψ.ofLp fun i => (e i).symm (y i)

theorem reindexMultiState_apply {n : ℕ} {ι κ : Fin n → Type*}
    (e : ∀ i : Fin n, ι i ≃ κ i) (ψ : EuclideanSpace ℂ (∀ i, ι i)) (y : ∀ i, κ i) :
    (reindexMultiState e ψ).ofLp y = ψ.ofLp fun i => (e i).symm (y i) := by
  rfl

/-- Local reindexing preserves inner products. -/
theorem inner_reindexMultiState {n : ℕ} {ι κ : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (e : ∀ i : Fin n, ι i ≃ κ i) (ψ φ : EuclideanSpace ℂ (∀ i, ι i)) :
    inner ℂ (reindexMultiState e ψ) (reindexMultiState e φ) = inner ℂ ψ φ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, reindexMultiState_apply,
    Pi.star_apply]
  exact Fintype.sum_equiv (Equiv.piCongrRight e).symm _ _ fun _ => rfl

/-- Local reindexing preserves norms. -/
theorem norm_reindexMultiState {n : ℕ} {ι κ : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (e : ∀ i : Fin n, ι i ≃ κ i) (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    ‖reindexMultiState e ψ‖ = ‖ψ‖ := by
  have h := inner_reindexMultiState e ψ ψ
  have hsq : ‖reindexMultiState e ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_pow]
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] using h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### Definition `def:swap-test`: The SWAP test -/

/-- The **SWAP matrix** on `ℂ^ι ⊗ ℂ^ι`, permuting `|a⟩|b⟩ ↦ |b⟩|a⟩`. -/
def swapMatrix (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => if p = q.swap then 1 else 0

theorem swapMatrix_apply (ι : Type*) [DecidableEq ι] (p q : ι × ι) :
    swapMatrix ι p q = if p = q.swap then 1 else 0 := by
  rfl

/-- The SWAP matrix is Hermitian. -/
theorem isHermitian_swapMatrix (ι : Type*) [DecidableEq ι] : (swapMatrix ι).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, swapMatrix_apply]
  by_cases h : q = p.swap
  · have h' : p = q.swap := by rw [h, Prod.swap_swap]
    rw [ite_eq_left h, ite_eq_left h', star_one]
  · have h' : p ≠ q.swap := fun hp => h (by rw [hp, Prod.swap_swap])
    rw [ite_eq_right h, ite_eq_right h', star_zero]

/-- The SWAP matrix squares to the identity. -/
theorem swapMatrix_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    swapMatrix ι * swapMatrix ι = 1 := by
  ext p q
  simp only [Matrix.mul_apply, swapMatrix_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single p.swap]
  · rw [ite_eq_left (by rw [Prod.swap_swap])]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : p.swap ≠ q.swap := fun h => hpq (Prod.swap_injective h)
      rw [ite_eq_right hne, ite_eq_right hpq]
  · intro r _ hr
    exact ite_eq_right fun hp => hr (by rw [hp, Prod.swap_swap])
  · intro hmem
    exact (hmem (mem_univ _)).elim

/-- The **symmetric subspace projector matrix** `Π_H = (I + SWAP_H) / 2` (`def:swap-test`). -/
noncomputable def symProjMatrix (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  (2⁻¹ : ℂ) • (1 + swapMatrix ι)

theorem symProjMatrix_apply (ι : Type*) [DecidableEq ι] (p q : ι × ι) :
    symProjMatrix ι p q = (2⁻¹ : ℂ) * ((if p = q then 1 else 0) + if p = q.swap then 1 else 0) := by
  simp [symProjMatrix, Matrix.one_apply, swapMatrix_apply]

/-- The **SWAP test POVM** `{Π_H, I - Π_H}` (`def:swap-test`), with `false` denoting acceptance
on the symmetric subspace and `true` denoting rejection. -/
noncomputable def swapTestPOVM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    POVM Bool (ι × ι) :=
  POVM.ofObservable (swapMatrix ι) (isHermitian_swapMatrix ι) (swapMatrix_mul_self ι)

theorem swapTestPOVM_effect_accept (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (swapTestPOVM ι).effect false = symProjMatrix ι := by
  rw [swapTestPOVM, POVM.ofObservable_effect, Bool.cond_false, symProjMatrix]

/-- The linear **SWAP operator** on `ℂ^{ι × ι}`, sending `Φ(a, b)` to `Φ(b, a)`. -/
noncomputable def swapOp (ι : Type*) :
    EuclideanSpace ℂ (ι × ι) →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun Φ := WithLp.toLp 2 fun p => Φ.ofLp p.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem swapOp_apply {ι : Type*} (Φ : EuclideanSpace ℂ (ι × ι)) (p : ι × ι) :
    (swapOp ι Φ).ofLp p = Φ.ofLp p.swap := by
  rfl

/-- The linear **symmetric subspace projector** `Π_H = (I + SWAP_H) / 2` (`def:swap-test`). -/
noncomputable def symProj (ι : Type*) :
    EuclideanSpace ℂ (ι × ι) →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
  (2⁻¹ : ℂ) • (LinearMap.id + swapOp ι)

theorem symProj_apply {ι : Type*} (Φ : EuclideanSpace ℂ (ι × ι)) (p : ι × ι) :
    (symProj ι Φ).ofLp p = (2⁻¹ : ℂ) * (Φ.ofLp p + Φ.ofLp p.swap) := by
  rfl

/-- `symProj` is the vector action of `symProjMatrix`. -/
theorem symProj_eq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : EuclideanSpace ℂ (ι × ι)) (p : ι × ι) :
    (symProj ι Φ).ofLp p = (symProjMatrix ι *ᵥ Φ.ofLp) p := by
  rw [symProj_apply, mulVec, dotProduct]
  have hrew : ∑ q : ι × ι, symProjMatrix ι p q * Φ.ofLp q =
      (2⁻¹ : ℂ) * ((∑ q : ι × ι, (if p = q then (1 : ℂ) else 0) * Φ.ofLp q) +
        ∑ q : ι × ι, (if p = q.swap then (1 : ℂ) else 0) * Φ.ofLp q) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [symProjMatrix_apply]
    ring
  rw [hrew]
  congr 1
  congr 1
  · rw [sum_eq_single p]
    · simp
    · intro q _ hq
      rw [ite_eq_right (Ne.symm hq), zero_mul]
    · intro h; exact (h (mem_univ _)).elim
  · rw [sum_eq_single p.swap]
    · simp
    · intro q _ hq
      have hne : p ≠ q.swap := fun hp => hq (by rw [hp, Prod.swap_swap])
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact (h (mem_univ _)).elim

/-- `symProj` is idempotent. -/
theorem symProj_idem {ι : Type*} (Φ : EuclideanSpace ℂ (ι × ι)) :
    symProj ι (symProj ι Φ) = symProj ι Φ := by
  ext p
  simp only [symProj_apply, Prod.swap_swap]
  ring

/-- `symProj` is self-adjoint. -/
theorem inner_symProj_left {ι : Type*} [Fintype ι] (Φ Ψ : EuclideanSpace ℂ (ι × ι)) :
    inner ℂ (symProj ι Φ) Ψ = inner ℂ Φ (symProj ι Ψ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, symProj_apply, Pi.star_apply,
    star_mul', star_add, mul_add, add_mul, sum_add_distrib]
  have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
  rw [h2]
  have hswap : ∑ x : ι × ι, Ψ.ofLp x * ((2⁻¹ : ℂ) * star (Φ.ofLp x.swap)) =
      ∑ x : ι × ι, (2⁻¹ : ℂ) * Ψ.ofLp x.swap * star (Φ.ofLp x) := by
    refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun x => ?_
    change Ψ.ofLp x * ((2⁻¹ : ℂ) * star (Φ.ofLp x.swap)) =
      (2⁻¹ : ℂ) * Ψ.ofLp x.swap.swap * star (Φ.ofLp x.swap)
    rw [Prod.swap_swap]
    ring
  rw [hswap]
  congr 1
  refine sum_congr rfl fun x _ => by ring

/-- The **SWAP test acceptance probability** `‖Π_H(|φ⟩⊗|φ'⟩)‖²` (`def:swap-test`). -/
noncomputable def swapTestProb {ι : Type*} [Fintype ι] (φ φ' : EuclideanSpace ℂ ι) : ℝ :=
  ‖symProj ι (prodState φ φ')‖ ^ 2

/-- The SWAP test acceptance probability agrees with the `swapTestPOVM` acceptance readout. -/
theorem swapTestProb_eq_povm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ φ' : EuclideanSpace ℂ ι) :
    swapTestProb φ φ' = (swapTestPOVM ι).prob (prodState φ φ') false := by
  have hsq : ((‖symProj ι (prodState φ φ')‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (symProj ι (prodState φ φ')) (symProj ι (prodState φ φ')) := by
    rw [Complex.ofReal_pow]
    simpa only [Complex.coe_algebraMap] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm
  rw [swapTestProb, POVM.prob, swapTestPOVM_effect_accept]
  have hre : ‖symProj ι (prodState φ φ')‖ ^ 2 =
      (inner ℂ (prodState φ φ') (symProj ι (prodState φ φ'))).re := by
    rw [← Complex.ofReal_re (‖symProj ι (prodState φ φ')‖ ^ 2), hsq, inner_symProj_left,
      symProj_idem]
  rw [hre, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [symProj_eq_mulVec, mul_comm]

/-- **SWAP test acceptance formula** (`def:swap-test`): for unit vectors `φ, φ'`,
`‖Π_H(|φ⟩⊗|φ'⟩)‖² = (1 + |⟨φ|φ'⟩|²) / 2`. -/
theorem swapTestProb_eq {ι : Type*} [Fintype ι] {φ φ' : EuclideanSpace ℂ ι}
    (hφ : ‖φ‖ = 1) (hφ' : ‖φ'‖ = 1) :
    swapTestProb φ φ' = (1 + ‖inner ℂ φ φ'‖ ^ 2) / 2 := by
  have hnorm : ‖symProj ι (prodState φ φ')‖ ^ 2 =
      (inner ℂ (prodState φ φ') (symProj ι (prodState φ φ'))).re := by
    have hsq : ((‖symProj ι (prodState φ φ')‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (symProj ι (prodState φ φ')) (symProj ι (prodState φ φ')) := by
      rw [Complex.ofReal_pow]
      simpa only [Complex.coe_algebraMap] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm
    rw [← Complex.ofReal_re (‖symProj ι (prodState φ φ')‖ ^ 2), hsq, inner_symProj_left,
      symProj_idem]
  have hswap : swapOp ι (prodState φ φ') = prodState φ' φ := by
    ext ⟨a, b⟩
    simp [swapOp_apply, mul_comm]
  have hsym : symProj ι (prodState φ φ') = (2⁻¹ : ℂ) • (prodState φ φ' + prodState φ' φ) := by
    rw [symProj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hswap]
  rw [swapTestProb, hnorm, hsym, inner_smul_right, inner_add_right, inner_prodState,
    inner_prodState, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hφ, hφ']
  have hprod : inner ℂ φ φ' * inner ℂ φ' φ = ((‖inner ℂ φ φ'‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm φ φ', Complex.conj_mul', Complex.ofReal_pow, RCLike.norm_conj]
  rw [hprod]
  have hreal :
      (2⁻¹ : ℂ) * ((((1 : ℝ) : ℂ) ^ 2 * ((1 : ℝ) : ℂ) ^ 2) + ((‖inner ℂ φ φ'‖ ^ 2 : ℝ) : ℂ)) =
        ((((1 + ‖inner ℂ φ φ'‖ ^ 2) / 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  simpa only [Complex.coe_algebraMap, Complex.ofReal_re] using congrArg Complex.re hreal

/-! ### Definition `def:product-test`: The product test -/

/-- Swapping the coordinates in `S ⊆ Fin n` between two basis tuples `x` and `y`. -/
def swapSubset {n : ℕ} {ι : Fin n → Type*} (S : Finset (Fin n)) (x y : ∀ i, ι i) :
    ∀ i, ι i :=
  fun i => if i ∈ S then y i else x i

theorem swapSubset_apply {n : ℕ} {ι : Fin n → Type*} (S : Finset (Fin n)) (x y : ∀ i, ι i)
    (i : Fin n) :
    swapSubset S x y i = if i ∈ S then y i else x i := by
  rfl

theorem swapSubset_swapSubset {n : ℕ} {ι : Fin n → Type*} (S T : Finset (Fin n))
    (x y : ∀ i, ι i) :
    swapSubset S (swapSubset T x y) (swapSubset T y x) = swapSubset (symmDiff S T) x y := by
  classical
  funext i
  simp only [swapSubset_apply, Finset.mem_symmDiff]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

/-- The **product-test accepting projector matrix** `Π_{Prod, n} = ⨂_{i=1}^n Π_{H_i}`
(`def:product-test`) on the two-copy `n`-partite space. -/
noncomputable def productTestProjMatrix {n : ℕ} (ι : Fin n → Type*) [∀ i, DecidableEq (ι i)] :
    Matrix ((∀ i, ι i) × (∀ i, ι i)) ((∀ i, ι i) × (∀ i, ι i)) ℂ :=
  Matrix.of fun p q => ∏ i : Fin n, symProjMatrix (ι i) (p.1 i, p.2 i) (q.1 i, q.2 i)

theorem productTestProjMatrix_apply {n : ℕ} (ι : Fin n → Type*) [∀ i, DecidableEq (ι i)]
    (p q : (∀ i, ι i) × (∀ i, ι i)) :
    productTestProjMatrix ι p q =
      ∏ i : Fin n, symProjMatrix (ι i) (p.1 i, p.2 i) (q.1 i, q.2 i) := by
  rfl

/-- The linear **product-test accepting projector** `Π_{Prod, n}` (`def:product-test`), acting
by averaging over all register-subset swaps `S ⊆ [n]`. -/
noncomputable def productTestProj {n : ℕ} (ι : Fin n → Type*) :
    EuclideanSpace ℂ ((∀ i, ι i) × (∀ i, ι i)) →ₗ[ℂ]
      EuclideanSpace ℂ ((∀ i, ι i) × (∀ i, ι i)) where
  toFun Φ := WithLp.toLp 2 fun p =>
    ((2 : ℂ)⁻¹) ^ n * ∑ S : Finset (Fin n), Φ.ofLp (swapSubset S p.1 p.2, swapSubset S p.2 p.1)
  map_add' Φ Ψ := by
    ext p
    simp [sum_add_distrib, mul_add]
  map_smul' c Φ := by
    ext p
    simp [← mul_sum, mul_left_comm]

theorem productTestProj_apply {n : ℕ} {ι : Fin n → Type*}
    (Φ : EuclideanSpace ℂ ((∀ i, ι i) × (∀ i, ι i))) (p : (∀ i, ι i) × (∀ i, ι i)) :
    (productTestProj ι Φ).ofLp p =
      ((2 : ℂ)⁻¹) ^ n * ∑ S : Finset (Fin n),
        Φ.ofLp (swapSubset S p.1 p.2, swapSubset S p.2 p.1) := by
  rfl

/-- `productTestProj` equals matrix-vector multiplication by `productTestProjMatrix`, confirming
that `Π_{Prod, n} = ⨂_i Π_{H_i} = 2^{-n} ∑_{S ⊆ [n]} SWAP_S`. -/
theorem productTestProj_eq_mulVec {n : ℕ} {ι : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (Φ : EuclideanSpace ℂ ((∀ i, ι i) × (∀ i, ι i))) (p : (∀ i, ι i) × (∀ i, ι i)) :
    (productTestProj ι Φ).ofLp p = (productTestProjMatrix ι *ᵥ Φ.ofLp) p := by
  classical
  simp only [mulVec, dotProduct, productTestProjMatrix_apply, symProjMatrix_apply,
    Prod.swap_prod_mk, Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
    mul_assoc, ← mul_sum]
  rw [productTestProj_apply]
  congr 1
  have hexpand' (q : (∀ i, ι i) × (∀ i, ι i)) :
      (∏ i : Fin n, ((if (p.1 i, p.2 i) = (q.1 i, q.2 i) then (1 : ℂ) else 0) +
        if (p.1 i, p.2 i) = (q.2 i, q.1 i) then 1 else 0)) =
      ∑ S : Finset (Fin n),
        if q = (swapSubset S p.1 p.2, swapSubset S p.2 p.1) then (1 : ℂ) else 0 := by
    rw [Finset.prod_add]
    let eCompl : Finset (Fin n) ≃ Finset (Fin n) :=
      { toFun := fun S => Sᶜ
        invFun := fun S => Sᶜ
        left_inv := fun S => compl_compl S
        right_inv := fun S => compl_compl S }
    refine Fintype.sum_equiv eCompl _ _ fun S => ?_
    change (∏ i ∈ S, if (p.1 i, p.2 i) = (q.1 i, q.2 i) then (1 : ℂ) else 0) *
        (∏ i ∈ univ \ S, if (p.1 i, p.2 i) = (q.2 i, q.1 i) then (1 : ℂ) else 0) =
      if q = (swapSubset Sᶜ p.1 p.2, swapSubset Sᶜ p.2 p.1) then 1 else 0
    by_cases hq : q = (swapSubset Sᶜ p.1 p.2, swapSubset Sᶜ p.2 p.1)
    · rw [ite_eq_left hq]
      have h1 : ∀ i ∈ S, (p.1 i, p.2 i) = (q.1 i, q.2 i) := by
        intro i hi
        have hni : i ∉ Sᶜ := by simp [hi]
        rw [hq]
        simp [swapSubset_apply, hni]
      have h2 : ∀ i ∈ univ \ S, (p.1 i, p.2 i) = (q.2 i, q.1 i) := by
        intro i hi
        have hi' : i ∈ Sᶜ := mem_compl.mpr (mem_sdiff.mp hi).2
        rw [hq]
        simp [swapSubset_apply, hi']
      rw [prod_eq_one (fun i hi => ite_eq_left (h1 i hi)),
        prod_eq_one (fun i hi => ite_eq_left (h2 i hi)), mul_one]
    · rw [ite_eq_right hq]
      have hne : ∃ i : Fin n,
          (i ∈ S ∧ (p.1 i, p.2 i) ≠ (q.1 i, q.2 i)) ∨
          (i ∉ S ∧ (p.1 i, p.2 i) ≠ (q.2 i, q.1 i)) := by
        by_contra hall
        push Not at hall
        apply hq
        ext i
        · by_cases hi : i ∈ S
          · have hni : i ∉ Sᶜ := by simp [hi]
            exact (congrArg Prod.fst ((hall i).1 hi)).symm.trans (by simp [swapSubset_apply, hni])
          · have hi' : i ∈ Sᶜ := mem_compl.mpr hi
            exact (congrArg Prod.snd ((hall i).2 hi)).symm.trans (by simp [swapSubset_apply, hi'])
        · by_cases hi : i ∈ S
          · have hni : i ∉ Sᶜ := by simp [hi]
            exact (congrArg Prod.snd ((hall i).1 hi)).symm.trans (by simp [swapSubset_apply, hni])
          · have hi' : i ∈ Sᶜ := mem_compl.mpr hi
            exact (congrArg Prod.fst ((hall i).2 hi)).symm.trans (by simp [swapSubset_apply, hi'])
      rcases hne with ⟨i, ⟨hiS, hne⟩ | ⟨hniS, hne⟩⟩
      · rw [prod_eq_zero hiS (ite_eq_right hne), zero_mul]
      · rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i, hniS⟩) (ite_eq_right hne), mul_zero]
  simp_rw [hexpand', sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_ite_eq']
  exact (ite_eq_left (mem_univ _)).symm

/-- `productTestProj` is idempotent. -/
theorem productTestProj_idem {n : ℕ} {ι : Fin n → Type*}
    (Φ : EuclideanSpace ℂ ((∀ i, ι i) × (∀ i, ι i))) :
    productTestProj ι (productTestProj ι Φ) = productTestProj ι Φ := by
  classical
  ext p
  simp only [productTestProj_apply, ← mul_sum, ← mul_assoc, swapSubset_swapSubset]
  have hinner (S : Finset (Fin n)) :
      ∑ T : Finset (Fin n),
        Φ.ofLp (swapSubset (symmDiff T S) p.1 p.2, swapSubset (symmDiff T S) p.2 p.1) =
      ∑ U : Finset (Fin n), Φ.ofLp (swapSubset U p.1 p.2, swapSubset U p.2 p.1) := by
    let e : Finset (Fin n) ≃ Finset (Fin n) :=
      { toFun := fun T => symmDiff T S
        invFun := fun U => symmDiff U S
        left_inv := fun T => by simp
        right_inv := fun U => by simp }
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  simp_rw [hinner, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hcancel : ((2 : ℂ)⁻¹) ^ n * ((2 : ℂ)⁻¹) ^ n * (2 : ℂ) ^ n = ((2 : ℂ)⁻¹) ^ n := by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
  rw [← mul_assoc, hcancel]

/-- `productTestProj` is self-adjoint. -/
theorem inner_productTestProj_left {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (Φ Ψ : EuclideanSpace ℂ ((∀ i, ι i) × (∀ i, ι i))) :
    inner ℂ (productTestProj ι Φ) Ψ = inner ℂ Φ (productTestProj ι Ψ) := by
  classical
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, productTestProj_apply,
    Pi.star_apply, star_mul', star_pow, star_sum]
  have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
  rw [h2]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  let e : ((∀ i, ι i) × (∀ i, ι i)) ≃ ((∀ i, ι i) × (∀ i, ι i)) :=
    { toFun := fun p => (swapSubset S p.1 p.2, swapSubset S p.2 p.1)
      invFun := fun p => (swapSubset S p.1 p.2, swapSubset S p.2 p.1)
      left_inv := fun ⟨x, y⟩ => by
        ext i <;> by_cases hi : i ∈ S <;> simp [swapSubset_apply, hi]
      right_inv := fun ⟨x, y⟩ => by
        ext i <;> by_cases hi : i ∈ S <;> simp [swapSubset_apply, hi] }
  refine Fintype.sum_equiv e _ _ fun p => ?_
  have hee : e (e p) = p := e.left_inv p
  change Ψ.ofLp p * (((2 : ℂ)⁻¹) ^ n * star (Φ.ofLp (e p))) =
    ((2 : ℂ)⁻¹) ^ n * Ψ.ofLp (e (e p)) * star (Φ.ofLp (e p))
  rw [hee]
  ring

/-- `productTestProj` is a contraction (`‖Π_{Prod, n} Φ‖ ≤ ‖Φ‖`). -/
theorem norm_productTestProj_le {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (Φ : EuclideanSpace ℂ ((∀ i, ι i) × (∀ i, ι i))) :
    ‖productTestProj ι Φ‖ ≤ ‖Φ‖ := by
  have horth : inner ℂ (productTestProj ι Φ) (Φ - productTestProj ι Φ) = 0 := by
    simp only [inner_sub_right, inner_productTestProj_left, productTestProj_idem, sub_self]
  have hpyth : ‖productTestProj ι Φ‖ ^ 2 + ‖Φ - productTestProj ι Φ‖ ^ 2 = ‖Φ‖ ^ 2 := by
    have hsum : productTestProj ι Φ + (Φ - productTestProj ι Φ) = Φ := add_sub_cancel _ _
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hsum, ← sq, ← sq, ← sq] at h
    exact h.symm
  have hsq : ‖productTestProj ι Φ‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
    linarith [sq_nonneg ‖Φ - productTestProj ι Φ‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `productTestProjMatrix` is Hermitian. -/
theorem isHermitian_productTestProjMatrix {n : ℕ} (ι : Fin n → Type*) [∀ i, DecidableEq (ι i)] :
    (productTestProjMatrix ι).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, productTestProjMatrix_apply, star_prod]
  refine prod_congr rfl fun i _ => ?_
  have hsym : (symProjMatrix (ι i)).IsHermitian := by
    rw [symProjMatrix]
    exact (Matrix.isHermitian_one.add (isHermitian_swapMatrix (ι i))).smul (by simp [IsSelfAdjoint])
  exact congrFun (congrFun hsym.eq (p.1 i, p.2 i)) (q.1 i, q.2 i)

/-- `productTestProjMatrix` is idempotent. -/
theorem productTestProjMatrix_mul_self {n : ℕ} (ι : Fin n → Type*)
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] :
    productTestProjMatrix ι * productTestProjMatrix ι = productTestProjMatrix ι := by
  ext p q
  have h := congrArg (fun v : EuclideanSpace ℂ _ => v.ofLp p)
    (productTestProj_idem (ι := ι) (ket q))
  rw [productTestProj_eq_mulVec, productTestProj_eq_mulVec] at h
  have hmul : (productTestProjMatrix ι *ᵥ (productTestProjMatrix ι *ᵥ (ket q).ofLp)) p =
      (productTestProjMatrix ι * productTestProjMatrix ι) p q := by
    rw [mulVec_mulVec]
    simp [mulVec, dotProduct, ket_apply]
  have hrhs : (productTestProjMatrix ι *ᵥ (ket q).ofLp) p = productTestProjMatrix ι p q := by
    simp [mulVec, dotProduct, ket_apply]
  have hlhs : (productTestProjMatrix ι *ᵥ (productTestProj ι (ket q)).ofLp) p =
      (productTestProjMatrix ι *ᵥ (productTestProjMatrix ι *ᵥ (ket q).ofLp)) p := by
    congr 1
    funext r
    exact productTestProj_eq_mulVec (ket q) r
  rw [hlhs, hmul, hrhs] at h
  exact h

/-- `productTestProjMatrix` is positive semidefinite. -/
theorem posSemidef_productTestProjMatrix {n : ℕ} (ι : Fin n → Type*)
    [∀ i, Finite (ι i)] [∀ i, DecidableEq (ι i)] :
    (productTestProjMatrix ι).PosSemidef := by
  let _ : ∀ i, Fintype (ι i) := fun i => Fintype.ofFinite (ι i)
  have h : productTestProjMatrix ι = (productTestProjMatrix ι)ᴴ * productTestProjMatrix ι := by
    rw [(isHermitian_productTestProjMatrix ι).eq, productTestProjMatrix_mul_self]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- `1 - productTestProjMatrix` is positive semidefinite. -/
theorem posSemidef_one_sub_productTestProjMatrix {n : ℕ} (ι : Fin n → Type*)
    [∀ i, Finite (ι i)] [∀ i, DecidableEq (ι i)] :
    (1 - productTestProjMatrix ι).PosSemidef := by
  let _ : ∀ i, Fintype (ι i) := fun i => Fintype.ofFinite (ι i)
  have h : 1 - productTestProjMatrix ι =
      (1 - productTestProjMatrix ι)ᴴ * (1 - productTestProjMatrix ι) := by
    rw [conjTranspose_sub, conjTranspose_one, (isHermitian_productTestProjMatrix ι).eq,
      sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      productTestProjMatrix_mul_self]
    abel
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- The **product-test POVM** `{Π_{Prod, n}, I - Π_{Prod, n}}` (`def:product-test`), with `false`
denoting acceptance and `true` denoting rejection. -/
noncomputable def productTestPOVM {n : ℕ} (ι : Fin n → Type*)
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] :
    POVM Bool ((∀ i, ι i) × (∀ i, ι i)) where
  effect b := bif b then 1 - productTestProjMatrix ι else productTestProjMatrix ι
  posSemidef b := by
    cases b
    · exact posSemidef_productTestProjMatrix ι
    · exact posSemidef_one_sub_productTestProjMatrix ι
  sum_effect := by
    rw [Fintype.sum_bool]
    simp

/-- The **two-input product-test acceptance probability** `PT_n(ψ, χ) = ‖Π_{Prod, n}(|ψ⟩⊗|χ⟩)‖²`
(Section 7, `eq:cross-product-test-formula`). -/
noncomputable def productTestProbTwo {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ χ : EuclideanSpace ℂ (∀ i, ι i)) : ℝ :=
  ‖productTestProj ι (prodState ψ χ)‖ ^ 2

/-- The **product-test acceptance probability** `PT_n(|ψ⟩) = ‖Π_{Prod, n}|ψ⟩^{⊗ 2}‖²`
(`def:product-test`). -/
noncomputable def productTestProb {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) : ℝ :=
  productTestProbTwo ψ ψ

theorem productTestProbTwo_eq_norm_sq {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ χ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProbTwo ψ χ = ‖productTestProj ι (prodState ψ χ)‖ ^ 2 := by
  rfl

theorem productTestProb_eq_norm_sq {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProb ψ = ‖productTestProj ι (prodState ψ ψ)‖ ^ 2 := by
  rfl

theorem productTestProbTwo_nonneg {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ χ : EuclideanSpace ℂ (∀ i, ι i)) : 0 ≤ productTestProbTwo ψ χ :=
  sq_nonneg _

theorem productTestProb_nonneg {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) : 0 ≤ productTestProb ψ :=
  sq_nonneg _

theorem productTestProbTwo_le_mul_norm_sq {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ χ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProbTwo ψ χ ≤ ‖ψ‖ ^ 2 * ‖χ‖ ^ 2 := by
  rw [productTestProbTwo, ← mul_pow, ← norm_prodState]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_productTestProj_le _)

theorem productTestProb_le_one {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) :
    productTestProb ψ ≤ 1 := by
  have h := productTestProbTwo_le_mul_norm_sq ψ ψ
  rw [hψ] at h
  simpa [productTestProb] using h

/-- Quadratic-form expression `PT_n(ψ, χ) = Re ⟨ψ⊗χ | Π_{Prod, n} | ψ⊗χ⟩`. -/
theorem productTestProbTwo_eq_re_inner {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ χ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProbTwo ψ χ = (inner ℂ (prodState ψ χ) (productTestProj ι (prodState ψ χ))).re := by
  have hsq : ((‖productTestProj ι (prodState ψ χ)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (productTestProj ι (prodState ψ χ)) (productTestProj ι (prodState ψ χ)) := by
    rw [Complex.ofReal_pow]
    simpa only [Complex.coe_algebraMap] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm
  rw [productTestProbTwo, ← Complex.ofReal_re (‖productTestProj ι (prodState ψ χ)‖ ^ 2), hsq,
    inner_productTestProj_left, productTestProj_idem]

/-- `productTestProbTwo` equals the accepting probability of `productTestPOVM`. -/
theorem productTestProbTwo_eq_povm {n : ℕ} {ι : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (ψ χ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProbTwo ψ χ = (productTestPOVM ι).prob (prodState ψ χ) false := by
  rw [productTestProbTwo_eq_re_inner, POVM.prob, productTestPOVM]
  simp only [Bool.cond_false, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [productTestProj_eq_mulVec, mul_comm]

/-- Product test on `n = 1` party accepts every unit state with certainty (`def:product-test`). -/
theorem productTestProb_one {ι : Fin 1 → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) :
    productTestProb ψ = 1 := by
  have hfix : productTestProj ι (prodState ψ ψ) = prodState ψ ψ := by
    ext ⟨x, y⟩
    rw [productTestProj_apply]
    have hsets : (univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
      ext S
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ S
      · right
        ext i
        rw [Fin.eq_zero i]
        simp [h0]
      · left
        ext i
        rw [Fin.eq_zero i]
        simp [h0]
    rw [hsets, sum_pair (by decide)]
    have h1 : swapSubset (∅ : Finset (Fin 1)) x y = x := by
      funext i; simp [swapSubset_apply]
    have h2 : swapSubset (∅ : Finset (Fin 1)) y x = y := by
      funext i; simp [swapSubset_apply]
    have h3 : swapSubset ({0} : Finset (Fin 1)) x y = y := by
      funext i; rw [Fin.eq_zero i]; simp [swapSubset_apply]
    have h4 : swapSubset ({0} : Finset (Fin 1)) y x = x := by
      funext i; rw [Fin.eq_zero i]; simp [swapSubset_apply]
    rw [h1, h2, h3, h4]
    simp only [prodState_apply, pow_one]
    ring
  rw [productTestProb, productTestProbTwo, hfix, norm_prodState, hψ]
  norm_num

/-- Local basis reindexing preserves `productTestProbTwo`. -/
theorem productTestProbTwo_reindex {n : ℕ} {ι κ : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (e : ∀ i : Fin n, ι i ≃ κ i) (ψ χ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProbTwo (reindexMultiState e ψ) (reindexMultiState e χ) =
      productTestProbTwo ψ χ := by
  let E := Equiv.prodCongr (Equiv.piCongrRight e) (Equiv.piCongrRight e)
  have hnorm : ‖productTestProj κ (prodState (reindexMultiState e ψ) (reindexMultiState e χ))‖ ^ 2 =
      ‖productTestProj ι (prodState ψ χ)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_equiv E.symm _ _ fun ⟨y₁, y₂⟩ => ?_
    simp only [productTestProj_apply, prodState_apply, reindexMultiState_apply, E,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply]
    congr 2
    congr 1
    refine sum_congr rfl fun S _ => ?_
    congr 1
    · exact congrArg ψ.ofLp (funext fun i => by
        by_cases hi : i ∈ S <;> simp [swapSubset_apply, hi])
    · exact congrArg χ.ofLp (funext fun i => by
        by_cases hi : i ∈ S <;> simp [swapSubset_apply, hi])
  exact hnorm

/-- Local basis reindexing preserves `productTestProb`. -/
theorem productTestProb_reindex {n : ℕ} {ι κ : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (e : ∀ i : Fin n, ι i ≃ κ i) (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProb (reindexMultiState e ψ) = productTestProb ψ :=
  productTestProbTwo_reindex e ψ ψ

/-! ### Reduced density matrices and Lemma `lem:purity-formula` -/

/-- Splitting an `n`-partite index tuple into the coordinates in `S` and those in `Sᶜ`. -/
def splitSubsetEquiv {n : ℕ} {ι : Fin n → Type*} (S : Finset (Fin n)) :
    (∀ i : Fin n, ι i) ≃ (∀ i : S, ι i) × (∀ i : (Sᶜ : Finset (Fin n)), ι i) where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, mem_compl.mpr hi⟩
  left_inv x := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    ext ⟨i, hi⟩
    · simp [hi]
    · have hni : i ∉ S := mem_compl.mp hi
      simp [hni]

theorem splitSubsetEquiv_symm_apply {n : ℕ} {ι : Fin n → Type*} (S : Finset (Fin n))
    (p : (∀ i : S, ι i) × (∀ i : (Sᶜ : Finset (Fin n)), ι i)) (i : Fin n) :
    (splitSubsetEquiv S).symm p i =
      if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, mem_compl.mpr hi⟩ := by
  rfl

/-- The **reduced density matrix** `ρ_S` of a pure `n`-partite state `|ψ⟩⟨ψ|` on the subset of
registers `S ⊆ [n]`, defined directly via `Cslib.Quantum.partialTraceRight` and
`Cslib.Quantum.pureState`. For `S = ∅`, the index type `∀ i : ∅, ι i` is a singleton and `ρ_∅`
is the `1 × 1` scalar matrix `[‖ψ‖²]` (`= [1]` for unit states). -/
noncomputable def reducedDensityMatrix {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (S : Finset (Fin n)) (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    Matrix (∀ i : S, ι i) (∀ i : S, ι i) ℂ :=
  partialTraceRight
    ((pureState ψ).submatrix (splitSubsetEquiv S).symm (splitSubsetEquiv S).symm)

theorem reducedDensityMatrix_apply {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (S : Finset (Fin n)) (ψ : EuclideanSpace ℂ (∀ i, ι i)) (u v : ∀ i : S, ι i) :
    reducedDensityMatrix S ψ u v =
      ∑ w : ∀ i : (Sᶜ : Finset (Fin n)), ι i,
        ψ.ofLp ((splitSubsetEquiv S).symm (u, w)) *
          star (ψ.ofLp ((splitSubsetEquiv S).symm (v, w))) := by
  unfold reducedDensityMatrix
  rw [partialTraceRight_apply]
  simp [pureState_apply]

/-- `reducedDensityMatrix S ψ` is a density matrix whenever `‖ψ‖ = 1`. -/
theorem isDensityMatrix_reducedDensityMatrix {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (S : Finset (Fin n)) {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (reducedDensityMatrix S ψ) := by
  have hsub : IsDensityMatrix
      ((pureState ψ).submatrix (splitSubsetEquiv S).symm (splitSubsetEquiv S).symm) := by
    refine ⟨(posSemidef_pureState ψ).submatrix _, ?_⟩
    rw [Matrix.trace, ← (isDensityMatrix_pureState hψ).trace_eq_one, Matrix.trace]
    exact Fintype.sum_equiv (splitSubsetEquiv S).symm _ _ fun _ => rfl
  exact hsub.partialTraceRight

/-- For `S = ∅`, `Tr(ρ_∅²) = 1` for unit states. -/
theorem trace_sq_reducedDensityMatrix_empty {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) :
    (reducedDensityMatrix ∅ ψ * reducedDensityMatrix ∅ ψ).trace = 1 := by
  have h1 : ∀ u v : ∀ i : (∅ : Finset (Fin n)), ι i, reducedDensityMatrix ∅ ψ u v = 1 := by
    intro u v
    have htr := (isDensityMatrix_reducedDensityMatrix ∅ hψ).trace_eq_one
    rw [Subsingleton.elim u default, Subsingleton.elim v default]
    simpa [Matrix.trace, Fintype.sum_unique] using htr
  simp [Matrix.trace, Matrix.mul_apply, h1]

/-- **Two-state purity formula** (`eq:cross-product-test-formula`, Harrow–Montanaro Lemma 2):
`PT_n(ψ, χ) = 2^{-n} ∑_{S ⊆ [n]} Re Tr(ρ_S^ψ ρ_S^χ)`. -/
theorem productTestProbTwo_eq_sum_trace {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ χ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProbTwo ψ χ =
      (1 / (2 : ℝ) ^ n) *
        ∑ S : Finset (Fin n), (reducedDensityMatrix S ψ * reducedDensityMatrix S χ).trace.re := by
  have hterm (S : Finset (Fin n)) :
      (reducedDensityMatrix S ψ * reducedDensityMatrix S χ).trace =
        ∑ p : (∀ i, ι i) × (∀ i, ι i),
          (ψ.ofLp (swapSubset S p.1 p.2) * χ.ofLp (swapSubset S p.2 p.1)) *
            star (ψ.ofLp p.1 * χ.ofLp p.2) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, reducedDensityMatrix_apply,
      sum_mul, mul_sum]
    let eS := splitSubsetEquiv (ι := ι) S
    let e : (((∀ i : S, ι i) × (∀ i : S, ι i)) ×
        ((∀ i : (Sᶜ : Finset (Fin n)), ι i) × (∀ i : (Sᶜ : Finset (Fin n)), ι i))) ≃
        ((∀ i, ι i) × (∀ i, ι i)) :=
      { toFun := fun ⟨⟨u, v⟩, ⟨w₁, w₂⟩⟩ => (eS.symm (v, w₁), eS.symm (u, w₂))
        invFun := fun ⟨x, y⟩ => ⟨⟨(eS y).1, (eS x).1⟩, ⟨(eS x).2, (eS y).2⟩⟩
        left_inv := fun ⟨⟨u, v⟩, ⟨w₁, w₂⟩⟩ => by simp
        right_inv := fun ⟨x, y⟩ => by simp }
    have hL :
        ∑ u : ∀ i : S, ι i, ∑ v : ∀ i : S, ι i,
          ∑ w₂ : ∀ i : (Sᶜ : Finset (Fin n)), ι i, ∑ w₁ : ∀ i : (Sᶜ : Finset (Fin n)), ι i,
            ψ.ofLp (eS.symm (u, w₁)) * star (ψ.ofLp (eS.symm (v, w₁))) *
              (χ.ofLp (eS.symm (v, w₂)) * star (χ.ofLp (eS.symm (u, w₂)))) =
        ∑ q : (((∀ i : S, ι i) × (∀ i : S, ι i)) ×
            ((∀ i : (Sᶜ : Finset (Fin n)), ι i) × (∀ i : (Sᶜ : Finset (Fin n)), ι i))),
          ψ.ofLp (eS.symm (q.1.1, q.2.1)) * star (ψ.ofLp (eS.symm (q.1.2, q.2.1))) *
            (χ.ofLp (eS.symm (q.1.2, q.2.2)) * star (χ.ofLp (eS.symm (q.1.1, q.2.2)))) := by
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_comm
    rw [hL]
    refine Fintype.sum_equiv e _ _ fun ⟨⟨u, v⟩, ⟨w₁, w₂⟩⟩ => ?_
    have hsw1 : swapSubset S (eS.symm (v, w₁)) (eS.symm (u, w₂)) = eS.symm (u, w₁) := by
      funext i
      by_cases hi : i ∈ S <;> simp [swapSubset_apply, eS, splitSubsetEquiv, hi]
    have hsw2 : swapSubset S (eS.symm (u, w₂)) (eS.symm (v, w₁)) = eS.symm (v, w₂) := by
      funext i
      by_cases hi : i ∈ S <;> simp [swapSubset_apply, eS, splitSubsetEquiv, hi]
    change ψ.ofLp (eS.symm (u, w₁)) * star (ψ.ofLp (eS.symm (v, w₁))) *
        (χ.ofLp (eS.symm (v, w₂)) * star (χ.ofLp (eS.symm (u, w₂)))) =
      (ψ.ofLp (swapSubset S (eS.symm (v, w₁)) (eS.symm (u, w₂))) *
          χ.ofLp (swapSubset S (eS.symm (u, w₂)) (eS.symm (v, w₁)))) *
        star (ψ.ofLp (eS.symm (v, w₁)) * χ.ofLp (eS.symm (u, w₂)))
    rw [hsw1, hsw2, star_mul']
    ring
  rw [productTestProbTwo_eq_re_inner, EuclideanSpace.inner_eq_star_dotProduct]
  have hinner :
      (productTestProj ι (prodState ψ χ)).ofLp ⬝ᵥ star (prodState ψ χ).ofLp =
        (((1 / (2 : ℝ) ^ n : ℝ) : ℂ)) *
          ∑ S : Finset (Fin n), (reducedDensityMatrix S ψ * reducedDensityMatrix S χ).trace := by
    simp_rw [hterm]
    simp only [dotProduct, Pi.star_apply, prodState_apply, productTestProj_apply, mul_sum, sum_mul]
    rw [sum_comm]
    have h2 : (((1 / (2 : ℝ) ^ n : ℝ) : ℂ)) = ((2 : ℂ)⁻¹) ^ n := by
      push_cast
      rw [one_div, inv_pow]
    rw [h2]
    refine sum_congr rfl fun S _ => sum_congr rfl fun p _ => by ring
  rw [hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]

/-- **Lemma (`lem:purity-formula`, Purity formula for the product test)**:
`PT_n(|ψ⟩) = 2^{-n} ∑_{S ⊆ [n]} Re Tr(ρ_S²)`. -/
theorem productTestProb_eq_sum_purity {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProb ψ =
      (1 / (2 : ℝ) ^ n) *
        ∑ S : Finset (Fin n), (reducedDensityMatrix S ψ * reducedDensityMatrix S ψ).trace.re :=
  productTestProbTwo_eq_sum_trace ψ ψ

/-- Each reduced density matrix `ρ_S` is Hermitian. -/
theorem isHermitian_reducedDensityMatrix {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (S : Finset (Fin n)) (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    (reducedDensityMatrix S ψ).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, reducedDensityMatrix_apply, star_sum, star_mul', star_star]
  refine sum_congr rfl fun w _ => mul_comm _ _

/-- **Hilbert–Schmidt Cauchy–Schwarz for two-input product tests** (`eq:hm-cross-cs`):
`PT_n(φ, χ) ≤ √(PT_n(φ) PT_n(χ))`. -/
theorem productTestProbTwo_le_sqrt {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (φ χ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProbTwo φ χ ≤ Real.sqrt (productTestProb φ * productTestProb χ) := by
  let a : EuclideanSpace ℂ (Σ S : Finset (Fin n), (∀ i : S, ι i) × (∀ i : S, ι i)) :=
    WithLp.toLp 2 fun ⟨S, u, v⟩ => reducedDensityMatrix S φ u v
  let b : EuclideanSpace ℂ (Σ S : Finset (Fin n), (∀ i : S, ι i) × (∀ i : S, ι i)) :=
    WithLp.toLp 2 fun ⟨S, u, v⟩ => reducedDensityMatrix S χ u v
  have htr (ψ₁ ψ₂ : EuclideanSpace ℂ (∀ i, ι i)) (S : Finset (Fin n)) :
      (reducedDensityMatrix S ψ₁ * reducedDensityMatrix S ψ₂).trace =
        ∑ p : (∀ i : S, ι i) × (∀ i : S, ι i),
          reducedDensityMatrix S ψ₂ p.1 p.2 * star (reducedDensityMatrix S ψ₁ p.1 p.2) := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    have hstep :
        ∑ u : ∀ i : S, ι i, (reducedDensityMatrix S ψ₁ * reducedDensityMatrix S ψ₂) u u =
        ∑ u : ∀ i : S, ι i, ∑ v : ∀ i : S, ι i,
          reducedDensityMatrix S ψ₂ v u * star (reducedDensityMatrix S ψ₁ v u) := by
      refine sum_congr rfl fun u _ => ?_
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun v _ => ?_
      have hH := congrFun (congrFun (isHermitian_reducedDensityMatrix S ψ₁).eq u) v
      simp only [conjTranspose_apply] at hH
      rw [hH, mul_comm]
    simp only [diag_apply]
    rw [hstep, sum_comm]
  have hinner_ab : (inner ℂ a b).re = (2 : ℝ) ^ n * productTestProbTwo φ χ := by
    rw [productTestProbTwo_eq_sum_trace, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma, Complex.re_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [htr φ χ S]
    rfl
  have hnorm_a : ‖a‖ ^ 2 = (2 : ℝ) ^ n * productTestProb φ := by
    have hre : (inner ℂ a a).re = ‖a‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using (norm_sq_eq_re_inner (𝕜 := ℂ) a).symm
    rw [← hre, productTestProb, productTestProbTwo_eq_sum_trace, ← mul_assoc,
      mul_one_div_cancel (by positivity), one_mul, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fintype.sum_sigma, Complex.re_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [htr φ φ S]
    rfl
  have hnorm_b : ‖b‖ ^ 2 = (2 : ℝ) ^ n * productTestProb χ := by
    have hre : (inner ℂ b b).re = ‖b‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using (norm_sq_eq_re_inner (𝕜 := ℂ) b).symm
    rw [← hre, productTestProb, productTestProbTwo_eq_sum_trace, ← mul_assoc,
      mul_one_div_cancel (by positivity), one_mul, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fintype.sum_sigma, Complex.re_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [htr χ χ S]
    rfl
  have hcs : (inner ℂ a b).re ≤ ‖a‖ * ‖b‖ := re_inner_le_norm (𝕜 := ℂ) a b
  have ha_eq : ‖a‖ = Real.sqrt ((2 : ℝ) ^ n * productTestProb φ) := by
    rw [← hnorm_a, Real.sqrt_sq (norm_nonneg _)]
  have hb_eq : ‖b‖ = Real.sqrt ((2 : ℝ) ^ n * productTestProb χ) := by
    rw [← hnorm_b, Real.sqrt_sq (norm_nonneg _)]
  rw [hinner_ab, ha_eq, hb_eq,
    ← Real.sqrt_mul (mul_nonneg (by positivity) (productTestProb_nonneg φ))] at hcs
  have hfac : (2 : ℝ) ^ n * productTestProb φ * ((2 : ℝ) ^ n * productTestProb χ) =
      ((2 : ℝ) ^ n) ^ 2 * (productTestProb φ * productTestProb χ) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hcs
  exact le_of_mul_le_mul_left hcs (by positivity)

/-- **AM–GM bound for two-input product tests** (`eq:hm-cross-cs`):
`PT_n(φ, χ) ≤ (PT_n(φ) + PT_n(χ)) / 2`. -/
theorem productTestProbTwo_le_avg {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (φ χ : EuclideanSpace ℂ (∀ i, ι i)) :
    productTestProbTwo φ χ ≤ (productTestProb φ + productTestProb χ) / 2 := by
  have hcs := productTestProbTwo_le_sqrt φ χ
  have ham : Real.sqrt (productTestProb φ * productTestProb χ) ≤
      (productTestProb φ + productTestProb χ) / 2 := by
    have hsq := sq_nonneg (Real.sqrt (productTestProb φ) - Real.sqrt (productTestProb χ))
    rw [Real.sqrt_mul (productTestProb_nonneg φ)]
    nlinarith [Real.sq_sqrt (productTestProb_nonneg φ), Real.sq_sqrt (productTestProb_nonneg χ)]
  exact hcs.trans ham

/-! ### Definition `def:overlap`: Closest-product-state overlap -/

/-- The **closest-product-state overlap** `Overlap_n(|ψ⟩)` (`def:overlap`): the supremum of
`|⟨ψ | v₁ ⊗ ⋯ ⊗ vₙ⟩|²` over all tuples of local unit vectors `vᵢ ∈ ℂ^{ιᵢ}`. -/
noncomputable def productOverlap {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) : ℝ :=
  sSup { r : ℝ | ∃ v : ∀ i : Fin n, EuclideanSpace ℂ (ι i),
    (∀ i, ‖v i‖ = 1) ∧ r = ‖inner ℂ ψ (multiProdState v)‖ ^ 2 }

/-- The set of squared overlaps of `ψ` with product unit states is bounded above by `‖ψ‖²`. -/
theorem bddAbove_productOverlap_set {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    BddAbove { r : ℝ | ∃ v : ∀ i : Fin n, EuclideanSpace ℂ (ι i),
      (∀ i, ‖v i‖ = 1) ∧ r = ‖inner ℂ ψ (multiProdState v)‖ ^ 2 } := by
  refine ⟨‖ψ‖ ^ 2, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ (multiProdState v)
  rw [norm_multiProdState_of_unit hv, mul_one] at hcs
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hcs

/-- Every product of unit vectors has squared overlap at most `productOverlap ψ`. -/
theorem norm_inner_multiProdState_sq_le_productOverlap {n : ℕ} {ι : Fin n → Type*}
    [∀ i, Fintype (ι i)] (ψ : EuclideanSpace ℂ (∀ i, ι i))
    {v : ∀ i : Fin n, EuclideanSpace ℂ (ι i)} (hv : ∀ i, ‖v i‖ = 1) :
    ‖inner ℂ ψ (multiProdState v)‖ ^ 2 ≤ productOverlap ψ :=
  le_csSup (bddAbove_productOverlap_set ψ) ⟨v, hv, rfl⟩

/-- If every product of unit vectors has squared overlap at most `c` with `ψ` (and at least one
such product exists), then `productOverlap ψ ≤ c`. -/
theorem productOverlap_le_of_forall {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} {c : ℝ}
    (hne : ∃ v : ∀ i : Fin n, EuclideanSpace ℂ (ι i), ∀ i, ‖v i‖ = 1)
    (hle : ∀ v : ∀ i : Fin n, EuclideanSpace ℂ (ι i),
      (∀ i, ‖v i‖ = 1) → ‖inner ℂ ψ (multiProdState v)‖ ^ 2 ≤ c) :
    productOverlap ψ ≤ c := by
  obtain ⟨v₀, hv₀⟩ := hne
  refine csSup_le ⟨_, v₀, hv₀, rfl⟩ ?_
  rintro r ⟨v, hv, rfl⟩
  exact hle v hv

/-- **Attainment of product overlap** (`def:overlap`): when all local spaces are nonempty, there
exists a tuple of local unit vectors attaining `productOverlap ψ` (by compactness in finite
dimensions). -/
theorem exists_productOverlap_eq {n : ℕ} {ι : Fin n → Type*}
    [∀ i, Fintype (ι i)] (hι : ∀ i, Nonempty (ι i))
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    ∃ v : ∀ i : Fin n, EuclideanSpace ℂ (ι i),
      (∀ i, ‖v i‖ = 1) ∧ ‖inner ℂ ψ (multiProdState v)‖ ^ 2 = productOverlap ψ := by
  classical
  let S : Set (∀ i : Fin n, EuclideanSpace ℂ (ι i)) :=
    Set.univ.pi fun i => Metric.sphere (0 : EuclideanSpace ℂ (ι i)) 1
  have hS_compact : IsCompact S := isCompact_univ_pi fun i => isCompact_sphere 0 1
  have hS_nonempty : S.Nonempty := by
    refine ⟨fun i => ket (Classical.arbitrary (ι i)), fun i _ => ?_⟩
    simp [norm_ket]
  let f : (∀ i : Fin n, EuclideanSpace ℂ (ι i)) → ℝ :=
    fun v => ‖inner ℂ ψ (multiProdState v)‖ ^ 2
  have hf_cont : Continuous f := by
    have hprod_cont (s : Finset (Fin n)) (x : ∀ i : Fin n, ι i) :
        Continuous fun v : ∀ i : Fin n, EuclideanSpace ℂ (ι i) =>
          ∏ i ∈ s, (v i).ofLp (x i) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [prod_insert ha]
        have ha_c : Continuous fun v : ∀ i : Fin n, EuclideanSpace ℂ (ι i) => (v a).ofLp (x a) :=
          (continuous_apply (x a)).comp
            ((PiLp.continuous_ofLp 2 (fun _ : ι a => ℂ)).comp (continuous_apply a))
        exact ha_c.mul ih
    have hmp : Continuous (multiProdState (n := n) (ι := ι)) :=
      (PiLp.continuous_toLp 2 (fun _ : ∀ i : Fin n, ι i => ℂ)).comp <|
        continuous_pi fun x => hprod_cont univ x
    exact ((continuous_const.inner hmp).norm).pow 2
  obtain ⟨v₀, hv₀S, hv₀max⟩ := hS_compact.exists_isMaxOn hS_nonempty hf_cont.continuousOn
  have hv₀_unit : ∀ i, ‖v₀ i‖ = 1 := fun i => by
    simpa [Metric.mem_sphere] using hv₀S i (Set.mem_univ i)
  refine ⟨v₀, hv₀_unit, le_antisymm (norm_inner_multiProdState_sq_le_productOverlap ψ hv₀_unit) ?_⟩
  refine csSup_le ⟨f v₀, v₀, hv₀_unit, rfl⟩ ?_
  rintro r ⟨v, hv, rfl⟩
  have hvS : v ∈ S := fun i _ => by simp [hv i]
  exact hv₀max hvS

/-- A unit `n`-partite state has nonempty local index types. -/
theorem nonempty_of_norm_multi_eq_one {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) (i : Fin n) : Nonempty (ι i) := by
  by_contra h
  have hemp : IsEmpty (∀ j : Fin n, ι j) := ⟨fun f => h ⟨f i⟩⟩
  have h0 : ‖ψ‖ = 0 := by
    have : ψ = 0 := Subsingleton.elim ψ 0
    simp [this]
  linarith

/-- For every unit state `ψ`, `0 < productOverlap ψ`. -/
theorem productOverlap_pos {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) :
    0 < productOverlap ψ := by
  classical
  have hsum : ∑ x : ∀ i, ι i, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hex : ∃ x : ∀ i, ι i, 0 < ‖ψ.ofLp x‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x : ∀ i, ι i, ‖ψ.ofLp x‖ ^ 2 = 0 :=
      sum_eq_zero fun x _ => le_antisymm (hall x) (sq_nonneg _)
    linarith
  obtain ⟨x, hx⟩ := hex
  let v : ∀ i : Fin n, EuclideanSpace ℂ (ι i) := fun i => ket (x i)
  have hv : ∀ i, ‖v i‖ = 1 := fun i => norm_ket (x i)
  have hmp : multiProdState v = ket x := by
    ext y
    simp only [multiProdState_apply, v, ket_apply]
    by_cases hy : y = x
    · subst hy
      simp
    · have hne : ∃ i, y i ≠ x i := Function.ne_iff.mp hy
      obtain ⟨i, hi⟩ := hne
      rw [ite_eq_right hy]
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have hinner : ‖inner ℂ ψ (multiProdState v)‖ ^ 2 = ‖ψ.ofLp x‖ ^ 2 := by
    rw [hmp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hterm : ∑ y : ∀ i, ι i, (ket x).ofLp y * star (ψ.ofLp y) = star (ψ.ofLp x) := by
      rw [sum_eq_single x]
      · simp [ket_apply]
      · intro y _ hy; simp [ket_apply, hy]
      · intro h; exact (h (mem_univ _)).elim
    rw [hterm, norm_star]
  exact lt_of_lt_of_le hx (hinner ▸ norm_inner_multiProdState_sq_le_productOverlap ψ hv)

/-- For every unit state `ψ`, `productOverlap ψ ≤ 1`. -/
theorem productOverlap_le_one {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) :
    productOverlap ψ ≤ 1 := by
  have hι := nonempty_of_norm_multi_eq_one hψ
  obtain ⟨v, hv, heq⟩ := exists_productOverlap_eq hι ψ
  rw [← heq]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ (multiProdState v)
  rw [hψ, norm_multiProdState_of_unit hv, mul_one] at hcs
  nlinarith [norm_nonneg (inner ℂ ψ (multiProdState v))]

/-- For `n = 1`, every unit state is product, so `Overlap_1(|ψ⟩) = 1` (`def:overlap`). -/
theorem productOverlap_one {ι : Fin 1 → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) :
    productOverlap ψ = 1 := by
  apply le_antisymm (productOverlap_le_one hψ)
  let v : ∀ i : Fin 1, EuclideanSpace ℂ (ι i) :=
    fun i => WithLp.toLp 2 fun x => ψ.ofLp fun j => (Fin.eq_zero j ▸ Fin.eq_zero i ▸ x)
  have hmp : multiProdState v = ψ := by
    ext x
    rw [multiProdState_apply, Fin.prod_univ_one]
    dsimp only [v]
    exact congrArg ψ.ofLp (funext fun j => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      rfl)
  have hv : ∀ i : Fin 1, ‖v i‖ = 1 := by
    intro i
    rw [Fin.eq_zero i]
    have hnorm := norm_multiProdState v
    rw [hmp, hψ, Fin.prod_univ_one] at hnorm
    exact hnorm.symm
  have hle := norm_inner_multiProdState_sq_le_productOverlap ψ hv
  rw [hmp, inner_self_eq_norm_sq_to_K, hψ] at hle
  simpa using hle

/-- Local basis reindexing preserves `productOverlap`. -/
theorem productOverlap_reindex {n : ℕ} {ι κ : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (e : ∀ i : Fin n, ι i ≃ κ i) (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    productOverlap (reindexMultiState e ψ) = productOverlap ψ := by
  have hset :
      { r : ℝ | ∃ w : ∀ i : Fin n, EuclideanSpace ℂ (κ i),
          (∀ i, ‖w i‖ = 1) ∧ r = ‖inner ℂ (reindexMultiState e ψ) (multiProdState w)‖ ^ 2 } =
      { r : ℝ | ∃ v : ∀ i : Fin n, EuclideanSpace ℂ (ι i),
          (∀ i, ‖v i‖ = 1) ∧ r = ‖inner ℂ ψ (multiProdState v)‖ ^ 2 } := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      let v : ∀ i : Fin n, EuclideanSpace ℂ (ι i) :=
        fun i => WithLp.toLp 2 fun x => (w i).ofLp (e i x)
      have hv : ∀ i, ‖v i‖ = 1 := fun i => by
        have hsq : ‖v i‖ ^ 2 = ‖w i‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv (e i) _ _ fun _ => rfl
        rw [hw i, one_pow] at hsq
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v i)])
      have hre : reindexMultiState e (multiProdState v) = multiProdState w := by
        ext y
        simp only [reindexMultiState_apply, multiProdState_apply, v, Equiv.apply_symm_apply]
      refine ⟨v, hv, ?_⟩
      rw [← hre, inner_reindexMultiState]
    · rintro ⟨v, hv, rfl⟩
      let w : ∀ i : Fin n, EuclideanSpace ℂ (κ i) :=
        fun i => WithLp.toLp 2 fun y => (v i).ofLp ((e i).symm y)
      have hw : ∀ i, ‖w i‖ = 1 := fun i => by
        have hsq : ‖w i‖ ^ 2 = ‖v i‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv (e i).symm _ _ fun _ => rfl
        rw [hv i, one_pow] at hsq
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (w i)])
      have hre : multiProdState w = reindexMultiState e (multiProdState v) := by
        ext y
        simp only [reindexMultiState_apply, multiProdState_apply, w]
      refine ⟨w, hw, ?_⟩
      rw [hre, inner_reindexMultiState]
  rw [productOverlap, productOverlap, hset]

/-! ### Definition `def:worst-case`: Dimension-free worst cases -/

/-- The **dimension-free worst-case product-test acceptance curve** `PT_n(ω)` (`def:worst-case`):
supremum of `PT_n(|ψ⟩)` over all finite local dimensions `d : Fin n → ℕ` and unit states
`|ψ⟩ ∈ ℂ^{∏ i, Fin (d i)}` with exact product overlap `Overlap_n(|ψ⟩) = ω`. -/
noncomputable def ptWorstCase (n : ℕ) (ω : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (d : Fin n → ℕ) (ψ : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i))),
    ‖ψ‖ = 1 ∧ productOverlap ψ = ω ∧ r = productTestProb ψ }

/-- The **monotone worst-case product-test acceptance curve** `PT_n^≤(ω)` (`def:worst-case`):
supremum of `PT_n(|ψ⟩)` over all finite local dimensions and unit states with
`Overlap_n(|ψ⟩) ≤ ω`. -/
noncomputable def ptWorstCaseLe (n : ℕ) (ω : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (d : Fin n → ℕ) (ψ : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i))),
    ‖ψ‖ = 1 ∧ productOverlap ψ ≤ ω ∧ r = productTestProb ψ }

/-- Any finite-dimensional `n`-partite unit state (on arbitrary finite basis types `ι`) has its
product-test acceptance probability in the defining set of `ptWorstCase n (productOverlap ψ)`. -/
theorem productTestProb_mem_ptWorstCase_set {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i, ι i)} (hψ : ‖ψ‖ = 1) :
    productTestProb ψ ∈ { r : ℝ | ∃ (d : Fin n → ℕ)
      (φ : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i))),
      ‖φ‖ = 1 ∧ productOverlap φ = productOverlap ψ ∧ r = productTestProb φ } := by
  let d : Fin n → ℕ := fun i => Fintype.card (ι i)
  let e : ∀ i : Fin n, ι i ≃ Fin (d i) := fun i => Fintype.equivFin (ι i)
  refine ⟨d, reindexMultiState e ψ, ?_, ?_, ?_⟩
  · rw [norm_reindexMultiState, hψ]
  · rw [productOverlap_reindex]
  · rw [productTestProb_reindex]

/-- Any unit state with `productOverlap ψ = ω` gives a lower bound on `ptWorstCase n ω`. -/
theorem le_ptWorstCase_of_unit {n : ℕ} {d : Fin n → ℕ}
    {ψ : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i))} {ω : ℝ}
    (hψ : ‖ψ‖ = 1) (hov : productOverlap ψ = ω) :
    productTestProb ψ ≤ ptWorstCase n ω := by
  refine le_csSup ?_ ⟨d, ψ, hψ, hov, rfl⟩
  refine ⟨1, ?_⟩
  rintro r ⟨_, φ, hφ, _, rfl⟩
  exact productTestProb_le_one hφ

/-- An upper bound on `productTestProb` for all unit states with `productOverlap = ω` bounds
`ptWorstCase n ω` from above, provided at least one such state exists. -/
theorem ptWorstCase_le_of_forall {n : ℕ} {ω c : ℝ}
    (hne : ∃ (d : Fin n → ℕ) (ψ : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i))),
      ‖ψ‖ = 1 ∧ productOverlap ψ = ω)
    (hle : ∀ (d : Fin n → ℕ) (ψ : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i))),
      ‖ψ‖ = 1 → productOverlap ψ = ω → productTestProb ψ ≤ c) :
    ptWorstCase n ω ≤ c := by
  obtain ⟨d₀, ψ₀, hψ₀, hov₀⟩ := hne
  refine csSup_le ⟨_, d₀, ψ₀, hψ₀, hov₀, rfl⟩ ?_
  rintro r ⟨d, ψ, hψ, hov, rfl⟩
  exact hle d ψ hψ hov

/-- Any unit state with `productOverlap ψ ≤ ω` gives a lower bound on `ptWorstCaseLe n ω`. -/
theorem le_ptWorstCaseLe_of_unit {n : ℕ} {d : Fin n → ℕ}
    {ψ : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i))} {ω : ℝ}
    (hψ : ‖ψ‖ = 1) (hov : productOverlap ψ ≤ ω) :
    productTestProb ψ ≤ ptWorstCaseLe n ω := by
  refine le_csSup ?_ ⟨d, ψ, hψ, hov, rfl⟩
  refine ⟨1, ?_⟩
  rintro r ⟨_, φ, hφ, _, rfl⟩
  exact productTestProb_le_one hφ

/-- An upper bound on `productTestProb` for all unit states with `productOverlap ≤ ω` bounds
`ptWorstCaseLe n ω` from above, provided at least one such state exists. -/
theorem ptWorstCaseLe_le_of_forall {n : ℕ} {ω c : ℝ}
    (hne : ∃ (d : Fin n → ℕ) (ψ : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i))),
      ‖ψ‖ = 1 ∧ productOverlap ψ ≤ ω)
    (hle : ∀ (d : Fin n → ℕ) (ψ : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i))),
      ‖ψ‖ = 1 → productOverlap ψ ≤ ω → productTestProb ψ ≤ c) :
    ptWorstCaseLe n ω ≤ c := by
  obtain ⟨d₀, ψ₀, hψ₀, hov₀⟩ := hne
  refine csSup_le ⟨_, d₀, ψ₀, hψ₀, hov₀, rfl⟩ ?_
  rintro r ⟨d, ψ, hψ, hov, rfl⟩
  exact hle d ψ hψ hov

end Papers.arxiv_2607_21477

end
