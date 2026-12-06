module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Khanh, V. V. H. Khoa, T. H. Mo,
   "Algebraic Farkas Lemma and Strong Duality for Perturbed Conic Linear Programming",
   arXiv:2601.10390, https://arxiv.org/abs/2601.10390. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.LocallyConvex.ConeBipolar
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Papers.arxiv_2601_10390.WeakClosure

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Parametric Infinite-Dimensional Gale Conic Linear Program (`arXiv:2601.10390v1`)

This module formalizes the parametric infinite-dimensional Gale conic linear programming problem
`(\mathrm{PG}_{\alpha, \beta})` and all associated dual-value, epigraphical, duality-gap, and
weak-closure calculations from `arXiv:2601.10390v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_10390.finsuppSeqSeparatedDualPair`,
  `Papers.arxiv_2601_10390.r2SeparatedDualPair`: separated dual pairs `(ℕ →₀ ℝ, ℕ → ℝ)` and
  `(ℝ × ℝ, ℝ × ℝ)`.
* `Papers.arxiv_2601_10390.mem_dual_finsuppPositiveCone_iff`: identification of the positive dual
  cone of `P = PointedCone.positive ℝ (ℕ →₀ ℝ)` (`ℝ_+^{(ℕ)}`) with `P^* = ℝ_+^ℕ`.
* `Papers.arxiv_2601_10390.galeCoeff1`, `Papers.arxiv_2601_10390.galeCoeff2`,
  `Papers.arxiv_2601_10390.galeA`, `Papers.arxiv_2601_10390.galeAdjoint`,
  `Papers.arxiv_2601_10390.galeConicLP`: problem operators and parametric conic linear program
  `(\mathrm{PG}_{\alpha, \beta})`.
* `Papers.arxiv_2601_10390.mem_gale_dualFeasible_iff`,
  `Papers.arxiv_2601_10390.mem_gale_dualFeasible_iff_nonpos`,
  `Papers.arxiv_2601_10390.mem_gale_domPerturbedDualVal_iff`,
  `Papers.arxiv_2601_10390.gale_perturbedDualVal_eq_zero`,
  `Papers.arxiv_2601_10390.gale_epigraphN_eq`,
  `Papers.arxiv_2601_10390.gale_epigraphN_eq_param`: dual feasibility, domain and vanishing of
  `v_{\mathcal{D}}`, and explicit descriptions of `\mathcal{N}`.
* `Papers.arxiv_2601_10390.gale_primalEpigraphH_eq`,
  `Papers.arxiv_2601_10390.gale_mem_epigraphN_diff_primalEpigraphH`,
  `Papers.arxiv_2601_10390.gale_primalEpigraphH_ssubset_epigraphN`,
  `Papers.arxiv_2601_10390.not_gale_conditionD`,
  `Papers.arxiv_2601_10390.gale_solvable_positive_duality_gap`: explicit description of
  `\mathcal{H}`, strict inclusion `\mathcal{H} ⊂ \mathcal{N}`, failure of Condition `(D)`, and
  solvable positive duality gap for `\alpha > 0, \beta = 0`.
* `Papers.arxiv_2601_10390.gale_zwReal_weakTopology_eq`,
  `Papers.arxiv_2601_10390.isClosed_gale_epigraphN`,
  `Papers.arxiv_2601_10390.gale_closure_primalEpigraphH_eq`,
  `Papers.arxiv_2601_10390.gale_closure_primalEpigraphH_eq_param`,
  `Papers.arxiv_2601_10390.gale_weakClosure_primalEpigraphH_eq`,
  `Papers.arxiv_2601_10390.gale_weakClosure_primalEpigraphH_eq_param`: identification of the weak
  topology `σ((ℝ × ℝ) × ℝ, (ℝ × ℝ) × ℝ)` with the product topology and closure identity
  `\overline{\mathcal{H}} = \mathcal{N}`.

## Source correspondence

`add-motivation-N.tex`:
* Section 2 duality-gap illustration (line 208): `gale_solvable_positive_duality_gap`.
* Example 3.1 (lines 296–362) and Eq. (3.9):
  `finsuppSeqSeparatedDualPair`, `r2SeparatedDualPair`,
  `mem_dual_finsuppPositiveCone_iff`, `galeCoeff1`, `galeCoeff2`, `galeA`,
  `galeA_apply_eq_erase_zero`, `galeAdjoint`, `galeConicLP`, `mem_gale_dualFeasible_iff`,
  `mem_gale_dualFeasible_iff_nonpos`, `mem_gale_domPerturbedDualVal_iff`,
  `gale_perturbedDualVal_eq_zero`, `gale_epigraphN_eq`, `gale_epigraphN_eq_param`.
* Example 3.2 (lines 389–400): `gale_primalEpigraphH_eq`,
  `gale_mem_epigraphN_diff_primalEpigraphH`, `gale_primalEpigraphH_ssubset_epigraphN`,
  `not_gale_conditionD`.
* Example 6.1 and Eq. (6.2) (lines 1003–1016):
  `gale_zwReal_weakTopology_eq`, `isClosed_gale_epigraphN`, `gale_closure_primalEpigraphH_eq`,
  `gale_closure_primalEpigraphH_eq_param`, `gale_weakClosure_primalEpigraphH_eq`,
  `gale_weakClosure_primalEpigraphH_eq_param`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2601_10390

/-! ### Sequence-space dual pair and nonnegative cone -/

/-- The separated dual pair `(ℕ →₀ ℝ, ℕ → ℝ)` of finitely-supported real sequences and arbitrary
real sequences under the coordinatewise pairing `⟨x, y⟩ = ∑ i ∈ x.support, x i * y i`. -/
@[expose] noncomputable def finsuppSeqSeparatedDualPair : SeparatedDualPair (ℕ →₀ ℝ) (ℕ → ℝ) where
  pairing :=
    { toFun := fun x ↦
        { toFun := fun y ↦ x.sum fun i xi ↦ xi * y i
          map_add' := fun _ _ ↦ by
            simp only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Finsupp.sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ DFunLike.ext _ _ fun y ↦
        Finsupp.sum_add_index' (h := fun i xi ↦ xi * y i)
          (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
      map_smul' := fun r x ↦ DFunLike.ext _ _ fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [Finsupp.sum_smul_index' (h := fun i xi ↦ xi * y i) (fun _ ↦ zero_mul _),
          Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul]; ring }
  nondegenerate := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · ext i
      rw [Finsupp.coe_zero, Pi.zero_apply]
      have h := hx fun j ↦ if j = i then 1 else 0
      change (∑ j ∈ x.support, x j * (if j = i then 1 else 0)) = 0 at h
      by_cases hi : i ∈ x.support
      · exact (show (∑ j ∈ x.support, x j * (if j = i then (1 : ℝ) else 0)) = x i by
          simp [hi]).symm.trans h
      · exact Finsupp.notMem_support_iff.mp hi
    · ext i
      have h := hy (Finsupp.single i 1)
      change (Finsupp.single i (1 : ℝ)).sum (fun j xj ↦ xj * y j) = 0 at h
      rwa [Finsupp.sum_single_index (zero_mul _), one_mul] at h

@[simp, grind =] lemma finsuppSeqSeparatedDualPair_pairing_apply (x : ℕ →₀ ℝ) (y : ℕ → ℝ) :
    finsuppSeqSeparatedDualPair.pairing x y = x.sum (fun i xi ↦ xi * y i) := rfl

/-- The standard Euclidean separated dual pair `(ℝ × ℝ, ℝ × ℝ)` with pairing
`⟨(z₁, z₂), (w₁, w₂)⟩ = z₁ * w₁ + z₂ * w₂`. -/
@[expose] def r2SeparatedDualPair : SeparatedDualPair (ℝ × ℝ) (ℝ × ℝ) :=
  realSeparatedDualPair.prod realSeparatedDualPair

@[simp, grind =] lemma r2SeparatedDualPair_pairing_apply (z w : ℝ × ℝ) :
    r2SeparatedDualPair.pairing z w = z.1 * w.1 + z.2 * w.2 := rfl

private lemma single_mem_finsuppPositiveCone (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Finsupp.single i r ∈ PointedCone.positive ℝ (ℕ →₀ ℝ) :=
  Finsupp.single_nonneg.mpr hr

/-- The positive dual cone of `PointedCone.positive ℝ (ℕ →₀ ℝ)` in `ℕ → ℝ` under
`finsuppSeqSeparatedDualPair` consists precisely of componentwise nonnegative sequences `ℝ_+^ℕ`. -/
theorem mem_dual_finsuppPositiveCone_iff {y : ℕ → ℝ} :
    y ∈ PointedCone.dual finsuppSeqSeparatedDualPair.pairing
      (PointedCone.positive ℝ (ℕ →₀ ℝ) : Set (ℕ →₀ ℝ)) ↔ ∀ i : ℕ, 0 ≤ y i := by
  rw [PointedCone.mem_dual]
  refine ⟨fun hy i ↦ ?_, fun hy x hx ↦ ?_⟩
  · have h := hy (single_mem_finsuppPositiveCone i zero_le_one)
    rwa [finsuppSeqSeparatedDualPair_pairing_apply,
      Finsupp.sum_single_index (zero_mul _), one_mul] at h
  · rw [finsuppSeqSeparatedDualPair_pairing_apply, Finsupp.sum]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hy i)

/-! ### Parametric Gale conic linear program -/

/-- First row `(1, 1, 2, 3, ...)` of the infinite Gale constraint matrix. -/
@[expose] def galeCoeff1 (i : ℕ) : ℝ := if i = 0 then 1 else (i : ℝ)

/-- Second row `(0, 1, 1, 1, ...)` of the infinite Gale constraint matrix. -/
@[expose] def galeCoeff2 (i : ℕ) : ℝ := if i = 0 then 0 else 1

@[simp] lemma galeCoeff1_zero : galeCoeff1 0 = 1 := rfl
@[simp] lemma galeCoeff2_zero : galeCoeff2 0 = 0 := rfl

lemma galeCoeff1_of_ne_zero {i : ℕ} (hi : i ≠ 0) : galeCoeff1 i = (i : ℝ) := by
  simp [galeCoeff1, hi]

lemma galeCoeff2_of_ne_zero {i : ℕ} (hi : i ≠ 0) : galeCoeff2 i = 1 := by
  simp [galeCoeff2, hi]

private lemma finsupp_sum_coeff_smul (c : ℕ → ℝ) (r : ℝ) (x : ℕ →₀ ℝ) :
    (r • x).sum (fun i xi ↦ c i * xi) = r * x.sum (fun i xi ↦ c i * xi) := by
  rw [Finsupp.sum_smul_index' (h := fun i xi ↦ c i * xi) (fun _ ↦ mul_zero _),
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul]; ring

/-- Primal constraint operator `A : (ℕ →₀ ℝ) →ₗ[ℝ] (ℝ × ℝ)` for the infinite-dimensional Gale
problem, mapping `x` to `(x₀ + ∑_{i ≥ 1} i x_i, ∑_{i ≥ 1} x_i)`. -/
@[expose] noncomputable def galeA : (ℕ →₀ ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x.sum (fun i xi ↦ galeCoeff1 i * xi), x.sum (fun i xi ↦ galeCoeff2 i * xi))
  map_add' _ _ := Prod.ext
    (Finsupp.sum_add_index' (h := fun i xi ↦ galeCoeff1 i * xi)
      (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _))
    (Finsupp.sum_add_index' (h := fun i xi ↦ galeCoeff2 i * xi)
      (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _))
  map_smul' r x := by
    exact Prod.ext (finsupp_sum_coeff_smul galeCoeff1 r x)
      (finsupp_sum_coeff_smul galeCoeff2 r x)

@[simp, grind =] lemma galeA_apply (x : ℕ →₀ ℝ) :
    galeA x = (x.sum (fun i xi ↦ galeCoeff1 i * xi), x.sum (fun i xi ↦ galeCoeff2 i * xi)) := rfl

lemma galeA_single (i : ℕ) (r : ℝ) :
    galeA (Finsupp.single i r) = (galeCoeff1 i * r, galeCoeff2 i * r) := by
  simp [galeA_apply, Finsupp.sum_single_index]

/-- Explicit coordinate representation of `galeA x` separating index `0` from positive indices
`x.support.erase 0`. -/
theorem galeA_apply_eq_erase_zero (x : ℕ →₀ ℝ) :
    galeA x =
      (x 0 + ∑ i ∈ x.support.erase 0, (i : ℝ) * x i, ∑ i ∈ x.support.erase 0, x i) := by
  simp only [galeA_apply, Finsupp.sum]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> by_cases h0 : 0 ∈ x.support
  · rw [← Finset.add_sum_erase _ _ h0, galeCoeff1_zero, one_mul]
    exact congrArg (x 0 + ·) (Finset.sum_congr rfl fun i hi ↦ by
      rw [galeCoeff1_of_ne_zero (Finset.ne_of_mem_erase hi)])
  · rw [Finsupp.notMem_support_iff.mp h0, zero_add, Finset.erase_eq_of_notMem h0]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [galeCoeff1_of_ne_zero (by rintro rfl; exact h0 hi)]
  · rw [← Finset.add_sum_erase _ _ h0, galeCoeff2_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [galeCoeff2_of_ne_zero (Finset.ne_of_mem_erase hi), one_mul]
  · rw [Finset.erase_eq_of_notMem h0]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [galeCoeff2_of_ne_zero (by rintro rfl; exact h0 hi), one_mul]

/-- Adjoint operator `A^* : (ℝ × ℝ) →ₗ[ℝ] (ℕ → ℝ)` of `galeA`, sending `(w₁, w₂)` to the sequence
`i ↦ galeCoeff1 i * w₁ + galeCoeff2 i * w₂`. -/
@[expose] def galeAdjoint : (ℝ × ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun w i := galeCoeff1 i * w.1 + galeCoeff2 i * w.2
  map_add' _ _ := funext fun _ ↦ by dsimp; ring
  map_smul' _ _ := funext fun _ ↦ by dsimp; ring

@[simp, grind =] lemma galeA_adj_apply (w : ℝ × ℝ) (i : ℕ) :
    galeAdjoint w i = galeCoeff1 i * w.1 + galeCoeff2 i * w.2 := rfl

/-- Adjointness identity `⟨x, galeAdjoint w⟩ = ⟨galeA x, w⟩` between `galeA` and `galeAdjoint`. -/
theorem galeA_adjoint_spec (x : ℕ →₀ ℝ) (w : ℝ × ℝ) :
    finsuppSeqSeparatedDualPair.pairing x (galeAdjoint w) =
      r2SeparatedDualPair.pairing (galeA x) w := by
  simp only [finsuppSeqSeparatedDualPair_pairing_apply, galeA_adj_apply,
    r2SeparatedDualPair_pairing_apply, galeA_apply, Finsupp.sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The parametric infinite-dimensional Gale conic linear programming problem with primal cone
`P = PointedCone.positive ℝ (ℕ →₀ ℝ)` (`ℝ_+^{(ℕ)}`), equality constraint cone `Q = ⊥ = {(0, 0)}`,
right-hand side `b = (α, β)`, and objective `c = (1, 0, 0, ...)`. -/
@[expose] noncomputable def galeConicLP (α β : ℝ) :
    ConicLP (ℕ →₀ ℝ) (ℕ → ℝ) (ℝ × ℝ) (ℝ × ℝ) where
  xy := finsuppSeqSeparatedDualPair
  zw := r2SeparatedDualPair
  A := galeA
  adjoint := galeAdjoint
  adjoint_spec := galeA_adjoint_spec
  P := PointedCone.positive ℝ (ℕ →₀ ℝ)
  Q := ⊥
  b := (α, β)
  c := fun i ↦ if i = 0 then 1 else 0

@[simp] lemma galeConicLP_xy (α β : ℝ) : (galeConicLP α β).xy = finsuppSeqSeparatedDualPair := rfl
@[simp] lemma galeConicLP_zw (α β : ℝ) : (galeConicLP α β).zw = r2SeparatedDualPair := rfl
@[simp] lemma galeConicLP_A (α β : ℝ) : (galeConicLP α β).A = galeA := rfl
@[simp] lemma galeConicLP_A_adj (α β : ℝ) : (galeConicLP α β).adjoint = galeAdjoint := rfl
@[simp] lemma galeConicLP_P (α β : ℝ) :
    (galeConicLP α β).P = PointedCone.positive ℝ (ℕ →₀ ℝ) := rfl
@[simp] lemma galeConicLP_Q (α β : ℝ) : (galeConicLP α β).Q = ⊥ := rfl
@[simp] lemma galeConicLP_b (α β : ℝ) : (galeConicLP α β).b = (α, β) := rfl
@[simp] lemma galeConicLP_c_apply (α β : ℝ) (i : ℕ) :
    (galeConicLP α β).c i = if i = 0 then 1 else 0 := rfl

private lemma galeConicLP_pairing_c (α β : ℝ) (x : ℕ →₀ ℝ) :
    (galeConicLP α β).xy.pairing x (galeConicLP α β).c = x 0 := by
  simp only [galeConicLP_xy, finsuppSeqSeparatedDualPair_pairing_apply, Finsupp.sum,
    galeConicLP_c_apply]
  by_cases h0 : 0 ∈ x.support <;> simp [h0, Finsupp.notMem_support_iff.mp]

/-! ### Dual feasibility, perturbed dual value function, and epigraph `\mathcal{N}` -/

/-- Dual feasibility characterization for `galeConicLP α β` in terms of the countable system of
linear inequalities `w₁ ≤ 1` and `i * w₁ + w₂ ≤ 0` for all `i ≥ 1`. -/
theorem mem_gale_dualFeasible_iff (α β : ℝ) {w : ℝ × ℝ} :
    w ∈ (galeConicLP α β).dualFeasible ↔
      w.1 ≤ 1 ∧ ∀ i : ℕ, 1 ≤ i → (i : ℝ) * w.1 + w.2 ≤ 0 := by
  rw [ConicLP.mem_dualFeasible_iff]
  have hQ : w ∈ (galeConicLP α β).dualConeQ :=
    (galeConicLP α β).mem_dualConeQ_iff.mpr fun z hz ↦ by change z = 0 at hz; simp [hz]
  rw [and_iff_right hQ, ConicLP.dualConeP_def]
  simp only [galeConicLP_xy, galeConicLP_P, galeConicLP_A_adj, mem_dual_finsuppPositiveCone_iff]
  refine ⟨fun h ↦ ⟨?_, fun i hi ↦ ?_⟩, fun ⟨hw1, hpos⟩ i ↦ ?_⟩
  · have h0 := h 0
    simp only [Pi.add_apply, Pi.neg_apply, galeA_adj_apply, galeCoeff1_zero, galeCoeff2_zero,
      galeConicLP_c_apply, ↓reduceIte] at h0
    linarith
  · have hi0 : i ≠ 0 := Nat.pos_iff_ne_zero.mp hi
    have hi' := h i
    simp only [Pi.add_apply, Pi.neg_apply, galeA_adj_apply, galeCoeff1_of_ne_zero hi0,
      galeCoeff2_of_ne_zero hi0, galeConicLP_c_apply, hi0, ↓reduceIte] at hi'
    linarith
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp only [Pi.add_apply, Pi.neg_apply, galeA_adj_apply, galeCoeff1_zero, galeCoeff2_zero,
        galeConicLP_c_apply, ↓reduceIte]
      linarith
    · have hle := hpos i (Nat.one_le_iff_ne_zero.mpr hi0)
      simp only [Pi.add_apply, Pi.neg_apply, galeA_adj_apply, galeCoeff1_of_ne_zero hi0,
        galeCoeff2_of_ne_zero hi0, galeConicLP_c_apply, hi0, ↓reduceIte]
      linarith

/-- Simplified finite-inequality characterization of the dual feasible set of `galeConicLP α β`:
`w` is dual feasible if and only if `w₁ ≤ 0` and `w₁ + w₂ ≤ 0`. -/
theorem mem_gale_dualFeasible_iff_nonpos (α β : ℝ) {w : ℝ × ℝ} :
    w ∈ (galeConicLP α β).dualFeasible ↔ w.1 ≤ 0 ∧ w.1 + w.2 ≤ 0 := by
  rw [mem_gale_dualFeasible_iff]
  refine ⟨fun ⟨_, hpos⟩ ↦ ⟨?_, by simpa using hpos 1 le_rfl⟩, fun ⟨hw1, hw12⟩ ↦ ⟨by linarith, ?_⟩⟩
  · by_contra! hw1_pos
    obtain ⟨n, hn⟩ := exists_nat_gt ((-w.2) / w.1)
    have hmn : (-w.2) / w.1 < (max n 1 : ℕ) := hn.trans_le (Nat.cast_le.mpr (le_max_left n 1))
    linarith [(div_lt_iff₀ hw1_pos).mp hmn, hpos (max n 1) (le_max_right n 1)]
  · intro i hi
    linarith [mul_le_mul_of_nonpos_right (Nat.one_le_cast.mpr hi : (1 : ℝ) ≤ i) hw1]

private lemma zero_mem_gale_dualFeasible (α β : ℝ) :
    (0 : ℝ × ℝ) ∈ (galeConicLP α β).dualFeasible := by
  rw [mem_gale_dualFeasible_iff_nonpos]; simp

private lemma gale_dual_pairing_nonpos (α β : ℝ) {z w : ℝ × ℝ}
    (hz1 : 0 ≤ z.2 + β) (hz2 : z.2 + β ≤ z.1 + α)
    (hw : w ∈ (galeConicLP α β).dualFeasible) :
    (galeConicLP α β).zw.pairing ((galeConicLP α β).b + z) w ≤ 0 := by
  obtain ⟨hw1, hw12⟩ := (mem_gale_dualFeasible_iff_nonpos α β).mp hw
  simp only [galeConicLP_zw, galeConicLP_b, r2SeparatedDualPair_pairing_apply, Prod.fst_add,
    Prod.snd_add]
  calc (α + z.1) * w.1 + (β + z.2) * w.2 ≤ (z.2 + β) * (w.1 + w.2) := by nlinarith
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz1 hw12

/-- Effective domain characterization of the perturbed dual value function `v_{\mathcal{D}}` for
`galeConicLP α β`: `z ∈ dom v_{\mathcal{D}}` if and only if `0 ≤ z₂ + β ≤ z₁ + α`. -/
theorem mem_gale_domPerturbedDualVal_iff (α β : ℝ) {z : ℝ × ℝ} :
    z ∈ (galeConicLP α β).domPerturbedDualVal ↔ 0 ≤ z.2 + β ∧ z.2 + β ≤ z.1 + α := by
  constructor
  · intro hz
    rw [ConicLP.mem_domPerturbedDualVal_iff] at hz
    have hbot : ⊥ < (galeConicLP α β).perturbedDualVal z :=
      (galeConicLP α β).bot_lt_perturbedDualVal_of_nonempty ⟨0, zero_mem_gale_dualFeasible α β⟩ z
    let M : ℝ := ((galeConicLP α β).perturbedDualVal z).toReal
    have hM : (galeConicLP α β).perturbedDualVal z = (M : EReal) :=
      (EReal.coe_toReal hz.ne hbot.ne').symm
    have hbd : ∀ w ∈ (galeConicLP α β).dualFeasible, (α + z.1) * w.1 + (β + z.2) * w.2 ≤ M := by
      intro w hw
      have hle := (galeConicLP α β).le_perturbedDualVal_of_mem (z := z) hw
      rw [hM, EReal.coe_le_coe_iff] at hle
      simpa only [galeConicLP_zw, galeConicLP_b, r2SeparatedDualPair_pairing_apply, Prod.fst_add,
        Prod.snd_add] using hle
    refine ⟨?_, ?_⟩
    · by_contra! hneg
      obtain ⟨k, hk⟩ := exists_nat_gt (M / (-(z.2 + β)))
      have hw : ((0 : ℝ), -(k : ℝ)) ∈ (galeConicLP α β).dualFeasible :=
        (mem_gale_dualFeasible_iff_nonpos α β).mpr
          ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
      linarith [hbd (0, -(k : ℝ)) hw, (div_lt_iff₀ (show 0 < -(z.2 + β) by linarith)).mp hk]
    · by_contra! hlt
      obtain ⟨k, hk⟩ := exists_nat_gt (M / ((z.2 + β) - (z.1 + α)))
      have hw : (-(k : ℝ), (k : ℝ)) ∈ (galeConicLP α β).dualFeasible :=
        (mem_gale_dualFeasible_iff_nonpos α β).mpr
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by ring_nf; exact le_rfl⟩
      nlinarith [hbd (-(k : ℝ), (k : ℝ)) hw,
        (div_lt_iff₀ (show 0 < (z.2 + β) - (z.1 + α) by linarith)).mp hk]
  · rintro ⟨hz1, hz2⟩
    rw [ConicLP.mem_domPerturbedDualVal_iff]
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_top (0 : ℝ))
    exact (galeConicLP α β).perturbedDualVal_le_iff.mpr fun w hw ↦
      EReal.coe_le_coe_iff.mpr (gale_dual_pairing_nonpos α β hz1 hz2 hw)

/-- On its effective domain `dom v_{\mathcal{D}}`, the perturbed dual optimal value function of
`galeConicLP α β` vanishes identically. -/
theorem gale_perturbedDualVal_eq_zero (α β : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ (galeConicLP α β).domPerturbedDualVal) :
    (galeConicLP α β).perturbedDualVal z = 0 := by
  obtain ⟨hz1, hz2⟩ := (mem_gale_domPerturbedDualVal_iff α β).mp hz
  refine le_antisymm ((galeConicLP α β).perturbedDualVal_le_iff.mpr fun w hw ↦
    EReal.coe_le_coe_iff.mpr (gale_dual_pairing_nonpos α β hz1 hz2 hw)) ?_
  simpa using (galeConicLP α β).le_perturbedDualVal_of_mem (z := z)
    (zero_mem_gale_dualFeasible α β)

/-- Explicit inequality description of the perturbed dual epigraph `\mathcal{N}` of
`galeConicLP α β`. -/
theorem gale_epigraphN_eq (α β : ℝ) :
    (galeConicLP α β).epigraphN =
      {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.2 + β ∧ p.1.2 + β ≤ p.1.1 + α ∧ 0 ≤ p.2} := by
  ext ⟨z, r⟩
  rw [ConicLP.mem_epigraphN_iff_mem_dom]
  refine ⟨fun ⟨hz, hr⟩ ↦ ?_, fun ⟨hz1, hz2, hr⟩ ↦ ?_⟩
  · rw [gale_perturbedDualVal_eq_zero α β hz] at hr
    obtain ⟨hz1, hz2⟩ := (mem_gale_domPerturbedDualVal_iff α β).mp hz
    exact ⟨hz1, hz2, EReal.coe_nonneg.mp hr⟩
  · have hz := (mem_gale_domPerturbedDualVal_iff α β).mpr ⟨hz1, hz2⟩
    exact ⟨hz, (gale_perturbedDualVal_eq_zero α β hz).trans_le (EReal.coe_nonneg.mpr hr)⟩

/-- Explicit nonnegative parametric representation of the perturbed dual epigraph `\mathcal{N}` of
`galeConicLP α β`. -/
theorem gale_epigraphN_eq_param (α β : ℝ) :
    (galeConicLP α β).epigraphN =
      {p : (ℝ × ℝ) × ℝ |
        ∃ t₁ ≥ (0 : ℝ), ∃ t₂ ≥ (0 : ℝ), ∃ t₃ ≥ (0 : ℝ),
          p = ((t₁ + t₂ - α, t₂ - β), t₃)} := by
  rw [gale_epigraphN_eq]
  ext ⟨⟨z₁, z₂⟩, r⟩
  simp only [mem_ofPred]
  refine ⟨fun ⟨hz1, hz2, hr⟩ ↦ ⟨(z₁ + α) - (z₂ + β), by linarith, z₂ + β, hz1, r, hr, ?_⟩, ?_⟩
  · ext <;> dsimp <;> ring
  · rintro ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, hp⟩
    rcases Prod.mk.inj hp with ⟨hz, rfl⟩
    rcases Prod.mk.inj hz with ⟨rfl, rfl⟩
    exact ⟨by linarith, by linarith, ht₃⟩

/-! ### Explicit representation of `\mathcal{H}`, failure of Condition `(D)`, and duality gap -/

/-- Explicit union-of-cones parametric representation of the primal epigraphical set `\mathcal{H}`
for `galeConicLP α β`. -/
theorem gale_primalEpigraphH_eq (α β : ℝ) :
    (galeConicLP α β).primalEpigraphH =
      {p : (ℝ × ℝ) × ℝ |
        ∃ t₁ ≥ (0 : ℝ), ∃ t₂ ≥ (0 : ℝ), p = ((t₁ - α, -β), t₁ + t₂)} ∪
      {p : (ℝ × ℝ) × ℝ |
        ∃ t₁ ≥ (0 : ℝ), ∃ t₃ ≥ (0 : ℝ), ∃ t₂ > (0 : ℝ),
          p = ((t₁ + t₂ - α, t₂ - β), t₃)} := by
  ext ⟨⟨z₁, z₂⟩, r⟩
  simp only [ConicLP.mem_primalEpigraphH_iff, mem_union, mem_ofPred]
  constructor
  · rintro ⟨x, hxP, q, hq, hAx, hxc⟩
    change q = 0 at hq; subst hq
    rw [sub_zero, galeConicLP_A, galeConicLP_b, galeA_apply_eq_erase_zero] at hAx
    rw [galeConicLP_pairing_c] at hxc
    have hx : ∀ i : ℕ, 0 ≤ x i := hxP
    let s : ℝ := ∑ i ∈ x.support.erase 0, x i
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hx i
    rcases Prod.mk.inj hAx with ⟨hz1, hz2⟩
    dsimp only [Prod.fst_sub, Prod.snd_sub] at hz1 hz2
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
    · left
      have hall0 : ∀ i ∈ x.support.erase 0, x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hx i).mp hs0.symm
      have hsum1 : (∑ i ∈ x.support.erase 0, (i : ℝ) * x i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, mul_zero]
      refine ⟨x 0, hx 0, r - x 0, by linarith, ?_⟩
      ext <;> dsimp
      · linarith
      · have hs0' : ∑ i ∈ x.support.erase 0, x i = 0 := hs0.symm
        linarith
      · ring
    · right
      have hs_le : s ≤ ∑ i ∈ x.support.erase 0, (i : ℝ) * x i :=
        Finset.sum_le_sum fun i hi ↦ by
          have hi1 : (1 : ℝ) ≤ i :=
            Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hi))
          simpa using mul_le_mul_of_nonneg_right hi1 (hx i)
      let t₁ : ℝ := x 0 + (∑ i ∈ x.support.erase 0, (i : ℝ) * x i) - s
      refine ⟨t₁, by dsimp [t₁]; linarith [hx 0], r, (hx 0).trans hxc, s, hs_pos, ?_⟩
      ext <;> dsimp [t₁, s] <;> linarith
  · rintro (⟨t₁, ht₁, t₂, ht₂, hp⟩ | ⟨t₁, ht₁, t₃, ht₃, t₂, ht₂, hp⟩)
    · rcases Prod.mk.inj hp with ⟨hz, rfl⟩
      rcases Prod.mk.inj hz with ⟨rfl, rfl⟩
      refine ⟨Finsupp.single 0 t₁, single_mem_finsuppPositiveCone 0 ht₁, 0, Submodule.zero_mem _,
        ?_, ?_⟩
      · rw [galeConicLP_A, galeConicLP_b, galeA_single, galeCoeff1_zero, galeCoeff2_zero,
          one_mul, zero_mul, sub_zero]
        exact Prod.ext rfl (zero_sub β)
      · rw [galeConicLP_pairing_c, Finsupp.single_eq_same]; linarith
    · rcases Prod.mk.inj hp with ⟨hz, rfl⟩
      rcases Prod.mk.inj hz with ⟨rfl, rfl⟩
      let N : ℕ := Nat.ceil (t₁ / t₂) + 2
      have hN0 : N ≠ 0 := by omega
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      have hNm1_pos : 0 < (N : ℝ) - 1 := by linarith
      have hceil : t₁ / t₂ ≤ (N : ℝ) - 1 := by
        have h1 : t₁ / t₂ ≤ (Nat.ceil (t₁ / t₂) : ℝ) := Nat.le_ceil (t₁ / t₂)
        have h2 : (N : ℝ) = (Nat.ceil (t₁ / t₂) : ℝ) + 2 := by exact_mod_cast rfl
        linarith
      let xN : ℝ := t₁ / ((N : ℝ) - 1)
      let x1 : ℝ := t₂ - xN
      have hxN_nonneg : 0 ≤ xN := div_nonneg ht₁ hNm1_pos.le
      have hx1_nonneg : 0 ≤ x1 :=
        sub_nonneg.mpr ((div_le_iff₀ hNm1_pos).mpr (by linarith [(div_le_iff₀ ht₂).mp hceil]))
      let x : ℕ →₀ ℝ := Finsupp.single 1 x1 + Finsupp.single N xN
      refine ⟨x, (PointedCone.positive ℝ (ℕ →₀ ℝ)).add_mem
        (single_mem_finsuppPositiveCone 1 hx1_nonneg)
        (single_mem_finsuppPositiveCone N hxN_nonneg), 0, Submodule.zero_mem _, ?_, ?_⟩
      · rw [galeConicLP_A, galeConicLP_b, sub_zero]
        have hAx : galeA x = (t₁ + t₂, t₂) := by
          change galeA (Finsupp.single 1 x1 + Finsupp.single N xN) = (t₁ + t₂, t₂)
          rw [map_add, galeA_single, galeA_single, galeCoeff1_of_ne_zero one_ne_zero,
            galeCoeff2_of_ne_zero one_ne_zero, galeCoeff1_of_ne_zero hN0,
            galeCoeff2_of_ne_zero hN0]
          ext <;> dsimp [x1, xN]
          · linarith [mul_div_cancel₀ t₁ hNm1_pos.ne']
          · ring
        rw [hAx]; rfl
      · rw [galeConicLP_pairing_c]
        have hx0 : x 0 = 0 := by
          dsimp [x]; rw [Finsupp.single_apply, Finsupp.single_apply]; simp [N]
        rwa [hx0]

/-- For every `α β : ℝ` and every `m > 0`, the point `((m - α, -β), m / 2)` lies in
`\mathcal{N} \ \mathcal{H}` for `galeConicLP α β`. -/
theorem gale_mem_epigraphN_diff_primalEpigraphH (α β : ℝ) {m : ℝ} (hm : 0 < m) :
    ((m - α, -β), m / 2) ∈
      (galeConicLP α β).epigraphN \ (galeConicLP α β).primalEpigraphH := by
  refine ⟨?_, ?_⟩
  · rw [gale_epigraphN_eq]
    exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
  · rw [gale_primalEpigraphH_eq]
    rintro (⟨t₁, _, t₂, ht₂, hp⟩ | ⟨t₁, _, t₃, _, t₂, ht₂, hp⟩)
    · rcases Prod.mk.inj hp with ⟨hz, hr⟩
      rcases Prod.mk.inj hz with ⟨hz1, _⟩
      linarith
    · rcases Prod.mk.inj hp with ⟨hz, _⟩
      rcases Prod.mk.inj hz with ⟨_, hz2⟩
      linarith

/-- For all parameters `α β : ℝ`, the primal epigraphical set `\mathcal{H}` is strictly contained
in `\mathcal{N}` for `galeConicLP α β`. -/
theorem gale_primalEpigraphH_ssubset_epigraphN (α β : ℝ) :
    (galeConicLP α β).primalEpigraphH ⊂ (galeConicLP α β).epigraphN := by
  rw [ssubset_iff_subset_not_subset]
  refine ⟨(galeConicLP α β).primalEpigraphH_subset_epigraphN, fun hsub ↦ ?_⟩
  have hdiff := gale_mem_epigraphN_diff_primalEpigraphH α β zero_lt_one
  exact hdiff.2 (hsub hdiff.1)

/-- For all parameters `α β : ℝ`, `galeConicLP α β` fails Condition `(D)` (`\mathcal{H} ≠
\mathcal{N}`). -/
theorem not_gale_conditionD (α β : ℝ) : ¬ (galeConicLP α β).ConditionD :=
  (gale_primalEpigraphH_ssubset_epigraphN α β).ne

/-- Whenever `α > 0` and `β = 0`, both the primal and dual problems of `galeConicLP α 0` are
solvable (attaining optimal solutions `Finsupp.single 0 α` and `(0, 0)`, respectively), yet a
strictly positive duality gap `val(\mathcal{D}) = 0 < α = val(\mathcal{P})` occurs. -/
theorem gale_solvable_positive_duality_gap {α : ℝ} (hα : 0 < α) :
    (galeConicLP α 0).IsPrimalOptimal (Finsupp.single 0 α) ∧
      (galeConicLP α 0).IsDualOptimal (0, 0) ∧
      (galeConicLP α 0).primalVal = (α : EReal) ∧
      (galeConicLP α 0).dualVal = 0 ∧
      (galeConicLP α 0).dualVal < (galeConicLP α 0).primalVal := by
  have hx0_feas : Finsupp.single 0 α ∈ (galeConicLP α 0).primalFeasible := by
    refine ⟨single_mem_finsuppPositiveCone 0 hα.le, ?_⟩
    change galeA (Finsupp.single 0 α) - (α, 0) = 0
    rw [galeA_single, galeCoeff1_zero, galeCoeff2_zero, one_mul, zero_mul, sub_self]
  have hx0_opt : (galeConicLP α 0).IsPrimalOptimal (Finsupp.single 0 α) := by
    refine ⟨hx0_feas, fun x hx ↦ ?_⟩
    rw [galeConicLP_pairing_c, galeConicLP_pairing_c, Finsupp.single_eq_same]
    have hAx : galeA x = (α, 0) := sub_eq_zero.mp hx.2
    rw [galeA_apply_eq_erase_zero] at hAx
    rcases Prod.mk.inj hAx with ⟨h1, h2⟩
    have hall0 : ∀ i ∈ x.support.erase 0, x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hx.1 i).mp h2
    have hsum1 : (∑ i ∈ x.support.erase 0, (i : ℝ) * x i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, mul_zero]
    linarith
  have hpval : (galeConicLP α 0).primalVal = (α : EReal) := by
    have heq := ((galeConicLP α 0).isPrimalOptimal_iff_primalVal_eq.mp hx0_opt).2
    rwa [galeConicLP_pairing_c, Finsupp.single_eq_same] at heq
  have hz0_dom : (0 : ℝ × ℝ) ∈ (galeConicLP α 0).domPerturbedDualVal :=
    (mem_gale_domPerturbedDualVal_iff α 0).mpr ⟨by simp, by simpa using hα.le⟩
  have hdval : (galeConicLP α 0).dualVal = 0 := by
    rw [← (galeConicLP α 0).perturbedDualVal_zero]
    exact gale_perturbedDualVal_eq_zero α 0 hz0_dom
  have hw0_opt : (galeConicLP α 0).IsDualOptimal (0, 0) :=
    (galeConicLP α 0).isDualOptimal_iff_dualVal_eq.mpr
      ⟨zero_mem_gale_dualFeasible α 0, by simpa using hdval⟩
  exact ⟨hx0_opt, hw0_opt, hpval, hdval, by rw [hdval, hpval]; exact EReal.coe_pos.mpr hα⟩

/-! ### Weak topology coincidence and closure identity `\overline{\mathcal{H}} = \mathcal{N}` -/

/-- On `(ℝ × ℝ) × ℝ`, the weak topology `(galeConicLP α β).zwReal.weakTopology` coincides with
the standard Euclidean product topology. -/
theorem gale_zwReal_weakTopology_eq (α β : ℝ) :
    (galeConicLP α β).zwReal.weakTopology =
      (inferInstance : TopologicalSpace ((ℝ × ℝ) × ℝ)) := by
  change ((realSeparatedDualPair.prod realSeparatedDualPair).prod
    realSeparatedDualPair).weakTopology =
      (inferInstance : TopologicalSpace ((ℝ × ℝ) × ℝ))
  rw [SeparatedDualPair.weakTopology_prod_eq, SeparatedDualPair.weakTopology_prod_eq,
    realSeparatedDualPair_weakTopology_eq]

/-- The epigraph `\mathcal{N}` of `galeConicLP α β` is closed in `(ℝ × ℝ) × ℝ`. -/
theorem isClosed_gale_epigraphN (α β : ℝ) : IsClosed (galeConicLP α β).epigraphN := by
  rw [gale_epigraphN_eq]
  have h1 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.2 + β} := isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.2 + β ≤ p.1.1 + α} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.2} := isClosed_le continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- In `(ℝ × ℝ) × ℝ`, the closure `\overline{\mathcal{H}}` of the primal epigraphical set of
`galeConicLP α β` equals `\mathcal{N}`. -/
theorem gale_closure_primalEpigraphH_eq (α β : ℝ) :
    closure (galeConicLP α β).primalEpigraphH = (galeConicLP α β).epigraphN := by
  refine Subset.antisymm
    (closure_minimal (galeConicLP α β).primalEpigraphH_subset_epigraphN
      (isClosed_gale_epigraphN α β)) ?_
  rw [gale_epigraphN_eq_param]
  rintro _ ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, rfl⟩
  let f : ℝ → (ℝ × ℝ) × ℝ := fun δ ↦ ((t₁ + (t₂ + δ) - α, (t₂ + δ) - β), t₃)
  have hf_cont : Continuous f := by fun_prop
  have hu_mem : ∀ n : ℕ, f (1 / ((n : ℝ) + 1)) ∈ (galeConicLP α β).primalEpigraphH := fun n ↦ by
    rw [gale_primalEpigraphH_eq]; right
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨t₁, ht₁, t₃, ht₃, t₂ + 1 / ((n : ℝ) + 1), by linarith, rfl⟩
  have hf0 : f 0 = ((t₁ + t₂ - α, t₂ - β), t₃) := by dsimp [f]; ext <;> dsimp <;> ring
  have hu_tendsto :
      Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) atTop (𝓝 ((t₁ + t₂ - α, t₂ - β), t₃)) := by
    rw [← hf0]; exact (hf_cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact mem_closure_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)

/-- Nonnegative parametric representation of the closure `\overline{\mathcal{H}}` of the primal
epigraphical set of `galeConicLP α β`. -/
theorem gale_closure_primalEpigraphH_eq_param (α β : ℝ) :
    closure (galeConicLP α β).primalEpigraphH =
      {p : (ℝ × ℝ) × ℝ |
        ∃ t₁ ≥ (0 : ℝ), ∃ t₂ ≥ (0 : ℝ), ∃ t₃ ≥ (0 : ℝ),
          p = ((t₁ + t₂ - α, t₂ - β), t₃)} := by
  rw [gale_closure_primalEpigraphH_eq, gale_epigraphN_eq_param]

/-- With respect to the weak topology `σ((ℝ × ℝ) × ℝ, (ℝ × ℝ) × ℝ)`
(`(galeConicLP α β).zwReal.weakTopology`), the closure of `\mathcal{H}` equals `\mathcal{N}`. -/
theorem gale_weakClosure_primalEpigraphH_eq (α β : ℝ) :
    @closure ((ℝ × ℝ) × ℝ) (galeConicLP α β).zwReal.weakTopology
      (galeConicLP α β).primalEpigraphH = (galeConicLP α β).epigraphN := by
  rw [gale_zwReal_weakTopology_eq α β]
  exact gale_closure_primalEpigraphH_eq α β

/-- With respect to the weak topology `σ((ℝ × ℝ) × ℝ, (ℝ × ℝ) × ℝ)`
(`(galeConicLP α β).zwReal.weakTopology`), the closure of `\mathcal{H}` has the nonnegative
parametric representation `{(t₁ + t₂ - α, t₂ - β, t₃) | t₁, t₂, t₃ ≥ 0}`. -/
theorem gale_weakClosure_primalEpigraphH_eq_param (α β : ℝ) :
    @closure ((ℝ × ℝ) × ℝ) (galeConicLP α β).zwReal.weakTopology
      (galeConicLP α β).primalEpigraphH =
      {p : (ℝ × ℝ) × ℝ |
        ∃ t₁ ≥ (0 : ℝ), ∃ t₂ ≥ (0 : ℝ), ∃ t₃ ≥ (0 : ℝ),
          p = ((t₁ + t₂ - α, t₂ - β), t₃)} := by
  rw [gale_weakClosure_primalEpigraphH_eq, gale_epigraphN_eq_param]

end Papers.arxiv_2601_10390
