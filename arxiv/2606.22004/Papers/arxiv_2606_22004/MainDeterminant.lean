module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004 (v2),
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Contour.Cycle.Circle
public import Papers.arxiv_2606_22004.Orthogonality
public import Papers.arxiv_2606_22004.BranchingAuxiliary

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Contour.Cycle.Winding
import TauCeti.Analysis.Contour.Residue.Basic

/-!
# Asymmetric Five-Vertex Model: Main Determinantal Formula (Theorem 1.1 & Proposition 2.6)

Formalizes Proposition 2.6 (`thm:G-formula-integral`) and Theorem 1.1
(`thm:determinantal-formula-first-chapter`) of `arXiv:2606.22004v2`, proving the `k × k`
determinantal contour-integral formula for `partitionG` (and positive-real `partitionGReal`)
for arbitrary spectral parameters `uRt`, under standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2606_22004.branchingEigenvalue1D`, `branchingEigenvalue`: single-variable and
  multivariable branching eigenvalues `Λ(V; Z)`.
* `Papers.arxiv_2606_22004.entryQIntegrand`, `entryQ`, `entryQReal`: contour-integral matrix
  entries `Q_{i,j}(x_i, y_j)` (with normalized `(2πi)⁻¹ ∮_C` measure from
  `main.tex`, lines 300 and 689).
* `Papers.arxiv_2606_22004.prop26_integral_eq_det_Q`: folding identity rewriting the `k`-fold
  contour integral of Proposition 2.6 as `det (Q_{i,j}(x_i, y_j))` for arbitrary `uRt`.
* `Papers.arxiv_2606_22004.partitionG_eq_prop26_integral_of_inj`: residue evaluation establishing
  Proposition 2.6 when `j ↦ uRt j ^ 2` is injective.
* `Papers.arxiv_2606_22004.partitionG_eq_det_Q`, `partitionG_eq_integral`,
  `partitionGReal_eq_det_Q`: **Theorem 1.1** and **Proposition 2.6** for arbitrary complex and
  positive-real spectral parameters.
* `Papers.arxiv_2606_22004.theorem1_1_and_orthogonality_witness`: non-degenerate `M = N = k = 2`
  joint-hypothesis witness verifying Theorem 1.1, Proposition 2.6, and Theorem 2.5
  simultaneously.

## Source correspondence

* `main.tex` (lines 294-303): Theorem 1.1
  (`thm:determinantal-formula-first-chapter`).
* `main.tex` (lines 659-711): Proposition 2.6
  (`thm:G-formula-integral`, lines 662-682) and determinant folding proof of Theorem 1.1
  (lines 684-711).
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators Topology
open TauCeti.Contour

section DefinitionsAndIdentities

/-- Single-variable branching eigenvalue factor `∏_m (1 - r^2) / (α^2 * (1 - v_m / z))`. -/
noncomputable def branchingEigenvalue1D (r α : ℂ) {M : ℕ} (vRt : Fin M → ℂ) (z : ℂ) : ℂ :=
  ∏ m : Fin M, (1 - r ^ 2) / (α ^ 2 * (1 - vRt m ^ 2 / z))

theorem branchingEigenvalue1D_def (r α : ℂ) {M : ℕ} (vRt : Fin M → ℂ) :
    branchingEigenvalue1D r α vRt =
      fun z ↦ ∏ m : Fin M, (1 - r ^ 2) / (α ^ 2 * (1 - vRt m ^ 2 / z)) := by rfl

@[simp]
theorem branchingEigenvalue1D_apply (r α : ℂ) {M : ℕ} (vRt : Fin M → ℂ) (z : ℂ) :
    branchingEigenvalue1D r α vRt z =
      ∏ m : Fin M, (1 - r ^ 2) / (α ^ 2 * (1 - vRt m ^ 2 / z)) := by rfl

/-- Multivariable branching eigenvalue `Λ(V; Z) = ∏_m ∏_j f(v_m / z_j) / α^2`. -/
noncomputable def branchingEigenvalue (r α : ℂ) {M k : ℕ} (vRt : Fin M → ℂ)
    (z : Fin k → ℂ) : ℂ :=
  ∏ m : Fin M, ∏ j : Fin k, couplingF r (vRt m ^ 2 / z j) / α ^ 2

theorem branchingEigenvalue_def (r α : ℂ) {M k : ℕ} (vRt : Fin M → ℂ) :
    branchingEigenvalue r α vRt =
      fun z ↦ ∏ m : Fin M, ∏ j : Fin k, couplingF r (vRt m ^ 2 / z j) / α ^ 2 := by rfl

@[simp]
theorem branchingEigenvalue_apply (r α : ℂ) {M k : ℕ} (vRt : Fin M → ℂ) (z : Fin k → ℂ) :
    branchingEigenvalue r α vRt z =
      ∏ m : Fin M, ∏ j : Fin k, couplingF r (vRt m ^ 2 / z j) / α ^ 2 := by rfl

/-- Factorization of `Λ(V; Z)` into single-variable factors. -/
theorem branchingEigenvalue_eq_prod_1D (r α : ℂ) {M k : ℕ} (vRt : Fin M → ℂ)
    (z : Fin k → ℂ) :
    branchingEigenvalue r α vRt z = ∏ j : Fin k, branchingEigenvalue1D r α vRt (z j) := by
  rw [branchingEigenvalue_apply, Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [branchingEigenvalue1D_apply]
    exact Finset.prod_congr rfl fun m _ ↦ by rw [couplingF_apply, div_div, mul_comm]

/-- Cleared form of `branchingEigenvalue1D` for `z ≠ 0`. -/
theorem branchingEigenvalue1D_eq_z_div (r α : ℂ) {M : ℕ} (vRt : Fin M → ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    branchingEigenvalue1D r α vRt z =
      ∏ m : Fin M, ((1 - r ^ 2) / α ^ 2) * (z / (z - vRt m ^ 2)) := by
  rw [branchingEigenvalue1D_apply]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  by_cases hzv : z - vRt m ^ 2 = 0
  · have hv : vRt m ^ 2 = z := by linear_combination -hzv
    rw [hzv, hv, div_self hz, sub_self, mul_zero, div_zero, div_zero, mul_zero]
  · rw [show 1 - vRt m ^ 2 / z = (z - vRt m ^ 2) / z by field_simp [hz]]
    by_cases hα : α = 0
    · simp [hα]
    · field_simp [hz, hzv, hα]

/-- Integrand of the matrix entry `Q_{i,j}(x_i, y_j)` from Theorem 1.1. -/
noncomputable def entryQIntegrand (r α : ℂ) {M N k : ℕ} (uRt : Fin N → ℂ) (vRt : Fin M → ℂ)
    (x y : Fin k → ℕ) (i j : Fin k) (z : ℂ) : ℂ :=
  z ^ ((i.1 : ℤ) - (j.1 : ℤ)) *
    (r ^ 2 * (padFin uRt (y j) / padFin uRt (x i)) / (r ^ 2 * z - padFin uRt (y j) ^ 2)) *
    (∏ n ∈ Finset.Icc 1 (x i),
      (padFin uRt n ^ 2 * (r ^ 2 - 1)) / (r ^ 2 * z - padFin uRt n ^ 2)) *
    (∏ n' ∈ Finset.Icc 1 (y j),
      (r ^ 2 * z - padFin uRt n' ^ 2) / (padFin uRt n' ^ 2 * (r ^ 2 - 1))) *
    branchingEigenvalue1D r α vRt z

theorem entryQIntegrand_def (r α : ℂ) {M N k : ℕ} (uRt : Fin N → ℂ) (vRt : Fin M → ℂ)
    (x y : Fin k → ℕ) (i j : Fin k) :
    entryQIntegrand r α uRt vRt x y i j = fun z ↦
      z ^ ((i.1 : ℤ) - (j.1 : ℤ)) *
        (r ^ 2 * (padFin uRt (y j) / padFin uRt (x i)) / (r ^ 2 * z - padFin uRt (y j) ^ 2)) *
        (∏ n ∈ Finset.Icc 1 (x i),
          (padFin uRt n ^ 2 * (r ^ 2 - 1)) / (r ^ 2 * z - padFin uRt n ^ 2)) *
        (∏ n' ∈ Finset.Icc 1 (y j),
          (r ^ 2 * z - padFin uRt n' ^ 2) / (padFin uRt n' ^ 2 * (r ^ 2 - 1))) *
        branchingEigenvalue1D r α vRt z := by rfl

@[simp]
theorem entryQIntegrand_apply (r α : ℂ) {M N k : ℕ} (uRt : Fin N → ℂ) (vRt : Fin M → ℂ)
    (x y : Fin k → ℕ) (i j : Fin k) (z : ℂ) :
    entryQIntegrand r α uRt vRt x y i j z =
      z ^ ((i.1 : ℤ) - (j.1 : ℤ)) *
        (r ^ 2 * (padFin uRt (y j) / padFin uRt (x i)) / (r ^ 2 * z - padFin uRt (y j) ^ 2)) *
        (∏ n ∈ Finset.Icc 1 (x i),
          (padFin uRt n ^ 2 * (r ^ 2 - 1)) / (r ^ 2 * z - padFin uRt n ^ 2)) *
        (∏ n' ∈ Finset.Icc 1 (y j),
          (r ^ 2 * z - padFin uRt n' ^ 2) / (padFin uRt n' ^ 2 * (r ^ 2 - 1))) *
        branchingEigenvalue1D r α vRt z := by rfl

/-- Normalized contour-integral matrix entry `Q_{i,j}(x_i, y_j)` from Theorem 1.1. -/
noncomputable def entryQ (r α : ℂ) {M N k : ℕ} (uRt : Fin N → ℂ) (vRt : Fin M → ℂ)
    (C : Cycle) (x y : Fin k → ℕ) (i j : Fin k) : ℂ :=
  normIntegral C (entryQIntegrand r α uRt vRt x y i j)

theorem entryQ_def (r α : ℂ) {M N k : ℕ} (uRt : Fin N → ℂ) (vRt : Fin M → ℂ)
    (C : Cycle) (x y : Fin k → ℕ) (i j : Fin k) :
    entryQ r α uRt vRt C x y i j = normIntegral C (entryQIntegrand r α uRt vRt x y i j) := by rfl

@[simp]
theorem entryQ_apply (r α : ℂ) {M N k : ℕ} (uRt : Fin N → ℂ) (vRt : Fin M → ℂ)
    (C : Cycle) (x y : Fin k → ℕ) (i j : Fin k) :
    entryQ r α uRt vRt C x y i j = normIntegral C (entryQIntegrand r α uRt vRt x y i j) := by rfl

/-- Positive-real specialization of the matrix entry `Q_{i,j}(x_i, y_j)`. -/
noncomputable def entryQReal (r α : ℝ) {M N k : ℕ} (u : Fin N → ℝ) (v : Fin M → ℝ)
    (C : Cycle) (x y : Fin k → ℕ) (i j : Fin k) : ℂ :=
  entryQ (r : ℂ) (α : ℂ) (fun n ↦ ((Real.sqrt (u n) : ℝ) : ℂ))
    (fun m ↦ ((Real.sqrt (v m) : ℝ) : ℂ)) C x y i j

theorem entryQReal_def (r α : ℝ) {M N k : ℕ} (u : Fin N → ℝ) (v : Fin M → ℝ)
    (C : Cycle) (x y : Fin k → ℕ) (i j : Fin k) :
    entryQReal r α u v C x y i j =
      entryQ (r : ℂ) (α : ℂ) (fun n ↦ ((Real.sqrt (u n) : ℝ) : ℂ))
        (fun m ↦ ((Real.sqrt (v m) : ℝ) : ℂ)) C x y i j := by rfl

@[simp]
theorem entryQReal_apply (r α : ℝ) {M N k : ℕ} (u : Fin N → ℝ) (v : Fin M → ℝ)
    (C : Cycle) (x y : Fin k → ℕ) (i j : Fin k) :
    entryQReal r α u v C x y i j =
      entryQ (r : ℂ) (α : ℂ) (fun n ↦ ((Real.sqrt (u n) : ℝ) : ℂ))
        (fun m ↦ ((Real.sqrt (v m) : ℝ) : ℂ)) C x y i j := by rfl

/-- Algebraic equivalence between the orthogonality single-particle product and
`entryQIntegrand`. -/
theorem orthogPhi_mul_orthogPhiT_eq_entryQIntegrand {r α : ℂ} {M N k : ℕ}
    {uRt : Fin N → ℂ} {vRt : Fin M → ℂ} {x y : Fin k → ℕ}
    (hr1 : 1 - r ^ 2 ≠ 0) (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) (i j : Fin k) {z : ℂ}
    (hz : r ^ 2 * z - padFin uRt (y j) ^ 2 ≠ 0) :
    z ^ ((i.1 : ℤ) - (j.1 : ℤ)) * (r ^ 2 / (r ^ 2 - 1)) *
        orthogPhi r (padFin uRt) (y j) z * orthogPhiT r uRt (x i) z *
        branchingEigenvalue1D r α vRt z =
      entryQIntegrand r α uRt vRt x y i j z := by
  have hxB := (isBoundedPos_iff N x).mp hx; have hyB := (isBoundedPos_iff N y).mp hy
  have hxi : 1 ≤ x i ∧ x i ≤ N := ⟨hxB.1.1 i, hxB.2 i⟩
  have hyj1 : 1 ≤ y j := hyB.1.1 j
  have hr1' : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hr1 (by linear_combination -h)
  have hux_eq : uRt ⟨x i - 1, by omega⟩ = padFin uRt (x i) := by rw [padFin_apply, dite_eq_left hxi]
  have hprod_x :
      (∏ s ∈ Finset.Icc 1 (x i),
        (padFin uRt s ^ 2 * (1 - r ^ 2)) / (padFin uRt s ^ 2 - r ^ 2 * z)) =
      ∏ n ∈ Finset.Icc 1 (x i),
        (padFin uRt n ^ 2 * (r ^ 2 - 1)) / (r ^ 2 * z - padFin uRt n ^ 2) :=
    Finset.prod_congr rfl fun n _ ↦ by
      rw [show padFin uRt n ^ 2 * (1 - r ^ 2) = -(padFin uRt n ^ 2 * (r ^ 2 - 1)) by ring,
        show padFin uRt n ^ 2 - r ^ 2 * z = -(r ^ 2 * z - padFin uRt n ^ 2) by ring, neg_div_neg_eq]
  have hprod_y :
      (∏ n' ∈ Finset.Icc 1 (y j),
        (r ^ 2 * z - padFin uRt n' ^ 2) / (padFin uRt n' ^ 2 * (r ^ 2 - 1))) =
      ((r ^ 2 * z - padFin uRt (y j) ^ 2) / (padFin uRt (y j) ^ 2 * (r ^ 2 - 1))) *
        ∏ s ∈ Finset.Ico 1 (y j),
          (padFin uRt s ^ 2 - r ^ 2 * z) / (padFin uRt s ^ 2 * (1 - r ^ 2)) := by
    have hIcc : Finset.Icc 1 (y j) = insert (y j) (Finset.Ico 1 (y j)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    exact congrArg _ <| Finset.prod_congr rfl fun s _ ↦ by
      rw [show r ^ 2 * z - padFin uRt s ^ 2 = -(padFin uRt s ^ 2 - r ^ 2 * z) by ring,
        show padFin uRt s ^ 2 * (r ^ 2 - 1) = -(padFin uRt s ^ 2 * (1 - r ^ 2)) by ring,
        neg_div_neg_eq]
  rw [orthogPhi_apply, orthogPhiT_apply, dite_eq_left hxi, hux_eq, hprod_x,
    entryQIntegrand_apply, hprod_y]
  have hpre :
      (r ^ 2 / (r ^ 2 - 1)) * (padFin uRt (y j))⁻¹ * (padFin uRt (x i))⁻¹ =
      (r ^ 2 * (padFin uRt (y j) / padFin uRt (x i)) / (r ^ 2 * z - padFin uRt (y j) ^ 2)) *
        ((r ^ 2 * z - padFin uRt (y j) ^ 2) / (padFin uRt (y j) ^ 2 * (r ^ 2 - 1))) := by
    by_cases huy : padFin uRt (y j) = 0
    · rw [huy]; simp
    · by_cases hux : padFin uRt (x i) = 0
      · rw [hux]; simp
      · field_simp [hr1', huy, hux, hz]
  linear_combination
    z ^ ((i.1 : ℤ) - (j.1 : ℤ)) *
      (∏ s ∈ Finset.Ico 1 (y j),
        (padFin uRt s ^ 2 - r ^ 2 * z) / (padFin uRt s ^ 2 * (1 - r ^ 2))) *
      (∏ n ∈ Finset.Icc 1 (x i),
        (padFin uRt n ^ 2 * (r ^ 2 - 1)) / (r ^ 2 * z - padFin uRt n ^ 2)) *
      branchingEigenvalue1D r α vRt z * hpre

/-- Explicit positive-real integral representation of `entryQReal` with real square root
`√(u_{y_j} / u_{x_i})`. -/
theorem entryQReal_eq_integral (r α : ℝ) {M N k : ℕ} {u : Fin N → ℝ} {v : Fin M → ℝ}
    (hu : ∀ n : Fin N, 0 < u n) (hv : ∀ m : Fin M, 0 < v m)
    (C : Cycle) (x y : Fin k → ℕ) (i j : Fin k) :
    entryQReal r α u v C x y i j =
      normIntegral C fun z ↦
        z ^ ((i.1 : ℤ) - (j.1 : ℤ)) *
          ((r : ℂ) ^ 2 * ((Real.sqrt (padFin u (y j) / padFin u (x i)) : ℝ) : ℂ) /
            ((r : ℂ) ^ 2 * z - ((padFin u (y j) : ℝ) : ℂ))) *
          (∏ n ∈ Finset.Icc 1 (x i),
            (((padFin u n : ℝ) : ℂ) * ((r : ℂ) ^ 2 - 1)) /
              ((r : ℂ) ^ 2 * z - ((padFin u n : ℝ) : ℂ))) *
          (∏ n' ∈ Finset.Icc 1 (y j),
            ((r : ℂ) ^ 2 * z - ((padFin u n' : ℝ) : ℂ)) /
              (((padFin u n' : ℝ) : ℂ) * ((r : ℂ) ^ 2 - 1))) *
          ∏ m : Fin M, (1 - (r : ℂ) ^ 2) / ((α : ℂ) ^ 2 * (1 - (v m : ℂ) / z)) := by
  have hpad (n : ℕ) :
      padFin (fun j : Fin N ↦ ((Real.sqrt (u j) : ℝ) : ℂ)) n =
        ((Real.sqrt (padFin u n) : ℝ) : ℂ) := by
    rw [padFin_apply, padFin_apply]; split_ifs <;> simp
  have hpad_nn (n : ℕ) : 0 ≤ padFin u n := by
    rw [padFin_apply]; split_ifs; exacts [le_of_lt (hu _), zero_le_one]
  have hpad_sq (n : ℕ) :
      padFin (fun j : Fin N ↦ ((Real.sqrt (u j) : ℝ) : ℂ)) n ^ 2 = ((padFin u n : ℝ) : ℂ) := by
    rw [hpad n, ← Complex.ofReal_pow, Real.sq_sqrt (hpad_nn n)]
  have hv_sq (m : Fin M) : ((Real.sqrt (v m) : ℝ) : ℂ) ^ 2 = (v m : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt (hv m))]
  rw [entryQReal_apply, entryQ_apply]
  refine normIntegral_congr fun z _ ↦ ?_
  rw [entryQIntegrand_apply, branchingEigenvalue1D_apply]
  simp_rw [hpad_sq, hv_sq]
  rw [hpad (y j), hpad (x i), ← Complex.ofReal_div, ← Real.sqrt_div (hpad_nn (y j))]

end DefinitionsAndIdentities

section FoldingIdentity

private lemma padFin_den_ne_zero_of_trace {r : ℂ} (hr0 : r ≠ 0) {N : ℕ} {uRt : Fin N → ℂ}
    {C : Cycle} (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) {w : ℂ} (hw : w ∈ Cycle.trace C) :
    padFin uRt s ^ 2 - r ^ 2 * w ≠ 0 := by
  rw [padFin_apply, dite_eq_left ⟨hs1, hsN⟩]
  intro h0
  exact hCu ⟨s - 1, by omega⟩ <| (by
    rw [eq_div_iff (pow_ne_zero 2 hr0)]; linear_combination -h0 :
    w = uRt ⟨s - 1, by omega⟩ ^ 2 / r ^ 2) ▸ hw

private lemma continuousOn_branchingEigenvalue1D {r α : ℂ} {M : ℕ} {vRt : Fin M → ℂ}
    {C : Cycle} (hα : α ≠ 0) (hC0 : (0 : ℂ) ∉ Cycle.trace C)
    (hCv : ∀ m : Fin M, vRt m ^ 2 ∉ Cycle.trace C) :
    ContinuousOn (branchingEigenvalue1D r α vRt) (Cycle.trace C) := by
  rw [branchingEigenvalue1D_def]
  refine continuousOn_finsetProd _ fun m _ ↦ continuousOn_const.div
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun w hw h0 ↦ hC0 (h0 ▸ hw)))) fun w hw h0 ↦ ?_
  have hw0 : w ≠ 0 := fun h ↦ hC0 (h ▸ hw)
  rcases mul_eq_zero.mp h0 with hα0 | h1
  · exact hα (eq_zero_of_pow_eq_zero hα0)
  · have hvw : vRt m ^ 2 / w = 1 := by linear_combination -h1
    exact hCv m ((div_eq_one_iff_eq hw0).mp hvw ▸ hw)

private lemma det_mul_det_eq_sum_prod {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) (f : Fin k → ℂ) :
    A.det * B.det * (∏ j : Fin k, f j) =
      ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ((p.1.sign : ℂ) * (p.2.sign : ℂ)) * ∏ j : Fin k, (A (p.1 j) j * B (p.2 j) j * f j) := by
  rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Finset.prod_mul_distrib]; ring

/-- **Determinant folding identity** (`main.tex`, lines 692-711):
for arbitrary spectral parameters `uRt`, the `k`-fold contour integral of Proposition 2.6 equals
`det (Q_{i,j}(x_i, y_j))`. -/
theorem prop26_integral_eq_det_Q {M N k : ℕ} {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (hα : α ≠ 0) {uRt : Fin N → ℂ} (hu : ∀ n : Fin N, uRt n ≠ 0) (vRt : Fin M → ℂ)
    {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C)
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hCv : ∀ m : Fin M, vRt m ^ 2 ∉ Cycle.trace C)
    {x y : Fin k → ℕ} (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) :
    (k.factorial : ℂ)⁻¹ * multiNormIntegral C k (fun z ↦
        orthogCk k r α * orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x *
          partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) y *
          branchingEigenvalue r α vRt z) =
      (Matrix.of fun i j ↦ entryQ r α uRt vRt C x y i j).det := by
  have hu_eq : ∀ j : Fin N, uRt j = padFin uRt (j.1 + 1) := fun j ↦ (padFin_succ uRt j).symm
  have hxB := (isBoundedPos_iff N x).mp hx; have hyB := (isBoundedPos_iff N y).mp hy
  have hF_eq (z : Fin k → ℂ) :
      partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) y =
        partitionF r α (padFin uRt) (fun j ↦ Complex.sqrt (z j)) y := by
    conv_lhs => rw [show uRt = fun j : Fin N ↦ padFin uRt (j.1 + 1) from funext hu_eq]
    exact partitionF_eq_partitionFFinite_of_le r α (padFin uRt) _ y
      (Finset.sup_le fun i _ ↦ hyB.2 i)
  let φL (j : Fin k) (w : ℂ) :=
    (r ^ 2 / (r ^ 2 - 1)) * w ^ (-(j.1 : ℤ)) * orthogPhi r (padFin uRt) (y j) w
  let φR (i : Fin k) (w : ℂ) := w ^ (i.1 : ℤ) * orthogPhiT r uRt (x i) w
  have hcontL (j : Fin k) : ContinuousOn (φL j) (Cycle.trace C) :=
    (continuousOn_const.mul (continuousOn_id.zpow₀ _ fun _ hw ↦
      Or.inl fun h ↦ hC0 (h ▸ hw))).mul <| by
        rw [orthogPhi_def]; exact continuousOn_const.mul (continuousOn_finsetProd _ fun n _ ↦
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div continuousOn_const
            fun _ _ ↦ mul_ne_zero (pow_ne_zero 2 (padFin_ne_zero hu n)) hr1)
  have hcontR (i : Fin k) : ContinuousOn (φR i) (Cycle.trace C) :=
    (continuousOn_id.zpow₀ _ fun _ _ ↦ Or.inr (Int.natCast_nonneg _)).mul <| by
      rw [orthogPhiT_def]; simp_rw [dite_eq_left (⟨hxB.1.1 i, hxB.2 i⟩ : 1 ≤ x i ∧ x i ≤ N)]
      exact continuousOn_const.mul (continuousOn_finsetProd _ fun n hn ↦
        continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          fun w hw ↦ padFin_den_ne_zero_of_trace hr0 hCu (Finset.mem_Icc.mp hn).1
            ((Finset.mem_Icc.mp hn).2.trans (hxB.2 i)) hw)
  have hcontΛ := continuousOn_branchingEigenvalue1D (r := r) hα hC0 hCv
  let U : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) := Finset.univ
  have hcongr :
      multiNormIntegral C k (fun z ↦
        orthogCk k r α * orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x *
          partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) y *
          branchingEigenvalue r α vRt z) =
      multiNormIntegral C k (fun z ↦
        ∑ p ∈ U, ((p.1.sign : ℂ) * (p.2.sign : ℂ)) *
          ∏ c : Fin k, (φL (p.1 c) (z c) * φR (p.2 c) (z c) *
            branchingEigenvalue1D r α vRt (z c))) := by
    refine multiNormIntegral_congr C fun z hz ↦ ?_
    have hz0 : ∀ c : Fin k, z c ≠ 0 := fun c h ↦ hC0 (h ▸ hz c)
    have hzu : ∀ c (n : Fin N), uRt n ^ 2 - r ^ 2 * z c ≠ 0 := fun c n h0 ↦
      hCu n <| (by rw [eq_div_iff (pow_ne_zero 2 hr0)]; linear_combination -h0 :
        z c = uRt n ^ 2 / r ^ 2) ▸ hz c
    have horth := orthogonality_integrand hr1 hr0 hα (padFin uRt) uRt hu_eq
      (fun n _ ↦ padFin_ne_zero hu n) ((isStrictPos_iff y).mpr hyB.1) hx hz0 hzu
    rw [hF_eq z, show orthogCk k r α * orthogRho N k r uRt z * vandermondeDet z ^ 2 *
        partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x *
        partitionF r α (padFin uRt) (fun j ↦ Complex.sqrt (z j)) y =
      orthogCk k r α * orthogRho N k r uRt z * vandermondeDet z ^ 2 *
        partitionF r α (padFin uRt) (fun j ↦ Complex.sqrt (z j)) y *
        partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x by ring,
      horth, branchingEigenvalue_eq_prod_1D, det_mul_det_eq_sum_prod]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg _ <| Finset.prod_congr rfl fun c _ ↦ ?_
    rw [orthogMatL_apply, orthogMatR_apply]
  rw [hcongr, multiNormIntegral_sum_prod C k U (fun p ↦ (p.1.sign : ℂ) * (p.2.sign : ℂ))
      (fun p c w ↦ φL (p.1 c) w * φR (p.2 c) w * branchingEigenvalue1D r α vRt w)
      (fun p _ c ↦ ((hcontL (p.1 c)).mul (hcontR (p.2 c))).mul hcontΛ),
    Fintype.sum_prod_type]
  dsimp only
  have hinner (σ : Equiv.Perm (Fin k)) :
      (∑ τ : Equiv.Perm (Fin k), ((σ.sign : ℂ) * (τ.sign : ℂ)) *
        ∏ c : Fin k, normIntegral C
          (fun w ↦ φL (σ c) w * φR (τ c) w * branchingEigenvalue1D r α vRt w)) =
      (Matrix.of fun i j ↦ entryQ r α uRt vRt C x y i j).det := by
    rw [Matrix.det_apply']
    refine (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun ρ ↦ ?_).symm
    rw [Equiv.coe_mulRight, show (σ.sign : ℂ) * ((ρ * σ).sign : ℂ) = (ρ.sign : ℂ) by
      rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_left_comm, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self]; simp]
    congr 1
    refine Fintype.prod_equiv σ⁻¹ _ _ fun j ↦ ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply σ j,
      Matrix.of_apply, entryQ_apply]
    refine (normIntegral_congr fun w hw ↦ ?_).symm
    have hw0 : w ≠ 0 := fun h ↦ hC0 (h ▸ hw)
    have hwy : r ^ 2 * w - padFin uRt (y j) ^ 2 ≠ 0 := fun h0 ↦
      padFin_den_ne_zero_of_trace hr0 hCu (hyB.1.1 j) (hyB.2 j) hw (by linear_combination -h0)
    rw [← orthogPhi_mul_orthogPhiT_eq_entryQIntegrand hr1 hx hy (ρ j) j hwy]
    dsimp only [φL, φR]
    rw [show ((ρ j).1 : ℤ) - (j.1 : ℤ) = ((ρ j).1 : ℤ) + -(j.1 : ℤ) by ring, zpow_add₀ hw0]
    ring
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

end FoldingIdentity

section ResidueEvaluationOfInj

private noncomputable def orthogPhiTCleared (r : ℂ) {N : ℕ} (uRt : Fin N → ℂ)
    (x' : ℕ) (w : ℂ) : ℂ :=
  if _ : 1 ≤ x' ∧ x' ≤ N then
    (uRt ⟨x' - 1, by omega⟩)⁻¹ *
      (∏ n : Fin N with n.1 < x', uRt n ^ 2 * (1 - r ^ 2)) *
      (∏ n : Fin N with x' ≤ n.1, (uRt n ^ 2 - r ^ 2 * w))
  else 0

private noncomputable def orthogMatRCleared (r : ℂ) {N k : ℕ} (uRt : Fin N → ℂ)
    (x' : Fin k → ℕ) (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ z j ^ i.1 * orthogPhiTCleared r uRt (x' i) (z j)

private noncomputable def branchingEig1DAlt (r α : ℂ) {M : ℕ} (vRt : Fin M → ℂ) (w : ℂ) : ℂ :=
  ∏ m : Fin M, ((1 - r ^ 2) / α ^ 2) * (w / (w - vRt m ^ 2))

private noncomputable def poleCoeff (r : ℂ) {N : ℕ} (uRt : Fin N → ℂ) (n : Fin N) : ℂ :=
  (-r ^ 2)⁻¹ * (∏ n' ∈ Finset.univ.erase n, (uRt n' ^ 2 - uRt n ^ 2))⁻¹

private lemma prod_mul_orthogPhiT_eq_cleared (r : ℂ) {N : ℕ} (uRt : Fin N → ℂ)
    (x' : ℕ) {w : ℂ} (hw : ∀ n : Fin N, uRt n ^ 2 - r ^ 2 * w ≠ 0) :
    (∏ n : Fin N, (uRt n ^ 2 - r ^ 2 * w)) * orthogPhiT r uRt x' w =
      orthogPhiTCleared r uRt x' w := by
  rw [orthogPhiT_apply, orthogPhiTCleared]
  split_ifs with h
  · have hlt :
        (∏ s ∈ Finset.Icc 1 x',
          (padFin uRt s ^ 2 * (1 - r ^ 2)) / (padFin uRt s ^ 2 - r ^ 2 * w)) =
        ∏ n : Fin N with n.1 < x', (uRt n ^ 2 * (1 - r ^ 2)) / (uRt n ^ 2 - r ^ 2 * w) :=
      (Finset.prod_bij (fun n _ ↦ n.1 + 1)
        (fun n hn ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by simpa using hn⟩)
        (fun _ _ _ _ hab ↦ Fin.ext (by omega))
        (fun s hs ↦ have := Finset.mem_Icc.mp hs;
          ⟨⟨s - 1, by omega⟩, by simp; omega, by simp; omega⟩)
        (fun _ _ ↦ by simp)).symm
    have hsplit :
        (∏ n : Fin N, (uRt n ^ 2 - r ^ 2 * w)) =
        (∏ n : Fin N with n.1 < x', (uRt n ^ 2 - r ^ 2 * w)) *
          (∏ n : Fin N with x' ≤ n.1, (uRt n ^ 2 - r ^ 2 * w)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun n : Fin N ↦ n.1 < x')]
      congr 2; ext n; simp [not_lt]
    have hcancel :
        (∏ n : Fin N with n.1 < x', (uRt n ^ 2 - r ^ 2 * w)) *
          (∏ n : Fin N with n.1 < x', (uRt n ^ 2 * (1 - r ^ 2)) / (uRt n ^ 2 - r ^ 2 * w)) =
        ∏ n : Fin N with n.1 < x', uRt n ^ 2 * (1 - r ^ 2) :=
      Finset.prod_mul_distrib.symm.trans <| Finset.prod_congr rfl fun n _ ↦
        mul_div_cancel₀ _ (hw n)
    rw [hlt, hsplit]
    linear_combination
      (uRt ⟨x' - 1, by omega⟩)⁻¹ * (∏ n : Fin N with x' ≤ n.1, (uRt n ^ 2 - r ^ 2 * w)) * hcancel
  · simp

private lemma prod_det_orthogMatR_eq_cleared (r : ℂ) {N k : ℕ} (uRt : Fin N → ℂ)
    (x' : Fin k → ℕ) {z : Fin k → ℂ} (hz : ∀ j (n : Fin N), uRt n ^ 2 - r ^ 2 * z j ≠ 0) :
    (∏ j : Fin k, ∏ n : Fin N, (uRt n ^ 2 - r ^ 2 * z j)) * (orthogMatR r uRt x' z).det =
      (orthogMatRCleared r uRt x' z).det := by
  rw [← Matrix.det_mul_row]; congr 1; ext i j
  simp only [orthogMatR_apply, orthogMatRCleared, Matrix.of_apply, zpow_natCast]
  rw [mul_left_comm, prod_mul_orthogPhiT_eq_cleared r uRt (x' i) (hz j)]

private lemma analyticAt_orthogPhi (r : ℂ) (uRt : ℕ → ℂ) (x : ℕ) (w : ℂ) :
    AnalyticAt ℂ (orthogPhi r uRt x) w := by
  rw [orthogPhi_def]; simp_rw [div_eq_mul_inv]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ ↦
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul analyticAt_const)

private lemma analyticAt_orthogPhiTCleared (r : ℂ) {N : ℕ} (uRt : Fin N → ℂ) (x' : ℕ) (w : ℂ) :
    AnalyticAt ℂ (orthogPhiTCleared r uRt x') w := by
  change AnalyticAt ℂ (fun z ↦ if _ : 1 ≤ x' ∧ x' ≤ N then
    (uRt ⟨x' - 1, by omega⟩)⁻¹ * (∏ n : Fin N with n.1 < x', uRt n ^ 2 * (1 - r ^ 2)) *
      (∏ n : Fin N with x' ≤ n.1, (uRt n ^ 2 - r ^ 2 * z)) else 0) w
  split_ifs
  · exact (analyticAt_const.mul analyticAt_const).mul
      (Finset.analyticAt_fun_prod _ fun _ _ ↦
        analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  · exact analyticAt_const

private lemma normIntegral_div_poleProd {M N : ℕ} {r : ℂ} (hr0 : r ≠ 0)
    {uRt : Fin N → ℂ} (hu : ∀ n : Fin N, uRt n ≠ 0)
    (hu_inj : Function.Injective fun n : Fin N ↦ uRt n ^ 2)
    {vRt : Fin M → ℂ} (hv : ∀ m : Fin M, vRt m ≠ 0)
    (huv : ∀ (n : Fin N) (m : Fin M), (uRt n / vRt m) ^ 2 - r ^ 2 ≠ 0)
    {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hw0 : Cycle.windingNumber 0 C = 0)
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber (uRt n ^ 2 / r ^ 2) C = 1)
    (hCv : ∀ m : Fin M, vRt m ^ 2 ∉ Cycle.trace C)
    (hwv : ∀ m : Fin M, Cycle.windingNumber (vRt m ^ 2) C = 0)
    {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g
      (Set.univ \ ((insert (0 : ℂ) (Finset.univ.image fun m : Fin M ↦ vRt m ^ 2) : Finset ℂ) :
        Set ℂ)))
    (hg_mero : ∀ s ∈ insert (0 : ℂ) (Finset.univ.image fun m : Fin M ↦ vRt m ^ 2),
      MeromorphicAt g s) :
    normIntegral C (fun w ↦ g w / ∏ n : Fin N, (uRt n ^ 2 - r ^ 2 * w)) =
      ∑ n : Fin N, poleCoeff r uRt n * g (uRt n ^ 2 / r ^ 2) := by
  classical
  let S_bad : Finset ℂ := insert 0 (Finset.univ.image fun m : Fin M ↦ vRt m ^ 2)
  let S_poles : Finset ℂ := Finset.univ.image fun n : Fin N ↦ uRt n ^ 2 / r ^ 2
  let S : Finset ℂ := S_bad ∪ S_poles
  let D (w : ℂ) : ℂ := ∏ n : Fin N, (uRt n ^ 2 - r ^ 2 * w)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hpole_not_bad (n : Fin N) : uRt n ^ 2 / r ^ 2 ∉ S_bad := by
    simp only [S_bad, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    refine ⟨div_ne_zero (pow_ne_zero 2 (hu n)) hr2, fun m hmv ↦ huv n m ?_⟩
    have h1 : uRt n ^ 2 = r ^ 2 * vRt m ^ 2 := by
      have := (div_eq_iff hr2).mp hmv.symm; linear_combination this
    rw [div_pow, h1, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hv m)), sub_self]
  have hdisj : Disjoint S_bad S_poles := Finset.disjoint_right.mpr fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨n, _, rfl⟩; exact hpole_not_bad n
  have hD_an (z : ℂ) : AnalyticAt ℂ D z :=
    Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hopen_bad : IsOpen (Set.univ \ (S_bad : Set ℂ)) :=
    isOpen_univ.sdiff S_bad.finite_toSet.isClosed
  have hdiff_f : DifferentiableOn ℂ (fun w ↦ g w / D w) (Set.univ \ (S : Set ℂ)) := fun w hw ↦ by
    have hg_at := (hg_diff.analyticAt (hopen_bad.mem_nhds
      ⟨trivial, fun h ↦ hw.2 (Finset.mem_union_left _ h)⟩)).differentiableAt
    have hD_ne : D w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ h0 ↦ hw.2 <|
      Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨n, Finset.mem_univ _,
        (div_eq_iff hr2).mpr (by linear_combination h0)⟩
    exact (hg_at.div (hD_an w).differentiableAt hD_ne).differentiableWithinAt
  have hmero_f : ∀ s ∈ S, s ∈ Set.univ → MeromorphicAt (fun w ↦ g w / D w) s := fun s hs _ ↦ by
    have hgs : MeromorphicAt g s := by
      rcases Finset.mem_union.mp hs with hsb | hsp
      · exact hg_mero s hsb
      · exact (hg_diff.analyticAt (hopen_bad.mem_nhds
          ⟨trivial, fun h ↦ Finset.disjoint_left.mp hdisj h hsp⟩)).meromorphicAt
    exact hgs.fun_div (hD_an s).meromorphicAt
  have hoff : ∀ s ∈ S, s ∉ Cycle.trace C := fun s hs ↦ by
    rcases Finset.mem_union.mp hs with hsb | hsp
    · rcases Finset.mem_insert.mp hsb with rfl | hmv
      · exact hC0
      · rcases Finset.mem_image.mp hmv with ⟨m, _, rfl⟩; exact hCv m
    · rcases Finset.mem_image.mp hsp with ⟨n, _, rfl⟩; exact hCu n
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [normIntegral_apply, Cycle.classicalResidueTheorem_nullHomologous isOpen_univ hdiff_f hmero_f
    (Cycle.isIn_iff.mpr (Set.subset_univ _)) hoff (Cycle.isNullHomologous_univ C),
    inv_mul_cancel_left₀ h2piI, Finset.sum_union hdisj]
  have hsum_bad : ∑ s ∈ S_bad, Cycle.windingNumber s C * residue (fun w ↦ g w / D w) s = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hmv
      · rw [hw0, zero_mul]
      · rcases Finset.mem_image.mp hmv with ⟨m, _, rfl⟩; rw [hwv m, zero_mul]
  rw [hsum_bad, zero_add,
    Finset.sum_image (s := (Finset.univ : Finset (Fin N)))
      fun a _ b _ hab ↦ hu_inj ((div_left_inj₀ hr2).mp hab)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hwu n, one_mul]
  let p := uRt n ^ 2 / r ^ 2
  let Q (w : ℂ) : ℂ := (-r ^ 2) * ∏ n' ∈ Finset.univ.erase n, (uRt n' ^ 2 - r ^ 2 * w)
  have hQ_an : AnalyticAt ℂ Q p := analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun _ _ ↦
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  have hQ_val : Q p = (-r ^ 2) * ∏ n' ∈ Finset.univ.erase n, (uRt n' ^ 2 - uRt n ^ 2) := by
    dsimp [Q, p]; congr 1
    exact Finset.prod_congr rfl fun n' _ ↦ by rw [mul_div_cancel₀ _ hr2]
  have hQ_ne : Q p ≠ 0 := by
    rw [hQ_val]
    exact mul_ne_zero (neg_ne_zero.mpr hr2) (Finset.prod_ne_zero_iff.mpr fun n' hn' h0 ↦
      (Finset.mem_erase.mp hn').1 (hu_inj (sub_eq_zero.mp h0)))
  have hg_an : AnalyticAt ℂ g p :=
    hg_diff.analyticAt (hopen_bad.mem_nhds ⟨trivial, hpole_not_bad n⟩)
  have hcongr : (fun w ↦ g w / D w) =ᶠ[𝓝[≠] p] fun w ↦ (g w / Q w) / (w - p) ^ (0 + 1) :=
    Filter.Eventually.of_forall fun w ↦ by
      have hDw : D w = Q w * (w - p) := by
        dsimp [D, Q, p]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
          show uRt n ^ 2 - r ^ 2 * w = (-r ^ 2) * (w - uRt n ^ 2 / r ^ 2) by
            field_simp [hr2]; ring]
        ring
      dsimp only
      rw [zero_add, pow_one, hDw, div_div]
  rw [residue_congr_nhdsNE hcongr,
    residue_div_sub_pow_of_analyticAt (g := fun w ↦ g w / Q w) (hg_an.div hQ_an hQ_ne) 0,
    iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hQ_val, poleCoeff,
    div_eq_inv_mul, mul_inv]

private lemma multiNormIntegral_sum_prod_div_poleProd {ι : Type*} {M N k : ℕ} {r : ℂ}
    (hr0 : r ≠ 0) {uRt : Fin N → ℂ} (hu : ∀ n : Fin N, uRt n ≠ 0)
    (hu_inj : Function.Injective fun n : Fin N ↦ uRt n ^ 2)
    {vRt : Fin M → ℂ} (hv : ∀ m : Fin M, vRt m ≠ 0)
    (huv : ∀ (n : Fin N) (m : Fin M), (uRt n / vRt m) ^ 2 - r ^ 2 ≠ 0)
    {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hw0 : Cycle.windingNumber 0 C = 0)
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber (uRt n ^ 2 / r ^ 2) C = 1)
    (hCv : ∀ m : Fin M, vRt m ^ 2 ∉ Cycle.trace C)
    (hwv : ∀ m : Fin M, Cycle.windingNumber (vRt m ^ 2) C = 0)
    (S : Finset ι) (c : ι → ℂ) (a : ι → Fin k → ℂ → ℂ)
    (ha_diff : ∀ s ∈ S, ∀ j, DifferentiableOn ℂ (a s j)
      (Set.univ \ ((insert (0 : ℂ) (Finset.univ.image fun m : Fin M ↦ vRt m ^ 2) : Finset ℂ) :
        Set ℂ)))
    (ha_mero : ∀ s ∈ S, ∀ j, ∀ z ∈ insert (0 : ℂ) (Finset.univ.image fun m : Fin M ↦ vRt m ^ 2),
      MeromorphicAt (a s j) z) :
    multiNormIntegral C k (fun z ↦
        (∑ s ∈ S, c s * ∏ j : Fin k, a s j (z j)) /
          ∏ j : Fin k, ∏ n : Fin N, (uRt n ^ 2 - r ^ 2 * z j)) =
      ∑ ν : Fin k → Fin N, (∏ j : Fin k, poleCoeff r uRt (ν j)) *
        ∑ s ∈ S, c s * ∏ j : Fin k, a s j (uRt (ν j) ^ 2 / r ^ 2) := by
  let D (w : ℂ) : ℂ := ∏ n : Fin N, (uRt n ^ 2 - r ^ 2 * w)
  have hD_ne : ∀ w ∈ Cycle.trace C, D w ≠ 0 := fun w hw ↦
    Finset.prod_ne_zero_iff.mpr fun n _ h0 ↦ hCu n <|
      (by rw [eq_div_iff (pow_ne_zero 2 hr0)]; linear_combination -h0 :
        w = uRt n ^ 2 / r ^ 2) ▸ hw
  have hD_cont : ContinuousOn D (Cycle.trace C) :=
    continuousOn_finsetProd _ fun _ _ ↦
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  have ha_cont (s) (hs : s ∈ S) (j) : ContinuousOn (fun w ↦ a s j w / D w) (Cycle.trace C) :=
    ((ha_diff s hs j).continuousOn.mono fun z hz ↦ ⟨trivial, fun hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hmv
      · exact hC0 hz
      · rcases Finset.mem_image.mp hmv with ⟨m, _, rfl⟩; exact hCv m hz⟩).div hD_cont hD_ne
  rw [multiNormIntegral_congr C (g := fun z ↦ ∑ s ∈ S, c s * ∏ j : Fin k, (a s j (z j) / D (z j)))
      fun z _ ↦ by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [mul_div_assoc, Finset.prod_div_distrib],
    multiNormIntegral_sum_prod C k S c (fun s j w ↦ a s j w / D w) ha_cont]
  have hres (s) (hs : s ∈ S) (j : Fin k) :
      normIntegral C (fun w ↦ a s j w / D w) =
        ∑ n : Fin N, poleCoeff r uRt n * a s j (uRt n ^ 2 / r ^ 2) :=
    normIntegral_div_poleProd hr0 hu hu_inj hv huv hC0 hw0 hCu hwu hCv hwv
      (ha_diff s hs j) (ha_mero s hs j)
  trans ∑ s ∈ S, c s * ∏ j : Fin k, ∑ n : Fin N, poleCoeff r uRt n * a s j (uRt n ^ 2 / r ^ 2)
  · exact Finset.sum_congr rfl fun s hs ↦ by
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ hres s hs j
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def leftDetFactor (r α : ℂ) {k : ℕ} (z : Fin k → ℂ) : ℂ :=
  match k with
  | 0 => 1
  | m + 1 =>
      (-(1 - r ^ 2) / α ^ 2) ^ (m + 1).choose 2 * (vandermondeDet z)⁻¹ *
        ∏ j : Fin (m + 1),
          z j ^ (m : ℤ) * (r * Complex.sqrt (z j) / α) * ((r ^ 2 - 1) / r ^ 2)

private lemma leftDetFactor_ne_zero {k : ℕ} {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (hα : α ≠ 0) {z : Fin k → ℂ} (hz : ∀ j, z j ≠ 0) (hz_inj : Function.Injective z) :
    leftDetFactor r α z ≠ 0 := by
  cases k with
  | zero => simp [leftDetFactor]
  | succ m =>
      have hr1' : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hr1 (by linear_combination -h)
      have hvan : vandermondeDet z ≠ 0 := vandermondeDet_def z ▸ Finset.prod_ne_zero_iff.mpr
        fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hj ↦ sub_ne_zero.mpr fun h ↦
          (Finset.mem_Ioi.mp hj).ne' (hz_inj h)
      have hzRt (j : Fin (m + 1)) : Complex.sqrt (z j) ≠ 0 := fun h ↦
        hz j (by rw [← Complex.sq_sqrt (z j), h]; simp)
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hr1)
        (pow_ne_zero 2 hα))) (inv_ne_zero hvan)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hz j))
        (div_ne_zero (mul_ne_zero hr0 (hzRt j)) hα)) (div_ne_zero hr1' (pow_ne_zero 2 hr0))

private lemma partitionFFinite_eq_leftDetFactor_mul_det {N k : ℕ} {r α : ℂ}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → ℂ} (hu : ∀ n : Fin N, uRt n ≠ 0)
    {z : Fin k → ℂ} (hz : ∀ j, z j ≠ 0) (hz_inj : Function.Injective z)
    {w : Fin k → ℕ} (hw : IsBoundedPos N w) :
    partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) w =
      leftDetFactor r α z * (orthogMatL r (padFin uRt) w z).det := by
  cases k with
  | zero =>
      simp [leftDetFactor, partitionFFinite_def, rectPartition_zero,
        show posIndicator N w = fun _ ↦ false from funext fun _ ↦ by simp]
  | succ m =>
      have hu_eq : ∀ j : Fin N, uRt j = padFin uRt (j.1 + 1) := fun j ↦ (padFin_succ uRt j).symm
      have hwB := (isBoundedPos_iff N w).mp hw
      have hF : partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) w =
          partitionF r α (padFin uRt) (fun j ↦ Complex.sqrt (z j)) w := by
        conv_lhs => rw [show uRt = fun j : Fin N ↦ padFin uRt (j.1 + 1) from funext hu_eq]
        exact partitionF_eq_partitionFFinite_of_le r α (padFin uRt) _ w
          (Finset.sup_le fun i _ ↦ hwB.2 i)
      let zRt (j : Fin (m + 1)) := Complex.sqrt (z j)
      have hzRt_sq (j) : zRt j ^ 2 = z j := Complex.sq_sqrt (z j)
      have hzRt (j) : zRt j ≠ 0 := fun h ↦ hz j (by rw [← hzRt_sq j, h]; simp)
      have hr1' : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hr1 (by linear_combination -h)
      rw [hF, partitionF_eq_formulaFDet hr1 hr0 hα (fun n _ ↦ padFin_ne_zero hu n) hzRt
        (by simpa only [hzRt_sq] using hz_inj) ((isStrictPos_iff w).mpr hwB.1), formulaFDet_def]
      simp_rw [hzRt_sq]
      let cL (j : Fin (m + 1)) := z j ^ (m : ℤ) * (r * zRt j / α) * ((r ^ 2 - 1) / r ^ 2)
      have hdetL : (Matrix.of fun i j : Fin (m + 1) ↦ z j ^ (m + 1 - 1 - i.1) *
            phiF r α (padFin uRt) (zRt j) (w i)).det =
          (∏ j, cL j) * (orthogMatL r (padFin uRt) w z).det := by
        rw [← Matrix.det_mul_row cL]; congr 1; ext i j
        simp only [Matrix.of_apply, orthogMatL_apply, cL, phiF_def, orthogPhi_apply, hzRt_sq,
          ← zpow_natCast, show ((m + 1 - 1 - i.1 : ℕ) : ℤ) = (m : ℤ) + -(i.1 : ℤ) by
            have := i.2; omega, zpow_add₀ (hz j), ← mul_assoc]
        congr 1; field_simp [hr0, hr1', hα, padFin_ne_zero hu (w i)]
      rw [hdetL, leftDetFactor]; ring

/-- **Proposition 2.6** (`thm:G-formula-integral`, `main.tex`,
lines 662-682) for injective spectral squares `j ↦ uRt j ^ 2`. -/
theorem partitionG_eq_prop26_integral_of_inj {M N k : ℕ} {r α : ℂ}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → ℂ} (hu : ∀ n : Fin N, uRt n ≠ 0)
    (hu_inj : Function.Injective fun n : Fin N ↦ uRt n ^ 2)
    {vRt : Fin M → ℂ} (hv : ∀ m : Fin M, vRt m ≠ 0)
    (huv : ∀ (n : Fin N) (m : Fin M), (uRt n / vRt m) ^ 2 - r ^ 2 ≠ 0)
    {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hw0 : Cycle.windingNumber 0 C = 0)
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber (uRt n ^ 2 / r ^ 2) C = 1)
    (hCv : ∀ m : Fin M, vRt m ^ 2 ∉ Cycle.trace C)
    (hwv : ∀ m : Fin M, Cycle.windingNumber (vRt m ^ 2) C = 0)
    {x y : Fin k → ℕ} (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) :
    partitionG r α uRt vRt x y =
      (k.factorial : ℂ)⁻¹ * multiNormIntegral C k (fun z ↦
        orthogCk k r α * orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x *
          partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) y *
          branchingEigenvalue r α vRt z) := by
  classical
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hu_eq : ∀ j : Fin N, uRt j = padFin uRt (j.1 + 1) := fun j ↦ (padFin_succ uRt j).symm
  have hyB := (isBoundedPos_iff N y).mp hy
  let S_bad : Finset ℂ := insert 0 (Finset.univ.image fun m : Fin M ↦ vRt m ^ 2)
  let D (w : ℂ) : ℂ := ∏ n : Fin N, (uRt n ^ 2 - r ^ 2 * w)
  have hD_ne_trace : ∀ w ∈ Cycle.trace C, D w ≠ 0 := fun w hw ↦
    Finset.prod_ne_zero_iff.mpr fun n _ h0 ↦ hCu n <|
      (by rw [eq_div_iff hr2]; linear_combination -h0 : w = uRt n ^ 2 / r ^ 2) ▸ hw
  have hD_cont : ContinuousOn D (Cycle.trace C) :=
    continuousOn_finsetProd _ fun _ _ ↦
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  let aL (w : Fin k → ℕ) (a : Fin k) (z : ℂ) : ℂ :=
    (r ^ 2 / (r ^ 2 - 1)) * z ^ (-(a.1 : ℤ)) * orthogPhi r (padFin uRt) (w a) z
  let aR (b : Fin k) (z : ℂ) : ℂ := z ^ b.1 * orthogPhiTCleared r uRt (x b) z
  have hdiff_aL (w) (a) : DifferentiableOn ℂ (aL w a) (Set.univ \ (S_bad : Set ℂ)) := fun z hz ↦
    (((differentiableAt_const _).mul (differentiableAt_id.zpow (Or.inl fun h ↦
      hz.2 (Finset.mem_insert.mpr (Or.inl h))))).mul
      (analyticAt_orthogPhi r (padFin uRt) (w a) z).differentiableAt).differentiableWithinAt
  have hmero_aL (w) (a) (s : ℂ) : MeromorphicAt (aL w a) s :=
    (analyticAt_const.meromorphicAt.mul ((MeromorphicAt.id s).zpow _)).mul
      (analyticAt_orthogPhi r (padFin uRt) (w a) s).meromorphicAt
  have hdiff_aR (b) : DifferentiableOn ℂ (aR b) (Set.univ \ (S_bad : Set ℂ)) := fun z _ ↦
    ((differentiableAt_id.pow b.1).mul
      (analyticAt_orthogPhiTCleared r uRt (x b) z).differentiableAt).differentiableWithinAt
  have hmero_aR (b) (s : ℂ) : MeromorphicAt (aR b) s :=
    ((analyticAt_id.pow b.1).mul (analyticAt_orthogPhiTCleared r uRt (x b) s)).meromorphicAt
  have hdiff_Λ : DifferentiableOn ℂ (branchingEig1DAlt r α vRt) (Set.univ \ (S_bad : Set ℂ)) :=
    fun z hz ↦ (DifferentiableAt.fun_finsetProd fun m _ ↦
      (differentiableAt_const ((1 - r ^ 2) / α ^ 2)).fun_mul
        (differentiableAt_fun_id.fun_div
          (differentiableAt_fun_id.fun_sub (differentiableAt_const (vRt m ^ 2)))
          fun h0 ↦ hz.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨m, Finset.mem_univ _, (sub_eq_zero.mp h0).symm⟩)))).differentiableWithinAt
  have hmero_Λ (s : ℂ) : MeromorphicAt (branchingEig1DAlt r α vRt) s :=
    MeromorphicAt.fun_prod fun _ _ ↦ analyticAt_const.meromorphicAt.mul
      (analyticAt_id.meromorphicAt.fun_div (analyticAt_id.sub analyticAt_const).meromorphicAt)
  let F1 (z : Fin k → ℂ) : ℂ :=
    (orthogMatL r (padFin uRt) y z).det * (orthogMatRCleared r uRt x z).det *
      ∏ j : Fin k, branchingEig1DAlt r α vRt (z j)
  let F2 (z : Fin k → ℂ) : ℂ :=
    ∑ w ∈ boundedPosFinset k N,
      partitionG r α uRt vRt w y *
        ((orthogMatL r (padFin uRt) w z).det * (orthogMatRCleared r uRt x z).det)
  let U : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) := Finset.univ
  let W := boundedPosFinset k N ×ˢ U
  have hF1_sep (z : Fin k → ℂ) :
      F1 z = ∑ p ∈ U, ((p.1.sign : ℂ) * (p.2.sign : ℂ)) *
        ∏ j : Fin k, (aL y (p.1 j) (z j) * aR (p.2 j) (z j) *
          branchingEig1DAlt r α vRt (z j)) := by
    rw [show F1 z = _ from det_mul_det_eq_sum_prod _ _ _]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg _ <| Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [orthogMatL_apply, orthogMatRCleared, Matrix.of_apply, aL, aR]
  have hF2_sep (z : Fin k → ℂ) :
      F2 z = ∑ s ∈ W, (partitionG r α uRt vRt s.1 y * ((s.2.1.sign : ℂ) * (s.2.2.sign : ℂ))) *
        ∏ j : Fin k, (aL s.1 (s.2.1 j) (z j) * aR (s.2.2 j) (z j)) := by
    dsimp only [F2, W]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hd := det_mul_det_eq_sum_prod (orthogMatL r (padFin uRt) w z)
      (orthogMatRCleared r uRt x z) (fun _ ↦ 1)
    simp only [Finset.prod_const_one, mul_one] at hd
    rw [hd, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by
      simp only [orthogMatL_apply, orthogMatRCleared, Matrix.of_apply, aL, aR]; ring
  have hF1_int :
      multiNormIntegral C k (fun z ↦ F1 z / ∏ j : Fin k, D (z j)) =
      ∑ ν : Fin k → Fin N, (∏ j : Fin k, poleCoeff r uRt (ν j)) *
        F1 (fun j ↦ uRt (ν j) ^ 2 / r ^ 2) := by
    simp_rw [hF1_sep]
    exact multiNormIntegral_sum_prod_div_poleProd hr0 hu hu_inj hv huv hC0 hw0 hCu hwu hCv hwv
      U _ (fun p j w ↦ aL y (p.1 j) w * aR (p.2 j) w * branchingEig1DAlt r α vRt w)
      (fun p _ j ↦ ((hdiff_aL y (p.1 j)).mul (hdiff_aR (p.2 j))).mul hdiff_Λ)
      (fun p _ j z _ ↦ ((hmero_aL y (p.1 j) z).mul (hmero_aR (p.2 j) z)).mul (hmero_Λ z))
  have hF2_int :
      multiNormIntegral C k (fun z ↦ F2 z / ∏ j : Fin k, D (z j)) =
      ∑ ν : Fin k → Fin N, (∏ j : Fin k, poleCoeff r uRt (ν j)) *
        F2 (fun j ↦ uRt (ν j) ^ 2 / r ^ 2) := by
    simp_rw [hF2_sep]
    exact multiNormIntegral_sum_prod_div_poleProd hr0 hu hu_inj hv huv hC0 hw0 hCu hwu hCv hwv
      W _ (fun s j w ↦ aL s.1 (s.2.1 j) w * aR (s.2.2 j) w)
      (fun s _ j ↦ (hdiff_aL s.1 (s.2.1 j)).mul (hdiff_aR (s.2.2 j)))
      (fun s _ j z _ ↦ (hmero_aL s.1 (s.2.1 j) z).mul (hmero_aR (s.2.2 j) z))
  have hF_eq_at_poles (ν : Fin k → Fin N) :
      F1 (fun j ↦ uRt (ν j) ^ 2 / r ^ 2) = F2 (fun j ↦ uRt (ν j) ^ 2 / r ^ 2) := by
    let zν : Fin k → ℂ := fun j ↦ uRt (ν j) ^ 2 / r ^ 2
    change F1 zν = F2 zν
    by_cases hν : Function.Injective ν
    · have hzν0 (j) : zν j ≠ 0 := div_ne_zero (pow_ne_zero 2 (hu (ν j))) hr2
      have hzν_inj : Function.Injective zν := fun a b hab ↦
        hν (hu_inj ((div_left_inj₀ hr2).mp hab))
      let zRt (j : Fin k) : ℂ := Complex.sqrt (zν j)
      have hzRt_sq (j) : zRt j ^ 2 = zν j := Complex.sq_sqrt (zν j)
      have hzRt0 (j) : zRt j ≠ 0 := fun h ↦ hzν0 j (by rw [← hzRt_sq j, h]; simp)
      have hvz (m : Fin M) (a : Fin k) : 1 - (vRt m / zRt a) ^ 2 ≠ 0 := fun h0 ↦ by
        rw [div_pow, hzRt_sq] at h0
        have h1 : vRt m ^ 2 = zν a := (div_eq_one_iff_eq (hzν0 a)).mp (by linear_combination -h0)
        have h2 : uRt (ν a) ^ 2 = r ^ 2 * vRt m ^ 2 := by
          have := (div_eq_iff hr2).mp h1.symm; linear_combination this
        exact huv (ν a) m (by rw [div_pow, h2, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hv m)),
          sub_self])
      have hbr := branching_rule_F_finite_at_poles hr1 hr0 hα uRt zRt vRt hu hzRt0 hv
        (by simpa only [hzRt_sq] using hzν_inj) (fun a ↦ ⟨ν a, hzRt_sq a⟩) hvz huv y hy
      have hΛ_eq :
          (∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) =
          ∏ j : Fin k, branchingEig1DAlt r α vRt (zν j) := by
        trans branchingEigenvalue r α vRt zν
        · rw [branchingEigenvalue_apply]
          exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun a _ ↦ by
            rw [div_pow, hzRt_sq]
        · rw [branchingEigenvalue_eq_prod_1D]
          exact Finset.prod_congr rfl fun j _ ↦ branchingEigenvalue1D_eq_z_div r α vRt (hzν0 j)
      rw [hΛ_eq] at hbr
      have hLHS :
          (∑ w ∈ boundedPosFinset k N,
            partitionFFinite r α uRt zRt w * partitionG r α uRt vRt w y) =
          leftDetFactor r α zν * ∑ w ∈ boundedPosFinset k N,
            partitionG r α uRt vRt w y * (orthogMatL r (padFin uRt) w zν).det := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [partitionFFinite_eq_leftDetFactor_mul_det hr1 hr0 hα hu hzν0 hzν_inj
          ((mem_boundedPosFinset k N w).mp hw)]; ring
      have hRHS :
          (∏ j : Fin k, branchingEig1DAlt r α vRt (zν j)) * partitionFFinite r α uRt zRt y =
          leftDetFactor r α zν * ((orthogMatL r (padFin uRt) y zν).det *
            ∏ j : Fin k, branchingEig1DAlt r α vRt (zν j)) := by
        rw [partitionFFinite_eq_leftDetFactor_mul_det hr1 hr0 hα hu hzν0 hzν_inj hy]; ring
      rw [hLHS, hRHS] at hbr
      have hdet_eq := mul_left_cancel₀ (leftDetFactor_ne_zero hr1 hr0 hα hzν0 hzν_inj) hbr
      dsimp only [F1, F2]
      calc (orthogMatL r (padFin uRt) y zν).det * (orthogMatRCleared r uRt x zν).det *
              ∏ j : Fin k, branchingEig1DAlt r α vRt (zν j)
          = ((orthogMatL r (padFin uRt) y zν).det *
              ∏ j : Fin k, branchingEig1DAlt r α vRt (zν j)) *
              (orthogMatRCleared r uRt x zν).det := by ring
        _ = (∑ w ∈ boundedPosFinset k N,
              partitionG r α uRt vRt w y * (orthogMatL r (padFin uRt) w zν).det) *
              (orthogMatRCleared r uRt x zν).det := by rw [← hdet_eq]
        _ = ∑ w ∈ boundedPosFinset k N,
              partitionG r α uRt vRt w y *
                ((orthogMatL r (padFin uRt) w zν).det * (orthogMatRCleared r uRt x zν).det) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · obtain ⟨a, b, hab_eq, hab⟩ := Function.not_injective_iff.mp hν
      have hcol (w : Fin k → ℕ) : (orthogMatL r (padFin uRt) w zν).det = 0 :=
        Matrix.det_zero_of_column_eq hab fun i ↦ by simp [zν, hab_eq]
      simp [F1, F2, hcol]
  have hint_eq :
      multiNormIntegral C k (fun z ↦ F1 z / ∏ j : Fin k, D (z j)) =
      multiNormIntegral C k (fun z ↦ F2 z / ∏ j : Fin k, D (z j)) := by
    rw [hF1_int, hF2_int]; exact Finset.sum_congr rfl fun ν _ ↦ by rw [hF_eq_at_poles ν]
  have hF1_orig :
      multiNormIntegral C k (fun z ↦ F1 z / ∏ j : Fin k, D (z j)) =
      multiNormIntegral C k (fun z ↦
        orthogCk k r α * orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x *
          partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) y *
          branchingEigenvalue r α vRt z) := by
    refine multiNormIntegral_congr C fun z hz ↦ ?_
    have hz0 (c : Fin k) : z c ≠ 0 := fun h ↦ hC0 (h ▸ hz c)
    have hzu (c : Fin k) (n : Fin N) : uRt n ^ 2 - r ^ 2 * z c ≠ 0 := fun h0 ↦
      hCu n <| (by rw [eq_div_iff hr2]; linear_combination -h0 : z c = uRt n ^ 2 / r ^ 2) ▸ hz c
    have hDz : (∏ j : Fin k, D (z j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
      hD_ne_trace (z j) (hz j)
    have hF_y : partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) y =
        partitionF r α (padFin uRt) (fun j ↦ Complex.sqrt (z j)) y := by
      conv_lhs => rw [show uRt = fun j : Fin N ↦ padFin uRt (j.1 + 1) from funext hu_eq]
      exact partitionF_eq_partitionFFinite_of_le r α (padFin uRt) _ y
        (Finset.sup_le fun i _ ↦ hyB.2 i)
    have horth := orthogonality_integrand hr1 hr0 hα (padFin uRt) uRt hu_eq
      (fun n _ ↦ padFin_ne_zero hu n) ((isStrictPos_iff y).mpr hyB.1) hx hz0 hzu
    have hΛ : (∏ j : Fin k, branchingEig1DAlt r α vRt (z j)) = branchingEigenvalue r α vRt z := by
      rw [branchingEigenvalue_eq_prod_1D]
      exact Finset.prod_congr rfl fun j _ ↦ (branchingEigenvalue1D_eq_z_div r α vRt (hz0 j)).symm
    dsimp only [F1]
    rw [← prod_det_orthogMatR_eq_cleared r uRt x hzu, hΛ, hF_y,
      show orthogCk k r α * orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x *
          partitionF r α (padFin uRt) (fun j ↦ Complex.sqrt (z j)) y =
        orthogCk k r α * orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionF r α (padFin uRt) (fun j ↦ Complex.sqrt (z j)) y *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x by ring,
      horth]
    change ((orthogMatL r (padFin uRt) y z).det *
        ((∏ j : Fin k, D (z j)) * (orthogMatR r uRt x z).det) *
        branchingEigenvalue r α vRt z) / (∏ j : Fin k, D (z j)) = _
    field_simp [hDz]
  have hcont_aLR (w : Fin k → ℕ) (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) (j : Fin k) :
      ContinuousOn (fun z ↦ aL w (p.1 j) z * aR (p.2 j) z / D z) (Cycle.trace C) :=
    (((hdiff_aL w (p.1 j)).mul (hdiff_aR (p.2 j))).continuousOn.mono fun z hz ↦
      ⟨trivial, fun hm ↦ by
        rcases Finset.mem_insert.mp hm with rfl | hmv
        · exact hC0 hz
        · rcases Finset.mem_image.mp hmv with ⟨m, _, rfl⟩; exact hCv m hz⟩).div hD_cont hD_ne_trace
  have hF2_eval :
      (k.factorial : ℂ)⁻¹ * multiNormIntegral C k (fun z ↦ F2 z / ∏ j : Fin k, D (z j)) =
      partitionG r α uRt vRt x y := by
    have hsplit_w :
        multiNormIntegral C k (fun z ↦ F2 z / ∏ j : Fin k, D (z j)) =
        ∑ w ∈ boundedPosFinset k N, partitionG r α uRt vRt w y *
          multiNormIntegral C k (fun z ↦
            (orthogMatL r (padFin uRt) w z).det * (orthogMatR r uRt x z).det) := by
      rw [multiNormIntegral_congr C (g := fun z ↦
            ∑ s ∈ W, (partitionG r α uRt vRt s.1 y * ((s.2.1.sign : ℂ) * (s.2.2.sign : ℂ))) *
              ∏ j : Fin k, (aL s.1 (s.2.1 j) (z j) * aR (s.2.2 j) (z j) / D (z j)))
          (fun z _ ↦ by
            rw [hF2_sep z, Finset.sum_div]
            exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_div_assoc, Finset.prod_div_distrib]),
        multiNormIntegral_sum_prod C k W
          (fun s ↦ partitionG r α uRt vRt s.1 y * ((s.2.1.sign : ℂ) * (s.2.2.sign : ℂ)))
          (fun s j z ↦ aL s.1 (s.2.1 j) z * aR (s.2.2 j) z / D z)
          (fun s _ j ↦ hcont_aLR s.1 s.2 j),
        Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp_rw [mul_assoc (partitionG r α uRt vRt w y)]; rw [← Finset.mul_sum]; congr 1
      rw [← multiNormIntegral_sum_prod C k U (fun p ↦ (p.1.sign : ℂ) * (p.2.sign : ℂ))
        (fun p j z ↦ aL w (p.1 j) z * aR (p.2 j) z / D z) (fun p _ j ↦ hcont_aLR w p j)]
      refine multiNormIntegral_congr C fun z hz ↦ ?_
      have hzu (c : Fin k) (n : Fin N) : uRt n ^ 2 - r ^ 2 * z c ≠ 0 := fun h0 ↦
        hCu n <| (by rw [eq_div_iff hr2]; linear_combination -h0 : z c = uRt n ^ 2 / r ^ 2) ▸ hz c
      have hDz : (∏ j : Fin k, D (z j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
        hD_ne_trace (z j) (hz j)
      have hd := det_mul_det_eq_sum_prod (orthogMatL r (padFin uRt) w z)
        (orthogMatRCleared r uRt x z) (fun _ ↦ 1)
      simp only [Finset.prod_const_one, mul_one] at hd
      have hdet_eq :
          (∑ p ∈ U, ((p.1.sign : ℂ) * (p.2.sign : ℂ)) *
            ∏ j : Fin k, (aL w (p.1 j) (z j) * aR (p.2 j) (z j) / D (z j))) =
          ((orthogMatL r (padFin uRt) w z).det * (orthogMatRCleared r uRt x z).det) /
            ∏ j : Fin k, D (z j) := by
        rw [hd, Finset.sum_div]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.prod_div_distrib, mul_div_assoc]
        simp only [orthogMatL_apply, orthogMatRCleared, Matrix.of_apply, aL, aR]
      rw [hdet_eq, ← prod_det_orthogMatR_eq_cleared r uRt x hzu]
      change ((orthogMatL r (padFin uRt) w z).det *
        ((∏ j : Fin k, D (z j)) * (orthogMatR r uRt x z).det)) / (∏ j : Fin k, D (z j)) = _
      field_simp [hDz]
    rw [hsplit_w, Finset.mul_sum]
    have hterm (w : Fin k → ℕ) (hw : w ∈ boundedPosFinset k N) :
        (k.factorial : ℂ)⁻¹ * (partitionG r α uRt vRt w y *
          multiNormIntegral C k (fun z ↦
            (orthogMatL r (padFin uRt) w z).det * (orthogMatR r uRt x z).det)) =
        partitionG r α uRt vRt w y * (if w = x then 1 else 0) := by
      have hwB := (mem_boundedPosFinset k N w).mp hw
      set I : ℂ := multiNormIntegral C k (fun z ↦
        orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionF r α (padFin uRt) (fun j ↦ Complex.sqrt (z j)) w *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x)
      have hrew :
          multiNormIntegral C k (fun z ↦
            (orthogMatL r (padFin uRt) w z).det * (orthogMatR r uRt x z).det) =
          orthogCk k r α * I := by
        rw [← multiNormIntegral_const_mul]
        refine multiNormIntegral_congr C fun z hz ↦ ?_
        simpa only [mul_assoc] using (orthogonality_integrand hr1 hr0 hα (padFin uRt) uRt hu_eq
          (fun n _ ↦ padFin_ne_zero hu n)
          ((isStrictPos_iff w).mpr ((isBoundedPos_iff N w).mp hwB).1)
          hx (fun c h ↦ hC0 (h ▸ hz c)) (fun c n h0 ↦ hCu n <| (by
            rw [eq_div_iff hr2]; linear_combination -h0 : z c = uRt n ^ 2 / r ^ 2) ▸ hz c)).symm
      have horth : (k.factorial : ℂ)⁻¹ * I = (orthogCk k r α)⁻¹ * (if w = x then 1 else 0) :=
        orthogonality_F_FT hr1 hr0 hα (padFin uRt) uRt hu_eq
          (fun n _ ↦ padFin_ne_zero hu n) hC0 hw0 hCu hwu hwB hx
      calc (k.factorial : ℂ)⁻¹ * (partitionG r α uRt vRt w y *
            multiNormIntegral C k (fun z ↦
              (orthogMatL r (padFin uRt) w z).det * (orthogMatR r uRt x z).det))
          = partitionG r α uRt vRt w y * (orthogCk k r α * ((k.factorial : ℂ)⁻¹ * I)) := by
              rw [hrew]; ring
        _ = partitionG r α uRt vRt w y * (if w = x then 1 else 0) := by
              rw [horth, ← mul_assoc (orthogCk k r α),
                mul_inv_cancel₀ (orthogCk_ne_zero k hr1 hα), one_mul]
    rw [Finset.sum_congr rfl hterm]; simp [(mem_boundedPosFinset k N x).mpr hx]
  rw [← hF1_orig, hint_eq, hF2_eval]

end ResidueEvaluationOfInj

section PerturbationAndMainTheorems

private noncomputable def perturbU {N : ℕ} (uRt : Fin N → ℂ) (t : ℝ) (j : Fin N) : ℂ :=
  uRt j + (t : ℂ) * (j.1 : ℂ)

private lemma perturbU_zero {N : ℕ} (uRt : Fin N → ℂ) : perturbU uRt 0 = uRt := by
  ext j; simp [perturbU]

private lemma continuous_perturbU {N : ℕ} (uRt : Fin N → ℂ) (j : Fin N) :
    Continuous (fun t : ℝ ↦ perturbU uRt t j) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private lemma continuousAt_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun t ↦ ∏ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eventually_perturbU_inj {N : ℕ} (uRt : Fin N → ℂ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (fun j : Fin N ↦ perturbU uRt t j ^ 2) := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  have hpair : ∀ i j : Fin N, i ≠ j →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), perturbU uRt t i ^ 2 ≠ perturbU uRt t j ^ 2 := by
    intro i j hij
    let a : ℂ := uRt i ^ 2 - uRt j ^ 2
    let b : ℂ := 2 * (uRt i * (i.1 : ℂ) - uRt j * (j.1 : ℂ))
    let c : ℂ := (i.1 : ℂ) ^ 2 - (j.1 : ℂ) ^ 2
    have hc : c ≠ 0 := by
      have hne : (i.1 : ℝ) ^ 2 - (j.1 : ℝ) ^ 2 ≠ 0 := fun h0 ↦ hij <| Fin.ext <|
        Nat.cast_injective <| (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp
          (sub_eq_zero.mp h0)
      rw [show c = (((i.1 : ℝ) ^ 2 - (j.1 : ℝ) ^ 2 : ℝ) : ℂ) by dsimp [c]; push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr hne
    have hpoly (t : ℝ) :
        perturbU uRt t i ^ 2 - perturbU uRt t j ^ 2 = a + b * (t : ℂ) + c * (t : ℂ) ^ 2 := by
      dsimp [perturbU, a, b, c]; ring
    by_cases ha : a ≠ 0
    · have hcont : ContinuousAt (fun t : ℝ ↦ perturbU uRt t i ^ 2 - perturbU uRt t j ^ 2) 0 :=
        (((continuous_perturbU uRt i).pow 2).sub ((continuous_perturbU uRt j).pow 2)).continuousAt
      exact ((hcont.eventually_ne (by rw [hpoly 0]; simpa using ha)).filter_mono
        nhdsWithin_le_nhds).mono fun _ ht ↦ sub_ne_zero.mp ht
    · push Not at ha
      by_cases hb : b ≠ 0
      · have hcont_bc : ContinuousAt (fun t : ℝ ↦ b + c * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        have hbc : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), b + c * (t : ℂ) ≠ 0 :=
          (hcont_bc.eventually_ne (by simpa using hb)).filter_mono nhdsWithin_le_nhds
        exact (hpos.and hbc).mono fun t ⟨htpos, htbc⟩ ↦ sub_ne_zero.mp (by
          rw [hpoly t, ha, zero_add,
            show b * (t : ℂ) + c * (t : ℂ) ^ 2 = (t : ℂ) * (b + c * (t : ℂ)) by ring]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htpos.ne') htbc)
      · push Not at hb
        exact hpos.mono fun t htpos ↦ sub_ne_zero.mp (by
          rw [hpoly t, ha, hb, zero_mul, zero_add, zero_add]
          exact mul_ne_zero hc (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr htpos.ne')))
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : Fin N × Fin N,
      p.1 ≠ p.2 → perturbU uRt t p.1 ^ 2 ≠ perturbU uRt t p.2 ^ 2 :=
    Filter.eventually_all.mpr fun p ↦ by
      by_cases hne : p.1 ≠ p.2
      · exact (hpair p.1 p.2 hne).mono fun _ ht _ ↦ ht
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hne
  exact hall.mono fun t ht i j hij ↦ by_contra fun hne ↦ ht (i, j) hne hij

private lemma eventually_perturbU_winding {N : ℕ} {r : ℂ} {uRt : Fin N → ℂ}
    {C : Cycle} (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber (uRt n ^ 2 / r ^ 2) C = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ n : Fin N, perturbU uRt t n ^ 2 / r ^ 2 ∉ Cycle.trace C) ∧
        (∀ n : Fin N, Cycle.windingNumber (perturbU uRt t n ^ 2 / r ^ 2) C = 1) := by
  have hsingle (n : Fin N) : ∀ᶠ t in 𝓝 (0 : ℝ),
      perturbU uRt t n ^ 2 / r ^ 2 ∉ Cycle.trace C ∧
        Cycle.windingNumber (perturbU uRt t n ^ 2 / r ^ 2) C = 1 := by
    let f (t : ℝ) : ℂ := perturbU uRt t n ^ 2 / r ^ 2
    have hf_cont : Continuous f := ((continuous_perturbU uRt n).pow 2).div_const _
    have hf0 : f 0 = uRt n ^ 2 / r ^ 2 := by simp [f, perturbU]
    have hnot : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∉ Cycle.trace C :=
      hf_cont.continuousAt.eventually
        ((Cycle.isCompact_trace C).isClosed.isOpen_compl.mem_nhds (hf0 ▸ hCu n))
    have hlc := (Cycle.isLocallyConstant_windingNumber C).eventually_eq ⟨f 0, hf0 ▸ hCu n⟩
    rw [nhds_subtype_eq_comap] at hlc
    have hlc' := hf_cont.continuousAt.eventually (Filter.eventually_comap.mp hlc)
    exact (hnot.and hlc').mono fun t ⟨hnt, hteq⟩ ↦
      ⟨hnt, (hteq ⟨f t, hnt⟩ rfl).trans (by dsimp only; rw [hf0, hwu n])⟩
  exact ((Filter.eventually_all.mpr hsingle).filter_mono nhdsWithin_le_nhds).mono fun t ht ↦
    ⟨fun n ↦ (ht n).1, fun n ↦ (ht n).2⟩

private lemma continuousAt_lMatrix_entry {r α v : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0)
    {u : ℝ → ℂ} (hu_cont : ContinuousAt u 0) (huv : (u 0 / v) ^ 2 - r ^ 2 ≠ 0)
    (o i : Bool × Bool) :
    ContinuousAt (fun t : ℝ ↦ lMatrix r α (u t / v) o i) 0 := by
  have hζ : ContinuousAt (fun t : ℝ ↦ u t / v) 0 := hu_cont.div_const v
  have hw1_cont : ContinuousAt (fun t : ℝ ↦ weightW1 r α ((u t / v) ^ 2)) 0 := by
    simp_rw [weightW1_apply]
    exact (continuousAt_const.mul ((hζ.pow 2).sub continuousAt_const)).div_const _
  have hw1_ne : weightW1 r α ((u 0 / v) ^ 2) ≠ 0 := by
    rw [weightW1_apply]; exact div_ne_zero (mul_ne_zero hα huv) hr1
  simp_rw [lMatrix_def, sixVertexMatrix_apply, weightW3_apply, weightW4_apply, weightW5_apply]
  rcases o with ⟨o1, o2⟩; rcases i with ⟨i1, i2⟩
  cases o1 <;> cases o2 <;> cases i1 <;> cases i2 <;> dsimp only
  all_goals first
    | exact continuousAt_const
    | exact ((hζ.pow 2).div_const α).div hw1_cont hw1_ne
    | exact (continuousAt_const.mul hζ).div hw1_cont hw1_ne
    | exact (continuousAt_const.mul (hζ.pow 2)).div hw1_cont hw1_ne

private lemma continuousAt_rectPartition {M N : ℕ}
    {verts : ℝ → Fin M → Fin N → Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hverts : ∀ m n o i, ContinuousAt (fun t ↦ verts t m n o i) 0)
    (lBC rBC : Fin M → Bool) (bot top : Fin N → Bool) :
    ContinuousAt (fun t ↦ rectPartition M N (verts t) lBC rBC bot top) 0 := by
  induction M generalizing top with
  | zero => simp_rw [rectPartition_zero]; exact continuousAt_const
  | succ m ih =>
      simp_rw [rectPartition_succ]
      refine continuousAt_finset_sum' _ fun mid _ ↦ ?_
      have hrow : ContinuousAt (fun t ↦ rowTransfer N (verts t 0) (lBC 0) (rBC 0) mid top) 0 := by
        simp_rw [rowTransfer_def, vertexEntry_apply]
        refine continuousAt_finset_sum' _ fun h _ ↦ ?_
        split_ifs
        · exact continuousAt_finset_prod' _ fun j _ ↦ hverts 0 j _ _
        · exact continuousAt_const
      exact hrow.mul (ih (fun a n o i ↦ hverts a.succ n o i)
        (fun i ↦ lBC i.succ) (fun i ↦ rBC i.succ) mid)

private lemma exists_pos_perturbU_safe {N : ℕ} {r : ℂ} (hr0 : r ≠ 0) {uRt : Fin N → ℂ}
    (hu : ∀ n : Fin N, uRt n ≠ 0) {C : Cycle}
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t ∈ Metric.closedBall (0 : ℝ) δ, ∀ n : Fin N, perturbU uRt t n ≠ 0) ∧
      (∀ t ∈ Metric.closedBall (0 : ℝ) δ, ∀ z ∈ Cycle.trace C, ∀ n : Fin N,
        r ^ 2 * z - perturbU uRt t n ^ 2 ≠ 0) := by
  have h1 (n : Fin N) : ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Metric.closedBall (0 : ℝ) δ, perturbU uRt t n ≠ 0 := by
    rcases Metric.eventually_nhds_iff.mp
      (((continuous_perturbU uRt n).continuousAt (x := (0 : ℝ))).eventually_ne
        (by simpa [perturbU] using hu n)) with ⟨ε, hε, hε'⟩
    exact ⟨ε / 2, half_pos hε, fun t ht ↦ hε' (lt_of_le_of_lt ht (half_lt_self hε))⟩
  have h2 (n : Fin N) : ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Metric.closedBall (0 : ℝ) δ, ∀ z ∈ Cycle.trace C,
        r ^ 2 * z - perturbU uRt t n ^ 2 ≠ 0 := by
    rcases (Cycle.trace C).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun _ _ z hz ↦ by simp [hemp] at hz⟩
    · have hcont : Continuous (fun z : ℂ ↦ ‖r ^ 2 * z - uRt n ^ 2‖) :=
        ((continuous_const.mul continuous_id).sub continuous_const).norm
      obtain ⟨z₀, hz₀, hmin⟩ := (Cycle.isCompact_trace C).exists_isMinOn hne hcont.continuousOn
      have hm_pos : 0 < ‖r ^ 2 * z₀ - uRt n ^ 2‖ := norm_pos_iff.mpr fun h0 ↦ hCu n <|
        (by rw [eq_div_iff (pow_ne_zero 2 hr0)]; linear_combination h0 :
          z₀ = uRt n ^ 2 / r ^ 2) ▸ hz₀
      rcases Metric.continuousAt_iff.mp ((continuous_perturbU uRt n).pow 2).continuousAt
        (‖r ^ 2 * z₀ - uRt n ^ 2‖) hm_pos with ⟨ε, hε, hε'⟩
      refine ⟨ε / 2, half_pos hε, fun t ht z hz h0 ↦ ?_⟩
      have hdist : ‖perturbU uRt t n ^ 2 - uRt n ^ 2‖ < ‖r ^ 2 * z₀ - uRt n ^ 2‖ := by
        simpa [perturbU, dist_eq_norm] using hε' (lt_of_le_of_lt ht (half_lt_self hε))
      have heq : r ^ 2 * z - uRt n ^ 2 = perturbU uRt t n ^ 2 - uRt n ^ 2 := by
        linear_combination h0
      rw [← heq] at hdist; exact not_lt_of_ge (hmin hz) hdist
  choose δ₁ hδ₁_pos hδ₁ using h1; choose δ₂ hδ₂_pos hδ₂ using h2
  let S : Finset ℝ := insert 1 ((Finset.univ.image δ₁) ∪ (Finset.univ.image δ₂))
  have hSne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨S.min' hSne, (Finset.lt_min'_iff S hSne).mpr fun x hx ↦ ?_,
    fun t ht n ↦ hδ₁ n t (Metric.closedBall_subset_closedBall (Finset.min'_le S _
      (by simp [S])) ht),
    fun t ht z hz n ↦ hδ₂ n t (Metric.closedBall_subset_closedBall (Finset.min'_le S _
      (by simp [S])) ht) z hz⟩
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact one_pos
  · rcases Finset.mem_union.mp hx' with h | h <;> rcases Finset.mem_image.mp h with ⟨n, _, rfl⟩
    exacts [hδ₁_pos n, hδ₂_pos n]

private lemma continuousAt_entryQ_perturbU {M N k : ℕ} {r α : ℂ}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → ℂ} (hu : ∀ n : Fin N, uRt n ≠ 0) (vRt : Fin M → ℂ)
    {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C)
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hCv : ∀ m : Fin M, vRt m ^ 2 ∉ Cycle.trace C)
    {x y : Fin k → ℕ} (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) (i j : Fin k) :
    ContinuousAt (fun t : ℝ ↦ entryQ r α (perturbU uRt t) vRt C x y i j) 0 := by
  obtain ⟨δ, hδ_pos, hδ_u, hδ_den⟩ := exists_pos_perturbU_safe hr0 hu hCu
  have hr1' : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hr1 (by linear_combination -h)
  have hxB := (isBoundedPos_iff N x).mp hx; have hyB := (isBoundedPos_iff N y).mp hy
  let K : Set (ℝ × ℂ) := Metric.closedBall (0 : ℝ) δ ×ˢ Cycle.trace C
  let f (t : ℝ) (z : ℂ) : ℂ := entryQIntegrand r α (perturbU uRt t) vRt x y i j z
  have hpad_cont (s : ℕ) : Continuous (fun p : ℝ × ℂ ↦ padFin (perturbU uRt p.1) s) := by
    simp_rw [padFin_apply]; split_ifs
    · exact (continuous_perturbU uRt _).comp continuous_fst
    · exact continuous_const
  have hpad_ne (s : ℕ) {p : ℝ × ℂ} (hp : p ∈ K) : padFin (perturbU uRt p.1) s ≠ 0 :=
    padFin_ne_zero (hδ_u p.1 hp.1) s
  have hden_ne {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) {p : ℝ × ℂ} (hp : p ∈ K) :
      r ^ 2 * p.2 - padFin (perturbU uRt p.1) s ^ 2 ≠ 0 := by
    rw [padFin_apply, dite_eq_left ⟨hs1, hsN⟩]
    exact hδ_den p.1 hp.1 p.2 hp.2 ⟨s - 1, by omega⟩
  have hf_contOn : ContinuousOn (Function.uncurry f) K := by
    change ContinuousOn (fun p : ℝ × ℂ ↦ entryQIntegrand r α (perturbU uRt p.1) vRt x y i j p.2) K
    simp_rw [entryQIntegrand_apply]
    refine ((((continuousOn_snd.zpow₀ _ fun (p : ℝ × ℂ) (hp : p ∈ K) ↦
      Or.inl fun h ↦ hC0 (h ▸ hp.2)).mul
      ((continuousOn_const.mul ((hpad_cont (y j)).continuousOn.div (hpad_cont (x i)).continuousOn
        fun (p : ℝ × ℂ) (hp : p ∈ K) ↦ hpad_ne (x i) hp)).div
        ((continuousOn_const.mul continuousOn_snd).sub ((hpad_cont (y j)).continuousOn.pow 2))
        fun (p : ℝ × ℂ) (hp : p ∈ K) ↦ hden_ne (hyB.1.1 j) (hyB.2 j) hp)).mul
      (continuousOn_finsetProd _ fun n hn ↦
        (((hpad_cont n).continuousOn.pow 2).mul continuousOn_const).div
          ((continuousOn_const.mul continuousOn_snd).sub ((hpad_cont n).continuousOn.pow 2))
          fun (p : ℝ × ℂ) (hp : p ∈ K) ↦ hden_ne (Finset.mem_Icc.mp hn).1
            ((Finset.mem_Icc.mp hn).2.trans (hxB.2 i)) hp)).mul
      (continuousOn_finsetProd _ fun n' _ ↦
        ((continuousOn_const.mul continuousOn_snd).sub ((hpad_cont n').continuousOn.pow 2)).div
          (((hpad_cont n').continuousOn.pow 2).mul continuousOn_const)
          fun (p : ℝ × ℂ) (hp : p ∈ K) ↦ mul_ne_zero (pow_ne_zero 2 (hpad_ne n' hp)) hr1')).mul
      ((continuousOn_branchingEigenvalue1D hα hC0 hCv).comp continuousOn_snd
        fun (p : ℝ × ℂ) (hp : p ∈ K) ↦ hp.2)
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : ℝ) δ).prod (Cycle.isCompact_trace C)
  have hf_unif : UniformContinuousOn (Function.uncurry f) K :=
    hK_cpt.uniformContinuousOn_of_continuous hf_contOn
  let cNorm : ℝ := ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖
  let L : ℝ := ∑ γ ∈ FreeAbelianGroup.support C,
    |(FreeAbelianGroup.coeff γ C : ℝ)| * ∫ s in Set.uIoc γ.a γ.b, ‖deriv γ s‖
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun γ _ ↦
    mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
  rw [Metric.continuousAt_iff]
  intro ε hε
  let η : ℝ := ε / (cNorm * L + 1)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  rcases Metric.uniformContinuousOn_iff.mp hf_unif η hη_pos with ⟨δ', hδ'_pos, hδ'⟩
  refine ⟨min δ δ', lt_min hδ_pos hδ'_pos, fun t ht ↦ ?_⟩
  have ht_ball : t ∈ Metric.closedBall (0 : ℝ) δ :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le ht (min_le_left _ _)))
  have h0_ball : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) δ := Metric.mem_closedBall_self hδ_pos.le
  have hft_cont : ContinuousOn (f t) (Cycle.trace C) :=
    hf_contOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hz ↦ ⟨ht_ball, hz⟩
  have hf0_cont : ContinuousOn (f 0) (Cycle.trace C) :=
    hf_contOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hz ↦ ⟨h0_ball, hz⟩
  have hbound : ∀ z ∈ Cycle.trace C, ‖f t z - f 0 z‖ ≤ η := fun z hz ↦ by
    have hdist : dist (t, z) (0, z) < δ' := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le ht (min_le_right _ _)
    simpa only [Function.uncurry_apply_pair, dist_eq_norm] using
      le_of_lt (hδ' (t, z) ⟨ht_ball, hz⟩ (0, z) ⟨h0_ball, hz⟩ hdist)
  rw [entryQ_apply, entryQ_apply, dist_eq_norm, normIntegral_apply, normIntegral_apply, ← mul_sub,
    ← Cycle.integral_sub hft_cont hf0_cont, norm_mul]
  refine (mul_le_mul_of_nonneg_left (Cycle.norm_integral_le_of_norm_le_const hbound)
    (norm_nonneg _)).trans_lt ?_
  rw [← mul_assoc, ← mul_div_cancel₀ ε (show cNorm * L + 1 ≠ 0 by positivity)]
  exact mul_lt_mul_of_pos_right (by linarith) hη_pos

/-- **Theorem 1.1** (`thm:determinantal-formula-first-chapter`,
`main.tex`, lines 294-303 and 684-711): determinantal
contour-integral formula for `partitionG` with arbitrary (possibly coincident) complex spectral
parameters `uRt`, `vRt`. -/
theorem partitionG_eq_det_Q {M N k : ℕ} {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (hα : α ≠ 0) {uRt : Fin N → ℂ} (hu : ∀ n : Fin N, uRt n ≠ 0)
    {vRt : Fin M → ℂ} (hv : ∀ m : Fin M, vRt m ≠ 0)
    (huv : ∀ (n : Fin N) (m : Fin M), (uRt n / vRt m) ^ 2 - r ^ 2 ≠ 0)
    {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hw0 : Cycle.windingNumber 0 C = 0)
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber (uRt n ^ 2 / r ^ 2) C = 1)
    (hCv : ∀ m : Fin M, vRt m ^ 2 ∉ Cycle.trace C)
    (hwv : ∀ m : Fin M, Cycle.windingNumber (vRt m ^ 2) C = 0)
    {x y : Fin k → ℕ} (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) :
    partitionG r α uRt vRt x y =
      (Matrix.of fun i j ↦ entryQ r α uRt vRt C x y i j).det := by
  have hev_u : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n : Fin N, perturbU uRt t n ≠ 0 :=
    (Filter.eventually_all.mpr fun n ↦
      (continuous_perturbU uRt n).continuousAt.eventually_ne (y := (0 : ℂ))
        (by simpa [perturbU] using hu n)).filter_mono nhdsWithin_le_nhds
  have hev_uv : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ (n : Fin N) (m : Fin M), (perturbU uRt t n / vRt m) ^ 2 - r ^ 2 ≠ 0 :=
    ((Filter.eventually_all.mpr fun p : Fin N × Fin M ↦ ((((continuous_perturbU uRt p.1).div_const
      (vRt p.2)).pow 2).sub continuous_const).continuousAt.eventually_ne (y := (0 : ℂ))
      (by simpa [perturbU] using huv p.1 p.2)).filter_mono nhdsWithin_le_nhds).mono
      fun _ ht n m ↦ ht (n, m)
  have hev_eq : (fun t : ℝ ↦ partitionG r α (perturbU uRt t) vRt x y) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ (Matrix.of fun i j ↦ entryQ r α (perturbU uRt t) vRt C x y i j).det) := by
    filter_upwards [hev_u, hev_uv, eventually_perturbU_inj uRt,
      eventually_perturbU_winding hCu hwu] with t htu htuv htinj htw
    rw [partitionG_eq_prop26_integral_of_inj hr1 hr0 hα htu htinj hv htuv hC0 hw0 htw.1 htw.2
        hCv hwv hx hy, prop26_integral_eq_det_Q hr1 hr0 hα htu vRt hC0 htw.1 hCv hx hy]
  have hcont_L : ContinuousAt (fun t : ℝ ↦ partitionG r α (perturbU uRt t) vRt x y) 0 := by
    simp_rw [partitionG_def]; exact continuousAt_rectPartition (fun m n o i ↦
      continuousAt_lMatrix_entry hr1 hα (continuous_perturbU uRt n).continuousAt
        (by simpa [perturbU] using huv n m) o i) _ _ _ _
  have hcont_R : ContinuousAt (fun t : ℝ ↦
      (Matrix.of fun i j ↦ entryQ r α (perturbU uRt t) vRt C x y i j).det) 0 := by
    simp_rw [Matrix.det_apply', Matrix.of_apply]
    exact continuousAt_finset_sum' _ fun σ _ ↦ continuousAt_const.mul
      (continuousAt_finset_prod' _ fun j _ ↦
        continuousAt_entryQ_perturbU hr1 hr0 hα hu vRt hC0 hCu hCv hx hy (σ j) j)
  simpa only [perturbU_zero] using tendsto_nhds_unique_of_eventuallyEq
    (hcont_L.tendsto.mono_left nhdsWithin_le_nhds) (hcont_R.tendsto.mono_left nhdsWithin_le_nhds)
    hev_eq

/-- **Proposition 2.6** (`thm:G-formula-integral`, `main.tex`,
lines 662-682) for arbitrary (possibly coincident) spectral parameters `uRt`, `vRt`. -/
theorem partitionG_eq_integral {M N k : ℕ} {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (hα : α ≠ 0) {uRt : Fin N → ℂ} (hu : ∀ n : Fin N, uRt n ≠ 0)
    {vRt : Fin M → ℂ} (hv : ∀ m : Fin M, vRt m ≠ 0)
    (huv : ∀ (n : Fin N) (m : Fin M), (uRt n / vRt m) ^ 2 - r ^ 2 ≠ 0)
    {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hw0 : Cycle.windingNumber 0 C = 0)
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber (uRt n ^ 2 / r ^ 2) C = 1)
    (hCv : ∀ m : Fin M, vRt m ^ 2 ∉ Cycle.trace C)
    (hwv : ∀ m : Fin M, Cycle.windingNumber (vRt m ^ 2) C = 0)
    {x y : Fin k → ℕ} (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) :
    partitionG r α uRt vRt x y =
      (k.factorial : ℂ)⁻¹ * multiNormIntegral C k (fun z ↦
        orthogCk k r α * orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x *
          partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) y *
          branchingEigenvalue r α vRt z) :=
  (partitionG_eq_det_Q hr1 hr0 hα hu hv huv hC0 hw0 hCu hwu hCv hwv hx hy).trans
    (prop26_integral_eq_det_Q hr1 hr0 hα hu vRt hC0 hCu hCv hx hy).symm

/-- **Theorem 1.1** (`thm:determinantal-formula-first-chapter`,
`main.tex`, lines 294-303) for positive real parameters
`r, α, u, v > 0` with `r ≠ 1` and `u n / v m ≠ r ^ 2`. -/
theorem partitionGReal_eq_det_Q {M N k : ℕ} {r α : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (hα : 0 < α)
    {u : Fin N → ℝ} (hu : ∀ n : Fin N, 0 < u n)
    {v : Fin M → ℝ} (hv : ∀ m : Fin M, 0 < v m)
    (huv : ∀ (n : Fin N) (m : Fin M), u n / v m ≠ r ^ 2)
    {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hw0 : Cycle.windingNumber 0 C = 0)
    (hCu : ∀ n : Fin N, (u n : ℂ) / (r : ℂ) ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber ((u n : ℂ) / (r : ℂ) ^ 2) C = 1)
    (hCv : ∀ m : Fin M, (v m : ℂ) ∉ Cycle.trace C)
    (hwv : ∀ m : Fin M, Cycle.windingNumber (v m : ℂ) C = 0)
    {x y : Fin k → ℕ} (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) :
    partitionGReal r α u v x y =
      (Matrix.of fun i j ↦ entryQReal r α u v C x y i j).det := by
  have hr1C : 1 - (r : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast show (1 : ℝ) - r ^ 2 ≠ 0 from
      fun h0 ↦ hr1 ((sq_eq_sq₀ hr0.le zero_le_one).mp (by linarith))
  have huRt_sq (n : Fin N) : ((Real.sqrt (u n) : ℝ) : ℂ) ^ 2 = (u n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt (hu n))]
  have hvRt_sq (m : Fin M) : ((Real.sqrt (v m) : ℝ) : ℂ) ^ 2 = (v m : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt (hv m))]
  have huvC (n : Fin N) (m : Fin M) :
      (((Real.sqrt (u n) : ℝ) : ℂ) / ((Real.sqrt (v m) : ℝ) : ℂ)) ^ 2 - (r : ℂ) ^ 2 ≠ 0 := by
    rw [div_pow, huRt_sq n, hvRt_sq m]; exact_mod_cast sub_ne_zero.mpr (huv n m)
  rw [partitionGReal_def]; simpa only [entryQReal_def] using partitionG_eq_det_Q hr1C
    (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.ofReal_ne_zero.mpr hα.ne')
    (fun n ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hu n)).ne')
    (fun m ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hv m)).ne') huvC hC0 hw0
    (fun n ↦ by simpa only [huRt_sq n] using hCu n)
    (fun n ↦ by simpa only [huRt_sq n] using hwu n)
    (fun m ↦ by simpa only [hvRt_sq m] using hCv m)
    (fun m ↦ by simpa only [hvRt_sq m] using hwv m) hx hy

/-- Non-degenerate `M = N = k = 2` joint-hypothesis witness verifying every hypothesis and
conclusion of `partitionGReal_eq_det_Q`, `partitionG_eq_det_Q`, `partitionG_eq_integral`,
`orthogonality_F_FT`, and `orthogonality_FFinite_FTFinite` simultaneously. -/
theorem theorem1_1_and_orthogonality_witness :
    let u : Fin 2 → ℝ := ![4, 9]
    let v : Fin 2 → ℝ := ![3, 5]
    let uRt : Fin 2 → ℂ := ![2, 3]
    let uRtNat : ℕ → ℂ := fun n ↦ if n = 1 then 2 else 3
    let vRt : Fin 2 → ℂ := ![(Real.sqrt 3 : ℂ), (Real.sqrt 5 : ℂ)]
    let C : Cycle := circleCycle (3 / 2 : ℂ) (1 : ℝ)
    let x : Fin 2 → ℕ := ![1, 2]
    let y : Fin 2 → ℕ := ![1, 2]
    ((0 : ℝ) < 2 ∧ (2 : ℝ) ≠ 1 ∧ (0 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) ≠ 1) ∧
      (1 - (2 : ℂ) ^ 2 ≠ 0 ∧ (2 : ℂ) ≠ 0 ∧ (3 / 2 : ℂ) ≠ 0) ∧
      (∀ n : Fin 2, 0 < u n) ∧ Function.Injective u ∧
      (∀ m : Fin 2, 0 < v m) ∧ Function.Injective v ∧
      (∀ (n m : Fin 2), u n / v m ≠ (2 : ℝ) ^ 2) ∧
      (∀ j : Fin 2, uRt j = uRtNat (j.1 + 1)) ∧ (∀ j : Fin 2, uRt j ^ 2 = (u j : ℂ)) ∧
      (∀ n : ℕ, 1 ≤ n → uRtNat n ≠ 0) ∧ (∀ n : Fin 2, uRt n ≠ 0) ∧
      (∀ m : Fin 2, vRt m ^ 2 = (v m : ℂ)) ∧ (∀ m : Fin 2, vRt m ≠ 0) ∧
      (∀ (n m : Fin 2), (uRt n / vRt m) ^ 2 - (2 : ℂ) ^ 2 ≠ 0) ∧
      ((0 : ℂ) ∉ Cycle.trace C ∧ Cycle.windingNumber 0 C = 0) ∧
      (∀ n : Fin 2, (u n : ℂ) / (2 : ℂ) ^ 2 ∉ Cycle.trace C ∧
        Cycle.windingNumber ((u n : ℂ) / (2 : ℂ) ^ 2) C = 1) ∧
      (∀ n : Fin 2, uRt n ^ 2 / (2 : ℂ) ^ 2 ∉ Cycle.trace C ∧
        Cycle.windingNumber (uRt n ^ 2 / (2 : ℂ) ^ 2) C = 1) ∧
      (∀ m : Fin 2, (v m : ℂ) ∉ Cycle.trace C ∧ Cycle.windingNumber (v m : ℂ) C = 0) ∧
      (∀ m : Fin 2, vRt m ^ 2 ∉ Cycle.trace C ∧ Cycle.windingNumber (vRt m ^ 2) C = 0) ∧
      IsBoundedPos 2 x ∧ IsBoundedPos 2 y ∧
      partitionGReal 2 (3 / 2) u v x y =
        (Matrix.of fun i j ↦ entryQReal 2 (3 / 2) u v C x y i j).det ∧
      partitionG (2 : ℂ) (3 / 2 : ℂ) uRt vRt x y =
        (Matrix.of fun i j ↦ entryQ (2 : ℂ) (3 / 2 : ℂ) uRt vRt C x y i j).det ∧
      partitionG (2 : ℂ) (3 / 2 : ℂ) uRt vRt x y =
        (Nat.factorial 2 : ℂ)⁻¹ * multiNormIntegral C 2 (fun z ↦
          orthogCk 2 (2 : ℂ) (3 / 2 : ℂ) * orthogRho 2 2 (2 : ℂ) uRt z *
            vandermondeDet z ^ 2 *
            partitionFTFinite (2 : ℂ) (3 / 2 : ℂ) uRt (fun j ↦ Complex.sqrt (z j)) x *
            partitionFFinite (2 : ℂ) (3 / 2 : ℂ) uRt (fun j ↦ Complex.sqrt (z j)) y *
            branchingEigenvalue (2 : ℂ) (3 / 2 : ℂ) vRt z) ∧
      (Nat.factorial 2 : ℂ)⁻¹ * multiNormIntegral C 2 (fun z ↦
          orthogRho 2 2 (2 : ℂ) uRt z * vandermondeDet z ^ 2 *
            partitionF (2 : ℂ) (3 / 2 : ℂ) uRtNat (fun j ↦ Complex.sqrt (z j)) x *
            partitionFTFinite (2 : ℂ) (3 / 2 : ℂ) uRt (fun j ↦ Complex.sqrt (z j)) x) =
        (orthogCk 2 (2 : ℂ) (3 / 2 : ℂ))⁻¹ ∧
      (Nat.factorial 2 : ℂ)⁻¹ * multiNormIntegral C 2 (fun z ↦
          orthogRho 2 2 (2 : ℂ) uRt z * vandermondeDet z ^ 2 *
            partitionFFinite (2 : ℂ) (3 / 2 : ℂ) uRt (fun j ↦ Complex.sqrt (z j)) x *
            partitionFTFinite (2 : ℂ) (3 / 2 : ℂ) uRt (fun j ↦ Complex.sqrt (z j)) x) =
        (orthogCk 2 (2 : ℂ) (3 / 2 : ℂ))⁻¹ := by
  intro u v uRt uRtNat vRt C x y
  have hr1C : 1 - (2 : ℂ) ^ 2 ≠ 0 := by norm_num
  have hr0C : (2 : ℂ) ≠ 0 := two_ne_zero
  have hα0C : (3 / 2 : ℂ) ≠ 0 := div_ne_zero (by norm_num) (by norm_num)
  have hu_pos : ∀ n : Fin 2, 0 < u n := Fin.forall_fin_two.mpr ⟨by simp [u], by simp [u]⟩
  have hv_pos : ∀ m : Fin 2, 0 < v m := Fin.forall_fin_two.mpr ⟨by simp [v], by simp [v]⟩
  have huv_real : ∀ n m : Fin 2, u n / v m ≠ (2 : ℝ) ^ 2 := Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by norm_num [u, v], by norm_num [u, v]⟩,
     Fin.forall_fin_two.mpr ⟨by norm_num [u, v], by norm_num [u, v]⟩⟩
  have huRt_eq : ∀ j : Fin 2, uRt j = uRtNat (j.1 + 1) := Fin.forall_fin_two.mpr
    ⟨by simp [uRt, uRtNat], by rw [show (1 : Fin 2).1 + 1 = 2 from rfl]; simp [uRt, uRtNat]⟩
  have huRt_sq : ∀ j : Fin 2, uRt j ^ 2 = (u j : ℂ) :=
    Fin.forall_fin_two.mpr ⟨by norm_num [uRt, u], by norm_num [uRt, u]⟩
  have huRtNat_ne : ∀ n, 1 ≤ n → uRtNat n ≠ 0 := fun n _ ↦ by dsimp [uRtNat]; split_ifs <;> norm_num
  have huRt_ne : ∀ n, uRt n ≠ 0 := Fin.forall_fin_two.mpr ⟨by norm_num [uRt], by norm_num [uRt]⟩
  have hvRt_sq : ∀ m : Fin 2, vRt m ^ 2 = (v m : ℂ) := Fin.forall_fin_two.mpr
    ⟨by simp [vRt, v, ← Complex.ofReal_pow], by simp [vRt, v, ← Complex.ofReal_pow]⟩
  have hvRt_ne : ∀ m : Fin 2, vRt m ≠ 0 := fun m h0 ↦ Complex.ofReal_ne_zero.mpr (hv_pos m).ne' <|
    by have h := congrArg (· ^ 2) h0; rwa [hvRt_sq m, zero_pow two_ne_zero] at h
  have huvC : ∀ n m : Fin 2, (uRt n / vRt m) ^ 2 - (2 : ℂ) ^ 2 ≠ 0 := fun n m ↦ by
    rw [div_pow, huRt_sq n, hvRt_sq m]; exact_mod_cast sub_ne_zero.mpr (huv_real n m)
  have hdist (a : ℝ) : dist (a : ℂ) (3 / 2 : ℂ) = |a - 3 / 2| := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) from by norm_num, Complex.dist_eq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h_in (a : ℝ) (ha : |a - 3 / 2| < 1) :
      (a : ℂ) ∉ Cycle.trace C ∧ Cycle.windingNumber (a : ℂ) C = 1 :=
    ⟨by rw [Cycle.trace_circleCycle, Metric.mem_sphere, hdist a, abs_one]; exact ha.ne,
     Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by rw [hdist a]; exact ha)⟩
  have h_out (a : ℝ) (ha : 1 < |a - 3 / 2|) :
      (a : ℂ) ∉ Cycle.trace C ∧ Cycle.windingNumber (a : ℂ) C = 0 :=
    ⟨by rw [Cycle.trace_circleCycle, Metric.mem_sphere, hdist a, abs_one]; exact ha.ne',
     Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist zero_le_one (by rw [hdist a]; exact ha)⟩
  have hC0 : (0 : ℂ) ∉ Cycle.trace C ∧ Cycle.windingNumber 0 C = 0 := h_out 0 (by norm_num)
  have hCu_real : ∀ n : Fin 2, (u n : ℂ) / (2 : ℂ) ^ 2 ∉ Cycle.trace C ∧
      Cycle.windingNumber ((u n : ℂ) / (2 : ℂ) ^ 2) C = 1 := Fin.forall_fin_two.mpr
    ⟨by rw [show (u 0 : ℂ) / (2 : ℂ) ^ 2 = ((1 : ℝ) : ℂ) by norm_num [u]]
        exact h_in 1 (by norm_num),
     by rw [show (u 1 : ℂ) / (2 : ℂ) ^ 2 = ((9 / 4 : ℝ) : ℂ) by norm_num [u]]
        exact h_in (9 / 4) (by norm_num)⟩
  have hCu : ∀ n : Fin 2, uRt n ^ 2 / (2 : ℂ) ^ 2 ∉ Cycle.trace C ∧
      Cycle.windingNumber (uRt n ^ 2 / (2 : ℂ) ^ 2) C = 1 := fun n ↦ by
    rw [huRt_sq n]; exact hCu_real n
  have hCv_real : ∀ m : Fin 2, (v m : ℂ) ∉ Cycle.trace C ∧
      Cycle.windingNumber (v m : ℂ) C = 0 := Fin.forall_fin_two.mpr
    ⟨by rw [show (v 0 : ℂ) = ((3 : ℝ) : ℂ) by norm_num [v]]; exact h_out 3 (by norm_num),
     by rw [show (v 1 : ℂ) = ((5 : ℝ) : ℂ) by norm_num [v]]; exact h_out 5 (by norm_num)⟩
  have hCv : ∀ m : Fin 2, vRt m ^ 2 ∉ Cycle.trace C ∧
      Cycle.windingNumber (vRt m ^ 2) C = 0 := fun m ↦ by rw [hvRt_sq m]; exact hCv_real m
  have hx_pos : IsBoundedPos 2 x := (isBoundedPos_iff 2 x).mpr
    ⟨⟨Fin.forall_fin_two.mpr ⟨by simp [x], by simp [x]⟩, fun i j hij ↦ by
        have hij' := Fin.lt_def.mp hij; have := i.2; have := j.2
        rw [show i = 0 from Fin.ext (by change i.1 = 0; omega),
          show j = 1 from Fin.ext (by change j.1 = 1; omega)]; decide⟩,
     Fin.forall_fin_two.mpr ⟨by simp [x], by simp [x]⟩⟩
  let hCu1 := fun n ↦ (hCu n).1; let hCu2 := fun n ↦ (hCu n).2
  let hCv1 := fun m ↦ (hCv m).1; let hCv2 := fun m ↦ (hCv m).2
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨hr1C, hr0C, hα0C⟩,
    hu_pos, by dsimp only [u]; exact Matrix.injective_pair_iff_ne.mpr (by norm_num),
    hv_pos, by dsimp only [v]; exact Matrix.injective_pair_iff_ne.mpr (by norm_num),
    huv_real, huRt_eq, huRt_sq, huRtNat_ne, huRt_ne, hvRt_sq, hvRt_ne, huvC, hC0,
    hCu_real, hCu, hCv_real, hCv, hx_pos, hx_pos,
    partitionGReal_eq_det_Q (by norm_num) (by norm_num) (by norm_num) hu_pos hv_pos huv_real
      hC0.1 hC0.2 (fun n ↦ (hCu_real n).1) (fun n ↦ (hCu_real n).2)
      (fun m ↦ (hCv_real m).1) (fun m ↦ (hCv_real m).2) hx_pos hx_pos,
    partitionG_eq_det_Q hr1C hr0C hα0C huRt_ne hvRt_ne huvC hC0.1 hC0.2
      hCu1 hCu2 hCv1 hCv2 hx_pos hx_pos,
    partitionG_eq_integral hr1C hr0C hα0C huRt_ne hvRt_ne huvC hC0.1 hC0.2
      hCu1 hCu2 hCv1 hCv2 hx_pos hx_pos,
    by have h := orthogonality_F_FT hr1C hr0C hα0C uRtNat uRt huRt_eq huRtNat_ne
         hC0.1 hC0.2 hCu1 hCu2 hx_pos hx_pos
       rwa [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), mul_one] at h,
    by have h := orthogonality_FFinite_FTFinite hr1C hr0C hα0C uRt huRt_ne
         hC0.1 hC0.2 hCu1 hCu2 hx_pos hx_pos
       rwa [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), mul_one] at h⟩

end PerturbationAndMainTheorems

end Papers.arxiv_2606_22004

end
