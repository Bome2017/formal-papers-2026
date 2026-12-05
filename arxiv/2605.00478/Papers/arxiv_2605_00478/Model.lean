module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Strong-disorder
   expansion of the root-averaged density of states for the Anderson model on the Bethe
   lattice", arXiv:2605.00478 (v1), https://arxiv.org/abs/2605.00478v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_00478.BetheWalks
public import Papers.arxiv_2605_00478.SingleSiteContinuation
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Anderson Hamiltonian, Diagonal Resolvent, and Density of States on the Bethe Lattice

This module constructs the Hilbert space $\ell^2(\mathbb{T}_q)$, the canonical vertex basis
$\{\delta_x\}_{x \in \mathbb{T}_q}$, the bounded adjacency operator $A$, bounded diagonal
multiplication operators, the random Anderson Hamiltonian
$H_{\lambda,\omega} = A + \lambda V_\omega$, the unperturbed diagonal resolvent
$D_{\lambda,\omega}(z)^{-1} = (\lambda V_\omega - z)^{-1}$, the diagonal Green function
$G_{\lambda,\omega}(0,0;z)$, the averaged diagonal resolvent $m_\lambda(z)$, and the
root-averaged density of states measure $N_\lambda$ together with its Stieltjes transform
identity, proving all results under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_00478.BetheL2`, `Papers.arxiv_2605_00478.deltaVertex`,
  `Papers.arxiv_2605_00478.norm_deltaVertex`, `Papers.arxiv_2605_00478.inner_deltaVertex_apply`,
  `Papers.arxiv_2605_00478.inner_deltaVertex_deltaVertex`: the complex Hilbert space
  $\ell^2(\mathbb{T}_q)$ and its orthonormal canonical vertex basis.
* `Papers.arxiv_2605_00478.adjacencyOp`, `Papers.arxiv_2605_00478.adjacencyOp_apply`,
  `Papers.arxiv_2605_00478.norm_adjacencyOp_le`,
  `Papers.arxiv_2605_00478.isSelfAdjoint_adjacencyOp`,
  `Papers.arxiv_2605_00478.inner_deltaVertex_adjacencyOp_deltaVertex`: the bounded self-adjoint
  adjacency operator $A$ on $\ell^2(\mathbb{T}_q)$ with $\|A\| \le q + 1$.
* `Papers.arxiv_2605_00478.diagMulOp`, `Papers.arxiv_2605_00478.potentialOp`,
  `Papers.arxiv_2605_00478.andersonOp`, `Papers.arxiv_2605_00478.diagResolventInvOp`:
  bounded diagonal multiplication operators, the random potential $V_\omega$, the Anderson
  Hamiltonian $H_{\lambda,\omega}$, and the diagonal resolvent $D_{\lambda,\omega}(z)^{-1}$.
* `Papers.arxiv_2605_00478.andersonResolventOp`, `Papers.arxiv_2605_00478.diagGreen`,
  `Papers.arxiv_2605_00478.avgDiagResolvent`,
  `Papers.arxiv_2605_00478.differentiableOn_diagGreen`,
  `Papers.arxiv_2605_00478.differentiableOn_avgDiagResolvent`: the full resolvent
  $(H_{\lambda,\omega} - z)^{-1}$, diagonal Green function $G_{\lambda,\omega}(0,0;z)$, and
  averaged diagonal resolvent $m_\lambda(z)$ holomorphic on $\mathbb{C}_+$.
* `Papers.arxiv_2605_00478.rootSpectralMeasure`, `Papers.arxiv_2605_00478.dosMeasure`,
  `Papers.arxiv_2605_00478.isProbabilityMeasure_dosMeasure`,
  `Papers.arxiv_2605_00478.resolventTransform_dosMeasure_eq`,
  `Papers.arxiv_2605_00478.IsBetheIIDPotential`: the root-averaged spectral measure $N_\lambda$,
  its Stieltjes transform relation $m_\lambda(z) = \int_{\mathbb{R}} (E - z)^{-1}\,dN_\lambda(E)$,
  and the i.i.d. compactly supported random potential predicate.

## Source correspondence

* `BetheLatticeDSarXiv.tex` (`arXiv:2605.00478v1`):
  * Sections 1–2 (lines 79–123, 231–260, 378–383): `BetheL2`, `deltaVertex`, `adjacencyOp`,
    `norm_adjacencyOp_le`, `potentialOp`, `andersonOp`, `diagGreen`, `avgDiagResolvent`,
    `dosMeasure`, `IsBetheIIDPotential`.
  * Section 3 (lines 492–540): `diagResolventInvOp`, `norm_diagResolventInvOp_le`,
    `andersonOp_sub_smul_eq`, `inner_deltaVertex_adjacencyOp_deltaVertex`,
    `inner_deltaVertex_diagResolventInvOp_deltaVertex`.
  * Section 5, equation `\label{eq:dos-stieltjes}` (lines 1092–1102):
    `isProbabilityMeasure_dosMeasure`, `resolventTransform_dosMeasure_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_00478

open scoped InnerProductSpace ENNReal Topology Polynomial
open MeasureTheory Set Filter

/-! ### Hilbert space $\ell^2(\mathbb{T}_q)$ and canonical vertex basis -/

section HilbertSpace

/-- The complex Hilbert space $\ell^2(\mathbb{T}_q)$ of square-summable complex functions on the
vertices of the Bethe lattice $\mathbb{T}_q$. -/
abbrev BetheL2 (q : ℕ) : Type := lp (fun _ : BetheVertex q ↦ ℂ) 2

/-- The canonical basis vector $\delta_x \in \ell^2(\mathbb{T}_q)$ supported at vertex $x$. -/
noncomputable def deltaVertex (q : ℕ) (x : BetheVertex q) : BetheL2 q :=
  lp.single 2 x (1 : ℂ)

/-- Definitional unfolding of `deltaVertex`. -/
theorem deltaVertex_def (q : ℕ) (x : BetheVertex q) :
    deltaVertex q x = lp.single 2 x (1 : ℂ) := rfl

/-- Coordinate evaluation of `deltaVertex q x` at vertex `y`. -/
@[simp, grind =]
theorem deltaVertex_apply (q : ℕ) (x y : BetheVertex q) :
    deltaVertex q x y = if y = x then 1 else 0 := by
  rw [deltaVertex_def, lp.single_apply, Pi.single_apply]

/-- Every canonical basis vector $\delta_x$ has unit norm in $\ell^2(\mathbb{T}_q)$. -/
@[simp, grind =]
theorem norm_deltaVertex (q : ℕ) (x : BetheVertex q) : ‖deltaVertex q x‖ = 1 := by
  rw [deltaVertex_def, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  simp

/-- Taking the inner product with $\delta_x$ extracts the $x$-th coordinate:
$\langle \delta_x, \psi \rangle = \psi(x)$. -/
@[simp, grind =]
theorem inner_deltaVertex_apply (q : ℕ) (x : BetheVertex q) (ψ : BetheL2 q) :
    ⟪deltaVertex q x, ψ⟫_ℂ = ψ x := by
  rw [deltaVertex_def, lp.inner_single_left]
  simp

/-- Orthonormality of the canonical vertex basis:
$\langle \delta_x, \delta_y \rangle = \mathbf{1}_{x = y}$. -/
theorem inner_deltaVertex_deltaVertex (q : ℕ) (x y : BetheVertex q) :
    ⟪deltaVertex q x, deltaVertex q y⟫_ℂ = if x = y then 1 else 0 := by
  rw [inner_deltaVertex_apply, deltaVertex_apply, eq_comm]

end HilbertSpace

/-! ### Adjacency operator $A$ on $\ell^2(\mathbb{T}_q)$ -/

section AdjacencyOperator

private lemma adj_neighbor_sq_le (q : ℕ) (ψ : BetheL2 q) (x : BetheVertex q) :
    ‖∑ y ∈ (betheGraph q).neighborFinset x, ψ y‖ ^ 2 ≤
      (q + 1 : ℝ) * ∑ y ∈ (betheGraph q).neighborFinset x, ‖ψ y‖ ^ 2 := by
  have h1 : ‖∑ y ∈ (betheGraph q).neighborFinset x, ψ y‖ ^ 2 ≤
      (∑ y ∈ (betheGraph q).neighborFinset x, (1 : ℝ) * ‖ψ y‖) ^ 2 := by
    have hsum : ‖∑ y ∈ (betheGraph q).neighborFinset x, ψ y‖ ≤
        ∑ y ∈ (betheGraph q).neighborFinset x, (1 : ℝ) * ‖ψ y‖ := by
      simpa only [one_mul] using norm_sum_le ((betheGraph q).neighborFinset x) ψ
    nlinarith [norm_nonneg (∑ y ∈ (betheGraph q).neighborFinset x, ψ y)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((betheGraph q).neighborFinset x)
    (fun _ ↦ (1 : ℝ)) (fun y ↦ ‖ψ y‖)
  have hcard : (∑ _y ∈ (betheGraph q).neighborFinset x, (1 : ℝ) ^ 2) = (q + 1 : ℝ) := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      (betheGraph q).card_neighborFinset_eq_degree, SimpleGraph.degree_regularTreeGraph,
      Nat.cast_add, Nat.cast_one]
  rw [hcard] at hcs
  exact h1.trans (by simpa only [one_mul] using hcs)

private lemma sum_neighbor_norm_sq_le (q : ℕ) (ψ : BetheL2 q) (S : Finset (BetheVertex q)) :
    ∑ x ∈ S, ∑ y ∈ (betheGraph q).neighborFinset x, ‖ψ y‖ ^ 2 ≤
      (q + 1 : ℝ) * ‖ψ‖ ^ 2 := by
  classical
  let T : Finset (BetheVertex q) := S.biUnion fun x ↦ (betheGraph q).neighborFinset x
  calc
    ∑ x ∈ S, ∑ y ∈ (betheGraph q).neighborFinset x, ‖ψ y‖ ^ 2
        = ∑ x ∈ S, ∑ y ∈ T, if y ∈ (betheGraph q).neighborFinset x then ‖ψ y‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (Finset.ext fun y ↦ ?_) fun _ _ ↦ rfl
          simp only [T, Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun hy ↦ ⟨⟨x, hx, hy⟩, hy⟩, fun h ↦ h.2⟩
    _ = ∑ y ∈ T, ∑ x ∈ S, if y ∈ (betheGraph q).neighborFinset x then ‖ψ y‖ ^ 2 else 0 :=
          Finset.sum_comm
    _ ≤ ∑ y ∈ T, ∑ _x ∈ (betheGraph q).neighborFinset y, ‖ψ y‖ ^ 2 := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ sq_nonneg _
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx ⊢
          exact hx.2.symm
    _ = (q + 1 : ℝ) * ∑ y ∈ T, ‖ψ y‖ ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul,
            (betheGraph q).card_neighborFinset_eq_degree, SimpleGraph.degree_regularTreeGraph,
            Nat.cast_add, Nat.cast_one, Finset.mul_sum]
    _ ≤ (q + 1 : ℝ) * ‖ψ‖ ^ 2 := by
          have hsum := lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ T
          simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
          exact mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma adj_finset_sum_sq_le (q : ℕ) (ψ : BetheL2 q) (S : Finset (BetheVertex q)) :
    ∑ x ∈ S, ‖∑ y ∈ (betheGraph q).neighborFinset x, ψ y‖ ^ 2 ≤
      (q + 1 : ℝ) ^ 2 * ‖ψ‖ ^ 2 := by
  calc
    ∑ x ∈ S, ‖∑ y ∈ (betheGraph q).neighborFinset x, ψ y‖ ^ 2
        ≤ ∑ x ∈ S, (q + 1 : ℝ) * ∑ y ∈ (betheGraph q).neighborFinset x, ‖ψ y‖ ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ adj_neighbor_sq_le q ψ x
    _ = (q + 1 : ℝ) * ∑ x ∈ S, ∑ y ∈ (betheGraph q).neighborFinset x, ‖ψ y‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (q + 1 : ℝ) * ((q + 1 : ℝ) * ‖ψ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_neighbor_norm_sq_le q ψ S) (by positivity)
    _ = (q + 1 : ℝ) ^ 2 * ‖ψ‖ ^ 2 := by ring

/-- Square-summability of neighbor sums `(Aψ)(x) = ∑_{y ∼ x} ψ(y)` for `ψ ∈ ℓ²(𝕋_q)`. -/
theorem memℓp_adjacency (q : ℕ) (ψ : BetheL2 q) :
    Memℓp (fun x : BetheVertex q ↦ ∑ y ∈ (betheGraph q).neighborFinset x, ψ y) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact summable_of_sum_le (fun _ ↦ sq_nonneg _) (adj_finset_sum_sq_le q ψ)

/-- The bounded adjacency operator $A$ on $\ell^2(\mathbb{T}_q)$, defined by
$(A\psi)(x) = \sum_{y \sim x} \psi(y)$. -/
noncomputable def adjacencyOp (q : ℕ) : BetheL2 q →L[ℂ] BetheL2 q :=
  LinearMap.mkContinuous
    ({ toFun := fun ψ ↦ ⟨fun x ↦ ∑ y ∈ (betheGraph q).neighborFinset x, ψ y, memℓp_adjacency q ψ⟩
       map_add' := fun φ ψ ↦ by
         ext x
         change ∑ y ∈ (betheGraph q).neighborFinset x, (φ y + ψ y) =
           (∑ y ∈ (betheGraph q).neighborFinset x, φ y) +
           ∑ y ∈ (betheGraph q).neighborFinset x, ψ y
         exact Finset.sum_add_distrib
       map_smul' := fun c ψ ↦ by
         ext x
         change ∑ y ∈ (betheGraph q).neighborFinset x, (c * ψ y) =
           c * ∑ y ∈ (betheGraph q).neighborFinset x, ψ y
         rw [Finset.mul_sum] } : BetheL2 q →ₗ[ℂ] BetheL2 q)
    (q + 1 : ℝ)
    (fun ψ ↦ by
      let y : BetheL2 q :=
        ⟨fun x ↦ ∑ z ∈ (betheGraph q).neighborFinset x, ψ z, memℓp_adjacency q ψ⟩
      change ‖y‖ ≤ (q + 1 : ℝ) * ‖ψ‖
      have hsq : ‖y‖ ^ 2 ≤ ((q + 1 : ℝ) * ‖ψ‖) ^ 2 := by
        have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
        rw [hnorm]
        calc
          ∑' x, ‖∑ z ∈ (betheGraph q).neighborFinset x, ψ z‖ ^ 2
              ≤ (q + 1 : ℝ) ^ 2 * ‖ψ‖ ^ 2 :=
                Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) (adj_finset_sum_sq_le q ψ)
          _ = ((q + 1 : ℝ) * ‖ψ‖) ^ 2 := by ring
      have h0 : 0 ≤ (q + 1 : ℝ) * ‖ψ‖ := by positivity
      nlinarith [norm_nonneg y, h0])

/-- Pointwise action of the adjacency operator: $(A\psi)(x) = \sum_{y \sim x} \psi(y)$. -/
@[simp, grind =]
theorem adjacencyOp_apply (q : ℕ) (ψ : BetheL2 q) (x : BetheVertex q) :
    (adjacencyOp q ψ) x = ∑ y ∈ (betheGraph q).neighborFinset x, ψ y := rfl

/-- Elementary operator-norm bound $\|A\| \le q + 1$ on $\ell^2(\mathbb{T}_q)$. -/
theorem norm_adjacencyOp_le (q : ℕ) : ‖adjacencyOp q‖ ≤ (q + 1 : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma summable_adj_pair_fst (q : ℕ) [DecidableRel (betheGraph q).Adj] (ψ : BetheL2 q) :
    Summable fun p : BetheVertex q × BetheVertex q ↦
      if (betheGraph q).Adj p.1 p.2 then ‖ψ p.1‖ ^ 2 else 0 := by
  refine summable_of_sum_le (c := (q + 1 : ℝ) * ‖ψ‖ ^ 2)
    (fun p ↦ by split_ifs <;> positivity) fun F ↦ ?_
  let S : Finset (BetheVertex q) := F.image Prod.fst
  let T : Finset (BetheVertex q) := F.image Prod.snd
  have hsub : F ⊆ S ×ˢ T := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    ∑ p ∈ F, (if (betheGraph q).Adj p.1 p.2 then ‖ψ p.1‖ ^ 2 else 0)
        ≤ ∑ p ∈ S ×ˢ T, (if (betheGraph q).Adj p.1 p.2 then ‖ψ p.1‖ ^ 2 else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by split_ifs <;> positivity
    _ = ∑ y ∈ T, ∑ x ∈ S, (if (betheGraph q).Adj x y then ‖ψ x‖ ^ 2 else 0) := by
          rw [Finset.sum_product, Finset.sum_comm]
    _ ≤ ∑ y ∈ T, ∑ x ∈ (betheGraph q).neighborFinset y, ‖ψ x‖ ^ 2 := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ sq_nonneg _
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx ⊢
          exact hx.2.symm
    _ ≤ (q + 1 : ℝ) * ‖ψ‖ ^ 2 := sum_neighbor_norm_sq_le q ψ T

private lemma summable_adj_kernel (q : ℕ) [DecidableRel (betheGraph q).Adj]
    (φ ψ : BetheL2 q) :
    Summable fun p : BetheVertex q × BetheVertex q ↦
      if (betheGraph q).Adj p.1 p.2 then star (φ p.2) * ψ p.1 else 0 := by
  have h1 := summable_adj_pair_fst q φ
  have h2 := summable_adj_pair_fst q ψ
  let e : (BetheVertex q × BetheVertex q) ≃ (BetheVertex q × BetheVertex q) := Equiv.prodComm _ _
  have h1' : Summable fun p : BetheVertex q × BetheVertex q ↦
      if (betheGraph q).Adj p.1 p.2 then ‖φ p.2‖ ^ 2 else 0 := by
    refine ((e.summable_iff).mpr h1).congr fun p ↦ ?_
    change (if (betheGraph q).Adj p.2 p.1 then ‖φ p.2‖ ^ 2 else 0) =
      if (betheGraph q).Adj p.1 p.2 then ‖φ p.2‖ ^ 2 else 0
    simp only [(betheGraph q).adj_comm]
  refine Summable.of_norm_bounded ((h1'.add h2).div_const 2) fun p ↦ ?_
  dsimp only [Pi.div_apply, Pi.add_apply]
  split_ifs with hadj
  · simp only [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖φ p.2‖ - ‖ψ p.1‖)]
  · simp

/-- The adjacency operator $A$ on $\ell^2(\mathbb{T}_q)$ is self-adjoint. -/
theorem isSelfAdjoint_adjacencyOp (q : ℕ) : IsSelfAdjoint (adjacencyOp q) := by
  let : DecidableRel (betheGraph q).Adj := Classical.decRel _
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  let K : BetheVertex q → BetheVertex q → ℂ := fun x y ↦
    if (betheGraph q).Adj x y then star (φ y) * ψ x else 0
  have hK : Summable (Function.uncurry K) := summable_adj_kernel q φ ψ
  have hlhs : ⟪adjacencyOp q φ, ψ⟫_ℂ = ∑' x, ∑' y, K x y := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    have hfin : ∑' y, K x y = ∑ y ∈ (betheGraph q).neighborFinset x, star (φ y) * ψ x := by
      rw [tsum_eq_sum (s := (betheGraph q).neighborFinset x)]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ((SimpleGraph.mem_neighborFinset ..).mp hy))
      · intro y hy
        exact ite_eq_right_iff.mpr fun hadj ↦
          False.elim (hy ((SimpleGraph.mem_neighborFinset ..).mpr hadj))
    rw [hfin]
    simp only [adjacencyOp_apply, RCLike.inner_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Complex.star_def, mul_comm]
  have hrhs : ⟪φ, adjacencyOp q ψ⟫_ℂ = ∑' y, ∑' x, K x y := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun y ↦ ?_
    have hfin : ∑' x, K x y = ∑ x ∈ (betheGraph q).neighborFinset y, star (φ y) * ψ x := by
      rw [tsum_eq_sum (s := (betheGraph q).neighborFinset y)]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact ite_eq_left_iff.mpr fun h ↦
          False.elim (h ((SimpleGraph.mem_neighborFinset ..).mp hx).symm)
      · intro x hx
        exact ite_eq_right_iff.mpr fun hadj ↦
          False.elim (hx ((SimpleGraph.mem_neighborFinset (betheGraph q) y x).mpr hadj.symm))
    rw [hfin]
    simp only [adjacencyOp_apply, RCLike.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Complex.star_def, mul_comm]
  have hcomm : (∑' x, ∑' y, K x y) = ∑' y, ∑' x, K x y := (Summable.tsum_comm hK).symm
  exact hlhs.trans (hcomm.trans hrhs.symm)

/-- Matrix elements of the adjacency operator in the canonical vertex basis:
$\langle \delta_x, A\delta_y \rangle = \mathbf{1}_{x \sim y}$. -/
theorem inner_deltaVertex_adjacencyOp_deltaVertex (q : ℕ) (x y : BetheVertex q)
    [Decidable ((betheGraph q).Adj x y)] :
    ⟪deltaVertex q x, adjacencyOp q (deltaVertex q y)⟫_ℂ =
      if (betheGraph q).Adj x y then 1 else 0 := by
  rw [inner_deltaVertex_apply, adjacencyOp_apply]
  simp only [deltaVertex_apply]
  by_cases hadj : (betheGraph q).Adj x y
  · have hy : y ∈ (betheGraph q).neighborFinset x :=
      (SimpleGraph.mem_neighborFinset (betheGraph q) x y).mpr hadj
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hadj)), Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hzy h)
    · intro hnot; exact False.elim (hnot hy)
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hadj h)), Finset.sum_eq_zero]
    intro z hz
    have hzy : z ≠ y := by
      rintro rfl
      exact hadj ((SimpleGraph.mem_neighborFinset (betheGraph q) x z).mp hz)
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hzy h)

end AdjacencyOperator

/-! ### Bounded diagonal operators, random potential $V_\omega$, and $D_{\lambda,\omega}(z)^{-1}$ -/

section DiagonalAndAnderson

/-- Square-summability of pointwise products `x ↦ f x * ψ x` for bounded `f` and `ψ ∈ ℓ²(𝕋_q)`. -/
theorem memℓp_diagMul (q : ℕ) (f : BetheVertex q → ℂ)
    (hf : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) (ψ : BetheL2 q) :
    Memℓp (fun x : BetheVertex q ↦ f x * ψ x) 2 := by
  obtain ⟨B, hB⟩ := hf
  let M : ℝ := max B 0
  have hM : 0 ≤ M := le_max_right B 0
  have hfM : ∀ x, ‖f x‖ ≤ M := fun x ↦ (hB x).trans (le_max_left B 0)
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum : Summable fun x ↦ M ^ 2 * ‖ψ x‖ ^ 2 := by
    have hψ := (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hψ
    exact hψ.mul_left (M ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_) hsum
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM]; exact hfM x)) (sq_nonneg _)

private lemma diagMul_norm_sq_le (q : ℕ) (f : BetheVertex q → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ x, ‖f x‖ ≤ M) (ψ y : BetheL2 q) (hy : ∀ x, y x = f x * ψ x) :
    ‖y‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 := by
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, mul_pow, h2, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x ↦ ?_)
    ((lp.memℓp y).summable (by norm_num) |>.congr fun x ↦ by simp)
    (((lp.memℓp ψ).summable (by norm_num) |>.congr fun x ↦ by simp).mul_left (M ^ 2))
  rw [hy x, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM]; exact hfM x)) (sq_nonneg _)

/-- Bounded diagonal multiplication operator $(\mathrm{diag}(f)\psi)(x) = f(x)\psi(x)$ on
$\ell^2(\mathbb{T}_q)$ for a uniformly bounded sequence $f : \mathbb{T}_q \to \mathbb{C}$. -/
noncomputable def diagMulOp (q : ℕ) (f : BetheVertex q → ℂ)
    (hf : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) : BetheL2 q →L[ℂ] BetheL2 q :=
  let M : ℝ := max (Classical.choose hf) 0
  have hM : 0 ≤ M := le_max_right _ 0
  have hfM : ∀ x, ‖f x‖ ≤ M := fun x ↦ (Classical.choose_spec hf x).trans (le_max_left _ 0)
  LinearMap.mkContinuous
    ({ toFun := fun ψ ↦ ⟨fun x ↦ f x * ψ x, memℓp_diagMul q f hf ψ⟩
       map_add' := fun φ ψ ↦ by
         ext x
         change f x * (φ x + ψ x) = f x * φ x + f x * ψ x
         exact mul_add _ _ _
       map_smul' := fun c ψ ↦ by
         ext x
         change f x * (c * ψ x) = c * (f x * ψ x)
         exact mul_left_comm _ _ _ } : BetheL2 q →ₗ[ℂ] BetheL2 q)
    M
    (fun ψ ↦ by
      let y : BetheL2 q := ⟨fun x ↦ f x * ψ x, memℓp_diagMul q f hf ψ⟩
      change ‖y‖ ≤ M * ‖ψ‖
      have hsq := diagMul_norm_sq_le q f hM hfM ψ y fun _ ↦ rfl
      have h0 : 0 ≤ M * ‖ψ‖ := mul_nonneg hM (norm_nonneg ψ)
      nlinarith [norm_nonneg y, h0])

/-- Pointwise evaluation of `diagMulOp`. -/
@[simp, grind =]
theorem diagMulOp_apply (q : ℕ) (f : BetheVertex q → ℂ)
    (hf : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) (ψ : BetheL2 q) (x : BetheVertex q) :
    (diagMulOp q f hf ψ) x = f x * ψ x := rfl

/-- Operator norm bound $\| \mathrm{diag}(f) \| \le M$ whenever $|f(x)| \le M$ for all $x$. -/
theorem norm_diagMulOp_le (q : ℕ) (f : BetheVertex q → ℂ)
    (hf : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, ‖f x‖ ≤ M) :
    ‖diagMulOp q f hf‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun ψ ↦ ?_
  have hsq := diagMul_norm_sq_le q f hM hfM ψ (diagMulOp q f hf ψ) (diagMulOp_apply q f hf ψ)
  have h0 : 0 ≤ M * ‖ψ‖ := mul_nonneg hM (norm_nonneg ψ)
  nlinarith [norm_nonneg (diagMulOp q f hf ψ), h0]

/-- Product of two diagonal multiplication operators is the diagonal operator of their product. -/
theorem diagMulOp_mul_diagMulOp (q : ℕ) (f g : BetheVertex q → ℂ)
    (hf : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) (hg : ∃ M : ℝ, ∀ x, ‖g x‖ ≤ M)
    (hfg : ∃ M : ℝ, ∀ x, ‖f x * g x‖ ≤ M) :
    diagMulOp q f hf * diagMulOp q g hg = diagMulOp q (fun x ↦ f x * g x) hfg := by
  ext ψ x
  change ((diagMulOp q f hf) (diagMulOp q g hg ψ)) x = _
  simp [mul_assoc]

/-- The diagonal operator with entries identically `1` is the identity operator. -/
theorem diagMulOp_one (q : ℕ) (h1 : ∃ M : ℝ, ∀ _x : BetheVertex q, ‖(1 : ℂ)‖ ≤ M) :
    diagMulOp q (fun _ ↦ 1) h1 = 1 := by
  ext ψ x
  simp

/-- A diagonal multiplication operator with real entries is self-adjoint. -/
theorem isSelfAdjoint_diagMulOp (q : ℕ) (f : BetheVertex q → ℂ)
    (hf : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) (hreal : ∀ x, (f x).im = 0) :
    IsSelfAdjoint (diagMulOp q f hf) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  simp only [lp.inner_eq_tsum, RCLike.inner_apply]
  refine tsum_congr fun x ↦ ?_
  change ψ x * star ((diagMulOp q f hf φ) x) = (diagMulOp q f hf ψ) x * star (φ x)
  rw [diagMulOp_apply, diagMulOp_apply]
  have hstar : star (f x) = f x := Complex.conj_eq_iff_im.mpr (hreal x)
  rw [star_mul', hstar]
  ring

/-- Matrix elements of `diagMulOp` in the canonical vertex basis:
$\langle \delta_x, \mathrm{diag}(f)\delta_y \rangle = f(x)\,\delta_{xy}$. -/
theorem inner_deltaVertex_diagMulOp_deltaVertex (q : ℕ) (f : BetheVertex q → ℂ)
    (hf : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) (x y : BetheVertex q) :
    ⟪deltaVertex q x, diagMulOp q f hf (deltaVertex q y)⟫_ℂ = if x = y then f x else 0 := by
  rw [inner_deltaVertex_apply, diagMulOp_apply, deltaVertex_apply, eq_comm]
  split_ifs <;> simp

/-- The bounded random potential multiplication operator $(V_\omega \psi)(x) = \omega_x \psi(x)$ on
$\ell^2(\mathbb{T}_q)$. -/
noncomputable def potentialOp (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (ω₀ : Ω) : BetheL2 q →L[ℂ] BetheL2 q :=
  diagMulOp q (fun x ↦ (ω x ω₀ : ℂ))
    (let ⟨B, hB⟩ := hω_bdd; ⟨B, fun x ↦ by simpa using hB x ω₀⟩)

/-- Pointwise action of `potentialOp`: $(V_\omega \psi)(x) = \omega_x \psi(x)$. -/
@[simp, grind =]
theorem potentialOp_apply (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (ω₀ : Ω) (ψ : BetheL2 q) (x : BetheVertex q) :
    (potentialOp q ω hω_bdd ω₀ ψ) x = (ω x ω₀ : ℂ) * ψ x := rfl

/-- The potential operator $V_\omega$ is self-adjoint for every configuration $\omega_0$. -/
theorem isSelfAdjoint_potentialOp (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (ω₀ : Ω) :
    IsSelfAdjoint (potentialOp q ω hω_bdd ω₀) :=
  isSelfAdjoint_diagMulOp q _ _ fun _ ↦ Complex.ofReal_im _

/-- The Anderson Hamiltonian $H_{\lambda,\omega} = A + \lambda V_\omega$ on
$\ell^2(\mathbb{T}_q)$. -/
noncomputable def andersonOp (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) : BetheL2 q →L[ℂ] BetheL2 q :=
  adjacencyOp q + (lam : ℂ) • potentialOp q ω hω_bdd ω₀

/-- Definitional unfolding of `andersonOp`. -/
theorem andersonOp_def (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) :
    andersonOp q ω hω_bdd lam ω₀ = adjacencyOp q + (lam : ℂ) • potentialOp q ω hω_bdd ω₀ := rfl

/-- The Anderson Hamiltonian $H_{\lambda,\omega} = A + \lambda V_\omega$ is self-adjoint for every
real disorder $\lambda$ and configuration $\omega_0$. -/
theorem isSelfAdjoint_andersonOp (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) :
    IsSelfAdjoint (andersonOp q ω hω_bdd lam ω₀) := by
  rw [andersonOp_def]
  refine (isSelfAdjoint_adjacencyOp q).add ?_
  rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal,
    (isSelfAdjoint_potentialOp q ω hω_bdd ω₀).star_eq]

/-- Operator norm bound $\|H_{\lambda,\omega}\| \le (q + 1) + |\lambda| B$ whenever
$|\omega_x(\omega_0)| \le B$. -/
theorem norm_andersonOp_le (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) {B : ℝ} (hB : 0 ≤ B)
    (hωB : ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) :
    ‖andersonOp q ω hω_bdd lam ω₀‖ ≤ (q + 1 : ℝ) + |lam| * B := by
  rw [andersonOp_def]
  calc
    ‖adjacencyOp q + (lam : ℂ) • potentialOp q ω hω_bdd ω₀‖
        ≤ ‖adjacencyOp q‖ + ‖(lam : ℂ) • potentialOp q ω hω_bdd ω₀‖ := norm_add_le _ _
    _ ≤ (q + 1 : ℝ) + |lam| * B := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        · exact norm_adjacencyOp_le q
        · exact norm_diagMulOp_le q _ _ hB fun x ↦ by simpa using hωB x ω₀

/-- Pointwise upper bound $|(\lambda r - z)^{-1}| \le (\mathrm{Im}\, z)^{-1}$ for
$\mathrm{Im}\, z > 0$ and real $\lambda, r$. -/
theorem norm_diagResolvent_entry_le (lam r : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖((lam : ℂ) * (r : ℂ) - z)⁻¹‖ ≤ (z.im)⁻¹ := by
  have him : z.im ≤ ‖(lam : ℂ) * (r : ℂ) - z‖ := by
    calc
      z.im ≤ |((lam : ℂ) * (r : ℂ) - z).im| := by simp [abs_of_pos hz]
      _ ≤ ‖(lam : ℂ) * (r : ℂ) - z‖ := Complex.abs_im_le_norm _
  rw [norm_inv]
  exact inv_anti₀ hz him

/-- The inverse diagonal resolvent $D_{\lambda,\omega}(z)^{-1} = (\lambda V_\omega - z)^{-1}$
for $\mathrm{Im}\, z > 0$, acting by $(D_{\lambda,\omega}(z)^{-1}\psi)(x) =
(\lambda\omega_x - z)^{-1}\psi(x)$. -/
noncomputable def diagResolventInvOp (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (lam : ℝ) (ω₀ : Ω) (z : ℂ) (hz : 0 < z.im) : BetheL2 q →L[ℂ] BetheL2 q :=
  diagMulOp q (fun x ↦ ((lam : ℂ) * (ω x ω₀ : ℂ) - z)⁻¹)
    ⟨(z.im)⁻¹, fun x ↦ norm_diagResolvent_entry_le lam (ω x ω₀) hz⟩

/-- Pointwise evaluation of `diagResolventInvOp`:
$(D_{\lambda,\omega}(z)^{-1}\psi)(x) = (\lambda\omega_x - z)^{-1}\psi(x)$. -/
@[simp, grind =]
theorem diagResolventInvOp_apply (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (lam : ℝ) (ω₀ : Ω) (z : ℂ) (hz : 0 < z.im) (ψ : BetheL2 q) (x : BetheVertex q) :
    (diagResolventInvOp q ω lam ω₀ z hz ψ) x = ((lam : ℂ) * (ω x ω₀ : ℂ) - z)⁻¹ * ψ x := rfl

/-- Operator norm bound $\|D_{\lambda,\omega}(z)^{-1}\| \le (\mathrm{Im}\, z)^{-1}$ for
$\mathrm{Im}\, z > 0$. -/
theorem norm_diagResolventInvOp_le (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    ‖diagResolventInvOp q ω lam ω₀ z hz‖ ≤ (z.im)⁻¹ :=
  norm_diagMulOp_le q _ _ (inv_nonneg.mpr hz.le) fun x ↦ norm_diagResolvent_entry_le lam (ω x ω₀) hz

/-- Matrix elements of $D_{\lambda,\omega}(z)^{-1}$ in the canonical vertex basis:
$\langle \delta_x, D_{\lambda,\omega}(z)^{-1}\delta_y \rangle =
\delta_{xy} (\lambda\omega_x - z)^{-1}$. -/
theorem inner_deltaVertex_diagResolventInvOp_deltaVertex (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im)
    (x y : BetheVertex q) :
    ⟪deltaVertex q x, diagResolventInvOp q ω lam ω₀ z hz (deltaVertex q y)⟫_ℂ =
      if x = y then ((lam : ℂ) * (ω x ω₀ : ℂ) - z)⁻¹ else 0 :=
  inner_deltaVertex_diagMulOp_deltaVertex q _ _ x y

private lemma diagResolvent_entry_ne_zero (lam r : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (lam : ℂ) * (r : ℂ) - z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, add_zero, Complex.zero_im, zero_sub, neg_eq_zero] at him
  linarith

/-- Right inverse identity $(\lambda V_\omega - z) D_{\lambda,\omega}(z)^{-1} = 1$. -/
theorem diagOp_mul_diagResolventInvOp (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    ((lam : ℂ) • potentialOp q ω hω_bdd ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) *
      diagResolventInvOp q ω lam ω₀ z hz = 1 := by
  ext ψ x
  change (((lam : ℂ) • potentialOp q ω hω_bdd ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q))
    (diagResolventInvOp q ω lam ω₀ z hz ψ)) x = ψ x
  simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, potentialOp_apply, diagResolventInvOp_apply]
  rw [← mul_assoc (lam : ℂ), ← sub_mul, ← mul_assoc,
    mul_inv_cancel₀ (diagResolvent_entry_ne_zero lam (ω x ω₀) hz), one_mul]

/-- Left inverse identity $D_{\lambda,\omega}(z)^{-1} (\lambda V_\omega - z) = 1$. -/
theorem diagResolventInvOp_mul_diagOp (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    diagResolventInvOp q ω lam ω₀ z hz *
      ((lam : ℂ) • potentialOp q ω hω_bdd ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) = 1 := by
  ext ψ x
  change (diagResolventInvOp q ω lam ω₀ z hz
    (((lam : ℂ) • potentialOp q ω hω_bdd ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) ψ)) x = ψ x
  simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, potentialOp_apply, diagResolventInvOp_apply]
  rw [← mul_assoc, ← sub_mul, ← mul_assoc,
    inv_mul_cancel₀ (diagResolvent_entry_ne_zero lam (ω x ω₀) hz), one_mul]

/-- Resolvent factorization $H_{\lambda,\omega} - z = (1 + A D_{\lambda,\omega}(z)^{-1})
(\lambda V_\omega - z)$ for $\mathrm{Im}\, z > 0$. -/
theorem andersonOp_sub_smul_eq (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    andersonOp q ω hω_bdd lam ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q) =
      (1 + adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz) *
        ((lam : ℂ) • potentialOp q ω hω_bdd ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) := by
  rw [add_mul, one_mul, mul_assoc, diagResolventInvOp_mul_diagOp q ω hω_bdd lam ω₀ hz, mul_one,
    andersonOp_def, add_sub_assoc, add_comm]

end DiagonalAndAnderson

/-! ### Full resolvent, diagonal Green function, and averaged diagonal resolvent -/

section ResolventAndGreen

private lemma isUnit_sub_smul_of_isSelfAdjoint {q : ℕ} {H : BetheL2 q →L[ℂ] BetheL2 q}
    (hH : IsSelfAdjoint H) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) := by
  have hz_not_mem : z ∉ spectrum ℂ H := by
    intro hmem
    obtain ⟨r, -, hr⟩ := hH.spectrumRestricts.algebraMap_image ▸ hmem
    have him := congrArg Complex.im hr
    simp at him
    linarith
  have hres : IsUnit (z • (1 : BetheL2 q →L[ℂ] BetheL2 q) - H) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact not_not.mp hz_not_mem
  have hneg : H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q) =
      -(z • (1 : BetheL2 q →L[ℂ] BetheL2 q) - H) := by abel
  rw [hneg]
  exact hres.neg

private lemma opNorm_ringInverse_sub_smul_le {q : ℕ} {H : BetheL2 q →L[ℂ] BetheL2 q}
    (hH : IsSelfAdjoint H) {z : ℂ} (hz : 0 < z.im) :
    ‖Ring.inverse (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q))‖ ≤ (z.im)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hz.le) fun φ ↦ ?_
  set ψ := Ring.inverse (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) φ
  have hHψ : (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) ψ = φ := by
    change ((H - z • 1) * Ring.inverse (H - z • 1)) φ = φ
    rw [Ring.mul_inverse_cancel _ (isUnit_sub_smul_of_isSelfAdjoint hH hz)]
    rfl
  have him_inner : (⟪(H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) ψ, ψ⟫_ℂ).im =
      z.im * ‖ψ‖ ^ 2 := by
    have hsymm : (⟪H ψ, ψ⟫_ℂ).im = 0 := by
      have h1 : (starRingEnd ℂ) ⟪H ψ, ψ⟫_ℂ = ⟪H ψ, ψ⟫_ℂ := by
        rw [inner_conj_symm]
        exact (hH.isSymmetric ψ ψ).symm
      exact Complex.conj_eq_iff_im.mp h1
    have hself : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.sub_im, hsymm, Complex.mul_im, Complex.conj_re, Complex.conj_im, hself,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hineq : z.im * ‖ψ‖ ^ 2 ≤ ‖φ‖ * ‖ψ‖ := by
    calc
      z.im * ‖ψ‖ ^ 2 = (⟪φ, ψ⟫_ℂ).im := by rw [← hHψ, him_inner]
      _ ≤ |((⟪φ, ψ⟫_ℂ)).im| := le_abs_self _
      _ ≤ ‖⟪φ, ψ⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖φ‖ * ‖ψ‖ := norm_inner_le_norm φ ψ
  have hmul : z.im * ‖ψ‖ ≤ ‖φ‖ := by
    rcases eq_or_lt_of_le (norm_nonneg ψ) with h0 | hpos
    · rw [← h0, mul_zero]
      exact norm_nonneg φ
    · nlinarith
  calc
    ‖ψ‖ = (z.im)⁻¹ * (z.im * ‖ψ‖) := by rw [inv_mul_cancel_left₀ hz.ne']
    _ ≤ (z.im)⁻¹ * ‖φ‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hz.le)

private lemma norm_root_matrix_le {q : ℕ} (T : BetheL2 q →L[ℂ] BetheL2 q) :
    ‖⟪deltaVertex q (betheRoot q), T (deltaVertex q (betheRoot q))⟫_ℂ‖ ≤ ‖T‖ := by
  calc
    ‖⟪deltaVertex q (betheRoot q), T (deltaVertex q (betheRoot q))⟫_ℂ‖
        ≤ ‖deltaVertex q (betheRoot q)‖ * ‖T (deltaVertex q (betheRoot q))‖ :=
          norm_inner_le_norm _ _
    _ ≤ ‖deltaVertex q (betheRoot q)‖ * (‖T‖ * ‖deltaVertex q (betheRoot q)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T _) (norm_nonneg _)
    _ = ‖T‖ := by rw [norm_deltaVertex, mul_one, one_mul]

/-- The resolvent operator $(H_{\lambda,\omega} - z)^{-1}$ of the Anderson Hamiltonian on
$\ell^2(\mathbb{T}_q)$. -/
noncomputable def andersonResolventOp (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) (z : ℂ) :
    BetheL2 q →L[ℂ] BetheL2 q :=
  Ring.inverse (andersonOp q ω hω_bdd lam ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q))

/-- Definitional unfolding of `andersonResolventOp`. -/
theorem andersonResolventOp_def (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) (z : ℂ) :
    andersonResolventOp q ω hω_bdd lam ω₀ z =
      Ring.inverse (andersonOp q ω hω_bdd lam ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) := rfl

/-- Right resolvent identity $(H_{\lambda,\omega} - z)(H_{\lambda,\omega} - z)^{-1} = 1$ for
$\mathrm{Im}\, z > 0$. -/
theorem andersonOp_sub_smul_mul_andersonResolventOp (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B)
    (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    (andersonOp q ω hω_bdd lam ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) *
      andersonResolventOp q ω hω_bdd lam ω₀ z = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_sub_smul_of_isSelfAdjoint
    (isSelfAdjoint_andersonOp q ω hω_bdd lam ω₀) hz)

/-- Left resolvent identity $(H_{\lambda,\omega} - z)^{-1}(H_{\lambda,\omega} - z) = 1$ for
$\mathrm{Im}\, z > 0$. -/
theorem andersonResolventOp_mul_andersonOp_sub_smul (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B)
    (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    andersonResolventOp q ω hω_bdd lam ω₀ z *
      (andersonOp q ω hω_bdd lam ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_sub_smul_of_isSelfAdjoint
    (isSelfAdjoint_andersonOp q ω hω_bdd lam ω₀) hz)

/-- Standard resolvent norm bound $\|(H_{\lambda,\omega} - z)^{-1}\| \le (\mathrm{Im}\, z)^{-1}$
for $\mathrm{Im}\, z > 0$. -/
theorem norm_andersonResolventOp_le (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    ‖andersonResolventOp q ω hω_bdd lam ω₀ z‖ ≤ (z.im)⁻¹ :=
  opNorm_ringInverse_sub_smul_le (isSelfAdjoint_andersonOp q ω hω_bdd lam ω₀) hz

/-- Complex derivative of the resolvent $z \mapsto (H_{\lambda,\omega} - z)^{-1}$ at
$\mathrm{Im}\, z > 0$: $\frac{d}{dz}(H_{\lambda,\omega} - z)^{-1} =
(H_{\lambda,\omega} - z)^{-2}$. -/
theorem hasDerivAt_andersonResolventOp (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (andersonResolventOp q ω hω_bdd lam ω₀)
      (andersonResolventOp q ω hω_bdd lam ω₀ z * andersonResolventOp q ω hω_bdd lam ω₀ z) z := by
  let H := andersonOp q ω hω_bdd lam ω₀
  have hu : IsUnit (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) :=
    isUnit_sub_smul_of_isSelfAdjoint (isSelfAdjoint_andersonOp q ω hω_bdd lam ω₀) hz
  have h1 : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℂ (BetheL2 q →L[ℂ] BetheL2 q)
        (hu.unit⁻¹ : (BetheL2 q →L[ℂ] BetheL2 q)ˣ) (hu.unit⁻¹ : (BetheL2 q →L[ℂ] BetheL2 q)ˣ))
      (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) :=
    hasFDerivAt_ringInverse (𝕜 := ℂ) hu.unit
  have h2 : HasDerivAt (fun w : ℂ ↦ H - w • (1 : BetheL2 q →L[ℂ] BetheL2 q))
      (-(1 : BetheL2 q →L[ℂ] BetheL2 q)) z := by
    have hsub : (fun w : ℂ ↦ H - w • (1 : BetheL2 q →L[ℂ] BetheL2 q)) =
        (fun _ ↦ H) - fun w : ℂ ↦ w • (1 : BetheL2 q →L[ℂ] BetheL2 q) := rfl
    rw [hsub, show -(1 : BetheL2 q →L[ℂ] BetheL2 q) = 0 - 1 by abel]
    exact (hasDerivAt_const z H).sub
      (by simpa using (hasDerivAt_id z).smul_const (1 : BetheL2 q →L[ℂ] BetheL2 q))
  have hinv : Ring.inverse (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) =
      (hu.unit⁻¹ : (BetheL2 q →L[ℂ] BetheL2 q)ˣ) := by
    conv_lhs => rw [← hu.unit_spec]
    exact Ring.inverse_unit hu.unit
  have hcomp := h1.comp_hasDerivAt z h2
  convert hcomp using 1
  · ext w; rfl
  · change Ring.inverse (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) *
        Ring.inverse (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) = _
    rw [hinv]
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, mul_neg, neg_mul, neg_neg,
      mul_one]

/-- The diagonal Green function at the root:
$G_{\lambda,\omega}(0,0;z) = \langle \delta_0, (H_{\lambda,\omega} - z)^{-1} \delta_0 \rangle$. -/
noncomputable def diagGreen (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) (z : ℂ) : ℂ :=
  ⟪deltaVertex q (betheRoot q),
    andersonResolventOp q ω hω_bdd lam ω₀ z (deltaVertex q (betheRoot q))⟫_ℂ

/-- Definitional unfolding of `diagGreen`. -/
theorem diagGreen_def (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) (z : ℂ) :
    diagGreen q ω hω_bdd lam ω₀ z =
      ⟪deltaVertex q (betheRoot q),
        andersonResolventOp q ω hω_bdd lam ω₀ z (deltaVertex q (betheRoot q))⟫_ℂ := rfl

/-- Upper bound $|G_{\lambda,\omega}(0,0;z)| \le (\mathrm{Im}\, z)^{-1}$ for
$\mathrm{Im}\, z > 0$. -/
theorem norm_diagGreen_le (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    ‖diagGreen q ω hω_bdd lam ω₀ z‖ ≤ (z.im)⁻¹ :=
  (norm_root_matrix_le _).trans (norm_andersonResolventOp_le q ω hω_bdd lam ω₀ hz)

/-- Complex derivative of $z \mapsto G_{\lambda,\omega}(0,0;z)$ at $\mathrm{Im}\, z > 0$:
$\partial_z G_{\lambda,\omega}(0,0;z) =
\langle \delta_0, (H_{\lambda,\omega} - z)^{-2} \delta_0 \rangle$. -/
theorem hasDerivAt_diagGreen (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (diagGreen q ω hω_bdd lam ω₀)
      ⟪deltaVertex q (betheRoot q),
        (andersonResolventOp q ω hω_bdd lam ω₀ z * andersonResolventOp q ω hω_bdd lam ω₀ z)
          (deltaVertex q (betheRoot q))⟫_ℂ z := by
  let L : (BetheL2 q →L[ℂ] BetheL2 q) →L[ℂ] ℂ :=
    (innerSL ℂ (deltaVertex q (betheRoot q))).comp
      (ContinuousLinearMap.apply ℂ (BetheL2 q) (deltaVertex q (betheRoot q)))
  exact L.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_andersonResolventOp q ω hω_bdd lam ω₀ hz)

/-- The diagonal Green function $z \mapsto G_{\lambda,\omega}(0,0;z)$ is holomorphic on the
upper half-plane $\{z \in \mathbb{C} : \mathrm{Im}\, z > 0\}$. -/
theorem differentiableOn_diagGreen (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) :
    DifferentiableOn ℂ (diagGreen q ω hω_bdd lam ω₀) {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (hasDerivAt_diagGreen q ω hω_bdd lam ω₀ hz).differentiableAt.differentiableWithinAt

/-- The disorder-averaged diagonal resolvent
$m_\lambda(z) = \mathbb{E}[G_{\lambda,\omega}(0,0;z)]$. -/
noncomputable def avgDiagResolvent (q : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : BetheVertex q → Ω → ℝ) (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B)
    (lam : ℝ) (z : ℂ) : ℂ :=
  ∫ ω₀, diagGreen q ω hω_bdd lam ω₀ z ∂P

/-- Definitional unfolding of `avgDiagResolvent`. -/
theorem avgDiagResolvent_def (q : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : BetheVertex q → Ω → ℝ) (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B)
    (lam : ℝ) (z : ℂ) :
    avgDiagResolvent q P ω hω_bdd lam z = ∫ ω₀, diagGreen q ω hω_bdd lam ω₀ z ∂P := rfl

/-- Uniform bound $|m_\lambda(z)| \le (\mathrm{Im}\, z)^{-1}$ for $\mathrm{Im}\, z > 0$ when
$\mathbb{P}$ is a probability measure. -/
theorem norm_avgDiagResolvent_le (q : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖avgDiagResolvent q P ω hω_bdd lam z‖ ≤ (z.im)⁻¹ := by
  rw [avgDiagResolvent_def]
  calc
    ‖∫ ω₀, diagGreen q ω hω_bdd lam ω₀ z ∂P‖
        ≤ ∫ ω₀, ‖diagGreen q ω hω_bdd lam ω₀ z‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _ω₀, (z.im)⁻¹ ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun ω₀ ↦
              norm_diagGreen_le q ω hω_bdd lam ω₀ hz)
    _ = (z.im)⁻¹ := by simp

end ResolventAndGreen

/-! ### Independent identically distributed compactly supported potential predicate -/

section IIDPotential

/-- The random potential $\{\omega_x\}_{x \in \mathbb{T}_q}$ on $(\Omega, \mathbb{P})$ is
independent, identically distributed with compactly supported common law $\mu$, and uniformly
bounded (`hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B`). -/
structure IsBetheIIDPotential (q : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : BetheVertex q → Ω → ℝ) (μ : Measure ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) : Prop where
  measurable_coord : ∀ x, Measurable (ω x)
  indep : ProbabilityTheory.iIndepFun ω P
  identDistrib : ∀ x, MeasureTheory.Measure.map (ω x) P = μ
  compact_support : IsCompact μ.support

/-- Under `IsBetheIIDPotential` on a probability space $(\Omega, \mathbb{P})$, the common
single-site law $\mu$ is a probability measure on $\mathbb{R}$. -/
theorem IsBetheIIDPotential.isProbabilityMeasure_law {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ω : BetheVertex q → Ω → ℝ} {μ : Measure ℝ}
    {hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B}
    (hω : IsBetheIIDPotential q P ω μ hω_bdd) : IsProbabilityMeasure μ := by
  rw [← hω.identDistrib (betheRoot q)]
  exact ⟨by
    rw [Measure.map_apply (hω.measurable_coord (betheRoot q)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

end IIDPotential

end Papers.arxiv_2605_00478
