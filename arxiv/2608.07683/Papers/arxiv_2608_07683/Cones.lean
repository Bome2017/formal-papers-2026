module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran J. Tessler, Elad Tzalik, "The Structure
   of Cycles in Projective Geometry over $\mathbb{F}_q$", arXiv:2608.07683,
   https://arxiv.org/abs/2608.07683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07683.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-!
# Incidence Commutator, Cones, Orthogonal Duality, and Homology Vanishing

This module formalizes the incidence commutator identity, odd-dimensional exactness, cones on the
projective incidence complex, the ordered-basis cone construction and its equivariance,
orthogonal-complement duality between homology and cohomology, and vanishing of homology away from
the middle dimension in even-dimensional projective geometry over $\mathbb{F}_q$ with
coefficients in a field $K$ satisfying $(q + 1) 1_K = 0$.

## Main declarations

- **Incidence commutator and odd-dimensional exactness**: `incidence_commutator_zero`,
  `incidence_commutator_succ`, `incidence_commutator`, `incidence_commutator_restricted_zero`,
  `incidence_commutator_restricted_succ`, `incidence_commutator_restricted`,
  `odd_middle_cycle_filled`, `odd_middle_cycle_filled_restricted`,
  `cycles_eq_boundaries_of_odd_finrank`, `odd_dimensional_exactness`.
- **Cones and ordered-basis cone construction**: `Cone`, `Cone.mem_boundaries_of_mem_cycles`,
  `Cone.cycles_eq_boundaries`, `Cone.subsingleton_homology`, `orderedBasisPrefix`,
  `orderedBasisPrefix_def`, `orderedBasisPrefix_zero`, `orderedBasisPrefix_eq_top`,
  `orderedBasisPrefix_mono`, `orderedBasisPrefix_succ_of_lt`, `orderedBasisPrefix_map`,
  `coneRank`, `coneRank_le`, `coneSubspace`, `coneSubspace_def`, `le_coneSubspace`,
  `finrank_coneSubspace`, `coneSubspace_mono`, `coneSubspace'`, `coneSubspace'_def`,
  `coneSubspace'_eq`, `orderedBasisConeMap`, `orderedBasisConeMap_zero_basisChain`,
  `orderedBasisConeMap_succ_basisChain`, `orderedBasisConeMap_support_le`,
  `orderedBasisConeMap_identity_zero`, `orderedBasisConeMap_identity_succ`,
  `orderedBasisConeMap_identity_succ_add`, `orderedBasisConeMap_identity`, `orderedBasisCone`,
  `defaultCone`, `coneRank_mapEquiv`, `coneSubspace_mapEquiv`, `orderedBasisConeMap_mapEquiv`.
- **Orthogonal-complement duality and homology away from the middle**: `orthogonalGr`,
  `orthogonalGr_submodule`, `orthogonalGr_symm_submodule`, `orthogonalGr_le_iff`,
  `perpChainEquiv`, `perpChainEquiv_basisChain`, `cochainSupportSize_perpChainEquiv`,
  `coboundary_perpChainEquiv_zero`, `perpChainEquiv_boundaryMap`,
  `perpChainEquiv_boundaryMap_apply`, `perpChainEquiv_mem_cocycles_iff`,
  `perpChainEquiv_mem_coboundaries_iff`, `homologyEquivCohomology`, `stdSymmBilinForm`,
  `stdSymmBilinForm_isSymm`, `stdSymmBilinForm_nondegenerate`,
  `cocycles_eq_coboundaries_of_cycles_eq_boundaries`,
  `cycles_eq_boundaries_of_even_finrank_ne`, `homology_eq_zero_of_even_finrank_ne`.

## Source correspondence

- `stability.tex`: `incidence_commutator_zero`,
  `incidence_commutator_succ`, `incidence_commutator`, `incidence_commutator_restricted`,
  `odd_middle_cycle_filled`, `odd_middle_cycle_filled_restricted`.
- `stability.tex`:
  `cycles_eq_boundaries_of_odd_finrank`, `odd_dimensional_exactness`.
- `stability.tex` (Cone definition): `Cone`.
- `stability.tex`: `orderedBasisPrefix`, `coneRank`, `coneSubspace`,
  `coneSubspace_mono`, `orderedBasisConeMap`, `orderedBasisConeMap_support_le`,
  `orderedBasisConeMap_identity`, `orderedBasisCone`.
- `stability.tex`: `orderedBasisConeMap_mapEquiv`.
- `stability.tex`: `orthogonalGr`, `perpChainEquiv`,
  `cochainSupportSize_perpChainEquiv`, `coboundary_perpChainEquiv_zero`,
  `perpChainEquiv_boundaryMap`, `homologyEquivCohomology`, `stdSymmBilinForm`,
  `stdSymmBilinForm_isSymm`, `stdSymmBilinForm_nondegenerate`.
- `stability.tex`:
  `cycles_eq_boundaries_of_even_finrank_ne`, `homology_eq_zero_of_even_finrank_ne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07683

/-! ### 1. Incidence Commutator and Odd-Dimensional Exactness -/

section IncidenceCommutator

variable {Fq K M : Type*} [Field Fq] [Finite Fq] [AddCommGroup M] [Module Fq M]
  [FiniteDimensional Fq M]

private lemma card_supFinset_eq_card_subFinset_of_ne {k : ℕ}
    {U W : Grassmannian Fq (k + 1) M} (hUW : U ≠ W) :
    (supFinset (U.submodule ⊔ W.submodule) (k + 2)).card =
      (subFinset (U.submodule ⊓ W.submodule) k).card := by
  have hsub_ne : U.submodule ≠ W.submodule := Grassmannian.submodule_injective.ne hUW
  have hsum : Module.finrank Fq ↥(U.submodule ⊔ W.submodule) +
      Module.finrank Fq ↥(U.submodule ⊓ W.submodule) = 2 * (k + 1) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U.submodule W.submodule
    rw [U.finrank_submodule, W.finrank_submodule] at h
    omega
  have hsup_gt : k + 1 < Module.finrank Fq ↥(U.submodule ⊔ W.submodule) := by
    by_contra hle
    push Not at hle
    have hle_eq : Module.finrank Fq ↥(U.submodule ⊔ W.submodule) = k + 1 := by
      have hge : k + 1 ≤ Module.finrank Fq ↥(U.submodule ⊔ W.submodule) := by
        simpa [U.finrank_submodule] using
          Submodule.finrank_mono (le_sup_left : U.submodule ≤ U.submodule ⊔ W.submodule)
      exact le_antisymm hle hge
    have hUeq : U.submodule = U.submodule ⊔ W.submodule :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [U.finrank_submodule, hle_eq])
    have hWU : W.submodule ≤ U.submodule := hUeq ▸ le_sup_right
    exact hsub_ne (Submodule.eq_of_le_of_finrank_eq hWU
      (by rw [W.finrank_submodule, U.finrank_submodule])).symm
  rcases Nat.eq_or_lt_of_le hsup_gt with h_eq | h_gt
  · have ha : Module.finrank Fq ↥(U.submodule ⊔ W.submodule) = k + 2 := by omega
    have hb : Module.finrank Fq ↥(U.submodule ⊓ W.submodule) = k := by omega
    rw [card_supFinset (by rw [ha]), ha, Nat.sub_self, qBinom_zero_right,
      card_subFinset, hb, qBinom_self]
  · have hb : Module.finrank Fq ↥(U.submodule ⊓ W.submodule) < k := by omega
    have hempty : supFinset (U.submodule ⊔ W.submodule) (k + 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro Y hY
      have hle := Submodule.finrank_mono (mem_supFinset.mp hY)
      rw [Y.finrank_submodule] at hle
      omega
    rw [hempty, Finset.card_empty, card_subFinset, qBinom_eq_zero_of_lt _ hb]

/-- Degree-zero incidence commutator on $M$: $\partial_1 d_0^M x = [\dim M]_q \, x$. -/
theorem incidence_commutator_zero [CommRing K] (x : Chain Fq K M 0) :
    (boundaryMap 1 (coboundaryChain 0 x) : Chain Fq K M 0) =
      (qInt (Nat.card Fq) (Module.finrank Fq M) : K) • x := by
  suffices hbasis : ∀ U : Grassmannian Fq 0 M,
      (boundaryMap 1 (coboundaryChain 0 (basisChain U : Chain Fq K M 0)) : Chain Fq K M 0) =
        (qInt (Nat.card Fq) (Module.finrank Fq M) : K) • (basisChain U : Chain Fq K M 0) by
    rw [chain_eq_sum_basisChain x, map_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun U _ ↦ by
      rw [map_smul, map_smul, hbasis U, smul_comm]
  intro U
  ext W
  have hWU : W = U := (Grassmannian.subsingleton_zero).elim W U
  subst hWU
  rw [boundaryMap_apply_coeff, Finsupp.smul_apply, smul_eq_mul, basisChain_apply_self, mul_one]
  have hcard : ∀ Y : Grassmannian Fq 1 M,
      (coboundaryChain 0 (basisChain W : Chain Fq K M 0) Y : K) = 1 := fun Y ↦ by
    rw [coboundaryChain_apply_coeff]
    classical
    simp [basisChain_apply, mem_subFinset, W.submodule_eq_bot_iff.mpr rfl]
  rw [Finset.sum_congr rfl fun Y _ ↦ hcard Y, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_supFinset (by rw [W.finrank_submodule]; exact Nat.zero_le 1),
    W.finrank_submodule, Nat.sub_zero, Nat.sub_zero, ← qInt_eq_qBinom]

/-- Positive-degree incidence commutator on $M$: for every $k \in \mathbb{N}$ and
$x \in C_{k+1}(M; K)$,
$\partial_{k+2} d_{k+1}^M x - d_k^M \partial_{k+1} x = ([\dim M - (k + 1)]_q - [k + 1]_q) \, x$. -/
theorem incidence_commutator_succ [CommRing K] {k : ℕ} (x : Chain Fq K M (k + 1)) :
    HSub.hSub (α := Chain Fq K M (k + 1)) (β := Chain Fq K M (k + 1))
        (boundaryMap (k + 2) (coboundaryChain (k + 1) x))
        (coboundaryChain k (boundaryMap (k + 1) x)) =
      ((qInt (Nat.card Fq) (Module.finrank Fq M - (k + 1)) : K) -
        (qInt (Nat.card Fq) (k + 1) : K)) • x := by
  suffices hbasis : ∀ U : Grassmannian Fq (k + 1) M,
      HSub.hSub (α := Chain Fq K M (k + 1)) (β := Chain Fq K M (k + 1))
          (boundaryMap (k + 2) (coboundaryChain (k + 1) (basisChain U)))
          (coboundaryChain k (boundaryMap (k + 1) (basisChain U))) =
        ((qInt (Nat.card Fq) (Module.finrank Fq M - (k + 1)) : K) -
          (qInt (Nat.card Fq) (k + 1) : K)) • (basisChain U : Chain Fq K M (k + 1)) by
    rw [chain_eq_sum_basisChain x, map_sum, map_sum, map_sum, map_sum,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun U _ ↦ by
      rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub, hbasis U, smul_comm]
  intro U
  ext W
  rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    boundaryMap_apply_coeff, coboundaryChain_apply_coeff]
  classical
  have h1 : ∑ Y ∈ supFinset W.submodule (k + 2),
      coboundaryChain (k + 1) (basisChain U : Chain Fq K M (k + 1)) Y =
      ((supFinset (U.submodule ⊔ W.submodule) (k + 2)).card : K) := by
    have hinner : ∀ Y : Grassmannian Fq (k + 2) M,
        coboundaryChain (k + 1) (basisChain U : Chain Fq K M (k + 1)) Y =
          if U.submodule ≤ Y.submodule then (1 : K) else 0 := fun Y ↦ by
      rw [coboundaryChain_apply_coeff]
      simp [basisChain_apply, mem_subFinset]
    rw [Finset.sum_congr rfl fun Y _ ↦ hinner Y, Finset.sum_boole]
    congr 2
    ext Y
    simp [sup_le_iff, and_comm]
  have h2 : ∑ T ∈ subFinset W.submodule k,
      boundaryMap (k + 1) (basisChain U : Chain Fq K M (k + 1)) T =
      ((subFinset (U.submodule ⊓ W.submodule) k).card : K) := by
    have hinner : ∀ T : Grassmannian Fq k M,
        boundaryMap (k + 1) (basisChain U : Chain Fq K M (k + 1)) T =
          if T.submodule ≤ U.submodule then (1 : K) else 0 := fun T ↦ by
      rw [boundaryMap_basisChain, Finset.sum_apply']
      simp [basisChain_apply, mem_subFinset]
    rw [Finset.sum_congr rfl fun T _ ↦ hinner T, Finset.sum_boole]
    congr 2
    ext T
    simp [le_inf_iff, and_comm]
  rw [h1, h2]
  by_cases hUW : U = W
  · subst hUW
    rw [sup_idem, inf_idem, basisChain_apply_self, mul_one,
      card_supFinset (by rw [U.finrank_submodule]; exact Nat.le_succ _),
      U.finrank_submodule, show k + 2 - (k + 1) = 1 by omega, ← qInt_eq_qBinom,
      card_subFinset, U.finrank_submodule,
      ← qBinom_symm (Nat.card Fq) (Nat.le_succ k),
      show k + 1 - k = 1 by omega, ← qInt_eq_qBinom]
  · rw [basisChain_apply_of_ne hUW, mul_zero,
      card_supFinset_eq_card_subFinset_of_ne hUW, sub_self]

/-- General incidence commutator identity on $M$: for every $j \in \mathbb{N}$ and
$x \in C_j(M; K)$,
$\partial_{j+1} d_j^M x - d_{j-1}^M \partial_j x = ([\dim M - j]_q - [j]_q) \, x$
(with $d_{-1}^M = 0$). -/
theorem incidence_commutator [CommRing K] {j : ℕ} (x : Chain Fq K M j) :
    (boundaryMap (j + 1) (coboundaryChain j x) : Chain Fq K M j) -
        (match j, x with
        | 0, _ => (0 : Chain Fq K M 0)
        | k + 1, x => coboundaryChain k (boundaryMap (k + 1) x)) =
      ((qInt (Nat.card Fq) (Module.finrank Fq M - j) : K) - (qInt (Nat.card Fq) j : K)) • x := by
  cases j with
  | zero =>
    rw [sub_zero, Nat.sub_zero, qInt_zero, Nat.cast_zero, sub_zero]
    exact incidence_commutator_zero x
  | succ k => exact incidence_commutator_succ x

/-- Degree-zero incidence commutator restricted to a subspace $M \le V$: for $x \in C_0(V; K)$
supported in $M$, $\partial_1 d_0^M x = [\dim M]_q \, x$. -/
theorem incidence_commutator_restricted_zero [CommRing K] {V : Type*} [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] (M : Submodule Fq V)
    {x : Chain Fq K V 0} (hx : ∀ U ∈ x.support, U.submodule ≤ M) :
    (boundaryMap 1 (restrictedCoboundary M 0 x) : Chain Fq K V 0) =
      (qInt (Nat.card Fq) (Module.finrank Fq M) : K) • x := by
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp ((mem_range_subspaceChainIncl_iff).mpr hx)
  rw [restrictedCoboundary_subspaceChainIncl, boundaryMap_subspaceChainIncl,
    incidence_commutator_zero y, map_smul]

/-- Positive-degree incidence commutator restricted to a subspace $M \le V$: for
$k \in \mathbb{N}$ and $x \in C_{k+1}(V; K)$ supported in $M$,
$\partial_{k+2} d_{k+1}^M x - d_k^M \partial_{k+1} x = ([\dim M - (k + 1)]_q - [k + 1]_q) \, x$. -/
theorem incidence_commutator_restricted_succ [CommRing K] {V : Type*} [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] (M : Submodule Fq V) {k : ℕ}
    {x : Chain Fq K V (k + 1)} (hx : ∀ U ∈ x.support, U.submodule ≤ M) :
    HSub.hSub (α := Chain Fq K V (k + 1)) (β := Chain Fq K V (k + 1))
        (boundaryMap (k + 2) (restrictedCoboundary M (k + 1) x))
        (restrictedCoboundary M k (boundaryMap (k + 1) x)) =
      ((qInt (Nat.card Fq) (Module.finrank Fq M - (k + 1)) : K) -
        (qInt (Nat.card Fq) (k + 1) : K)) • x := by
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp ((mem_range_subspaceChainIncl_iff).mpr hx)
  have hbd1 : (boundaryMap (k + 1) (subspaceChainIncl M (k + 1) y) : Chain Fq K V k) =
      subspaceChainIncl M k (boundaryMap (k + 1) y) :=
    boundaryMap_subspaceChainIncl M (k + 1) y
  have hbd2 : (boundaryMap (k + 2) (subspaceChainIncl M (k + 2) (coboundaryChain (k + 1) y)) :
      Chain Fq K V (k + 1)) =
      subspaceChainIncl M (k + 1) (boundaryMap (k + 2) (coboundaryChain (k + 1) y)) :=
    boundaryMap_subspaceChainIncl M (k + 2) (coboundaryChain (k + 1) y)
  rw [restrictedCoboundary_subspaceChainIncl, hbd2, hbd1, restrictedCoboundary_subspaceChainIncl,
    ← map_sub, incidence_commutator_succ y, map_smul]

/-- Restricted incidence commutator identity for any $j \in \mathbb{N}$ and any chain
$x \in C_j(V; K)$ supported in $M \le V$. -/
theorem incidence_commutator_restricted [CommRing K] {V : Type*} [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] (M : Submodule Fq V) {j : ℕ}
    {x : Chain Fq K V j} (hx : ∀ U ∈ x.support, U.submodule ≤ M) :
    (boundaryMap (j + 1) (restrictedCoboundary M j x) : Chain Fq K V j) -
        (match j, x with
        | 0, _ => 0
        | k + 1, x => restrictedCoboundary M k (boundaryMap (k + 1) x)) =
      ((qInt (Nat.card Fq) (Module.finrank Fq M - j) : K) - (qInt (Nat.card Fq) j : K)) • x := by
  cases j with
  | zero =>
    rw [sub_zero, Nat.sub_zero, qInt_zero, Nat.cast_zero, sub_zero]
    exact incidence_commutator_restricted_zero M hx
  | succ k => exact incidence_commutator_restricted_succ M hx

/-- If $\dim M = 2j + 1$ and $(q + 1) 1_K = 0$, every $j$-cycle $z \in Z_j(M; K)$ is the
boundary of $q^{-j} d_j^M z$. -/
theorem odd_middle_cycle_filled [Field K] {j : ℕ}
    (hdim : Module.finrank Fq M = 2 * j + 1) (hq : (Nat.card Fq : K) + 1 = 0)
    {z : Chain Fq K M j} (hz : z ∈ cycles Fq K M j) :
    (boundaryMap (j + 1) (((Nat.card Fq : K) ^ j)⁻¹ • coboundaryChain j z) :
      Chain Fq K M j) = z := by
  have hsub : Module.finrank Fq M - j = j + 1 := by omega
  have hq_ne : (Nat.card Fq : K) ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hq
    exact one_ne_zero hq
  have hpow_ne : (Nat.card Fq : K) ^ j ≠ 0 := pow_ne_zero j hq_ne
  have hscalar : ((qInt (Nat.card Fq) (Module.finrank Fq M - j) : K) -
      (qInt (Nat.card Fq) j : K)) = (Nat.card Fq : K) ^ j := by
    rw [hsub, qInt_succ, Nat.cast_add, Nat.cast_pow, add_sub_cancel_left]
  have hcomm := incidence_commutator z
  have hcyc : boundaryMap j z = 0 := mem_cycles_iff.mp hz
  have hbd : (boundaryMap (j + 1) (coboundaryChain j z) : Chain Fq K M j) =
      ((Nat.card Fq : K) ^ j) • z := by
    cases j with
    | zero =>
      rw [sub_zero, hscalar] at hcomm
      exact hcomm
    | succ k =>
      change HSub.hSub (α := Chain Fq K M (k + 1)) (β := Chain Fq K M (k + 1))
          (boundaryMap (k + 2) (coboundaryChain (k + 1) z))
          (coboundaryChain k (boundaryMap (k + 1) z)) = _ at hcomm
      rw [hcyc, map_zero, sub_zero, hscalar] at hcomm
      exact hcomm
  rw [map_smul, hbd, smul_smul, inv_mul_cancel₀ hpow_ne, one_smul]

/-- Restricted cycle filling: if $M \le V$ has dimension $2j + 1$, $(q + 1) 1_K = 0$, and
$z \in Z_j(V; K)$ is supported in $M$, then $\partial_{j+1}(q^{-j} d_j^M z) = z$. -/
theorem odd_middle_cycle_filled_restricted [Field K] {V : Type*} [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] (M : Submodule Fq V) {j : ℕ}
    (hdim : Module.finrank Fq M = 2 * j + 1) (hq : (Nat.card Fq : K) + 1 = 0)
    {z : Chain Fq K V j} (hz : z ∈ cycles Fq K V j)
    (hsupp : ∀ U ∈ z.support, U.submodule ≤ M) :
    (boundaryMap (j + 1) (((Nat.card Fq : K) ^ j)⁻¹ • restrictedCoboundary M j z) :
      Chain Fq K V j) = z := by
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp ((mem_range_subspaceChainIncl_iff).mpr hsupp)
  have hy : y ∈ cycles Fq K M j := (subspaceChainIncl_mem_cycles_iff y).mp hz
  rw [restrictedCoboundary_subspaceChainIncl, ← map_smul, boundaryMap_subspaceChainIncl]
  exact congrArg (subspaceChainIncl M j) (odd_middle_cycle_filled hdim hq hy)

end IncidenceCommutator

section OddDimensionalExactness

private lemma chain_eq_zero_of_finrank_lt {Fq K V : Type*} [Field Fq] [CommRing K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {d : ℕ}
    (hd : Module.finrank Fq V < d) (x : Chain Fq K V d) : x = 0 := by
  ext U
  have hle : d ≤ Module.finrank Fq V := U.finrank_submodule ▸ Submodule.finrank_le U.submodule
  omega

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

/-- If $\dim V$ is odd and $(q + 1) 1_K = 0$, then $Z_t(V; K) = B_t(V; K)$ for every $t$. -/
theorem cycles_eq_boundaries_of_odd_finrank (hodd : Odd (Module.finrank Fq V))
    (hq : (Nat.card Fq : K) + 1 = 0) (t : ℕ) :
    cycles Fq K V t = boundaries Fq K V t := by
  refine le_antisymm ?_ (boundaries_le_cycles hq t)
  intro z hz
  rcases le_or_gt t (Module.finrank Fq V) with ht | ht
  · have hcomm := incidence_commutator z
    have hcyc : boundaryMap t z = 0 := mem_cycles_iff.mp hz
    have hpar : ¬ Even (Module.finrank Fq V) := Nat.not_even_iff_odd.mpr hodd
    cases t with
    | zero =>
      rw [sub_zero, Nat.sub_zero, qInt_zero, Nat.cast_zero, sub_zero,
        qInt_cast_eq_ite hq] at hcomm
      simp only [hpar, ↓reduceIte, one_smul] at hcomm
      exact mem_boundaries_iff.mpr ⟨coboundaryChain 0 z, hcomm⟩
    | succ k =>
      change HSub.hSub (α := Chain Fq K V (k + 1)) (β := Chain Fq K V (k + 1))
          (boundaryMap (k + 2) (coboundaryChain (k + 1) z))
          (coboundaryChain k (boundaryMap (k + 1) z)) = _ at hcomm
      rw [hcyc, map_zero, sub_zero] at hcomm
      have hopp : Even (Module.finrank Fq V - (k + 1)) ↔ ¬ Even (k + 1) := by
        have hsum : Module.finrank Fq V - (k + 1) + (k + 1) = Module.finrank Fq V :=
          Nat.sub_add_cancel ht
        rw [← hsum, Nat.even_add] at hpar
        tauto
      rw [qInt_cast_eq_ite hq, qInt_cast_eq_ite hq] at hcomm
      by_cases hk : Even (k + 1)
      · have hnot : ¬ Even (Module.finrank Fq V - (k + 1)) := fun h ↦ hopp.mp h hk
        simp only [hnot, ↓reduceIte, hk, sub_zero, one_smul] at hcomm
        exact mem_boundaries_iff.mpr ⟨coboundaryChain (k + 1) z, hcomm⟩
      · have hev : Even (Module.finrank Fq V - (k + 1)) := hopp.mpr hk
        simp only [hev, ↓reduceIte, hk, zero_sub] at hcomm
        refine mem_boundaries_iff.mpr ⟨-coboundaryChain (k + 1) z, ?_⟩
        rw [map_neg, hcomm, neg_smul, one_smul, neg_neg]
  · rw [chain_eq_zero_of_finrank_lt ht z]
    exact Submodule.zero_mem _

/-- Odd-dimensional exactness: if $\dim V$ is odd and $(q + 1) 1_K = 0$, then $H_t(V; K) = 0$
for every $t \in \mathbb{N}$. -/
theorem odd_dimensional_exactness (hodd : Odd (Module.finrank Fq V))
    (hq : (Nat.card Fq : K) + 1 = 0) (t : ℕ) :
    Subsingleton (Homology Fq K V t) :=
  (subsingleton_homology_iff hq t).mpr (cycles_eq_boundaries_of_odd_finrank hodd hq t)

end OddDimensionalExactness

/-! ### 2. Cones, Ordered-Basis Cone Construction, and Equivariance -/

section ConeDefinition

/-- A cone on $V$ through degree $k$: a family of linear maps $c_j : C_j(V; K) \to C_{j+1}(V; K)$
for $0 \le j \le k$ satisfying $\partial_1 c_0 = I$ and
$\partial_{j+2} c_{j+1} + c_j \partial_{j+1} = I$. -/
structure Cone (Fq K V : Type*) [Field Fq] [Finite Fq] [Field K] [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] (k : ℕ) where
  /-- The cone linear map $c_j : C_j(V; K) \to C_{j+1}(V; K)$ for each $j \le k$. -/
  map : ∀ j : ℕ, j ≤ k → Chain Fq K V j →ₗ[K] Chain Fq K V (j + 1)
  /-- Degree-$0$ cone identity $\partial_1 c_0 = I$ whenever $0 \le k$. -/
  cone_zero : ∀ hk : 0 ≤ k, boundaryMap 1 ∘ₗ map 0 hk = LinearMap.id
  /-- Degree-$(j + 1)$ cone identity $\partial_{j+2} c_{j+1} + c_j \partial_{j+1} = I$. -/
  cone_succ : ∀ j (hj : j + 1 ≤ k),
    HAdd.hAdd (α := Chain Fq K V (j + 1) →ₗ[K] Chain Fq K V (j + 1))
      (β := Chain Fq K V (j + 1) →ₗ[K] Chain Fq K V (j + 1))
      (boundaryMap (j + 2) ∘ₗ map (j + 1) hj)
      (map j (Nat.le_of_succ_le hj) ∘ₗ boundaryMap (j + 1)) = LinearMap.id

/-- Any cone through degree $k$ fills every $j$-cycle for $j \le k$. -/
theorem Cone.mem_boundaries_of_mem_cycles {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {k j : ℕ} (c : Cone Fq K V k)
    (hj : j ≤ k) {z : Chain Fq K V j} (hz : z ∈ cycles Fq K V j) :
    z ∈ boundaries Fq K V j := by
  cases j with
  | zero =>
    refine mem_boundaries_iff.mpr ⟨c.map 0 hj z, ?_⟩
    exact LinearMap.congr_fun (c.cone_zero hj) z
  | succ d =>
    refine mem_boundaries_iff.mpr ⟨c.map (d + 1) hj z, ?_⟩
    have h := LinearMap.congr_fun (c.cone_succ d hj) z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [mem_cycles_iff.mp hz, map_zero, add_zero] at h
    exact h

/-- Any cone through degree $k$ forces $Z_j(V; K) = B_j(V; K)$ for all $j \le k$ when
$(q + 1) 1_K = 0$. -/
theorem Cone.cycles_eq_boundaries {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {k j : ℕ} (c : Cone Fq K V k)
    (hq : (Nat.card Fq : K) + 1 = 0) (hj : j ≤ k) :
    cycles Fq K V j = boundaries Fq K V j :=
  le_antisymm (fun _ hz ↦ c.mem_boundaries_of_mem_cycles hj hz) (boundaries_le_cycles hq j)

/-- Any cone through degree $k$ implies $H_j(V; K) = 0$ for all $j \le k$ when
$(q + 1) 1_K = 0$. -/
theorem Cone.subsingleton_homology {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {k j : ℕ} (c : Cone Fq K V k)
    (hq : (Nat.card Fq : K) + 1 = 0) (hj : j ≤ k) :
    Subsingleton (Homology Fq K V j) :=
  (subsingleton_homology_iff hq j).mpr (c.cycles_eq_boundaries hq hj)

end ConeDefinition

section OrderedBasisPrefix

variable {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V]

/-- Submodule spanned by the first $s$ vectors of an ordered basis $\mathbf{b}$ of length $n$. -/
noncomputable def orderedBasisPrefix {n : ℕ} (b : Module.Basis (Fin n) Fq V) (s : ℕ) :
    Submodule Fq V :=
  Submodule.span Fq (b '' {i : Fin n | (i : ℕ) < s})

/-- Definitional unfolding of `orderedBasisPrefix`. -/
theorem orderedBasisPrefix_def {n : ℕ} (b : Module.Basis (Fin n) Fq V) (s : ℕ) :
    orderedBasisPrefix b s = Submodule.span Fq (b '' {i : Fin n | (i : ℕ) < s}) := rfl

/-- The empty prefix ($s = 0$) spans $\bot$. -/
@[simp]
theorem orderedBasisPrefix_zero {n : ℕ} (b : Module.Basis (Fin n) Fq V) :
    orderedBasisPrefix b 0 = ⊥ := by
  rw [orderedBasisPrefix_def]
  have hempty : {i : Fin n | (i : ℕ) < 0} = ∅ := by ext i; simp
  rw [hempty, Set.image_empty, Submodule.span_empty]

/-- Any prefix of length $s \ge n$ spans the entire space $V$. -/
theorem orderedBasisPrefix_eq_top {n : ℕ} (b : Module.Basis (Fin n) Fq V) {s : ℕ} (hs : n ≤ s) :
    orderedBasisPrefix b s = ⊤ := by
  rw [orderedBasisPrefix_def]
  have huniv : {i : Fin n | (i : ℕ) < s} = Set.univ := by
    ext i; simp [Nat.lt_of_lt_of_le i.isLt hs]
  rw [huniv, Set.image_univ, b.span_eq]

/-- Prefix subspaces are monotone in the prefix length $s$. -/
theorem orderedBasisPrefix_mono {n : ℕ} (b : Module.Basis (Fin n) Fq V) {s t : ℕ} (hst : s ≤ t) :
    orderedBasisPrefix b s ≤ orderedBasisPrefix b t := by
  refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
  exact Nat.lt_of_lt_of_le hi hst

/-- Extending a prefix from $s < n$ to $s + 1$ adjoins the line spanned by $b_s$. -/
theorem orderedBasisPrefix_succ_of_lt {n : ℕ} (b : Module.Basis (Fin n) Fq V) {s : ℕ}
    (hs : s < n) :
    orderedBasisPrefix b (s + 1) = orderedBasisPrefix b s ⊔ Fq ∙ b ⟨s, hs⟩ := by
  rw [orderedBasisPrefix_def, orderedBasisPrefix_def]
  have hins : {i : Fin n | (i : ℕ) < s + 1} = insert ⟨s, hs⟩ {i : Fin n | (i : ℕ) < s} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
    omega
  rw [hins, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- Pushing an ordered basis forward along $g : V \simeq_{\mathbb{F}_q} V$ sends prefix subspaces
to their images under $g$. -/
theorem orderedBasisPrefix_map {n : ℕ} (b : Module.Basis (Fin n) Fq V) (g : V ≃ₗ[Fq] V) (s : ℕ) :
    orderedBasisPrefix (b.map g) s = (orderedBasisPrefix b s).map g.toLinearMap := by
  rw [orderedBasisPrefix_def, orderedBasisPrefix_def, Submodule.map_span]
  congr 1
  ext w
  simp [Module.Basis.map_apply]

end OrderedBasisPrefix

section OrderedBasisCone

variable {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]

private lemma orderedBasisPrefix_succ_finrank_le {n : ℕ} (b : Module.Basis (Fin n) Fq V)
    (U : Submodule Fq V) (s : ℕ) :
    Module.finrank Fq ↥(U ⊔ orderedBasisPrefix b (s + 1)) ≤
      Module.finrank Fq ↥(U ⊔ orderedBasisPrefix b s) + 1 := by
  by_cases hs : s < n
  · rw [orderedBasisPrefix_succ_of_lt b hs, ← sup_assoc]
    by_cases hmem : b ⟨s, hs⟩ ∈ U ⊔ orderedBasisPrefix b s
    · rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))]
      exact Nat.le_succ _
    · rw [Submodule.finrank_sup_span_singleton hmem]
  · have hge : n ≤ s := Nat.le_of_not_lt hs
    rw [orderedBasisPrefix_eq_top b (Nat.le_succ_of_le hge), orderedBasisPrefix_eq_top b hge]
    exact Nat.le_succ _

private lemma exists_le_of_discrete_ivt (f : ℕ → ℕ) (hstep : ∀ s, f (s + 1) ≤ f s + 1)
    {k m : ℕ} (h0 : f 0 ≤ k) (hm : k ≤ f m) : ∃ r ≤ m, f r = k := by
  induction m with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 hm⟩
  | succ m ih =>
    rcases le_or_gt k (f m) with hkm | hmk
    · obtain ⟨r, hr, hfr⟩ := ih hkm
      exact ⟨r, Nat.le_succ_of_le hr, hfr⟩
    · have hk1 : k ≤ f (m + 1) := hm
      have hk2 : f (m + 1) ≤ f m + 1 := hstep m
      exact ⟨m + 1, le_rfl, by omega⟩

/-- Existence of a prefix index $r \le n$ attaining $\dim(W + \langle b_1, \dots, b_r \rangle) =
2j + 1$ when $2j + 1 \le n$. -/
theorem exists_finrank_sup_orderedBasisPrefix_eq {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (W : Grassmannian Fq j V) (hj : 2 * j + 1 ≤ n) :
    ∃ r, Module.finrank Fq ↥(W.submodule ⊔ orderedBasisPrefix b r) = 2 * j + 1 := by
  have hn : Module.finrank Fq V = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have h0 : Module.finrank Fq ↥(W.submodule ⊔ orderedBasisPrefix b 0) ≤ 2 * j + 1 := by
    rw [orderedBasisPrefix_zero, sup_bot_eq, W.finrank_submodule]
    omega
  have hm : 2 * j + 1 ≤ Module.finrank Fq ↥(W.submodule ⊔ orderedBasisPrefix b n) := by
    rw [orderedBasisPrefix_eq_top b le_rfl, sup_top_eq, finrank_top, hn]
    exact hj
  obtain ⟨r, -, hr⟩ := exists_le_of_discrete_ivt
    (fun s ↦ Module.finrank Fq ↥(W.submodule ⊔ orderedBasisPrefix b s))
    (orderedBasisPrefix_succ_finrank_le b W.submodule) h0 hm
  exact ⟨r, hr⟩

/-- The cone prefix index $r_{\mathbf{b}}(W)$: the least $r$ with
$\dim(W + \langle b_1, \dots, b_r \rangle) = 2j + 1$. -/
noncomputable def coneRank {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (W : Grassmannian Fq j V) (hj : 2 * j + 1 ≤ n) : ℕ :=
  Nat.find (exists_finrank_sup_orderedBasisPrefix_eq b W hj)

/-- Bound $r_{\mathbf{b}}(W) \le n$. -/
theorem coneRank_le {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ} (W : Grassmannian Fq j V)
    (hj : 2 * j + 1 ≤ n) : coneRank b W hj ≤ n := by
  have hn : Module.finrank Fq V = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have h0 : Module.finrank Fq ↥(W.submodule ⊔ orderedBasisPrefix b 0) ≤ 2 * j + 1 := by
    rw [orderedBasisPrefix_zero, sup_bot_eq, W.finrank_submodule]
    omega
  have hm : 2 * j + 1 ≤ Module.finrank Fq ↥(W.submodule ⊔ orderedBasisPrefix b n) := by
    rw [orderedBasisPrefix_eq_top b le_rfl, sup_top_eq, finrank_top, hn]
    exact hj
  obtain ⟨r, hrn, hfr⟩ := exists_le_of_discrete_ivt
    (fun s ↦ Module.finrank Fq ↥(W.submodule ⊔ orderedBasisPrefix b s))
    (orderedBasisPrefix_succ_finrank_le b W.submodule) h0 hm
  exact (Nat.find_min' (exists_finrank_sup_orderedBasisPrefix_eq b W hj) hfr).trans hrn

/-- The cone subspace
$M_{\mathbf{b}}(W) = W + \langle b_1, \dots, b_{r_{\mathbf{b}}(W)} \rangle$. -/
noncomputable def coneSubspace {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (W : Grassmannian Fq j V) (hj : 2 * j + 1 ≤ n) : Submodule Fq V :=
  W.submodule ⊔ orderedBasisPrefix b (coneRank b W hj)

/-- Definitional unfolding of `coneSubspace`. -/
theorem coneSubspace_def {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (W : Grassmannian Fq j V) (hj : 2 * j + 1 ≤ n) :
    coneSubspace b W hj = W.submodule ⊔ orderedBasisPrefix b (coneRank b W hj) := rfl

/-- Every $W \in \mathrm{Gr}_j(V)$ is contained in $M_{\mathbf{b}}(W)$. -/
theorem le_coneSubspace {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (W : Grassmannian Fq j V) (hj : 2 * j + 1 ≤ n) :
    W.submodule ≤ coneSubspace b W hj := le_sup_left

/-- Dimension of the cone subspace: $\dim M_{\mathbf{b}}(W) = 2j + 1$. -/
theorem finrank_coneSubspace {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (W : Grassmannian Fq j V) (hj : 2 * j + 1 ≤ n) :
    Module.finrank Fq (coneSubspace b W hj) = 2 * j + 1 :=
  Nat.find_spec (exists_finrank_sup_orderedBasisPrefix_eq b W hj)

/-- Monotonicity of cone subspaces: if $U \in \mathrm{Gr}_j(V)$, $W \in \mathrm{Gr}_{j+1}(V)$,
$U \le W$, and $2(j + 1) + 1 \le n$, then $M_{\mathbf{b}}(U) \le M_{\mathbf{b}}(W)$. -/
theorem coneSubspace_mono {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    {U : Grassmannian Fq j V} {W : Grassmannian Fq (j + 1) V} (hUW : U.submodule ≤ W.submodule)
    (hjW : 2 * (j + 1) + 1 ≤ n) :
    coneSubspace b U (by omega) ≤ coneSubspace b W hjW := by
  let r := coneRank b W hjW
  have hrW : Module.finrank Fq ↥(W.submodule ⊔ orderedBasisPrefix b r) = 2 * (j + 1) + 1 :=
    finrank_coneSubspace b W hjW
  have hnotle : ¬ W.submodule ≤ U.submodule := fun hWU ↦ by
    have hle := Submodule.finrank_mono hWU
    rw [W.finrank_submodule, U.finrank_submodule] at hle
    omega
  obtain ⟨v, hvW, hvU⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  have hWspan : U.submodule ⊔ Fq ∙ v = W.submodule :=
    Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hUW hvW hvU
      (by rw [W.finrank_submodule, U.finrank_submodule])
  have hsup_eq : W.submodule ⊔ orderedBasisPrefix b r =
      (U.submodule ⊔ orderedBasisPrefix b r) ⊔ Fq ∙ v := by
    rw [← hWspan]; ac_rfl
  have hle_fin : Module.finrank Fq ↥(W.submodule ⊔ orderedBasisPrefix b r) ≤
      Module.finrank Fq ↥(U.submodule ⊔ orderedBasisPrefix b r) + 1 := by
    rw [hsup_eq]
    by_cases hv : v ∈ U.submodule ⊔ orderedBasisPrefix b r
    · rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))]
      exact Nat.le_succ _
    · rw [Submodule.finrank_sup_span_singleton hv]
  have h0 : Module.finrank Fq ↥(U.submodule ⊔ orderedBasisPrefix b 0) ≤ 2 * j + 1 := by
    rw [orderedBasisPrefix_zero, sup_bot_eq, U.finrank_submodule]
    omega
  have hm : 2 * j + 1 ≤ Module.finrank Fq ↥(U.submodule ⊔ orderedBasisPrefix b r) := by omega
  obtain ⟨s, hsr, hfs⟩ := exists_le_of_discrete_ivt
    (fun s ↦ Module.finrank Fq ↥(U.submodule ⊔ orderedBasisPrefix b s))
    (orderedBasisPrefix_succ_finrank_le b U.submodule) h0 hm
  have hrank : coneRank b U (by omega) ≤ r :=
    (Nat.find_min' (exists_finrank_sup_orderedBasisPrefix_eq b U (by omega)) hfs).trans hsr
  exact sup_le_sup hUW (orderedBasisPrefix_mono b hrank)

/-- Equivariance of the cone prefix index under $g \in \mathrm{GL}(V)$:
$r_{g\mathbf{b}}(gW) = r_{\mathbf{b}}(W)$. -/
theorem coneRank_mapEquiv {n : ℕ} (b : Module.Basis (Fin n) Fq V) (g : V ≃ₗ[Fq] V) {j : ℕ}
    (W : Grassmannian Fq j V) (hj : 2 * j + 1 ≤ n) :
    coneRank (b.map g) (Grassmannian.mapEquiv g W) hj = coneRank b W hj := by
  have hdim : ∀ s : ℕ,
      Module.finrank Fq ↥((Grassmannian.mapEquiv g W).submodule ⊔ orderedBasisPrefix (b.map g) s) =
        Module.finrank Fq ↥(W.submodule ⊔ orderedBasisPrefix b s) := fun s ↦ by
    rw [Grassmannian.mapEquiv_submodule, orderedBasisPrefix_map, ← Submodule.map_sup]
    exact ((W.submodule ⊔ orderedBasisPrefix b s).equivMapOfInjective g.toLinearMap
      g.injective).symm.finrank_eq
  simp_rw [coneRank, hdim]

/-- Equivariance of cone subspaces under $g \in \mathrm{GL}(V)$:
$M_{g\mathbf{b}}(gW) = g M_{\mathbf{b}}(W)$. -/
theorem coneSubspace_mapEquiv {n : ℕ} (b : Module.Basis (Fin n) Fq V) (g : V ≃ₗ[Fq] V) {j : ℕ}
    (W : Grassmannian Fq j V) (hj : 2 * j + 1 ≤ n) :
    coneSubspace (b.map g) (Grassmannian.mapEquiv g W) hj =
      (coneSubspace b W hj).map g.toLinearMap := by
  rw [coneSubspace_def, coneSubspace_def, coneRank_mapEquiv, Grassmannian.mapEquiv_submodule,
    orderedBasisPrefix_map, Submodule.map_sup]

/-- Totalized cone subspace equal to `coneSubspace` when $2j + 1 \le n$ and $\top$ otherwise. -/
noncomputable def coneSubspace' {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (W : Grassmannian Fq j V) : Submodule Fq V :=
  if hj : 2 * j + 1 ≤ n then coneSubspace b W hj else ⊤

/-- Definitional unfolding of `coneSubspace'`. -/
theorem coneSubspace'_def {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (W : Grassmannian Fq j V) :
    coneSubspace' b W = if hj : 2 * j + 1 ≤ n then coneSubspace b W hj else ⊤ := rfl

/-- When $2j + 1 \le n$, `coneSubspace'` agrees with `coneSubspace`. -/
theorem coneSubspace'_eq {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (W : Grassmannian Fq j V) (hj : 2 * j + 1 ≤ n) :
    coneSubspace' b W = coneSubspace b W hj := by
  simp [coneSubspace'_def, hj]

end OrderedBasisCone

section OrderedBasisConeMaps

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

/-- The ordered-basis cone map $c_{\mathbf{b}, j} : C_j(V; K) \to C_{j+1}(V; K)$ defined
recursively by $c_{\mathbf{b}, j}[W] = q^{-j} d_j^{M_{\mathbf{b}}(W)}([W] - c_{\mathbf{b}, j-1}
(\partial_j [W]))$. -/
noncomputable def orderedBasisConeMap [Field K] {n : ℕ} (b : Module.Basis (Fin n) Fq V) :
    (j : ℕ) → Chain Fq K V j →ₗ[K] Chain Fq K V (j + 1)
  | 0 =>
    Finsupp.linearCombination K fun W : Grassmannian Fq 0 V ↦
      restrictedCoboundary (coneSubspace' b W) 0 (basisChain W)
  | j + 1 =>
    Finsupp.linearCombination K fun W : Grassmannian Fq (j + 1) V ↦
      ((Nat.card Fq : K) ^ (j + 1))⁻¹ •
        restrictedCoboundary (coneSubspace' b W) (j + 1)
          (basisChain W - orderedBasisConeMap b j (boundaryMap (j + 1) (basisChain W)))

/-- Evaluation of `orderedBasisConeMap b 0` on a basis chain `[W]`. -/
theorem orderedBasisConeMap_zero_basisChain [Field K] {n : ℕ} (b : Module.Basis (Fin n) Fq V)
    (W : Grassmannian Fq 0 V) :
    (orderedBasisConeMap b 0 (basisChain W) : Chain Fq K V 1) =
      restrictedCoboundary (coneSubspace' b W) 0 (basisChain W) := by
  change Finsupp.linearCombination K
    (fun W' : Grassmannian Fq 0 V ↦
      (restrictedCoboundary (coneSubspace' b W') 0 (basisChain W') : Chain Fq K V 1))
    (Finsupp.single W 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Evaluation of `orderedBasisConeMap b (j + 1)` on a basis chain `[W]`. -/
theorem orderedBasisConeMap_succ_basisChain [Field K] {n : ℕ} (b : Module.Basis (Fin n) Fq V)
    {j : ℕ} (W : Grassmannian Fq (j + 1) V) :
    (orderedBasisConeMap b (j + 1) (basisChain W) : Chain Fq K V (j + 2)) =
      ((Nat.card Fq : K) ^ (j + 1))⁻¹ •
        restrictedCoboundary (coneSubspace' b W) (j + 1)
          (basisChain W - orderedBasisConeMap b j (boundaryMap (j + 1) (basisChain W))) := by
  change Finsupp.linearCombination K
    (fun W' : Grassmannian Fq (j + 1) V ↦
      ((Nat.card Fq : K) ^ (j + 1))⁻¹ •
        (restrictedCoboundary (coneSubspace' b W') (j + 1)
          (basisChain W' - orderedBasisConeMap b j (boundaryMap (j + 1) (basisChain W'))) :
          Chain Fq K V (j + 2)))
    (Finsupp.single W 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Support assertion for the ordered-basis cone: whenever $2j + 1 \le n$, every subspace in the
support of $c_{\mathbf{b}, j}[W]$ is contained in $M_{\mathbf{b}}(W)$. -/
theorem orderedBasisConeMap_support_le [Field K] {n : ℕ} (b : Module.Basis (Fin n) Fq V)
    {j : ℕ} (hj : 2 * j + 1 ≤ n) (W : Grassmannian Fq j V) {Y : Grassmannian Fq (j + 1) V}
    (hY : Y ∈ (orderedBasisConeMap b j (basisChain W) : Chain Fq K V (j + 1)).support) :
    Y.submodule ≤ coneSubspace b W hj := by
  cases j with
  | zero =>
    rw [orderedBasisConeMap_zero_basisChain, coneSubspace'_eq b W hj] at hY
    exact restrictedCoboundary_support_le _ hY
  | succ k =>
    rw [orderedBasisConeMap_succ_basisChain, coneSubspace'_eq b W hj] at hY
    exact restrictedCoboundary_support_le _ (Finsupp.support_smul hY)

omit [Finite Fq] [FiniteDimensional Fq V] in
private lemma support_sub_le [CommRing K] {d : ℕ} {x y : Chain Fq K V d} {M : Submodule Fq V}
    (hx : ∀ U ∈ x.support, U.submodule ≤ M) (hy : ∀ U ∈ y.support, U.submodule ≤ M) :
    ∀ U ∈ (x - y).support, U.submodule ≤ M := by
  intro U hU
  by_contra hUM
  have hx0 : x U = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hUM (hx U h)
  have hy0 : y U = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hUM (hy U h)
  exact Finsupp.mem_support_iff.mp hU (by simp [hx0, hy0])

omit [Finite Fq] [FiniteDimensional Fq V] in
private lemma support_sum_le [CommRing K] {d : ℕ} {ι : Type*} {s : Finset ι}
    {f : ι → Chain Fq K V d} {M : Submodule Fq V}
    (hf : ∀ i ∈ s, ∀ U ∈ (f i).support, U.submodule ≤ M) :
    ∀ U ∈ (∑ i ∈ s, f i).support, U.submodule ≤ M := by
  intro U hU
  by_contra hUM
  have hzero : (∑ i ∈ s, f i) U = 0 := by
    rw [Finset.sum_apply']
    exact Finset.sum_eq_zero fun i hi ↦
      Finsupp.notMem_support_iff.mp fun hmem ↦ hUM (hf i hi U hmem)
  exact Finsupp.mem_support_iff.mp hU hzero

/-- Degree-zero cone identity for `orderedBasisConeMap`: when $1 \le n$ and $(q + 1) 1_K = 0$,
$\partial_1 c_{\mathbf{b}, 0}(x) = x$. -/
theorem orderedBasisConeMap_identity_zero [Field K] {n : ℕ} (b : Module.Basis (Fin n) Fq V)
    (hn : 1 ≤ n) (hq : (Nat.card Fq : K) + 1 = 0) (x : Chain Fq K V 0) :
    (boundaryMap 1 (orderedBasisConeMap b 0 x) : Chain Fq K V 0) = x := by
  suffices hbasis : ∀ W : Grassmannian Fq 0 V,
      (boundaryMap 1 (orderedBasisConeMap b 0 (basisChain W : Chain Fq K V 0)) :
        Chain Fq K V 0) = basisChain W by
    rw [chain_eq_sum_basisChain x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun W _ ↦ by rw [map_smul, map_smul, hbasis W]
  intro W
  rw [orderedBasisConeMap_zero_basisChain, coneSubspace'_eq b W hn]
  have h := odd_middle_cycle_filled_restricted (coneSubspace b W hn)
    (finrank_coneSubspace b W hn) hq (z := (basisChain W : Chain Fq K V 0))
    (mem_cycles_iff.mpr (by simp))
    (fun U hU ↦ by
      simp only [support_basisChain, Finset.mem_singleton] at hU
      rw [hU]
      exact le_coneSubspace b W hn)
  rwa [pow_zero, inv_one, one_smul] at h

/-- Positive-degree cone identity for `orderedBasisConeMap`: when $2(j + 1) + 1 \le n$ and
$(q + 1) 1_K = 0$,
$\partial_{j+2} c_{\mathbf{b}, j+1}(x) = x - c_{\mathbf{b}, j}(\partial_{j+1} x)$. -/
theorem orderedBasisConeMap_identity_succ [Field K] {n : ℕ} (b : Module.Basis (Fin n) Fq V)
    {j : ℕ} (hj : 2 * (j + 1) + 1 ≤ n) (hq : (Nat.card Fq : K) + 1 = 0)
    (x : Chain Fq K V (j + 1)) :
    (boundaryMap (j + 2) (orderedBasisConeMap b (j + 1) x) : Chain Fq K V (j + 1)) =
      x - orderedBasisConeMap b j (boundaryMap (j + 1) x) := by
  induction j with
  | zero =>
    suffices hbasis : ∀ W : Grassmannian Fq 1 V,
        (boundaryMap 2 (orderedBasisConeMap b 1 (basisChain W : Chain Fq K V 1)) :
          Chain Fq K V 1) =
          basisChain W - orderedBasisConeMap b 0 (boundaryMap 1 (basisChain W)) by
      rw [chain_eq_sum_basisChain x, map_sum, map_sum, map_sum, map_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun W _ ↦ by
        rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub, hbasis W]
    intro W
    rw [orderedBasisConeMap_succ_basisChain, coneSubspace'_eq b W hj]
    let M := coneSubspace b W hj
    let z : Chain Fq K V 1 := basisChain W - orderedBasisConeMap b 0 (boundaryMap 1 (basisChain W))
    have hz_supp : ∀ Y ∈ z.support, Y.submodule ≤ M := by
      refine support_sub_le (fun Y hY ↦ ?_) ?_
      · simp only [support_basisChain, Finset.mem_singleton] at hY
        rw [hY]
        exact le_coneSubspace b W hj
      · rw [boundaryMap_basisChain, map_sum]
        refine support_sum_le fun U hU Y hY ↦ ?_
        have hUW : U.submodule ≤ W.submodule := mem_subFinset.mp hU
        exact (orderedBasisConeMap_support_le b (by omega) U hY).trans
          (coneSubspace_mono b hUW hj)
    have hz_cyc : z ∈ cycles Fq K V 1 := by
      rw [mem_cycles_iff]
      change boundaryMap 1
        (basisChain W - orderedBasisConeMap b 0 (boundaryMap 1 (basisChain W))) = 0
      rw [map_sub, orderedBasisConeMap_identity_zero b (by omega) hq, sub_self]
    exact odd_middle_cycle_filled_restricted M (finrank_coneSubspace b W hj) hq hz_cyc hz_supp
  | succ k ih =>
    suffices hbasis : ∀ W : Grassmannian Fq (k + 2) V,
        (boundaryMap (k + 3) (orderedBasisConeMap b (k + 2) (basisChain W : Chain Fq K V (k + 2))) :
          Chain Fq K V (k + 2)) =
          basisChain W - orderedBasisConeMap b (k + 1) (boundaryMap (k + 2) (basisChain W)) by
      rw [chain_eq_sum_basisChain x, map_sum, map_sum, map_sum, map_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun W _ ↦ by
        rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub, hbasis W]
    intro W
    rw [orderedBasisConeMap_succ_basisChain, coneSubspace'_eq b W hj]
    let M := coneSubspace b W hj
    let z : Chain Fq K V (k + 2) :=
      basisChain W - orderedBasisConeMap b (k + 1) (boundaryMap (k + 2) (basisChain W))
    have hz_supp : ∀ Y ∈ z.support, Y.submodule ≤ M := by
      refine support_sub_le (fun Y hY ↦ ?_) ?_
      · simp only [support_basisChain, Finset.mem_singleton] at hY
        rw [hY]
        exact le_coneSubspace b W hj
      · rw [boundaryMap_basisChain, map_sum]
        refine support_sum_le fun U hU Y hY ↦ ?_
        have hUW : U.submodule ≤ W.submodule := mem_subFinset.mp hU
        exact (orderedBasisConeMap_support_le b (by omega) U hY).trans
          (coneSubspace_mono b hUW hj)
    have hz_cyc : z ∈ cycles Fq K V (k + 2) := by
      rw [mem_cycles_iff]
      change (boundaryMap (k + 2)
        (basisChain W - orderedBasisConeMap b (k + 1) (boundaryMap (k + 2) (basisChain W))) :
        Chain Fq K V (k + 1)) = 0
      have hih : (boundaryMap (k + 2)
          (orderedBasisConeMap b (k + 1) (boundaryMap (k + 2) (basisChain W))) :
          Chain Fq K V (k + 1)) =
          (boundaryMap (k + 2) (basisChain W) : Chain Fq K V (k + 1)) -
            orderedBasisConeMap b k (boundaryMap (k + 1) (boundaryMap (k + 2) (basisChain W))) :=
        ih (by omega) (boundaryMap (k + 2) (basisChain W))
      rw [map_sub, hih, boundaryMap_comp_boundaryMap hq (k + 1) (basisChain W),
        map_zero, sub_zero, sub_self]
    exact odd_middle_cycle_filled_restricted M (finrank_coneSubspace b W hj) hq hz_cyc hz_supp

/-- Additive form of the positive-degree cone identity:
$\partial_{j+2} c_{\mathbf{b}, j+1}(x) + c_{\mathbf{b}, j}(\partial_{j+1} x) = x$. -/
theorem orderedBasisConeMap_identity_succ_add [Field K] {n : ℕ} (b : Module.Basis (Fin n) Fq V)
    {j : ℕ} (hj : 2 * (j + 1) + 1 ≤ n) (hq : (Nat.card Fq : K) + 1 = 0)
    (x : Chain Fq K V (j + 1)) :
    HAdd.hAdd (α := Chain Fq K V (j + 1)) (β := Chain Fq K V (j + 1))
      (boundaryMap (j + 2) (orderedBasisConeMap b (j + 1) x))
      (orderedBasisConeMap b j (boundaryMap (j + 1) x)) = x := by
  rw [orderedBasisConeMap_identity_succ b hj hq x, sub_add_cancel]

/-- General cone identity for `orderedBasisConeMap`: when $2j + 1 \le n$ and $(q + 1) 1_K = 0$,
$\partial_{j+1} c_{\mathbf{b}, j}(x) = x - c_{\mathbf{b}, j-1}(\partial_j x)$ (with
$c_{\mathbf{b}, -1} = 0$). -/
theorem orderedBasisConeMap_identity [Field K] {n : ℕ} (b : Module.Basis (Fin n) Fq V)
    {j : ℕ} (hj : 2 * j + 1 ≤ n) (hq : (Nat.card Fq : K) + 1 = 0) (x : Chain Fq K V j) :
    (boundaryMap (j + 1) (orderedBasisConeMap b j x) : Chain Fq K V j) =
      HSub.hSub (α := Chain Fq K V j) (β := Chain Fq K V j) x
        (match j, x with
        | 0, _ => (0 : Chain Fq K V 0)
        | k + 1, x => orderedBasisConeMap b k (boundaryMap (k + 1) x)) := by
  cases j with
  | zero =>
    rw [sub_zero]
    exact orderedBasisConeMap_identity_zero b (by omega) hq x
  | succ k => exact orderedBasisConeMap_identity_succ b hj hq x

/-- The ordered-basis cone on $V$ through degree $k$ whenever $2k + 1 \le n$ and
$(q + 1) 1_K = 0$. -/
noncomputable def orderedBasisCone [Field K] {n : ℕ} (b : Module.Basis (Fin n) Fq V) {k : ℕ}
    (hk : 2 * k + 1 ≤ n) (hq : (Nat.card Fq : K) + 1 = 0) : Cone Fq K V k where
  map j _ := orderedBasisConeMap b j
  cone_zero hk0 := LinearMap.ext fun x ↦ orderedBasisConeMap_identity_zero b (by omega) hq x
  cone_succ j hj := LinearMap.ext fun x ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    exact orderedBasisConeMap_identity_succ_add b (by omega) hq x

/-- Canonical cone on $V$ through degree $k$ when $2k + 1 \le \dim V$ and $(q + 1) 1_K = 0$,
built from `Module.finBasis Fq V`. -/
noncomputable def defaultCone [Field K] {k : ℕ} (hk : 2 * k + 1 ≤ Module.finrank Fq V)
    (hq : (Nat.card Fq : K) + 1 = 0) : Cone Fq K V k :=
  orderedBasisCone (Module.finBasis Fq V) hk hq

private lemma chainMapEquiv_restrictedCoboundary [Field K] (M : Submodule Fq V) (g : V ≃ₗ[Fq] V)
    (j : ℕ) (x : Chain Fq K V j) :
    restrictedCoboundary (M.map g.toLinearMap) j (chainMapEquiv g j x) =
      chainMapEquiv g (j + 1) (restrictedCoboundary M j x) := by
  suffices hbasis : ∀ U : Grassmannian Fq j V,
      restrictedCoboundary (M.map g.toLinearMap) j (chainMapEquiv g j (basisChain U)) =
        chainMapEquiv g (j + 1) (restrictedCoboundary M j (basisChain U)) by
    rw [chain_eq_sum_basisChain x, map_sum, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun U _ ↦ by
      rw [map_smul, map_smul, map_smul, map_smul, hbasis U]
  intro U
  rw [chainMapEquiv_basisChain, restrictedCoboundary_basisChain, restrictedCoboundary_basisChain,
    map_sum]
  simp only [chainMapEquiv_basisChain]
  symm
  have hle_iff : ∀ A B : Submodule Fq V, A.map g.toLinearMap ≤ B.map g.toLinearMap ↔ A ≤ B := by
    intro A B
    refine ⟨fun h ↦ ?_, fun h ↦ Submodule.map_mono h⟩
    have hcom := Submodule.comap_mono (f := g.toLinearMap) h
    rwa [Submodule.comap_map_eq_of_injective g.injective,
      Submodule.comap_map_eq_of_injective g.injective] at hcom
  refine Finset.sum_bij (fun Y _ ↦ Grassmannian.mapEquiv g Y) (fun Y hY ↦ ?_)
    (fun _ _ _ _ h ↦ (Grassmannian.mapEquiv g).injective h) (fun Y' hY' ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_intervalFinset, Grassmannian.mapEquiv_submodule, Grassmannian.mapEquiv_submodule,
      hle_iff, hle_iff]
    exact mem_intervalFinset.mp hY
  · refine ⟨(Grassmannian.mapEquiv g).symm Y', ?_, Equiv.apply_symm_apply _ _⟩
    have hmem := mem_intervalFinset.mp hY'
    rw [mem_intervalFinset]
    constructor
    · rw [← hle_iff, ← Grassmannian.mapEquiv_submodule, ← Grassmannian.mapEquiv_submodule,
        Equiv.apply_symm_apply]
      exact hmem.1
    · rw [← hle_iff, ← Grassmannian.mapEquiv_submodule, Equiv.apply_symm_apply]
      exact hmem.2

/-- Equivariance of the ordered-basis cone map: for $g \in \mathrm{GL}(V)$ and $2j + 1 \le n$,
$c_{g\mathbf{b}, j}(g x) = g \, c_{\mathbf{b}, j}(x)$. -/
theorem orderedBasisConeMap_mapEquiv [Field K] {n : ℕ} (b : Module.Basis (Fin n) Fq V)
    (g : V ≃ₗ[Fq] V) {j : ℕ} (hj : 2 * j + 1 ≤ n) (x : Chain Fq K V j) :
    orderedBasisConeMap (b.map g) j (chainMapEquiv g j x) =
      chainMapEquiv g (j + 1) (orderedBasisConeMap b j x) := by
  induction j with
  | zero =>
    suffices hbasis : ∀ W : Grassmannian Fq 0 V,
        orderedBasisConeMap (b.map g) 0 (chainMapEquiv g 0 (basisChain W)) =
          chainMapEquiv g 1 (orderedBasisConeMap b 0 (basisChain W)) by
      rw [chain_eq_sum_basisChain x, map_sum, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun W _ ↦ by
        rw [map_smul, map_smul, map_smul, map_smul, hbasis W]
    intro W
    rw [chainMapEquiv_basisChain, orderedBasisConeMap_zero_basisChain,
      orderedBasisConeMap_zero_basisChain, coneSubspace'_eq (b.map g) _ hj,
      coneSubspace'_eq b W hj, coneSubspace_mapEquiv, ← chainMapEquiv_basisChain g W,
      chainMapEquiv_restrictedCoboundary]
  | succ k ih =>
    suffices hbasis : ∀ W : Grassmannian Fq (k + 1) V,
        orderedBasisConeMap (b.map g) (k + 1) (chainMapEquiv g (k + 1) (basisChain W)) =
          chainMapEquiv g (k + 2) (orderedBasisConeMap b (k + 1) (basisChain W)) by
      rw [chain_eq_sum_basisChain x, map_sum, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun W _ ↦ by
        rw [map_smul, map_smul, map_smul, map_smul, hbasis W]
    intro W
    have hbd : (boundaryMap (k + 1) (chainMapEquiv g (k + 1) (basisChain W)) :
        Chain Fq K V k) = chainMapEquiv g k (boundaryMap (k + 1) (basisChain W)) :=
      chainMapEquiv_boundaryMap g (k + 1) (basisChain W)
    rw [chainMapEquiv_basisChain, orderedBasisConeMap_succ_basisChain,
      orderedBasisConeMap_succ_basisChain, coneSubspace'_eq (b.map g) _ hj,
      coneSubspace'_eq b W hj, coneSubspace_mapEquiv, ← chainMapEquiv_basisChain g W,
      hbd, ih (by omega), ← map_sub, chainMapEquiv_restrictedCoboundary, map_smul]

end OrderedBasisConeMaps

/-! ### 3. Orthogonal-Complement Duality and Homology Away from Middle -/

section OrthogonalGr

variable {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]

/-- Orthogonal complementation bijection $\mathrm{Gr}_j(V) \simeq \mathrm{Gr}_{n-j}(V)$ induced by
a nondegenerate symmetric bilinear form $B$ on $V$. -/
noncomputable def orthogonalGr {B : LinearMap.BilinForm Fq V} (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) {j : ℕ} (hj : j ≤ Module.finrank Fq V) :
    Grassmannian Fq j V ≃ Grassmannian Fq (Module.finrank Fq V - j) V where
  toFun U := ⟨B.orthogonal U.submodule, inferInstance, by
    rw [LinearMap.BilinForm.finrank_orthogonal hB_nd U.submodule, U.finrank_submodule]⟩
  invFun W := ⟨B.orthogonal W.submodule, inferInstance, by
    rw [LinearMap.BilinForm.finrank_orthogonal hB_nd W.submodule, W.finrank_submodule]
    omega⟩
  left_inv U := Grassmannian.ext
    (LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_symm.isRefl U.submodule)
  right_inv W := Grassmannian.ext
    (LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_symm.isRefl W.submodule)

/-- Underlying submodule of `orthogonalGr` applied to $U$ is `B.orthogonal U.submodule`. -/
@[simp, grind =]
theorem orthogonalGr_submodule {B : LinearMap.BilinForm Fq V} (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) {j : ℕ} (hj : j ≤ Module.finrank Fq V) (U : Grassmannian Fq j V) :
    (orthogonalGr hB_symm hB_nd hj U).submodule = B.orthogonal U.submodule := rfl

/-- Underlying submodule of `(orthogonalGr ...).symm` applied to $W$ is `B.orthogonal W.submodule`.
-/
@[simp, grind =]
theorem orthogonalGr_symm_submodule {B : LinearMap.BilinForm Fq V} (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) {j : ℕ} (hj : j ≤ Module.finrank Fq V)
    (W : Grassmannian Fq (Module.finrank Fq V - j) V) :
    ((orthogonalGr hB_symm hB_nd hj).symm W).submodule = B.orthogonal W.submodule := rfl

/-- Orthogonal complementation reverses subspace inclusion. -/
theorem orthogonalGr_le_iff {B : LinearMap.BilinForm Fq V} (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) {j k : ℕ} (hj : j ≤ Module.finrank Fq V)
    (hk : k ≤ Module.finrank Fq V) (U : Grassmannian Fq j V) (W : Grassmannian Fq k V) :
    (orthogonalGr hB_symm hB_nd hk W).submodule ≤ (orthogonalGr hB_symm hB_nd hj U).submodule ↔
      U.submodule ≤ W.submodule := by
  simp only [orthogonalGr_submodule]
  refine ⟨fun h ↦ ?_, LinearMap.BilinForm.orthogonal_le⟩
  have h2 := LinearMap.BilinForm.orthogonal_le (B := B) h
  rwa [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_symm.isRefl,
    LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_symm.isRefl] at h2

end OrthogonalGr

section OrthogonalDuality

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

/-- Orthogonal-complement isomorphism $x \mapsto x^\perp$ from $C_j(V; K)$ to $C^{n-j}(V; K)$
sending $[U]$ to $\delta_{U^\perp}$. -/
noncomputable def perpChainEquiv [CommRing K] {B : LinearMap.BilinForm Fq V} (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) {j : ℕ} (hj : j ≤ Module.finrank Fq V) :
    Chain Fq K V j ≃ₗ[K] Cochain Fq K V (Module.finrank Fq V - j) :=
  (Finsupp.mapDomain.linearEquiv K K (orthogonalGr hB_symm hB_nd hj)).trans
    (cochainEquivChain Fq K V (Module.finrank Fq V - j)).symm

/-- `perpChainEquiv` maps a basis chain `[U]` to the coordinate cochain `coordCochain U^\perp`. -/
@[simp]
theorem perpChainEquiv_basisChain [CommRing K] {B : LinearMap.BilinForm Fq V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {j : ℕ} (hj : j ≤ Module.finrank Fq V)
    (U : Grassmannian Fq j V) :
    perpChainEquiv (K := K) hB_symm hB_nd hj (basisChain U) =
      coordCochain (orthogonalGr hB_symm hB_nd hj U) := by
  rw [perpChainEquiv, LinearEquiv.trans_apply]
  change (cochainEquivChain Fq K V (Module.finrank Fq V - j)).symm
      ((basisChain U : Chain Fq K V j).mapDomain (orthogonalGr hB_symm hB_nd hj)) = _
  rw [basisChain_def, Finsupp.mapDomain_single, ← basisChain_def,
    cochainEquivChain_symm_basisChain]

/-- `perpChainEquiv` preserves support size: $|x^\perp| = |\mathrm{supp}(x)|$. -/
theorem cochainSupportSize_perpChainEquiv [CommRing K] {B : LinearMap.BilinForm Fq V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {j : ℕ} (hj : j ≤ Module.finrank Fq V)
    (x : Chain Fq K V j) :
    cochainSupportSize (perpChainEquiv hB_symm hB_nd hj x) = x.support.card := by
  rw [cochainSupportSize_eq_support_card, perpChainEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  change (x.mapDomain (orthogonalGr hB_symm hB_nd hj)).support.card = x.support.card
  rw [← Equiv.coe_toEmbedding (orthogonalGr hB_symm hB_nd hj),
    Finsupp.support_mapDomain_embedding, Finset.card_map]

/-- At $j = 0$, $d_n(x^\perp) = 0$ for every $0$-chain $x \in C_0(V; K)$. -/
theorem coboundary_perpChainEquiv_zero [CommRing K] {B : LinearMap.BilinForm Fq V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) (x : Chain Fq K V 0) :
    coboundary (Module.finrank Fq V)
      (perpChainEquiv hB_symm hB_nd (Nat.zero_le _) x) = 0 := by
  refine cochain_ext_basisChain fun Y ↦ ?_
  have hle : Module.finrank Fq V + 1 ≤ Module.finrank Fq V :=
    Y.finrank_submodule ▸ Submodule.finrank_le Y.submodule
  omega

private lemma perpChainEquiv_boundaryMap_basis_apply [CommRing K] {B : LinearMap.BilinForm Fq V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ Module.finrank Fq V) (U : Grassmannian Fq j V)
    (Y : Grassmannian Fq (Module.finrank Fq V - j + 1) V)
    (Y' : Grassmannian Fq (Module.finrank Fq V - (j - 1)) V)
    (hY : Y.submodule = Y'.submodule) :
    perpChainEquiv (K := K) hB_symm hB_nd (Nat.le_trans (Nat.sub_le j 1) hj2)
        (boundaryMap j (basisChain U)) (basisChain Y') =
      coboundary (Module.finrank Fq V - j) (perpChainEquiv hB_symm hB_nd hj2 (basisChain U))
        (basisChain Y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [boundaryMap_basisChain, map_sum, LinearMap.coe_sum, Finset.sum_apply,
    coboundary_basisChain, boundaryMap_basisChain, perpChainEquiv_basisChain, map_sum]
  classical
  have hL : ∑ W ∈ subFinset U.submodule k,
      perpChainEquiv (K := K) hB_symm hB_nd (by omega) (basisChain W) (basisChain Y') =
      if (orthogonalGr hB_symm hB_nd hj2 U).submodule ≤ Y.submodule then (1 : K) else 0 := by
    simp only [perpChainEquiv_basisChain, coordCochain_apply, basisChain_apply]
    have hbij : ∀ W : Grassmannian Fq k V,
        (if Y' = orthogonalGr hB_symm hB_nd (by omega) W then (1 : K) else 0) =
          if (orthogonalGr hB_symm hB_nd (by omega)).symm Y' = W then (1 : K) else 0 := fun W ↦ by
      by_cases h1 : Y' = orthogonalGr hB_symm hB_nd (by omega) W
      · simp only [h1, Equiv.symm_apply_apply, ↓reduceIte]
      · have h2 : (orthogonalGr hB_symm hB_nd (by omega)).symm Y' ≠ W :=
          fun h ↦ h1 ((Equiv.symm_apply_eq _).mp h)
        simp only [h1, h2, ↓reduceIte]
    rw [Finset.sum_congr rfl fun W _ ↦ hbij W, Finset.sum_ite_eq]
    have heq : (orthogonalGr hB_symm hB_nd (by omega)).symm Y' ∈ subFinset U.submodule k ↔
        (orthogonalGr hB_symm hB_nd hj2 U).submodule ≤ Y.submodule := by
      rw [mem_subFinset, orthogonalGr_symm_submodule, ← hY, orthogonalGr_submodule]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h2 := LinearMap.BilinForm.orthogonal_le (B := B) h
        rwa [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_symm.isRefl] at h2
      · have h2 := LinearMap.BilinForm.orthogonal_le (B := B) h
        rwa [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_symm.isRefl] at h2
    by_cases h1 : (orthogonalGr hB_symm hB_nd (by omega)).symm Y' ∈ subFinset U.submodule k
    · have h2 := heq.mp h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ (orthogonalGr hB_symm hB_nd hj2 U).submodule ≤ Y.submodule :=
        fun h ↦ h1 (heq.mpr h)
      simp only [h1, h2, ↓reduceIte]
  have hR : ∑ T ∈ subFinset Y.submodule (Module.finrank Fq V - (k + 1)),
      coordCochain (orthogonalGr hB_symm hB_nd hj2 U) (basisChain T : Chain Fq K V _) =
      if (orthogonalGr hB_symm hB_nd hj2 U).submodule ≤ Y.submodule then (1 : K) else 0 := by
    simp only [coordCochain_apply, basisChain_apply, Finset.sum_ite_eq', mem_subFinset]
  rw [hL, hR]

/-- Evaluation form of $(\partial_j x)^\perp = d_{n-j}(x^\perp)$ for $1 \le j \le n$. -/
theorem perpChainEquiv_boundaryMap_apply [CommRing K] {B : LinearMap.BilinForm Fq V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ Module.finrank Fq V) (x : Chain Fq K V j)
    (Y : Grassmannian Fq (Module.finrank Fq V - j + 1) V)
    (Y' : Grassmannian Fq (Module.finrank Fq V - (j - 1)) V)
    (hY : Y.submodule = Y'.submodule) :
    perpChainEquiv (K := K) hB_symm hB_nd (Nat.le_trans (Nat.sub_le j 1) hj2)
        (boundaryMap j x) (basisChain Y') =
      coboundary (Module.finrank Fq V - j) (perpChainEquiv hB_symm hB_nd hj2 x)
        (basisChain Y) := by
  rw [chain_eq_sum_basisChain x, map_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply,
    map_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [perpChainEquiv_boundaryMap_basis_apply hB_symm hB_nd hj1 hj2 U Y Y' hY]

omit [Finite Fq] [FiniteDimensional Fq V] in
private lemma cochain_eq_rec_eq_iff [CommRing K] {a b : ℕ} (h : a = b) (φ : Cochain Fq K V a)
    (ψ : Cochain Fq K V b) :
    (h ▸ φ) = ψ ↔ ∀ (Y : Grassmannian Fq b V) (Y' : Grassmannian Fq a V),
      Y.submodule = Y'.submodule → φ (basisChain Y') = ψ (basisChain Y) := by
  subst h
  constructor
  · intro heq Y Y' hsub
    have hYY' : Y = Y' := Grassmannian.ext hsub
    subst hYY'
    exact heq ▸ rfl
  · intro h
    refine cochain_ext_basisChain fun Y ↦ h Y Y rfl

/-- Orthogonal-complement duality intertwining identity: for $1 \le j \le n$,
$(\partial_j x)^\perp = d_{n-j}(x^\perp)$. -/
theorem perpChainEquiv_boundaryMap [CommRing K] {B : LinearMap.BilinForm Fq V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ Module.finrank Fq V) (x : Chain Fq K V j) :
    ((by omega : Module.finrank Fq V - (j - 1) = Module.finrank Fq V - j + 1) ▸
      perpChainEquiv (K := K) hB_symm hB_nd (Nat.le_trans (Nat.sub_le j 1) hj2)
        (boundaryMap j x)) =
      coboundary (Module.finrank Fq V - j) (perpChainEquiv hB_symm hB_nd hj2 x) :=
  (cochain_eq_rec_eq_iff _ _ _).mpr fun Y Y' hY ↦
    perpChainEquiv_boundaryMap_apply hB_symm hB_nd hj1 hj2 x Y Y' hY

omit [Finite Fq] [FiniteDimensional Fq V] in
private lemma eq_rec_eq_zero_iff [CommRing K] {a b : ℕ} (h : a = b) (φ : Cochain Fq K V a) :
    (h ▸ φ) = 0 ↔ φ = 0 := by
  subst h; rfl

omit [Finite Fq] [FiniteDimensional Fq V] in
private lemma eq_rec_inj [CommRing K] {a b : ℕ} (h : a = b) {φ ψ : Cochain Fq K V a}
    (heq : (h ▸ φ) = (h ▸ ψ)) : φ = ψ := by
  subst h; exact heq

private lemma eq_rec_mem_coboundaries_iff [CommRing K] {a b : ℕ} (h : a = b)
    (φ : Cochain Fq K V a) :
    (h ▸ φ) ∈ coboundaries Fq K V b ↔ φ ∈ coboundaries Fq K V a := by
  subst h; rfl

/-- `perpChainEquiv` identifies cycles $Z_j(V; K)$ with cocycles $Z^{n-j}(V; K)$. -/
theorem perpChainEquiv_mem_cocycles_iff [CommRing K] {B : LinearMap.BilinForm Fq V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {j : ℕ} (hj : j ≤ Module.finrank Fq V)
    (x : Chain Fq K V j) :
    perpChainEquiv (K := K) hB_symm hB_nd hj x ∈ cocycles Fq K V (Module.finrank Fq V - j) ↔
      x ∈ cycles Fq K V j := by
  rw [mem_cocycles_iff, mem_cycles_iff]
  cases j with
  | zero =>
    rw [boundaryMap_zero, LinearMap.zero_apply]
    have h0 : coboundary (Module.finrank Fq V - 0)
        (perpChainEquiv (K := K) hB_symm hB_nd hj x) = 0 :=
      coboundary_perpChainEquiv_zero hB_symm hB_nd x
    exact iff_of_true h0 rfl
  | succ k =>
    rw [← perpChainEquiv_boundaryMap hB_symm hB_nd (Nat.succ_pos k) hj x,
      eq_rec_eq_zero_iff, map_eq_zero_iff _ (perpChainEquiv _ _ _).injective]

/-- `perpChainEquiv` identifies boundaries $B_j(V; K)$ with coboundaries $B^{n-j}(V; K)$. -/
theorem perpChainEquiv_mem_coboundaries_iff [CommRing K] {B : LinearMap.BilinForm Fq V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {j : ℕ} (hj : j ≤ Module.finrank Fq V)
    (x : Chain Fq K V j) :
    perpChainEquiv (K := K) hB_symm hB_nd hj x ∈
        coboundaries Fq K V (Module.finrank Fq V - j) ↔
      x ∈ boundaries Fq K V j := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · have hsub : Module.finrank Fq V - Module.finrank Fq V = 0 := Nat.sub_self _
    rw [← eq_rec_mem_coboundaries_iff hsub, coboundaries_zero, Submodule.mem_bot,
      eq_rec_eq_zero_iff, map_eq_zero_iff _ (perpChainEquiv _ _ _).injective]
    constructor
    · rintro rfl; exact Submodule.zero_mem _
    · intro hx
      obtain ⟨y, rfl⟩ := mem_boundaries_iff.mp hx
      have hy0 : y = 0 := chain_eq_zero_of_finrank_lt (Nat.lt_succ_self _) y
      rw [hy0, map_zero]
  · have hm : Module.finrank Fq V - j = Module.finrank Fq V - (j + 1) + 1 := by omega
    rw [← eq_rec_mem_coboundaries_iff hm, coboundaries_succ, LinearMap.mem_range,
      mem_boundaries_iff]
    constructor
    · rintro ⟨ψ, hψ⟩
      obtain ⟨y, rfl⟩ := (perpChainEquiv (K := K) hB_symm hB_nd hlt).surjective ψ
      refine ⟨y, ?_⟩
      apply (perpChainEquiv (K := K) hB_symm hB_nd hj).injective
      have hbd := perpChainEquiv_boundaryMap (K := K) hB_symm hB_nd (Nat.succ_pos j) hlt y
      rw [← hbd] at hψ
      exact eq_rec_inj hm hψ
    · rintro ⟨y, rfl⟩
      refine ⟨perpChainEquiv hB_symm hB_nd hlt y, ?_⟩
      exact (perpChainEquiv_boundaryMap hB_symm hB_nd (Nat.succ_pos j) hlt y).symm

/-- Orthogonal-complement duality isomorphism $H_j(V; K) \simeq H^{n-j}(V; K)$ for $0 \le j \le n$.
-/
noncomputable def homologyEquivCohomology [CommRing K] {B : LinearMap.BilinForm Fq V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {j : ℕ} (hj : j ≤ Module.finrank Fq V) :
    Homology Fq K V j ≃ₗ[K] Cohomology Fq K V (Module.finrank Fq V - j) := by
  let e : cycles Fq K V j ≃ₗ[K] cocycles Fq K V (Module.finrank Fq V - j) :=
    { toFun := fun x ↦ ⟨perpChainEquiv hB_symm hB_nd hj x.1,
        (perpChainEquiv_mem_cocycles_iff hB_symm hB_nd hj x.1).mpr x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1)
      invFun := fun φ ↦ ⟨(perpChainEquiv hB_symm hB_nd hj).symm φ.1, by
        have h := φ.2
        rw [← (perpChainEquiv hB_symm hB_nd hj).apply_symm_apply φ.1] at h
        exact (perpChainEquiv_mem_cocycles_iff hB_symm hB_nd hj _).mp h⟩
      left_inv := fun x ↦ Subtype.ext ((perpChainEquiv _ _ _).symm_apply_apply x.1)
      right_inv := fun φ ↦ Subtype.ext ((perpChainEquiv _ _ _).apply_symm_apply φ.1) }
  refine Submodule.Quotient.equiv _ _ e ?_
  ext ⟨φ, hφ⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨⟨y, hy⟩, hyb, hy_eq⟩
    have hyeq : perpChainEquiv (K := K) hB_symm hB_nd hj y = φ := congrArg Subtype.val hy_eq
    rw [← hyeq]
    exact (perpChainEquiv_mem_coboundaries_iff hB_symm hB_nd hj y).mpr hyb
  · intro hmem
    let y := (perpChainEquiv (K := K) hB_symm hB_nd hj).symm φ
    have hy_eq : perpChainEquiv (K := K) hB_symm hB_nd hj y = φ :=
      (perpChainEquiv _ _ _).apply_symm_apply φ
    have hyc : y ∈ cycles Fq K V j :=
      (perpChainEquiv_mem_cocycles_iff hB_symm hB_nd hj y).mp (hy_eq ▸ hφ)
    have hyb : y ∈ boundaries Fq K V j :=
      (perpChainEquiv_mem_coboundaries_iff hB_symm hB_nd hj y).mp (hy_eq ▸ hmem)
    exact ⟨⟨y, hyc⟩, hyb, Subtype.ext hy_eq⟩

end OrthogonalDuality

section StdSymmBilinForm

/-- Standard symmetric nondegenerate $\mathbb{F}_q$-bilinear form on $V$ defined by coordinatewise
dot product in `Module.finBasis Fq V`, valid in every characteristic. -/
noncomputable def stdSymmBilinForm (Fq V : Type*) [Field Fq] [AddCommGroup V] [Module Fq V]
    [FiniteDimensional Fq V] : LinearMap.BilinForm Fq V :=
  LinearMap.mk₂ Fq
    (fun u v ↦ ∑ i : Fin (Module.finrank Fq V),
      (Module.finBasis Fq V).repr u i * (Module.finBasis Fq V).repr v i)
    (fun u₁ u₂ v ↦ by
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        Finset.mul_sum])
    (fun u v₁ v₂ ↦ by
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        Finset.mul_sum])

/-- `stdSymmBilinForm` is symmetric in every characteristic. -/
theorem stdSymmBilinForm_isSymm (Fq V : Type*) [Field Fq] [AddCommGroup V] [Module Fq V]
    [FiniteDimensional Fq V] : (stdSymmBilinForm Fq V).IsSymm :=
  ⟨fun u v ↦ by
    simp only [stdSymmBilinForm, LinearMap.mk₂_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩

/-- `stdSymmBilinForm` is nondegenerate in every characteristic. -/
theorem stdSymmBilinForm_nondegenerate (Fq V : Type*) [Field Fq] [AddCommGroup V] [Module Fq V]
    [FiniteDimensional Fq V] : (stdSymmBilinForm Fq V).Nondegenerate := by
  have hleft : ∀ u : V, (∀ v : V, stdSymmBilinForm Fq V u v = 0) → u = 0 := by
    intro u hu
    apply (Module.finBasis Fq V).repr.injective
    ext i
    have hi := hu ((Module.finBasis Fq V) i)
    simp only [stdSymmBilinForm, LinearMap.mk₂_apply, Module.Basis.repr_self, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    simpa using hi
  refine ⟨hleft, fun v hv ↦ hleft v fun u ↦ ?_⟩
  rw [(stdSymmBilinForm_isSymm Fq V).eq v u]
  exact hv u

end StdSymmBilinForm

section HomologyAwayFromMiddle

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

/-- Universal coefficient duality over a field $K$: if $Z_j(V; K) = B_j(V; K)$ and
$(q + 1) 1_K = 0$, then $Z^j(V; K) = B^j(V; K)$. -/
theorem cocycles_eq_coboundaries_of_cycles_eq_boundaries (hq : (Nat.card Fq : K) + 1 = 0)
    {j : ℕ} (hexact : cycles Fq K V j = boundaries Fq K V j) :
    cocycles Fq K V j = coboundaries Fq K V j := by
  refine le_antisymm ?_ (coboundaries_le_cocycles hq j)
  intro φ hφ
  have hbd_ker : boundaries Fq K V j ≤ LinearMap.ker φ := by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_boundaries_iff.mp hx
    exact LinearMap.congr_fun (mem_cocycles_iff.mp hφ) y
  have hcyc_ker : cycles Fq K V j ≤ LinearMap.ker φ := hexact ▸ hbd_ker
  cases j with
  | zero =>
    rw [coboundaries_zero, Submodule.mem_bot]
    ext U
    have htop : boundaries Fq K V 0 = ⊤ := by
      rw [← hexact, eq_top_iff]
      intro x _
      rw [mem_cycles_iff, boundaryMap_zero, LinearMap.zero_apply]
    have hmem : (basisChain U : Chain Fq K V 0) ∈ LinearMap.ker φ :=
      hbd_ker (htop ▸ trivial)
    exact hmem
  | succ k =>
    rw [coboundaries_succ, LinearMap.mem_range]
    let f := (boundaryMap (k + 1) : Chain Fq K V (k + 1) →ₗ[K] Chain Fq K V k)
    obtain ⟨qcomp, hqcomp⟩ := Submodule.exists_isCompl (LinearMap.range f)
    let proj := (LinearMap.range f).projectionOnto qcomp hqcomp
    let ψ₀ : (Chain Fq K V (k + 1) ⧸ LinearMap.ker f) →ₗ[K] K :=
      (LinearMap.ker f).liftQ φ hcyc_ker
    refine ⟨ψ₀ ∘ₗ f.quotKerEquivRange.symm.toLinearMap ∘ₗ proj, ?_⟩
    refine LinearMap.ext fun x ↦ ?_
    rw [coboundary_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hfx : f x ∈ LinearMap.range f := LinearMap.mem_range_self f x
    have hproj : proj (f x) = ⟨f x, hfx⟩ := Submodule.projectionOnto_apply_left hqcomp ⟨f x, hfx⟩
    rw [hproj]
    have hinv : f.quotKerEquivRange.symm ⟨f x, hfx⟩ = Submodule.Quotient.mk x := by
      apply f.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hinv]
    rfl

/-- If $\dim V = 2m$ and $(q + 1) 1_K = 0$, then $Z_t(V; K) = B_t(V; K)$ for every $t \ne m$. -/
theorem cycles_eq_boundaries_of_even_finrank_ne {m t : ℕ} (hdim : Module.finrank Fq V = 2 * m)
    (hq : (Nat.card Fq : K) + 1 = 0) (ht : t ≠ m) :
    cycles Fq K V t = boundaries Fq K V t := by
  rcases lt_trichotomy t m with htm | rfl | hmt
  · have hk : 2 * t + 1 ≤ Module.finrank Fq V := by omega
    exact (defaultCone hk hq).cycles_eq_boundaries hq le_rfl
  · exact absurd rfl ht
  · by_cases ht2m : t ≤ 2 * m
    · have hle : t ≤ Module.finrank Fq V := by omega
      let j := 2 * m - t
      have hjm : j < m := by omega
      have hjk : 2 * j + 1 ≤ Module.finrank Fq V := by omega
      have hexj : cycles Fq K V j = boundaries Fq K V j :=
        (defaultCone hjk hq).cycles_eq_boundaries hq le_rfl
      have hcoex : cocycles Fq K V j = coboundaries Fq K V j :=
        cocycles_eq_coboundaries_of_cycles_eq_boundaries hq hexj
      have hsub_coh : Subsingleton (Cohomology Fq K V (Module.finrank Fq V - t)) := by
        have heq : Module.finrank Fq V - t = j := by omega
        rw [heq, Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top, ← hcoex]
      have hequiv := homologyEquivCohomology (K := K) (stdSymmBilinForm_isSymm Fq V)
        (stdSymmBilinForm_nondegenerate Fq V) hle
      have hsub_hom : Subsingleton (Homology Fq K V t) := hequiv.toEquiv.subsingleton
      exact (subsingleton_homology_iff hq t).mp hsub_hom
    · refine le_antisymm (fun z _ ↦ ?_) (boundaries_le_cycles hq t)
      have hlt : Module.finrank Fq V < t := by omega
      rw [chain_eq_zero_of_finrank_lt hlt z]
      exact Submodule.zero_mem _

/-- Homology away from the middle dimension: if $\dim V = 2m$ and $(q + 1) 1_K = 0$, then
$H_t(V; K) = 0$ for every $t \ne m$. -/
theorem homology_eq_zero_of_even_finrank_ne {m t : ℕ} (hdim : Module.finrank Fq V = 2 * m)
    (hq : (Nat.card Fq : K) + 1 = 0) (ht : t ≠ m) :
    Subsingleton (Homology Fq K V t) :=
  (subsingleton_homology_iff hq t).mpr (cycles_eq_boundaries_of_even_finrank_ne hdim hq ht)

end HomologyAwayFromMiddle

end Papers.arxiv_2608_07683

end
