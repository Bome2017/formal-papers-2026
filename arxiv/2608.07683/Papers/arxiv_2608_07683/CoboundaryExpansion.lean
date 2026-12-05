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

public import Papers.arxiv_2608_07683.Cones
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cochain Contraction, Cone Size Bounds, and Coboundary Expansion

This module formalizes the dual cochain contraction of ordered-basis cones, the recursive cone
support bound and its $q$-factorial closed form, the Grassmannian coboundary expansion theorem
in degrees $k$ and $n - k$ for $1 \le k < n / 2$, the explicit three-dimensional coboundary
expansion constants $h_{0,3} = [3]_q$, $h_{1,3} = 1 / q$, and $h_{2,3} = 1$, and the
codimension-one chain correction corollary over $\mathbb{F}_q$ with coefficients in a field $K$
satisfying $(q + 1) 1_K = 0$.

## Main declarations

- **Cochain contraction**: `orderedBasisCochainContraction`,
  `orderedBasisCochainContraction_def`, `orderedBasisCochainContraction_apply`,
  `cochain_contraction_zero`, `cochain_contraction_zero_apply`, `cochain_contraction_succ`,
  `cochain_contraction_succ_apply`, `cochain_contraction_succ_sub`.
- **Cone size bound**: `coneBound`, `coneBound_zero`, `coneBound_succ`, `coneBound_pos`,
  `coneBound_mono`, `orderedBasisConeMap_support_card_le`,
  `orderedBasisConeMap_support_card_le_of_le`, `coneBound_closed_form`.
- **Coboundary expansion**: `grassmann_coboundary_expansion`,
  `grassmann_coboundary_expansion_coneBound`.
- **Three-dimensional expansion**: `weighted_projective_lines_boundary_card_le`,
  `coboundaryExpansion_zero_three`, `coboundaryExpansion_one_three`,
  `coboundaryExpansion_two_three`, `three_dimensional_expansion`.
- **Codimension-one chain correction**: `correcting_codimension_one_chain`.

## Source correspondence

- `stability.tex`: `orderedBasisCochainContraction`,
  `cochain_contraction_zero`, `cochain_contraction_succ`.
- `stability.tex`: `coneBound`, `coneBound_pos`, `coneBound_mono`,
  `orderedBasisConeMap_support_card_le`, `orderedBasisConeMap_support_card_le_of_le`,
  `coneBound_closed_form`.
- `stability.tex`:
  `grassmann_coboundary_expansion`, `grassmann_coboundary_expansion_coneBound`.
- `stability.tex`:
  `weighted_projective_lines_boundary_card_le`.
- `stability.tex`:
  `coboundaryExpansion_zero_three`, `coboundaryExpansion_one_three`,
  `coboundaryExpansion_two_three`, `three_dimensional_expansion`.
- `stability.tex`:
  `correcting_codimension_one_chain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07683

/-! ### 1. Cochain Contraction -/

section CochainContraction

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

/-- The dual cochain contraction $\iota_{\mathbf{b}, j} : C^{j+1}(V; K) \to C^j(V; K)$
defined by $(\iota_{\mathbf{b}, j} \varphi)(x) = \varphi(c_{\mathbf{b}, j}(x))$. -/
noncomputable def orderedBasisCochainContraction {n : ℕ} (b : Module.Basis (Fin n) Fq V)
    (j : ℕ) : Cochain Fq K V (j + 1) →ₗ[K] Cochain Fq K V j :=
  (orderedBasisConeMap b j).dualMap

/-- Definitional unfolding of `orderedBasisCochainContraction`. -/
theorem orderedBasisCochainContraction_def {n : ℕ} (b : Module.Basis (Fin n) Fq V) (j : ℕ) :
    (orderedBasisCochainContraction (K := K) b j :
        Cochain Fq K V (j + 1) →ₗ[K] Cochain Fq K V j) =
      (orderedBasisConeMap b j).dualMap := rfl

/-- Evaluation of `orderedBasisCochainContraction`:
$(\iota_{\mathbf{b}, j} \varphi)(x) = \varphi(c_{\mathbf{b}, j}(x))$. -/
@[simp]
theorem orderedBasisCochainContraction_apply {n : ℕ} (b : Module.Basis (Fin n) Fq V) (j : ℕ)
    (φ : Cochain Fq K V (j + 1)) (x : Chain Fq K V j) :
    orderedBasisCochainContraction b j φ x = φ (orderedBasisConeMap b j x) := rfl

/-- Degree-zero cochain contraction identity: when $1 \le n$ and $(q + 1) 1_K = 0$,
$\iota_{\mathbf{b}, 0} \circ d_0 = I_{C^0(V; K)}$. -/
theorem cochain_contraction_zero {n : ℕ} (b : Module.Basis (Fin n) Fq V) (hn : 1 ≤ n)
    (hq : (Nat.card Fq : K) + 1 = 0) :
    (orderedBasisCochainContraction (K := K) b 0) ∘ₗ coboundary 0 = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, orderedBasisCochainContraction_apply,
    coboundary_apply, orderedBasisConeMap_identity_zero b hn hq x]

/-- Evaluation form of the degree-zero cochain contraction identity:
$\iota_{\mathbf{b}, 0}(d_0 \varphi) = \varphi$. -/
theorem cochain_contraction_zero_apply {n : ℕ} (b : Module.Basis (Fin n) Fq V) (hn : 1 ≤ n)
    (hq : (Nat.card Fq : K) + 1 = 0) (φ : Cochain Fq K V 0) :
    orderedBasisCochainContraction b 0 (coboundary 0 φ) = φ :=
  LinearMap.congr_fun (cochain_contraction_zero b hn hq) φ

/-- Positive-degree cochain contraction identity: when $2(j + 1) + 1 \le n$ and
$(q + 1) 1_K = 0$,
$\iota_{\mathbf{b}, j+1} \circ d_{j+1} + d_j \circ \iota_{\mathbf{b}, j} = I_{C^{j+1}(V; K)}$. -/
theorem cochain_contraction_succ {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (hj : 2 * (j + 1) + 1 ≤ n) (hq : (Nat.card Fq : K) + 1 = 0) :
    (orderedBasisCochainContraction (K := K) b (j + 1)) ∘ₗ coboundary (j + 1) +
        coboundary j ∘ₗ orderedBasisCochainContraction (K := K) b j =
      LinearMap.id := by
  refine LinearMap.ext fun α ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    orderedBasisCochainContraction_apply, coboundary_apply]
  rw [← map_add, orderedBasisConeMap_identity_succ_add b hj hq x]

/-- Pointwise evaluation form of the positive-degree cochain contraction identity:
$\iota_{\mathbf{b}, j+1}(d_{j+1} \alpha) + d_j(\iota_{\mathbf{b}, j} \alpha) = \alpha$. -/
theorem cochain_contraction_succ_apply {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (hj : 2 * (j + 1) + 1 ≤ n) (hq : (Nat.card Fq : K) + 1 = 0) (α : Cochain Fq K V (j + 1)) :
    orderedBasisCochainContraction b (j + 1) (coboundary (j + 1) α) +
        coboundary j (orderedBasisCochainContraction b j α) =
      α :=
  LinearMap.congr_fun (cochain_contraction_succ b hj hq) α

/-- Difference form of the positive-degree cochain contraction identity:
$\alpha - d_j(\iota_{\mathbf{b}, j} \alpha) = \iota_{\mathbf{b}, j+1}(d_{j+1} \alpha)$. -/
theorem cochain_contraction_succ_sub {n : ℕ} (b : Module.Basis (Fin n) Fq V) {j : ℕ}
    (hj : 2 * (j + 1) + 1 ≤ n) (hq : (Nat.card Fq : K) + 1 = 0) (α : Cochain Fq K V (j + 1)) :
    α - coboundary j (orderedBasisCochainContraction b j α) =
      orderedBasisCochainContraction b (j + 1) (coboundary (j + 1) α) :=
  sub_eq_of_eq_add (cochain_contraction_succ_apply b hj hq α).symm

end CochainContraction

/-! ### 2. Cone Size Bound -/

section ConeSizeBound

/-- The recursive cone size bound $\kappa_j$: $\kappa_0 = 1$ and
$\kappa_{j+1} = [j + 2]_q (1 + [j + 1]_q \kappa_j)$. -/
def coneBound (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => qInt q (j + 2) * (1 + qInt q (j + 1) * coneBound q j)

/-- At $j = 0$, $\kappa_0 = 1$. -/
@[simp, grind =]
theorem coneBound_zero (q : ℕ) : coneBound q 0 = 1 := rfl

/-- Recurrence step for `coneBound`:
$\kappa_{j+1} = [j + 2]_q (1 + [j + 1]_q \kappa_j)$. -/
theorem coneBound_succ (q j : ℕ) :
    coneBound q (j + 1) = qInt q (j + 2) * (1 + qInt q (j + 1) * coneBound q j) := rfl

/-- Every cone bound $\kappa_j$ is strictly positive. -/
theorem coneBound_pos (q j : ℕ) : 0 < coneBound q j := by
  induction j with
  | zero => simp
  | succ j _ =>
    rw [coneBound_succ]
    exact Nat.mul_pos (qInt_pos q (by omega)) (Nat.add_pos_left Nat.zero_lt_one _)

/-- Monotonicity of $\kappa_j$ in $j$. -/
theorem coneBound_mono (q : ℕ) {i j : ℕ} (hij : i ≤ j) : coneBound q i ≤ coneBound q j := by
  have hstep : ∀ m : ℕ, coneBound q m ≤ coneBound q (m + 1) := fun m ↦ by
    rw [coneBound_succ]
    have h1 : 1 ≤ qInt q (m + 2) := qInt_pos q (by omega)
    have h2 : 1 ≤ qInt q (m + 1) := qInt_pos q (by omega)
    have h3 : coneBound q m ≤ 1 + qInt q (m + 1) * coneBound q m := by
      have hmul : coneBound q m ≤ qInt q (m + 1) * coneBound q m := Nat.le_mul_of_pos_left _ h2
      omega
    exact h3.trans (Nat.le_mul_of_pos_left _ h1)
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

private lemma support_sum_subset_biUnion {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {ι : Type*} (s : Finset ι) (f : ι → α →₀ M) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion fun i ↦ (f i).support := by
  intro Y hY
  by_contra hnot
  apply Finsupp.mem_support_iff.mp hY
  rw [Finset.sum_apply']
  exact Finset.sum_eq_zero fun i hi ↦
    Finsupp.notMem_support_iff.mp fun hmem ↦ hnot (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)

private lemma restrictedCoboundary_support_card_le {Fq K V : Type*} [Field Fq] [Finite Fq]
    [CommRing K] [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    {M : Submodule Fq V} {j : ℕ} (hM : Module.finrank Fq M = 2 * j + 1)
    (z : Chain Fq K V j) :
    (restrictedCoboundary M j z).support.card ≤ qInt (Nat.card Fq) (j + 1) * z.support.card := by
  classical
  have hbasis : ∀ U : Grassmannian Fq j V,
      (restrictedCoboundary M j (basisChain U : Chain Fq K V j)).support.card ≤
        qInt (Nat.card Fq) (j + 1) := by
    intro U
    by_cases hUM : U.submodule ≤ M
    · have hsub : (restrictedCoboundary M j (basisChain U : Chain Fq K V j)).support ⊆
          intervalFinset (j + 1) U.submodule M := by
        rw [restrictedCoboundary_basisChain]
        intro Y hY
        obtain ⟨Y₀, hY₀, hYY₀⟩ := Finset.mem_biUnion.mp
          (support_sum_subset_biUnion (intervalFinset (j + 1) U.submodule M)
            (fun Y' ↦ (basisChain Y' : Chain Fq K V (j + 1))) hY)
        have hYeq : Y = Y₀ := by
          have := Finsupp.support_single_subset hYY₀
          simpa using this
        rwa [hYeq]
      have hcard : (intervalFinset (j + 1) U.submodule M).card =
          qInt (Nat.card Fq) (j + 1) := by
        rw [card_intervalFinset hUM (by rw [U.finrank_submodule]; exact Nat.le_succ j),
          U.finrank_submodule, hM, show 2 * j + 1 - j = j + 1 by omega,
          Nat.add_sub_cancel_left, ← qInt_eq_qBinom]
      exact (Finset.card_le_card hsub).trans_eq hcard
    · rw [restrictedCoboundary_basisChain_of_not_le hUM, Finsupp.support_zero, Finset.card_empty]
      exact Nat.zero_le _
  have hsupp : (restrictedCoboundary M j z).support ⊆
      z.support.biUnion fun U ↦ (restrictedCoboundary (K := K) M j (basisChain U)).support := by
    let f : Grassmannian Fq j V → Chain Fq K V (j + 1) :=
      fun U' ↦ z U' • restrictedCoboundary M j (basisChain U')
    have hsum_eq : restrictedCoboundary M j z = ∑ U' ∈ z.support, f U' := by
      conv_lhs => rw [chain_eq_sum_basisChain z, map_sum]
      refine Finset.sum_congr rfl fun U' _ ↦ ?_
      rw [map_smul]
    rw [hsum_eq]
    intro Y hY
    obtain ⟨U, hU, hYU⟩ := Finset.mem_biUnion.mp (support_sum_subset_biUnion z.support f hY)
    exact Finset.mem_biUnion.mpr ⟨U, hU, Finsupp.support_smul hYU⟩
  calc (restrictedCoboundary M j z).support.card
      ≤ (z.support.biUnion
          fun U ↦ (restrictedCoboundary M j (basisChain U)).support).card :=
        Finset.card_le_card hsupp
    _ ≤ ∑ U ∈ z.support, (restrictedCoboundary M j (basisChain U)).support.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _U ∈ z.support, qInt (Nat.card Fq) (j + 1) :=
        Finset.sum_le_sum fun U _ ↦ hbasis U
    _ = qInt (Nat.card Fq) (j + 1) * z.support.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Cone size bound: for every ordered basis $\mathbf{b}$, every $j$ with $2j + 1 \le n$, and
every $W \in \mathrm{Gr}_j(V)$, $|c_{\mathbf{b}, j}[W]| \le \kappa_j$. -/
theorem orderedBasisConeMap_support_card_le {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {n : ℕ}
    (b : Module.Basis (Fin n) Fq V) {j : ℕ} (hj : 2 * j + 1 ≤ n)
    (W : Grassmannian Fq j V) :
    (orderedBasisConeMap (K := K) b j (basisChain W)).support.card ≤
      coneBound (Nat.card Fq) j := by
  classical
  induction j with
  | zero =>
    rw [orderedBasisConeMap_zero_basisChain, coneSubspace'_eq b W hj, coneBound_zero]
    have hle := restrictedCoboundary_support_card_le (K := K) (finrank_coneSubspace b W hj)
      (basisChain W)
    rw [qInt_one, one_mul, support_basisChain, Finset.card_singleton] at hle
    exact hle
  | succ j ih =>
    rw [orderedBasisConeMap_succ_basisChain, coneSubspace'_eq b W hj, coneBound_succ]
    let z : Chain Fq K V (j + 1) :=
      basisChain W - orderedBasisConeMap b j (boundaryMap (j + 1) (basisChain W))
    have hsmul : ((((Nat.card Fq : K) ^ (j + 1))⁻¹ •
        restrictedCoboundary (coneSubspace b W hj) (j + 1) z : Chain Fq K V (j + 2))).support ⊆
        (restrictedCoboundary (coneSubspace b W hj) (j + 1) z).support := Finsupp.support_smul
    have hrc := restrictedCoboundary_support_card_le (K := K) (finrank_coneSubspace b W hj) z
    have hsub : z.support.card ≤ 1 + qInt (Nat.card Fq) (j + 1) * coneBound (Nat.card Fq) j := by
      have hzsub : z.support.card ≤ (basisChain W : Chain Fq K V (j + 1)).support.card +
          (orderedBasisConeMap (K := K) b j (boundaryMap (j + 1) (basisChain W))).support.card :=
        (Finset.card_le_card Finsupp.support_sub).trans (Finset.card_union_le _ _)
      have hw1 : (basisChain W : Chain Fq K V (j + 1)).support.card = 1 := by
        rw [support_basisChain, Finset.card_singleton]
      have hbd : (orderedBasisConeMap (K := K) b j
            (boundaryMap (j + 1) (basisChain W))).support.card ≤
          qInt (Nat.card Fq) (j + 1) * coneBound (Nat.card Fq) j := by
        rw [boundaryMap_basisChain, map_sum]
        calc (∑ U ∈ subFinset W.submodule j,
                orderedBasisConeMap (K := K) b j (basisChain U)).support.card
            ≤ ((subFinset W.submodule j).biUnion
                fun U ↦ (orderedBasisConeMap (K := K) b j (basisChain U)).support).card :=
              Finset.card_le_card (support_sum_subset_biUnion _ _)
          _ ≤ ∑ U ∈ subFinset W.submodule j,
                (orderedBasisConeMap (K := K) b j (basisChain U)).support.card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _U ∈ subFinset W.submodule j, coneBound (Nat.card Fq) j :=
              Finset.sum_le_sum fun U _ ↦ ih (by omega) U
          _ = qInt (Nat.card Fq) (j + 1) * coneBound (Nat.card Fq) j := by
              rw [Finset.sum_const, smul_eq_mul, card_subFinset, W.finrank_submodule,
                ← qBinom_symm (Nat.card Fq) (Nat.le_succ j), show j + 1 - j = 1 by omega,
                ← qInt_eq_qBinom]
      omega
    exact (Finset.card_le_card hsmul).trans (hrc.trans (Nat.mul_le_mul_left _ hsub))

/-- Cone size bound in all degrees up to $k$: if $i \le k$ and $2k + 1 \le n$, then
$|c_{\mathbf{b}, i}[W]| \le \kappa_k$ for all $W \in \mathrm{Gr}_i(V)$. -/
theorem orderedBasisConeMap_support_card_le_of_le {Fq K V : Type*} [Field Fq] [Finite Fq]
    [Field K] [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {n k i : ℕ}
    (b : Module.Basis (Fin n) Fq V) (hik : i ≤ k) (hk : 2 * k + 1 ≤ n)
    (W : Grassmannian Fq i V) :
    (orderedBasisConeMap (K := K) b i (basisChain W)).support.card ≤
      coneBound (Nat.card Fq) k :=
  (orderedBasisConeMap_support_card_le b (by omega) W).trans (coneBound_mono (Nat.card Fq) hik)

/-- Closed-form formula for the cone bound:
$\kappa_j = [j + 1]_q ([j]_q!)^2 \left(1 + \sum_{r=1}^j \frac{1}{([r]_q!)^2}\right)$. -/
theorem coneBound_closed_form (q j : ℕ) :
    (coneBound q j : ℝ) =
      (qInt q (j + 1) : ℝ) * (qFact q j : ℝ) ^ 2 *
        (1 + ∑ r ∈ Finset.Icc 1 j, (1 : ℝ) / (qFact q r : ℝ) ^ 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [coneBound_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ih]
    have hqfact_ne : (qFact q (j + 1) : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_pos.mpr (qFact_pos q (j + 1))).ne'
    have hmul : (qInt q (j + 1) : ℝ) * (qFact q j : ℝ) = (qFact q (j + 1) : ℝ) := by
      rw [qFact_succ, Nat.cast_mul, mul_comm]
    rw [Finset.sum_Icc_succ_top (by omega)]
    calc (qInt q (j + 2) : ℝ) * (1 + (qInt q (j + 1) : ℝ) * ((qInt q (j + 1) : ℝ) *
            (qFact q j : ℝ) ^ 2 * (1 + ∑ r ∈ Finset.Icc 1 j, (1 : ℝ) / (qFact q r : ℝ) ^ 2)))
        = (qInt q (j + 2) : ℝ) * (1 + (qFact q (j + 1) : ℝ) ^ 2 *
            (1 + ∑ r ∈ Finset.Icc 1 j, (1 : ℝ) / (qFact q r : ℝ) ^ 2)) := by
          congr 2; rw [← hmul]; ring
      _ = (qInt q (j + 2) : ℝ) * (qFact q (j + 1) : ℝ) ^ 2 *
            (1 + (∑ r ∈ Finset.Icc 1 j, (1 : ℝ) / (qFact q r : ℝ) ^ 2 +
              (1 : ℝ) / (qFact q (j + 1) : ℝ) ^ 2)) := by
          rw [mul_add ((qInt q (j + 2) : ℝ) * (qFact q (j + 1) : ℝ) ^ 2), mul_one,
            mul_add ((qInt q (j + 2) : ℝ) * (qFact q (j + 1) : ℝ) ^ 2),
            mul_assoc (qInt q (j + 2) : ℝ) ((qFact q (j + 1) : ℝ) ^ 2)
              ((1 : ℝ) / (qFact q (j + 1) : ℝ) ^ 2),
            mul_one_div_cancel hqfact_ne, mul_one]
          ring

end ConeSizeBound

/-! ### 3. Grassmannian Coboundary Expansion -/

section CoboundaryExpansionTheorem

private lemma card_univGrFinset_eq {Fq V : Type*} [Field Fq] [Finite Fq] [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] (d : ℕ) :
    (univGrFinset Fq V d).card = qBinom (Nat.card Fq) (Module.finrank Fq V) d := by
  have heq : univGrFinset Fq V d = subFinset (⊤ : Submodule Fq V) d := by
    ext U
    simp [mem_univGrFinset]
  rw [heq, card_subFinset, finrank_top]

private lemma exists_linearEquiv_mapEquiv_eq {Fq V : Type*} [Field Fq] [AddCommGroup V]
    [Module Fq V] {d : ℕ} (U U' : Grassmannian Fq d V) :
    ∃ g : V ≃ₗ[Fq] V, Grassmannian.mapEquiv g U = U' := by
  let f : U.submodule ≃ₗ[Fq] U'.submodule :=
    LinearEquiv.ofFinrankEq U.submodule U'.submodule
      (U.finrank_submodule.trans U'.finrank_submodule.symm)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, Grassmannian.ext ?_⟩
  rw [Grassmannian.mapEquiv_submodule]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    have hgu : (f ⟨u, hu⟩ : V) = g.toLinearMap u := hg ⟨u, hu⟩
    rw [← hgu]
    exact (f ⟨u, hu⟩).2
  · rw [← (U.submodule.equivMapOfInjective g.toLinearMap g.injective).finrank_eq,
      U.finrank_submodule, U'.finrank_submodule]

private lemma grassmannian_incidence_count {Fq V : Type*} [Field Fq] [Finite Fq]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] (k : ℕ) :
    (univGrFinset Fq V k).card * qInt (Nat.card Fq) (Module.finrank Fq V - k) =
      (univGrFinset Fq V (k + 1)).card * qInt (Nat.card Fq) (k + 1) := by
  classical
  have hl : ∑ W ∈ univGrFinset Fq V k, ∑ U ∈ univGrFinset Fq V (k + 1),
      (if W.submodule ≤ U.submodule then 1 else 0) =
      (univGrFinset Fq V k).card * qInt (Nat.card Fq) (Module.finrank Fq V - k) := by
    have hinner : ∀ W ∈ univGrFinset Fq V k,
        ∑ U ∈ univGrFinset Fq V (k + 1), (if W.submodule ≤ U.submodule then 1 else 0) =
          qInt (Nat.card Fq) (Module.finrank Fq V - k) := fun W _ ↦ by
      rw [← Finset.card_filter]
      have hfilt : (univGrFinset Fq V (k + 1)).filter (fun U ↦ W.submodule ≤ U.submodule) =
          supFinset W.submodule (k + 1) := by ext U; simp
      rw [hfilt, card_supFinset (by rw [W.finrank_submodule]; exact Nat.le_succ k),
        W.finrank_submodule, Nat.add_sub_cancel_left, ← qInt_eq_qBinom]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hr : ∑ U ∈ univGrFinset Fq V (k + 1), ∑ W ∈ univGrFinset Fq V k,
      (if W.submodule ≤ U.submodule then 1 else 0) =
      (univGrFinset Fq V (k + 1)).card * qInt (Nat.card Fq) (k + 1) := by
    have hinner : ∀ U ∈ univGrFinset Fq V (k + 1),
        ∑ W ∈ univGrFinset Fq V k, (if W.submodule ≤ U.submodule then 1 else 0) =
          qInt (Nat.card Fq) (k + 1) := fun U _ ↦ by
      rw [← Finset.card_filter]
      have hfilt : (univGrFinset Fq V k).filter (fun W ↦ W.submodule ≤ U.submodule) =
          subFinset U.submodule k := by ext W; simp
      rw [hfilt, card_subFinset, U.finrank_submodule,
        ← qBinom_symm (Nat.card Fq) (Nat.le_succ k), show k + 1 - k = 1 by omega,
        ← qInt_eq_qBinom]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  rw [← hl, ← hr, Finset.sum_comm]

private lemma univGrFinset_card_pos {Fq V : Type*} [Field Fq] [Finite Fq] [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] {d : ℕ} (hd : d ≤ Module.finrank Fq V) :
    0 < (univGrFinset Fq V d).card := by
  obtain ⟨Usub, -, hUdim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule Fq V) (h := d)
    (by rw [finrank_top]; exact hd)
  exact Finset.card_pos.mpr ⟨⟨Usub, inferInstance, hUdim⟩, mem_univGrFinset _⟩

private lemma cochainSupportSize_cast {Fq K V : Type*} [Field Fq] [Finite Fq] [CommSemiring K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {a b : ℕ} (h : a = b)
    (φ : Cochain Fq K V a) : cochainSupportSize (h ▸ φ) = cochainSupportSize φ := by
  subst h
  rfl

private lemma one_le_cone_bound {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {n k : ℕ}
    (hdim : Module.finrank Fq V = n) (hkn : 1 ≤ n) (hq : (Nat.card Fq : K) + 1 = 0)
    {Λ : ℝ}
    (hcone : ∀ (b : Module.Basis (Fin n) Fq V) (j : ℕ), j ≤ k →
      ∀ W : Grassmannian Fq j V,
        ((orderedBasisConeMap (K := K) b j (basisChain W)).support.card : ℝ) ≤ Λ) :
    0 < Λ := by
  let b₀ : Module.Basis (Fin n) Fq V := (Module.finBasis Fq V).reindex (finCongr hdim)
  let W₀ := Grassmannian.defaultZero Fq V
  have hbd : boundaryMap 1 (orderedBasisConeMap (K := K) b₀ 0 (basisChain W₀)) = basisChain W₀ :=
    orderedBasisConeMap_identity_zero b₀ hkn hq (basisChain W₀)
  have hne : (orderedBasisConeMap (K := K) b₀ 0 (basisChain W₀)) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hbd
    have h1 := congrArg (fun x : Chain Fq K V 0 ↦ x W₀) hbd.symm
    simp only [basisChain_apply_self, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hcard : 1 ≤ (orderedBasisConeMap (K := K) b₀ 0 (basisChain W₀)).support.card :=
    Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hne)
  have h1 : (1 : ℝ) ≤ Λ := by
    have hle : ((1 : ℕ) : ℝ) ≤
        ((orderedBasisConeMap (K := K) b₀ 0 (basisChain W₀)).support.card : ℝ) :=
      Nat.cast_le.mpr hcard
    rw [Nat.cast_one] at hle
    exact hle.trans (hcone b₀ 0 (Nat.zero_le k) W₀)
  linarith

private lemma grassmann_coboundary_expansion_low {Fq K V : Type*} [Field Fq] [Finite Fq]
    [Field K] [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {m : ℕ}
    (hm : 2 * (m + 1) < Module.finrank Fq V) (hq : (Nat.card Fq : K) + 1 = 0) {Λ : ℝ}
    (hΛpos : 0 < Λ)
    (hcone : ∀ (b : Module.Basis (Fin (Module.finrank Fq V)) Fq V) (W : Grassmannian Fq (m + 1) V),
      ((orderedBasisConeMap (K := K) b (m + 1) (basisChain W)).support.card : ℝ) ≤ Λ) :
    (qInt (Nat.card Fq) (Module.finrank Fq V - (m + 1)) : ℝ) /
        ((qInt (Nat.card Fq) (m + 2) : ℝ) * Λ) ≤
      coboundaryExpansion Fq K V (m + 1) := by
  classical
  let k := m + 1
  let n := Module.finrank Fq V
  have hFinV : Finite V := Module.finite_of_finite Fq
  have hFinB : Finite (Module.Basis (Fin n) Fq V) :=
    Finite.of_injective (fun b : Module.Basis (Fin n) Fq V ↦ (b : Fin n → V))
      DFunLike.coe_injective
  let univB : Finset (Module.Basis (Fin n) Fq V) := Set.finite_univ.toFinset
  have hmemB : ∀ b : Module.Basis (Fin n) Fq V, b ∈ univB :=
    fun b ↦ Set.finite_univ.mem_toFinset.mpr (Set.mem_univ b)
  have hBpos : 0 < univB.card := Finset.card_pos.mpr ⟨Module.finBasis Fq V, hmemB _⟩
  refine le_coboundaryExpansion (by omega) hq fun α₀ hα₀ ↦ ?_
  obtain ⟨γ₀, hγ₀mem, hγ₀dist⟩ := exists_coboundaryDist_eq α₀
  let α : Cochain Fq K V k := α₀ - γ₀
  have hcobeq : coboundary k α = coboundary k α₀ := by
    have hγ₀cyc : coboundary k γ₀ = 0 :=
      mem_cocycles_iff.mp (coboundaries_le_cocycles hq k hγ₀mem)
    simp [α, map_sub, hγ₀cyc]
  have hdistα : coboundaryDist Fq K V k α = cochainSupportSize α := by
    rw [coboundaryDist_sub_coboundary α₀ hγ₀mem]; exact hγ₀dist.symm
  let N : Grassmannian Fq (k + 1) V → ℕ := fun U ↦
    ∑ b ∈ univB, ∑ W ∈ univGrFinset Fq V k,
      if U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0
  have hB_le : univB.card * cochainSupportSize α ≤
      ∑ U ∈ cochainSupport (coboundary k α), N U := by
    have hsingle : ∀ b : Module.Basis (Fin n) Fq V,
        cochainSupportSize α ≤ ∑ W ∈ univGrFinset Fq V k,
          ∑ U ∈ cochainSupport (coboundary k α),
            if U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0 := by
      intro b
      have hcontr := cochain_contraction_succ_sub b (by omega : 2 * k + 1 ≤ n) hq α
      have hmin : cochainSupportSize α ≤
          cochainSupportSize (orderedBasisCochainContraction b k (coboundary k α)) := by
        rw [← hcontr]
        have hmem_cob : coboundary m (orderedBasisCochainContraction b m α) ∈
            coboundaries Fq K V k := by
          change _ ∈ coboundaries Fq K V (m + 1)
          rw [coboundaries_succ]
          exact ⟨_, rfl⟩
        exact hdistα ▸ coboundaryDist_le α hmem_cob
      refine hmin.trans ?_
      rw [cochainSupportSize_eq_support_card, Finset.card_eq_sum_ones]
      let supp := (cochainEquivChain Fq K V k
        (orderedBasisCochainContraction b k (coboundary k α))).support
      have hle_sum : ∑ _W ∈ supp, (1 : ℕ) ≤
          ∑ W ∈ univGrFinset Fq V k, if W ∈ supp then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const,
          smul_eq_mul, mul_one]
        exact Finset.card_le_card fun W hW ↦ Finset.mem_filter.mpr ⟨mem_univGrFinset W, hW⟩
      refine hle_sum.trans (Finset.sum_le_sum fun W _ ↦ ?_)
      split_ifs with hW
      · rw [Finsupp.mem_support_iff, cochainEquivChain_apply_eval,
          orderedBasisCochainContraction_apply,
          chain_eq_sum_basisChain (orderedBasisConeMap (K := K) b k (basisChain W)), map_sum] at hW
        have hex : ∃ U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support,
            coboundary k α (basisChain U) ≠ 0 := by
          by_contra hnone; push Not at hnone; apply hW
          exact Finset.sum_eq_zero fun U hU ↦ by rw [map_smul, hnone U hU, smul_zero]
        obtain ⟨U, hUcone, hUd⟩ := hex
        calc 1 = ∑ U' ∈ ({U} : Finset _), (if U' ∈
              (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0) := by
              simp only [Finset.sum_singleton, hUcone, ↓reduceIte]
          _ ≤ ∑ U' ∈ cochainSupport (coboundary k α),
              if U' ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0 :=
            Finset.sum_le_sum_of_subset
              (Finset.singleton_subset_iff.mpr (mem_cochainSupport.mpr hUd))
      · exact Nat.zero_le _
    have hswap : ∀ b : Module.Basis (Fin n) Fq V,
        (∑ W ∈ univGrFinset Fq V k, ∑ U ∈ cochainSupport (coboundary k α),
          if U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0) =
        ∑ U ∈ cochainSupport (coboundary k α), ∑ W ∈ univGrFinset Fq V k,
          if U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0 :=
      fun _ ↦ Finset.sum_comm
    calc univB.card * cochainSupportSize α
        = ∑ _b ∈ univB, cochainSupportSize α := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ b ∈ univB, ∑ W ∈ univGrFinset Fq V k, ∑ U ∈ cochainSupport (coboundary k α),
            if U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0 :=
          Finset.sum_le_sum fun b _ ↦ hsingle b
      _ = ∑ b ∈ univB, ∑ U ∈ cochainSupport (coboundary k α), ∑ W ∈ univGrFinset Fq V k,
            if U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0 :=
          Finset.sum_congr rfl fun b _ ↦ hswap b
      _ = ∑ U ∈ cochainSupport (coboundary k α), N U := Finset.sum_comm
  have hN_const : ∀ U U' : Grassmannian Fq (k + 1) V, N U = N U' := by
    intro U U'
    obtain ⟨g, rfl⟩ := exists_linearEquiv_mapEquiv_eq U U'
    dsimp only [N]
    refine Finset.sum_bij (fun b _ ↦ b.map g) (fun b _ ↦ hmemB _) ?_ ?_ fun b _ ↦ ?_
    · intro b₁ _ b₂ _ heq; ext i
      have hi : (b₁.map g) i = (b₂.map g) i := DFunLike.congr_fun heq i
      simp only [Module.Basis.map_apply] at hi; exact g.injective hi
    · intro b' _; refine ⟨b'.map g.symm, hmemB _, ?_⟩; ext i; simp [Module.Basis.map_apply]
    · refine Finset.sum_bij (fun W _ ↦ Grassmannian.mapEquiv g W)
          (fun W _ ↦ mem_univGrFinset _) (fun _ _ _ _ h ↦ (Grassmannian.mapEquiv g).injective h)
          (fun W' _ ↦ ⟨(Grassmannian.mapEquiv g).symm W', mem_univGrFinset _,
            Equiv.apply_symm_apply _ _⟩) fun W _ ↦ ?_
      have hmem_iff : Grassmannian.mapEquiv g U ∈
          (orderedBasisConeMap (K := K) (b.map g) k
            (basisChain (Grassmannian.mapEquiv g W))).support ↔
          U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support := by
        rw [← chainMapEquiv_basisChain g W,
          orderedBasisConeMap_mapEquiv b g (by omega) (basisChain W),
          chainMapEquiv_support, Finset.mem_map]
        exact ⟨fun ⟨U₀, hU₀, heq⟩ ↦ ((Grassmannian.mapEquiv g).injective heq) ▸ hU₀,
          fun hU ↦ ⟨U, hU, rfl⟩⟩
      exact if_congr hmem_iff.symm rfl rfl
  obtain ⟨U₀sub, -, hU₀dim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule Fq V)
    (h := k + 1) (by rw [finrank_top]; omega)
  let U₀ : Grassmannian Fq (k + 1) V := ⟨U₀sub, inferInstance, hU₀dim⟩
  have hN_bound : ((univGrFinset Fq V (k + 1)).card : ℝ) * (N U₀ : ℝ) ≤
      (univB.card : ℝ) * ((univGrFinset Fq V k).card : ℝ) * Λ := by
    have hswap : ∀ b : Module.Basis (Fin n) Fq V,
        (∑ U ∈ univGrFinset Fq V (k + 1), ∑ W ∈ univGrFinset Fq V k,
          if U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0) =
        ∑ W ∈ univGrFinset Fq V k, ∑ U ∈ univGrFinset Fq V (k + 1),
          if U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0 :=
      fun _ ↦ Finset.sum_comm
    have hconst_lhs : (univGrFinset Fq V (k + 1)).card * N U₀ =
        ∑ _U ∈ univGrFinset Fq V (k + 1), N U₀ := by rw [Finset.sum_const, smul_eq_mul]
    have hsum_nat : (univGrFinset Fq V (k + 1)).card * N U₀ =
        ∑ b ∈ univB, ∑ W ∈ univGrFinset Fq V k,
          (orderedBasisConeMap (K := K) b k (basisChain W)).support.card := by
      calc (univGrFinset Fq V (k + 1)).card * N U₀
          = ∑ _U ∈ univGrFinset Fq V (k + 1), N U₀ := hconst_lhs
        _ = ∑ U ∈ univGrFinset Fq V (k + 1), N U :=
            Finset.sum_congr rfl fun U _ ↦ (hN_const U U₀).symm
        _ = ∑ b ∈ univB, ∑ U ∈ univGrFinset Fq V (k + 1), ∑ W ∈ univGrFinset Fq V k,
              if U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ b ∈ univB, ∑ W ∈ univGrFinset Fq V k, ∑ U ∈ univGrFinset Fq V (k + 1),
              if U ∈ (orderedBasisConeMap (K := K) b k (basisChain W)).support then 1 else 0 :=
            Finset.sum_congr rfl fun b _ ↦ hswap b
        _ = ∑ b ∈ univB, ∑ W ∈ univGrFinset Fq V k,
              (orderedBasisConeMap (K := K) b k (basisChain W)).support.card := by
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext U; simp [mem_univGrFinset]
    have hsum_real : ((univGrFinset Fq V (k + 1)).card : ℝ) * (N U₀ : ℝ) =
        ∑ b ∈ univB, ∑ W ∈ univGrFinset Fq V k,
          ((orderedBasisConeMap (K := K) b k (basisChain W)).support.card : ℝ) := by
      exact_mod_cast hsum_nat
    rw [hsum_real]
    calc ∑ b ∈ univB, ∑ W ∈ univGrFinset Fq V k,
            ((orderedBasisConeMap (K := K) b k (basisChain W)).support.card : ℝ)
        ≤ ∑ _b ∈ univB, ∑ _W ∈ univGrFinset Fq V k, Λ :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun W _ ↦ hcone b W
      _ = (univB.card : ℝ) * ((univGrFinset Fq V k).card : ℝ) * Λ := by
          simp [Finset.sum_const, mul_assoc]
  have hB_le_real : (univB.card : ℝ) * (cochainSupportSize α : ℝ) ≤
      (cochainSupportSize (coboundary k α) : ℝ) * (N U₀ : ℝ) := by
    have hconst_rhs : ∑ _U ∈ cochainSupport (coboundary k α), N U₀ =
        cochainSupportSize (coboundary k α) * N U₀ := by
      rw [Finset.sum_const, smul_eq_mul]; rfl
    exact_mod_cast hB_le.trans
      ((Finset.sum_le_sum fun U _ ↦ (hN_const U U₀).le).trans_eq hconst_rhs)
  have hgrk_pos : (0 : ℝ) < ((univGrFinset Fq V k).card : ℝ) :=
    Nat.cast_pos.mpr (univGrFinset_card_pos (by omega))
  have hBpos_real : (0 : ℝ) < (univB.card : ℝ) := Nat.cast_pos.mpr hBpos
  have hgr_le : ((univGrFinset Fq V (k + 1)).card : ℝ) * (cochainSupportSize α : ℝ) ≤
      ((univGrFinset Fq V k).card : ℝ) * Λ * (cochainSupportSize (coboundary k α) : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hBpos_real
    nlinarith
      [mul_le_mul_of_nonneg_left hB_le_real (Nat.cast_nonneg (univGrFinset Fq V (k + 1)).card),
       mul_le_mul_of_nonneg_left hN_bound (Nat.cast_nonneg (cochainSupportSize (coboundary k α)))]
  have hinc : ((univGrFinset Fq V k).card : ℝ) * (qInt (Nat.card Fq) (n - k) : ℝ) =
      ((univGrFinset Fq V (k + 1)).card : ℝ) * (qInt (Nat.card Fq) (k + 1) : ℝ) := by
    exact_mod_cast grassmannian_incidence_count k
  have hqint_le : (qInt (Nat.card Fq) (n - k) : ℝ) * (cochainSupportSize α : ℝ) ≤
      (qInt (Nat.card Fq) (k + 1) : ℝ) * Λ * (cochainSupportSize (coboundary k α) : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hgrk_pos
    nlinarith [mul_le_mul_of_nonneg_left hgr_le (Nat.cast_nonneg (qInt (Nat.card Fq) (k + 1)))]
  have hdist_pos : (0 : ℝ) < (coboundaryDist Fq K V k α₀ : ℝ) :=
    Nat.cast_pos.mpr (coboundaryDist_pos_of_notMem hα₀)
  have hden_pos : (0 : ℝ) < (qInt (Nat.card Fq) (k + 1) : ℝ) * Λ :=
    mul_pos (Nat.cast_pos.mpr (qInt_pos _ (Nat.succ_pos k))) hΛpos
  rw [div_le_div_iff₀ hden_pos hdist_pos, ← hcobeq, ← hγ₀dist]
  linarith [hqint_le]

private lemma grassmann_coboundary_expansion_dual {Fq K V : Type*} [Field Fq] [Finite Fq]
    [Field K] [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {m : ℕ}
    (hm : 2 * (m + 1) < Module.finrank Fq V) (hq : (Nat.card Fq : K) + 1 = 0) {Λ : ℝ}
    (hΛpos : 0 < Λ)
    (hcone : ∀ (b : Module.Basis (Fin (Module.finrank Fq V)) Fq V) (W : Grassmannian Fq m V),
      ((orderedBasisConeMap (K := K) b m (basisChain W)).support.card : ℝ) ≤ Λ) :
    1 / Λ ≤ coboundaryExpansion Fq K V (Module.finrank Fq V - (m + 1)) := by
  classical
  refine le_coboundaryExpansion (by omega) hq fun α hα ↦ ?_
  let hB_symm := stdSymmBilinForm_isSymm Fq V
  let hB_nd := stdSymmBilinForm_nondegenerate Fq V
  let perpK := perpChainEquiv (K := K) hB_symm hB_nd (by omega : m + 1 ≤ Module.finrank Fq V)
  let perpM := perpChainEquiv (K := K) hB_symm hB_nd (by omega : m ≤ Module.finrank Fq V)
  let β : Chain Fq K V (m + 1) := perpK.symm α
  let z : Chain Fq K V m := boundaryMap (m + 1) β
  let b := Module.finBasis Fq V
  have hcone_id : boundaryMap ((m + 1) + 1) (orderedBasisConeMap b (m + 1) β) =
      β - orderedBasisConeMap b m z :=
    orderedBasisConeMap_identity_succ b (by omega) hq β
  have hcob_diff : α - perpK (orderedBasisConeMap b m z) ∈
      coboundaries Fq K V (Module.finrank Fq V - (m + 1)) := by
    have h1 : α - perpK (orderedBasisConeMap b m z) = perpK (β - orderedBasisConeMap b m z) := by
      rw [map_sub, LinearEquiv.apply_symm_apply]
    rw [h1]
    exact (perpChainEquiv_mem_coboundaries_iff hB_symm hB_nd _ _).mpr
      (mem_boundaries_iff.mpr ⟨orderedBasisConeMap b (m + 1) β, hcone_id⟩)
  have hdist_le : coboundaryDist Fq K V (Module.finrank Fq V - (m + 1)) α ≤
      (orderedBasisConeMap (K := K) b m z).support.card := by
    have h1 := coboundaryDist_le α hcob_diff
    rw [sub_sub_cancel, cochainSupportSize_perpChainEquiv] at h1
    exact h1
  have hcone_bound : ((orderedBasisConeMap (K := K) b m z).support.card : ℝ) ≤
      (z.support.card : ℝ) * Λ := by
    have hsupp : (orderedBasisConeMap (K := K) b m z).support ⊆
        z.support.biUnion fun W ↦ (orderedBasisConeMap (K := K) b m (basisChain W)).support := by
      conv_lhs => rw [chain_eq_sum_basisChain z, map_sum]
      intro Y hY
      obtain ⟨W, hW, hYW⟩ := Finset.mem_biUnion.mp (support_sum_subset_biUnion _ _ hY)
      rw [map_smul] at hYW
      exact Finset.mem_biUnion.mpr ⟨W, hW, Finsupp.support_smul hYW⟩
    have hcard_real : ((orderedBasisConeMap (K := K) b m z).support.card : ℝ) ≤
        ∑ W ∈ z.support,
          ((orderedBasisConeMap (K := K) b m (basisChain W)).support.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsupp).trans Finset.card_biUnion_le
    refine hcard_real.trans ?_
    calc ∑ W ∈ z.support, ((orderedBasisConeMap (K := K) b m (basisChain W)).support.card : ℝ)
        ≤ ∑ _W ∈ z.support, Λ := Finset.sum_le_sum fun W _ ↦ hcone b W
      _ = (z.support.card : ℝ) * Λ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hz_card : z.support.card =
      cochainSupportSize (coboundary (Module.finrank Fq V - (m + 1)) α) := by
    have hbd := perpChainEquiv_boundaryMap (K := K) hB_symm hB_nd (Nat.succ_pos m)
      (by omega : m + 1 ≤ Module.finrank Fq V) β
    change _ = coboundary (Module.finrank Fq V - (m + 1)) (perpK β) at hbd
    rw [perpK.apply_symm_apply α] at hbd
    have hsz : cochainSupportSize (coboundary (Module.finrank Fq V - (m + 1)) α) =
        cochainSupportSize (perpM z) := by
      rw [← hbd]; exact cochainSupportSize_cast _ _
    rw [hsz, cochainSupportSize_perpChainEquiv]
  have hdist_pos : (0 : ℝ) <
      (coboundaryDist Fq K V (Module.finrank Fq V - (m + 1)) α : ℝ) :=
    Nat.cast_pos.mpr (coboundaryDist_pos_of_notMem hα)
  rw [div_le_div_iff₀ hΛpos hdist_pos, one_mul, ← hz_card]
  exact (Nat.cast_le.mpr hdist_le).trans hcone_bound

/-- Coboundary expansion theorem: for $1 \le k < n / 2$ (with $\dim V = n$), if every
ordered-basis cone in degree $j \le k$ has support at most $\Lambda$, then
$h_{k,n} \ge \frac{[n - k]_q}{[k + 1]_q \Lambda}$ and $h_{n-k, n} \ge \frac{1}{\Lambda}$. -/
theorem grassmann_coboundary_expansion {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {n k : ℕ}
    (hdim : Module.finrank Fq V = n) (hk1 : 1 ≤ k) (hkn : 2 * k < n)
    (hq : (Nat.card Fq : K) + 1 = 0) {Λ : ℝ}
    (hcone : ∀ (b : Module.Basis (Fin n) Fq V) (j : ℕ), j ≤ k →
      ∀ W : Grassmannian Fq j V,
        ((orderedBasisConeMap (K := K) b j (basisChain W)).support.card : ℝ) ≤ Λ) :
    (qInt (Nat.card Fq) (n - k) : ℝ) / ((qInt (Nat.card Fq) (k + 1) : ℝ) * Λ) ≤
        coboundaryExpansion Fq K V k ∧
      1 / Λ ≤ coboundaryExpansion Fq K V (n - k) := by
  have hΛpos : 0 < Λ := one_le_cone_bound hdim (by omega) hq hcone
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk1
  subst hm
  subst hdim
  exact ⟨grassmann_coboundary_expansion_low hkn hq hΛpos fun b W ↦ hcone b (m + 1) le_rfl W,
    grassmann_coboundary_expansion_dual hkn hq hΛpos fun b W ↦ hcone b m (Nat.le_succ m) W⟩

/-- Coboundary expansion theorem specialized to $\Lambda = \kappa_k$: for $1 \le k < n / 2$
(with $\dim V = n$),
$h_{k,n} \ge \frac{[n - k]_q}{[k + 1]_q \kappa_k}$ and $h_{n-k, n} \ge \frac{1}{\kappa_k}$. -/
theorem grassmann_coboundary_expansion_coneBound {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {n k : ℕ}
    (hdim : Module.finrank Fq V = n) (hk1 : 1 ≤ k) (hkn : 2 * k < n)
    (hq : (Nat.card Fq : K) + 1 = 0) :
    (qInt (Nat.card Fq) (n - k) : ℝ) /
          ((qInt (Nat.card Fq) (k + 1) : ℝ) * (coneBound (Nat.card Fq) k : ℝ)) ≤
        coboundaryExpansion Fq K V k ∧
      1 / (coneBound (Nat.card Fq) k : ℝ) ≤ coboundaryExpansion Fq K V (n - k) :=
  grassmann_coboundary_expansion hdim hk1 hkn hq fun b _ hj W ↦
    Nat.cast_le.mpr (orderedBasisConeMap_support_card_le_of_le b hj (by omega) W)

end CoboundaryExpansionTheorem

/-! ### 4. Expansion in Dimension Three -/

section DimensionThree

private lemma two_le_natCard_field (Fq : Type*) [Field Fq] [Finite Fq] :
    2 ≤ Nat.card Fq := by
  cases nonempty_fintype Fq
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma one_ne_neg_one_of_even {K : Type*} [Ring K] [Nontrivial K] {q : ℕ}
    (hq : (q : K) + 1 = 0) (hqeven : Even q) : (1 : K) ≠ -1 := by
  intro heq
  have h2 : (2 : K) = 0 := by
    calc (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1 : K) := by rw [← heq]
      _ = 0 := add_neg_cancel 1
  obtain ⟨m, hm⟩ := hqeven
  have hqm : (q : K) = (2 : K) * (m : K) := by rw [hm, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [hqm, h2, zero_mul, zero_add] at hq
  exact one_ne_zero hq

private lemma two_mul_le_sq_sub_add_one {q : ℕ} (hq2 : 2 ≤ q) (hodd : ¬ Even q) :
    2 * q ≤ q ^ 2 - q + 1 := by
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hq2_eq : q = 2 := by omega
    exact hodd ⟨1, by omega⟩
  have hq_le : 3 * q ≤ q ^ 2 + 1 := by nlinarith
  omega

private lemma interPoint_finrank_three {Fq M : Type*} [Field Fq] [AddCommGroup M] [Module Fq M]
    [FiniteDimensional Fq M] (hdim : Module.finrank Fq M = 3)
    {L₁ L₂ : Grassmannian Fq 2 M} (hne : L₁ ≠ L₂) :
    Module.finrank Fq ↥(L₁.submodule ⊓ L₂.submodule) = 1 := by
  have hsup_le : Module.finrank Fq ↥(L₁.submodule ⊔ L₂.submodule) ≤ 3 :=
    (Submodule.finrank_le _).trans_eq hdim
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq L₁.submodule L₂.submodule
  rw [L₁.finrank_submodule, L₂.finrank_submodule] at hadd
  have hlt : Module.finrank Fq ↥(L₁.submodule ⊓ L₂.submodule) < 2 := by
    by_contra hge
    have hinf_eq : Module.finrank Fq ↥(L₁.submodule ⊓ L₂.submodule) = 2 := by
      have hle2 : Module.finrank Fq ↥(L₁.submodule ⊓ L₂.submodule) ≤ 2 :=
        (Submodule.finrank_mono inf_le_left).trans_eq L₁.finrank_submodule
      omega
    have h1 : L₁.submodule ⊓ L₂.submodule = L₁.submodule :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [L₁.finrank_submodule, hinf_eq])
    have h2 : L₁.submodule ⊓ L₂.submodule = L₂.submodule :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [L₂.finrank_submodule, hinf_eq])
    exact hne (Grassmannian.ext (h1.symm.trans h2))
  omega

private noncomputable def interPoint {Fq M : Type*} [Field Fq] [AddCommGroup M] [Module Fq M]
    [FiniteDimensional Fq M] (hdim : Module.finrank Fq M = 3)
    {L₁ L₂ : Grassmannian Fq 2 M} (hne : L₁ ≠ L₂) : Grassmannian Fq 1 M :=
  ⟨L₁.submodule ⊓ L₂.submodule, inferInstance, interPoint_finrank_three hdim hne⟩

private lemma eq_interPoint_of_le {Fq M : Type*} [Field Fq] [AddCommGroup M] [Module Fq M]
    [FiniteDimensional Fq M] (hdim : Module.finrank Fq M = 3)
    {L₁ L₂ : Grassmannian Fq 2 M} (hne : L₁ ≠ L₂) {P : Grassmannian Fq 1 M}
    (hP1 : P.submodule ≤ L₁.submodule) (hP2 : P.submodule ≤ L₂.submodule) :
    P = interPoint hdim hne :=
  Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq (le_inf hP1 hP2)
    (by rw [P.finrank_submodule, (interPoint hdim hne).finrank_submodule]))

private lemma card_subFinset_one_of_two {Fq M : Type*} [Field Fq] [Finite Fq] [AddCommGroup M]
    [Module Fq M] [FiniteDimensional Fq M] (L : Grassmannian Fq 2 M) :
    (subFinset L.submodule 1).card = Nat.card Fq + 1 := by
  rw [card_subFinset, L.finrank_submodule, ← qInt_eq_qBinom, qInt_two]

/-- Weighted projective lines lemma: in a $3$-dimensional $\mathbb{F}_q$-space $M$, if
$z \in C_2(M; K)$ is nonzero and the sum of its coefficients vanishes, then
$|\partial_2 z| \le q |\mathrm{supp}(z)|$. -/
theorem weighted_projective_lines_boundary_card_le {Fq K M : Type*} [Field Fq] [Finite Fq]
    [CommRing K] [AddCommGroup M] [Module Fq M] [FiniteDimensional Fq M]
    (hdim : Module.finrank Fq M = 3) {z : Chain Fq K M 2} (hz : z ≠ 0)
    (hsum : ∑ L ∈ z.support, z L = 0) :
    (boundaryMap 2 z).support.card ≤ Nat.card Fq * z.support.card := by
  classical
  let q := Nat.card Fq
  have hq1 : 1 ≤ q := Nat.le_of_lt (two_le_natCard_field Fq)
  let S := z.support
  have hSne : S.Nonempty := Finsupp.support_nonempty_iff.mpr hz
  have hsupp_bd : (boundaryMap 2 z).support ⊆ S.biUnion fun L ↦ subFinset L.submodule 1 := by
    intro P hP
    have hne0 : boundaryMap 2 z P ≠ 0 := Finsupp.mem_support_iff.mp hP
    rw [boundaryMap_apply_coeff] at hne0
    obtain ⟨L, hLP, hLz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    exact Finset.mem_biUnion.mpr
      ⟨L, Finsupp.mem_support_iff.mpr hLz, mem_subFinset.mpr (mem_supFinset.mp hLP)⟩
  by_cases hconc : ∃ P : Grassmannian Fq 1 M, ∀ L ∈ S, P.submodule ≤ L.submodule
  · obtain ⟨P, hP⟩ := hconc
    have hPnot : P ∉ (boundaryMap 2 z).support := by
      rw [Finsupp.notMem_support_iff, boundaryMap_apply_coeff]
      have hsub : S ⊆ supFinset P.submodule 2 := fun L hL ↦ mem_supFinset.mpr (hP L hL)
      have heq := Finset.sum_subset hsub fun L _ hLS ↦ Finsupp.notMem_support_iff.mp hLS
      rw [← heq]
      exact hsum
    have hsupp' : (boundaryMap 2 z).support ⊆
        S.biUnion fun L ↦ (subFinset L.submodule 1).erase P := by
      intro Q hQ
      obtain ⟨L, hLS, hQL⟩ := Finset.mem_biUnion.mp (hsupp_bd hQ)
      refine Finset.mem_biUnion.mpr ⟨L, hLS, Finset.mem_erase.mpr ⟨fun heq ↦ hPnot (heq ▸ hQ), hQL⟩⟩
    calc (boundaryMap 2 z).support.card
        ≤ (S.biUnion fun L ↦ (subFinset L.submodule 1).erase P).card :=
          Finset.card_le_card hsupp'
      _ ≤ ∑ L ∈ S, ((subFinset L.submodule 1).erase P).card := Finset.card_biUnion_le
      _ = ∑ _L ∈ S, q := Finset.sum_congr rfl fun L hL ↦ by
            rw [Finset.card_erase_of_mem (mem_subFinset.mpr (hP L hL)), card_subFinset_one_of_two L,
              Nat.add_sub_cancel]
      _ = q * S.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  · obtain ⟨L₁, hL₁⟩ := hSne
    have hexL₂ : ∃ L₂ ∈ S, L₂ ≠ L₁ := by
      by_contra hnone; push Not at hnone
      obtain ⟨Psub, hPL₁, hPdim⟩ := Submodule.exists_le_and_finrank_eq L₁.submodule (h := 1)
        (by rw [L₁.finrank_submodule]; omega)
      exact hconc ⟨⟨Psub, inferInstance, hPdim⟩, fun L hL ↦ (hnone L hL).symm ▸ hPL₁⟩
    obtain ⟨L₂, hL₂, h21⟩ := hexL₂
    let P := interPoint hdim h21.symm
    have hPL₁ : P.submodule ≤ L₁.submodule := inf_le_left
    have hPL₂ : P.submodule ≤ L₂.submodule := inf_le_right
    have hexL₃ : ∃ L₃ ∈ S, ¬ P.submodule ≤ L₃.submodule := by
      by_contra hnone; push Not at hnone; exact hconc ⟨P, hnone⟩
    obtain ⟨L₃, hL₃, hPL₃⟩ := hexL₃
    have h31 : L₃ ≠ L₁ := fun heq ↦ hPL₃ (heq ▸ hPL₁)
    have h32 : L₃ ≠ L₂ := fun heq ↦ hPL₃ (heq ▸ hPL₂)
    let Q₁ := interPoint hdim h31.symm
    let Q₂ := interPoint hdim h32.symm
    have hQ₁_in₁ : Q₁ ∈ subFinset L₁.submodule 1 := mem_subFinset.mpr inf_le_left
    have hQ₁_in₃ : Q₁ ∈ subFinset L₃.submodule 1 := mem_subFinset.mpr inf_le_right
    have hQ₂_in₂ : Q₂ ∈ subFinset L₂.submodule 1 := mem_subFinset.mpr inf_le_left
    have hQ₂_in₃ : Q₂ ∈ subFinset L₃.submodule 1 := mem_subFinset.mpr inf_le_right
    have hQne : Q₁ ≠ Q₂ := fun heq ↦ by
      have hQ₂ : Q₁.submodule ≤ L₂.submodule := heq ▸ (inf_le_left : Q₂.submodule ≤ L₂.submodule)
      have hQP : Q₁ = P := eq_interPoint_of_le hdim h21.symm inf_le_left hQ₂
      exact hPL₃ (hQP ▸ (mem_subFinset.mp hQ₁_in₃))
    let A₁ := subFinset L₁.submodule 1
    let A₂ := subFinset L₂.submodule 1
    let A₃ := subFinset L₃.submodule 1
    have hA₁₂_card : (A₁ ∪ A₂).card ≤ 2 * q + 1 := by
      have hPin : P ∈ A₁ ∩ A₂ :=
        Finset.mem_inter.mpr ⟨mem_subFinset.mpr hPL₁, mem_subFinset.mpr hPL₂⟩
      have hinter_pos : 1 ≤ (A₁ ∩ A₂).card := Finset.card_pos.mpr ⟨P, hPin⟩
      have hadd := Finset.card_union_add_card_inter A₁ A₂
      rw [card_subFinset_one_of_two L₁, card_subFinset_one_of_two L₂] at hadd; omega
    have hA₁₂₃_card : (A₁ ∪ A₂ ∪ A₃).card ≤ 3 * q := by
      have hQ₁_in : Q₁ ∈ (A₁ ∪ A₂) ∩ A₃ :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_left A₂ hQ₁_in₁, hQ₁_in₃⟩
      have hQ₂_in : Q₂ ∈ (A₁ ∪ A₂) ∩ A₃ :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_right A₁ hQ₂_in₂, hQ₂_in₃⟩
      have hinter_ge2 : 2 ≤ ((A₁ ∪ A₂) ∩ A₃).card := by
        rw [← Finset.card_pair hQne]
        exact Finset.card_le_card fun X hX ↦ by
          rcases Finset.mem_insert.mp hX with rfl | hX'
          · exact hQ₁_in
          · exact (Finset.mem_singleton.mp hX') ▸ hQ₂_in
      have hadd := Finset.card_union_add_card_inter (A₁ ∪ A₂) A₃
      rw [card_subFinset_one_of_two L₃] at hadd; omega
    let S' := ((S.erase L₁).erase L₂).erase L₃
    have hS_card : S.card = S'.card + 3 := by
      have hc1 := Finset.card_erase_add_one hL₁
      have hc2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h21, hL₂⟩)
      have hc3 := Finset.card_erase_add_one
        (Finset.mem_erase.mpr ⟨h32, Finset.mem_erase.mpr ⟨h31, hL₃⟩⟩)
      dsimp only [S']; omega
    have hcover : (boundaryMap 2 z).support ⊆
        (A₁ ∪ A₂ ∪ A₃) ∪ S'.biUnion fun L ↦ subFinset L.submodule 1 \ A₁ := by
      intro X hX
      obtain ⟨L, hLS, hXL⟩ := Finset.mem_biUnion.mp (hsupp_bd hX)
      by_cases hL1 : L = L₁
      · rw [hL1] at hXL; exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ hXL))
      · by_cases hL2 : L = L₂
        · rw [hL2] at hXL; exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hXL))
        · by_cases hL3 : L = L₃
          · rw [hL3] at hXL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hXL)
          · by_cases hXA₁ : X ∈ A₁
            · exact Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _ hXA₁))
            · have hLS' : L ∈ S' := Finset.mem_erase.mpr
                ⟨hL3, Finset.mem_erase.mpr ⟨hL2, Finset.mem_erase.mpr ⟨hL1, hLS⟩⟩⟩
              exact Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨L, hLS', Finset.mem_sdiff.mpr ⟨hXL, hXA₁⟩⟩)
    have htail : (S'.biUnion fun L ↦ subFinset L.submodule 1 \ A₁).card ≤ S'.card * q := by
      refine Finset.card_biUnion_le.trans ?_
      have hterm : ∀ L ∈ S', (subFinset L.submodule 1 \ A₁).card ≤ q := fun L hL ↦ by
        have hL1 : L ≠ L₁ :=
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hL))).1
        let R := interPoint hdim hL1.symm
        have hpos : 1 ≤ (subFinset L.submodule 1 ∩ A₁).card := Finset.card_pos.mpr
          ⟨R, Finset.mem_inter.mpr ⟨mem_subFinset.mpr inf_le_right, mem_subFinset.mpr inf_le_left⟩⟩
        have hadd := Finset.card_sdiff_add_card_inter (subFinset L.submodule 1) A₁
        rw [card_subFinset_one_of_two L] at hadd; omega
      calc ∑ L ∈ S', (subFinset L.submodule 1 \ A₁).card
          ≤ ∑ _L ∈ S', q := Finset.sum_le_sum hterm
        _ = S'.card * q := by rw [Finset.sum_const, smul_eq_mul]
    calc (boundaryMap 2 z).support.card
        ≤ ((A₁ ∪ A₂ ∪ A₃) ∪ S'.biUnion fun L ↦ subFinset L.submodule 1 \ A₁).card :=
          Finset.card_le_card hcover
      _ ≤ (A₁ ∪ A₂ ∪ A₃).card + (S'.biUnion fun L ↦ subFinset L.submodule 1 \ A₁).card :=
          Finset.card_union_le _ _
      _ ≤ 3 * q + S'.card * q := Nat.add_le_add hA₁₂₃_card htail
      _ = q * S.card := by rw [hS_card]; ring

/-- In dimension $3$, $h_{0,3} = [3]_q$. -/
theorem coboundaryExpansion_zero_three {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    (hdim : Module.finrank Fq V = 3) (hq : (Nat.card Fq : K) + 1 = 0) :
    coboundaryExpansion Fq K V 0 = (qInt (Nat.card Fq) 3 : ℝ) := by
  classical
  let P₀ := Grassmannian.defaultZero Fq V
  have hratio : ∀ α : Cochain Fq K V 0, α ∉ coboundaries Fq K V 0 →
      (cochainSupportSize (coboundary 0 α) : ℝ) / (coboundaryDist Fq K V 0 α : ℝ) =
        (qInt (Nat.card Fq) 3 : ℝ) := fun α hα ↦ by
    rw [coboundaries_zero, Submodule.mem_bot] at hα
    have hα0 : α (basisChain P₀) ≠ 0 := fun h0 ↦ hα (cochain_ext_basisChain fun P ↦ by
      rw [Grassmannian.subsingleton_zero.elim P P₀, h0, LinearMap.zero_apply])
    have hdist1 : coboundaryDist Fq K V 0 α = 1 := by
      have hsupp : (cochainEquivChain Fq K V 0 α).support = {P₀} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨Finsupp.mem_support_iff.mpr (by simpa [cochainEquivChain_apply_eval]),
          fun P _ ↦ Grassmannian.subsingleton_zero.elim P P₀⟩
      have hle : coboundaryDist Fq K V 0 α ≤ 1 := by
        have h := coboundaryDist_le_cochainSupportSize α
        rwa [cochainSupportSize_eq_support_card, hsupp, Finset.card_singleton] at h
      have hpos : 0 < coboundaryDist Fq K V 0 α :=
        coboundaryDist_pos_of_notMem (by simpa [coboundaries_zero] using hα)
      omega
    have hd_supp : (cochainEquivChain Fq K V 1 (coboundary 0 α)).support =
        univGrFinset Fq V 1 := by
      ext L
      simp only [Finsupp.mem_support_iff, cochainEquivChain_apply_eval, coboundary_basisChain,
        boundaryMap_basisChain, map_sum, mem_univGrFinset, iff_true]
      have hsub : subFinset L.submodule 0 = {P₀} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨mem_subFinset.mpr (by rw [Grassmannian.defaultZero_submodule]; exact bot_le),
          fun P _ ↦ Grassmannian.subsingleton_zero.elim P P₀⟩
      rwa [hsub, Finset.sum_singleton]
    have hd_card : cochainSupportSize (coboundary 0 α) = qInt (Nat.card Fq) 3 := by
      rw [cochainSupportSize_eq_support_card, hd_supp, card_univGrFinset_eq, hdim, ← qInt_eq_qBinom]
    rw [hd_card, hdist1, Nat.cast_one, div_one]
  refine le_antisymm ?_ ?_
  · obtain ⟨α, hα⟩ := exists_notMem_coboundaries (Fq := Fq) (K := K) (X := V) (j := 0)
      (by rw [hdim]; omega) hq
    exact (coboundaryExpansion_le hα).trans (hratio α hα).le
  · exact le_coboundaryExpansion (by rw [hdim]; omega) hq fun α hα ↦ (hratio α hα).ge

private lemma coboundary_zero_const_chain {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] (γ : Cochain Fq K V 1)
    (hγ : γ ∈ coboundaries Fq K V 1) :
    ∃ c : K, ∀ L : Grassmannian Fq 1 V, cochainEquivChain Fq K V 1 γ L = c := by
  rw [coboundaries_succ, LinearMap.mem_range] at hγ
  obtain ⟨ψ, rfl⟩ := hγ
  let P₀ := Grassmannian.defaultZero Fq V
  refine ⟨ψ (basisChain P₀), fun L ↦ ?_⟩
  rw [cochainEquivChain_apply_eval, coboundary_basisChain, boundaryMap_basisChain, map_sum]
  have hsub : subFinset L.submodule 0 = {P₀} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨mem_subFinset.mpr (by rw [Grassmannian.defaultZero_submodule]; exact bot_le),
      fun P _ ↦ Grassmannian.subsingleton_zero.elim P P₀⟩
  rw [hsub, Finset.sum_singleton]

private lemma two_mul_le_pm_one_support {α : Type*} {q : ℕ} (hq2 : 2 ≤ q)
    {S₀ Sopp supp : Finset α} (hS₀ : S₀.card = q ^ 2 - q + 1) (hSopp : Sopp.card = q)
    (hdisj : Disjoint S₀ Sopp) (hsub0 : S₀ ⊆ supp) (hsub_even : Even q → Sopp ⊆ supp) :
    2 * q ≤ supp.card := by
  classical
  by_cases hqeven : Even q
  · have hge : 2 * q ≤ q ^ 2 + 1 := by nlinarith
    have hq_sq : q ≤ q ^ 2 := by nlinarith
    calc 2 * q ≤ q ^ 2 + 1 := hge
      _ = (S₀ ∪ Sopp).card := by
          rw [Finset.card_union_of_disjoint hdisj, hS₀, hSopp]; omega
      _ ≤ supp.card := Finset.card_le_card (Finset.union_subset hsub0 (hsub_even hqeven))
  · exact (hS₀ ▸ two_mul_le_sq_sub_add_one hq2 hqeven).trans (Finset.card_le_card hsub0)

/-- In dimension $3$, $h_{1,3} = 1 / q$. -/
theorem coboundaryExpansion_one_three {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    (hdim : Module.finrank Fq V = 3) (hq : (Nat.card Fq : K) + 1 = 0) :
    coboundaryExpansion Fq K V 1 = 1 / (Nat.card Fq : ℝ) := by
  classical
  let q := Nat.card Fq
  have hq2 : 2 ≤ q := two_le_natCard_field Fq
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_antisymm ?_ ?_
  · have hgr2_card : 1 < Nat.card (Grassmannian Fq 2 V) := by
      rw [natCard_grassmannian_eq, hdim, ← qBinom_symm q (by omega : 2 ≤ 3),
        show 3 - 2 = 1 by omega, ← qInt_eq_qBinom, qInt_succ, qInt_two]
      nlinarith
    have hnontriv : Nontrivial (Grassmannian Fq 2 V) :=
      Finite.one_lt_card_iff_nontrivial.mp hgr2_card
    obtain ⟨P₁, P₂, hP12⟩ := exists_pair_ne (Grassmannian Fq 2 V)
    let αhat : Chain Fq K V 1 := boundaryMap 2 (basisChain P₁) - boundaryMap 2 (basisChain P₂)
    let α : Cochain Fq K V 1 := (cochainEquivChain Fq K V 1).symm αhat
    have hd1 : cochainSupportSize (coboundary 1 α) = 2 := by
      let Vtop : Grassmannian Fq 3 V := Grassmannian.ofFinrankEq hdim
      have hsub3 : Subsingleton (Grassmannian Fq 3 V) :=
        Grassmannian.subsingleton_of_finrank_le (by omega)
      have hcob2 : ∀ P : Grassmannian Fq 2 V,
          coboundaryChain 2 (basisChain P : Chain Fq K V 2) = basisChain Vtop := fun P ↦ by
        rw [coboundaryChain_basisChain]
        have hsup : supFinset P.submodule 3 = {Vtop} := by
          rw [Finset.eq_singleton_iff_unique_mem]
          exact ⟨mem_supFinset.mpr (by rw [Grassmannian.ofFinrankEq_submodule]; exact le_top),
            fun Y _ ↦ hsub3.elim Y Vtop⟩
        rw [hsup, Finset.sum_singleton]
      have hcob_zero : coboundaryChain 2 (basisChain P₁ - basisChain P₂ : Chain Fq K V 2) = 0 := by
        rw [map_sub, hcob2 P₁, hcob2 P₂, sub_self]
      have hcomm := incidence_commutator_succ (basisChain P₁ - basisChain P₂ : Chain Fq K V 2)
      have hdim3 : Module.finrank Fq V - (1 + 1) = 1 := by rw [hdim]
      rw [hcob_zero, map_zero, zero_sub, hdim3, qInt_one, qInt_two, Nat.cast_one, Nat.cast_add,
        Nat.cast_one, hq, sub_zero, one_smul, map_sub] at hcomm
      have hcob_eq :
          cochainEquivChain Fq K V 2 (coboundary 1 α) = basisChain P₂ - basisChain P₁ := by
        rw [cochainEquivChain_coboundary, LinearEquiv.apply_symm_apply]
        dsimp only [αhat]
        have hneg := congrArg Neg.neg hcomm
        rwa [neg_neg, neg_sub] at hneg
      rw [cochainSupportSize_eq_support_card, hcob_eq]
      have hsupp : (basisChain P₂ - basisChain P₁ : Chain Fq K V 2).support = {P₂, P₁} := by
        ext P
        simp only [Finsupp.mem_support_iff, Finsupp.sub_apply, basisChain_apply,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases h2 : P₂ = P <;> by_cases h1 : P₁ = P
        · exact False.elim (hP12 (h1.trans h2.symm))
        · simp [h2, h1, one_ne_zero]
        · simp [h2, h1, neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)]
        · simp [h2, h1, eq_comm]
      rw [hsupp, Finset.card_pair hP12.symm]
    let L₀ := interPoint hdim hP12
    let S₁ := (subFinset P₁.submodule 1).erase L₀
    let S₂ := (subFinset P₂.submodule 1).erase L₀
    let S₀ := univGrFinset Fq V 1 \ (S₁ ∪ S₂)
    have hL₀₁ : L₀ ∈ subFinset P₁.submodule 1 := mem_subFinset.mpr inf_le_left
    have hL₀₂ : L₀ ∈ subFinset P₂.submodule 1 := mem_subFinset.mpr inf_le_right
    have hS₁_card : S₁.card = q := by
      rw [Finset.card_erase_of_mem hL₀₁, card_subFinset_one_of_two P₁, Nat.add_sub_cancel]
    have hS₂_card : S₂.card = q := by
      rw [Finset.card_erase_of_mem hL₀₂, card_subFinset_one_of_two P₂, Nat.add_sub_cancel]
    have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun L hL1 hL2 ↦ by
      have hL1' := Finset.mem_erase.mp hL1
      have hL2' := Finset.mem_erase.mp hL2
      exact hL1'.1 (eq_interPoint_of_le hdim hP12 (mem_subFinset.mp hL1'.2)
        (mem_subFinset.mp hL2'.2))
    have hS₀_card : S₀.card = q ^ 2 - q + 1 := by
      have hcard_u : (S₁ ∪ S₂).card = 2 * q := by
        rw [Finset.card_union_of_disjoint hdisj12, hS₁_card, hS₂_card, two_mul]
      have huniv : (univGrFinset Fq V 1).card = q ^ 2 + q + 1 := by
        rw [card_univGrFinset_eq, hdim, ← qInt_eq_qBinom, qInt_succ, qInt_two]; ring
      have hsub := Finset.card_sdiff_add_card_inter (univGrFinset Fq V 1) (S₁ ∪ S₂)
      rw [Finset.inter_eq_right.mpr fun L _ ↦ mem_univGrFinset L, huniv, hcard_u] at hsub
      have hq_sq : q ≤ q ^ 2 := by nlinarith
      zify [hq_sq] at hsub ⊢
      linarith
    have hαhat_val : ∀ L : Grassmannian Fq 1 V,
        αhat L = (if L.submodule ≤ P₁.submodule then (1 : K) else 0) -
          (if L.submodule ≤ P₂.submodule then (1 : K) else 0) := fun L ↦ by
      have hbd : ∀ P : Grassmannian Fq 2 V,
          (boundaryMap 2 (basisChain P : Chain Fq K V 2) : Chain Fq K V 1) L =
            if L.submodule ≤ P.submodule then 1 else 0 := fun P ↦ by
        rw [boundaryMap_basisChain, Finset.sum_apply']
        simp [basisChain_apply, mem_subFinset]
      rw [Finsupp.sub_apply, hbd P₁, hbd P₂]
    have hα₁ : ∀ L ∈ S₁, αhat L = 1 := fun L hL ↦ by
      have hL' := Finset.mem_erase.mp hL
      have hnot2 : ¬ L.submodule ≤ P₂.submodule := fun h2 ↦
        hL'.1 (eq_interPoint_of_le hdim hP12 (mem_subFinset.mp hL'.2) h2)
      simp only [hαhat_val L, mem_subFinset.mp hL'.2, hnot2, ↓reduceIte, sub_zero]
    have hα₂ : ∀ L ∈ S₂, αhat L = -1 := fun L hL ↦ by
      have hL' := Finset.mem_erase.mp hL
      have hnot1 : ¬ L.submodule ≤ P₁.submodule := fun h1 ↦
        hL'.1 (eq_interPoint_of_le hdim hP12 h1 (mem_subFinset.mp hL'.2))
      simp only [hαhat_val L, hnot1, mem_subFinset.mp hL'.2, ↓reduceIte, zero_sub]
    have hα₀ : ∀ L ∈ S₀, αhat L = 0 := fun L hL ↦ by
      have hnot := (Finset.mem_sdiff.mp hL).2
      rw [Finset.mem_union, not_or] at hnot
      by_cases hL0 : L = L₀
      · subst hL0
        simp only [hαhat_val L₀, mem_subFinset.mp hL₀₁, mem_subFinset.mp hL₀₂, ↓reduceIte,
          sub_self]
      · have hnot1 : ¬ L.submodule ≤ P₁.submodule := fun h1 ↦
          hnot.1 (Finset.mem_erase.mpr ⟨hL0, mem_subFinset.mpr h1⟩)
        have hnot2 : ¬ L.submodule ≤ P₂.submodule := fun h2 ↦
          hnot.2 (Finset.mem_erase.mpr ⟨hL0, mem_subFinset.mpr h2⟩)
        simp only [hαhat_val L, hnot1, hnot2, ↓reduceIte, sub_zero]
    have hdist_ge : 2 * q ≤ coboundaryDist Fq K V 1 α := by
      refine le_coboundaryDist fun γ hγ ↦ ?_
      obtain ⟨c, hc⟩ := coboundary_zero_const_chain γ hγ
      have hdiff_mem : ∀ L : Grassmannian Fq 1 V,
          L ∈ (cochainEquivChain Fq K V 1 (α - γ)).support ↔ αhat L ≠ c := fun L ↦ by
        rw [Finsupp.mem_support_iff, map_sub, Finsupp.sub_apply,
          LinearEquiv.apply_symm_apply, hc L, sub_ne_zero]
      rw [cochainSupportSize_eq_support_card]
      by_cases hc0 : c = 0
      · subst hc0
        have hsub : S₁ ∪ S₂ ⊆ (cochainEquivChain Fq K V 1 (α - γ)).support := by
          intro L hL; rw [hdiff_mem]
          rcases Finset.mem_union.mp hL with h1 | h2
          · rw [hα₁ L h1]; exact one_ne_zero
          · rw [hα₂ L h2]; exact neg_ne_zero.mpr one_ne_zero
        calc 2 * q = (S₁ ∪ S₂).card := by
              rw [Finset.card_union_of_disjoint hdisj12, hS₁_card, hS₂_card, two_mul]
          _ ≤ (cochainEquivChain Fq K V 1 (α - γ)).support.card := Finset.card_le_card hsub
      · by_cases hc1 : c = 1
        · subst hc1
          refine two_mul_le_pm_one_support hq2 hS₀_card hS₂_card
            (Finset.disjoint_left.mpr fun L hL0 hL2 ↦
              (Finset.mem_sdiff.mp hL0).2 (Finset.mem_union_right S₁ hL2))
            (fun L hL ↦ by rw [hdiff_mem, hα₀ L hL]; exact zero_ne_one)
            fun hqeven L hL ↦ by
              rw [hdiff_mem, hα₂ L hL]; exact (one_ne_neg_one_of_even hq hqeven).symm
        · by_cases hcm1 : c = -1
          · subst hcm1
            refine two_mul_le_pm_one_support hq2 hS₀_card hS₁_card
              (Finset.disjoint_left.mpr fun L hL0 hL1 ↦
                (Finset.mem_sdiff.mp hL0).2 (Finset.mem_union_left S₂ hL1))
              (fun L hL ↦ by rw [hdiff_mem, hα₀ L hL]; exact (neg_ne_zero.mpr one_ne_zero).symm)
              fun hqeven L hL ↦ by
                rw [hdiff_mem, hα₁ L hL]; exact one_ne_neg_one_of_even hq hqeven
          · have hsub : univGrFinset Fq V 1 ⊆ (cochainEquivChain Fq K V 1 (α - γ)).support := by
              intro L hL; rw [hdiff_mem]
              by_cases hL1 : L ∈ S₁
              · rw [hα₁ L hL1]; exact Ne.symm hc1
              · by_cases hL2 : L ∈ S₂
                · rw [hα₂ L hL2]; exact Ne.symm hcm1
                · rw [hα₀ L (Finset.mem_sdiff.mpr ⟨hL, by rw [Finset.mem_union]; tauto⟩)]
                  exact Ne.symm hc0
            have huniv : (univGrFinset Fq V 1).card = q ^ 2 + q + 1 := by
              rw [card_univGrFinset_eq, hdim, ← qInt_eq_qBinom, qInt_succ, qInt_two]; ring
            have hge : 2 * q ≤ q ^ 2 + q + 1 := by nlinarith
            calc 2 * q ≤ (univGrFinset Fq V 1).card := huniv ▸ hge
              _ ≤ (cochainEquivChain Fq K V 1 (α - γ)).support.card := Finset.card_le_card hsub
    have hα_not : α ∉ coboundaries Fq K V 1 := fun hmem ↦ by
      have h0 := coboundaryDist_eq_zero_iff.mpr hmem; omega
    have hle := coboundaryExpansion_le hα_not
    rw [hd1] at hle
    have hdist_real : (2 : ℝ) * (q : ℝ) ≤ (coboundaryDist Fq K V 1 α : ℝ) := by
      exact_mod_cast hdist_ge
    calc coboundaryExpansion Fq K V 1
        ≤ (2 : ℝ) / (coboundaryDist Fq K V 1 α : ℝ) := hle
      _ ≤ (2 : ℝ) / ((2 : ℝ) * (q : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hdist_real
      _ = 1 / (q : ℝ) := by field_simp
  · refine le_coboundaryExpansion (by rw [hdim]; omega) hq fun α hα ↦ ?_
    let αhat := cochainEquivChain Fq K V 1 α
    let βhat := cochainEquivChain Fq K V 2 (coboundary 1 α)
    have hβ_eq : βhat = coboundaryChain 1 αhat := cochainEquivChain_coboundary 1 α
    have hsum : ∑ L ∈ βhat.support, βhat L = 0 := by
      rw [Finset.sum_subset (fun L _ ↦ mem_univGrFinset L)
        fun L _ hL ↦ Finsupp.notMem_support_iff.mp hL]
      have hcoeff : ∀ L : Grassmannian Fq 2 V,
          βhat L = ∑ P ∈ univGrFinset Fq V 1, if P.submodule ≤ L.submodule then αhat P else 0 :=
        fun L ↦ by
          rw [hβ_eq, coboundaryChain_apply_coeff, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext P; simp) fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl fun L _ ↦ hcoeff L, Finset.sum_comm]
      refine Finset.sum_eq_zero fun P _ ↦ ?_
      have hfilt : (univGrFinset Fq V 2).filter (fun L ↦ P.submodule ≤ L.submodule) =
          supFinset P.submodule 2 := by ext L; simp
      have hinner : ∑ L ∈ univGrFinset Fq V 2,
          (if P.submodule ≤ L.submodule then αhat P else 0) =
          ((supFinset P.submodule 2).card : K) * αhat P := by
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
      rw [hinner, card_supFinset (by rw [P.finrank_submodule]; omega), P.finrank_submodule, hdim,
        show 3 - 1 = 2 by omega, show 2 - 1 = 1 by omega, ← qInt_eq_qBinom, qInt_two,
        Nat.cast_add, Nat.cast_one, hq, zero_mul]
    have hcomm := incidence_commutator_succ αhat
    rw [hdim, show 3 - 1 = 2 by omega, qInt_two, qInt_one, Nat.cast_add, Nat.cast_one, hq,
      zero_sub, neg_smul, one_smul] at hcomm
    change boundaryMap 2 (coboundaryChain 1 αhat) - coboundaryChain 0 (boundaryMap 1 αhat) =
      -αhat at hcomm
    rw [← hβ_eq] at hcomm
    let γ : Cochain Fq K V 1 :=
      coboundary 0 ((cochainEquivChain Fq K V 0).symm (boundaryMap 1 αhat))
    have hγmem : γ ∈ coboundaries Fq K V 1 := by rw [coboundaries_succ]; exact ⟨_, rfl⟩
    have hdiff_eq : cochainEquivChain Fq K V 1 (α - γ) = -boundaryMap 2 βhat := by
      rw [map_sub]
      change αhat - cochainEquivChain Fq K V 1 γ = -boundaryMap 2 βhat
      rw [cochainEquivChain_coboundary, LinearEquiv.apply_symm_apply]
      calc αhat - coboundaryChain 0 (boundaryMap 1 αhat)
          = -(boundaryMap 2 βhat - coboundaryChain 0 (boundaryMap 1 αhat)) -
              coboundaryChain 0 (boundaryMap 1 αhat) := by rw [hcomm, neg_neg]
        _ = -boundaryMap 2 βhat := by
            rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
              add_comm (-boundaryMap 2 βhat), ← add_assoc, add_neg_cancel, zero_add]
    have hβ0 : βhat ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, neg_zero] at hdiff_eq
      exact hα (sub_eq_zero.mp ((cochainEquivChain Fq K V 1).injective
        (hdiff_eq.trans (map_zero _).symm)) ▸ hγmem)
    have hdist_le : coboundaryDist Fq K V 1 α ≤ q * cochainSupportSize (coboundary 1 α) := by
      calc coboundaryDist Fq K V 1 α ≤ cochainSupportSize (α - γ) := coboundaryDist_le α hγmem
        _ = (boundaryMap 2 βhat).support.card := by
            rw [cochainSupportSize_eq_support_card, hdiff_eq, Finsupp.support_neg]
        _ ≤ q * cochainSupportSize (coboundary 1 α) :=
            weighted_projective_lines_boundary_card_le hdim hβ0 hsum
    have hdist_pos : (0 : ℝ) < (coboundaryDist Fq K V 1 α : ℝ) :=
      Nat.cast_pos.mpr (coboundaryDist_pos_of_notMem hα)
    have hdist_real : (coboundaryDist Fq K V 1 α : ℝ) ≤
        (cochainSupportSize (coboundary 1 α) : ℝ) * (q : ℝ) := by
      rw [mul_comm]; exact_mod_cast hdist_le
    rw [div_le_div_iff₀ hqpos hdist_pos, one_mul]; exact hdist_real

/-- In dimension $3$, $h_{2,3} = 1$. -/
theorem coboundaryExpansion_two_three {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    (hdim : Module.finrank Fq V = 3) (hq : (Nat.card Fq : K) + 1 = 0) :
    coboundaryExpansion Fq K V 2 = 1 := by
  classical
  have hodd : Odd (Module.finrank Fq V) := by rw [hdim]; exact ⟨1, rfl⟩
  have hcoex : cocycles Fq K V 2 = coboundaries Fq K V 2 :=
    cocycles_eq_coboundaries_of_cycles_eq_boundaries hq
      (cycles_eq_boundaries_of_odd_finrank hodd hq 2)
  let Vtop : Grassmannian Fq 3 V := Grassmannian.ofFinrankEq hdim
  have hsub3 : Subsingleton (Grassmannian Fq 3 V) :=
    Grassmannian.subsingleton_of_finrank_le (by omega)
  obtain ⟨Psub, -, hPdim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule Fq V) (h := 2)
    (by rw [finrank_top, hdim]; omega)
  let P : Grassmannian Fq 2 V := ⟨Psub, inferInstance, hPdim⟩
  have hratio : ∀ α : Cochain Fq K V 2, α ∉ coboundaries Fq K V 2 →
      (cochainSupportSize (coboundary 2 α) : ℝ) / (coboundaryDist Fq K V 2 α : ℝ) = 1 :=
    fun α hα ↦ by
      have hnotcoc : α ∉ cocycles Fq K V 2 := hcoex ▸ hα
      rw [mem_cocycles_iff] at hnotcoc
      have hlam0 : coboundary 2 α (basisChain Vtop) ≠ 0 := fun h0 ↦
        hnotcoc (cochain_ext_basisChain fun Y ↦ by rw [hsub3.elim Y Vtop, h0, LinearMap.zero_apply])
      have hd_supp : (cochainEquivChain Fq K V 3 (coboundary 2 α)).support = {Vtop} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨Finsupp.mem_support_iff.mpr (by simpa [cochainEquivChain_apply_eval]),
          fun Y _ ↦ hsub3.elim Y Vtop⟩
      have hd_card : cochainSupportSize (coboundary 2 α) = 1 := by
        rw [cochainSupportSize_eq_support_card, hd_supp, Finset.card_singleton]
      let c := coboundary 2 α (basisChain Vtop)
      let γ : Cochain Fq K V 2 := α - c • coordCochain P
      have hγcoc : γ ∈ cocycles Fq K V 2 := by
        rw [mem_cocycles_iff]
        refine cochain_ext_basisChain fun Y ↦ ?_
        have hPin : P ∈ subFinset Vtop.submodule 2 := by
          rw [mem_subFinset, Grassmannian.ofFinrankEq_submodule]; exact le_top
        have hcoord : coboundary 2 (coordCochain (K := K) P) (basisChain Vtop) = 1 := by
          rw [coboundary_basisChain, boundaryMap_basisChain, map_sum]
          simp [coordCochain_apply, basisChain_apply, hPin]
        rw [hsub3.elim Y Vtop, LinearMap.zero_apply]
        dsimp only [γ]
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hcoord, mul_one, sub_self]
      have hdist_le : coboundaryDist Fq K V 2 α ≤ 1 := by
        have hle := coboundaryDist_le α (hcoex ▸ hγcoc)
        have hsub_eq : α - γ = c • coordCochain P := sub_sub_cancel α (c • coordCochain P)
        rw [hsub_eq, cochainSupportSize_smul hlam0] at hle
        have hcoord_card : cochainSupportSize (coordCochain (K := K) P : Cochain Fq K V 2) = 1 := by
          rw [cochainSupportSize_eq_support_card, cochainEquivChain_coordCochain,
            support_basisChain, Finset.card_singleton]
        rwa [hcoord_card] at hle
      have hdist_pos : 0 < coboundaryDist Fq K V 2 α := coboundaryDist_pos_of_notMem hα
      have hdist1 : coboundaryDist Fq K V 2 α = 1 := by omega
      rw [hd_card, hdist1, Nat.cast_one, div_one]
  refine le_antisymm ?_ ?_
  · obtain ⟨α, hα⟩ := exists_notMem_coboundaries (Fq := Fq) (K := K) (X := V) (j := 2)
      (by rw [hdim]; omega) hq
    exact (coboundaryExpansion_le hα).trans (hratio α hα).le
  · exact le_coboundaryExpansion (by rw [hdim]; omega) hq fun α hα ↦ (hratio α hα).ge

/-- Coboundary expansion constants in dimension $3$: if $\dim V = 3$ and $(q + 1) 1_K = 0$, then
$h_{0,3} = [3]_q$, $h_{1,3} = 1 / q$, and $h_{2,3} = 1$. -/
theorem three_dimensional_expansion {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]
    (hdim : Module.finrank Fq V = 3) (hq : (Nat.card Fq : K) + 1 = 0) :
    coboundaryExpansion Fq K V 0 = (qInt (Nat.card Fq) 3 : ℝ) ∧
      coboundaryExpansion Fq K V 1 = 1 / (Nat.card Fq : ℝ) ∧
      coboundaryExpansion Fq K V 2 = 1 :=
  ⟨coboundaryExpansion_zero_three hdim hq, coboundaryExpansion_one_three hdim hq,
    coboundaryExpansion_two_three hdim hq⟩

end DimensionThree

/-! ### 5. Correcting Codimension-One Chains -/

section CodimensionOneCorrection

private noncomputable def perpGrDeg {Fq E : Type*} [Field Fq] [AddCommGroup E] [Module Fq E]
    [FiniteDimensional Fq E] (B : LinearMap.BilinForm Fq E) (hB_nd : B.Nondegenerate)
    (hB_symm : B.IsSymm) {d r : ℕ} (hdr : Module.finrank Fq E - d = r)
    (hd : d ≤ Module.finrank Fq E) : Grassmannian Fq d E ≃ Grassmannian Fq r E where
  toFun W := ⟨B.orthogonal W.submodule, inferInstance, by
    rw [LinearMap.BilinForm.finrank_orthogonal hB_nd W.submodule, W.finrank_submodule, hdr]⟩
  invFun U := ⟨B.orthogonal U.submodule, inferInstance, by
    rw [LinearMap.BilinForm.finrank_orthogonal hB_nd U.submodule, U.finrank_submodule]; omega⟩
  left_inv W := Grassmannian.ext
    (LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_symm.isRefl W.submodule)
  right_inv U := Grassmannian.ext
    (LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_symm.isRefl U.submodule)

private noncomputable def perpCochainEquiv {Fq K E : Type*} [Field Fq] [Finite Fq] [CommRing K]
    [AddCommGroup E] [Module Fq E] [FiniteDimensional Fq E] (B : LinearMap.BilinForm Fq E)
    (hB_nd : B.Nondegenerate) (hB_symm : B.IsSymm) {d r : ℕ}
    (hdr : Module.finrank Fq E - d = r) (hd : d ≤ Module.finrank Fq E) :
    Chain Fq K E d ≃ₗ[K] Cochain Fq K E r :=
  (Finsupp.mapDomain.linearEquiv K K (perpGrDeg B hB_nd hB_symm hdr hd)).trans
    (cochainEquivChain Fq K E r).symm

private lemma cochainSupportSize_perpCochainEquiv {Fq K E : Type*} [Field Fq] [Finite Fq]
    [CommRing K] [AddCommGroup E] [Module Fq E] [FiniteDimensional Fq E]
    (B : LinearMap.BilinForm Fq E) (hB_nd : B.Nondegenerate) (hB_symm : B.IsSymm) {d r : ℕ}
    (hdr : Module.finrank Fq E - d = r) (hd : d ≤ Module.finrank Fq E) (x : Chain Fq K E d) :
    cochainSupportSize (perpCochainEquiv (K := K) B hB_nd hB_symm hdr hd x) = x.support.card := by
  rw [cochainSupportSize_eq_support_card, perpCochainEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  change (x.mapDomain (perpGrDeg B hB_nd hB_symm hdr hd)).support.card = x.support.card
  rw [← Equiv.coe_toEmbedding (perpGrDeg B hB_nd hB_symm hdr hd),
    Finsupp.support_mapDomain_embedding, Finset.card_map]

private lemma perpCochainEquiv_basisChain {Fq K E : Type*} [Field Fq] [Finite Fq] [CommRing K]
    [AddCommGroup E] [Module Fq E] [FiniteDimensional Fq E]
    (B : LinearMap.BilinForm Fq E) (hB_nd : B.Nondegenerate) (hB_symm : B.IsSymm) {d r : ℕ}
    (hdr : Module.finrank Fq E - d = r) (hd : d ≤ Module.finrank Fq E)
    (W : Grassmannian Fq d E) :
    perpCochainEquiv (K := K) B hB_nd hB_symm hdr hd (basisChain W) =
      coordCochain (perpGrDeg B hB_nd hB_symm hdr hd W) := by
  change (cochainEquivChain Fq K E r).symm
      ((basisChain W : Chain Fq K E d).mapDomain (perpGrDeg B hB_nd hB_symm hdr hd)) = _
  rw [basisChain_def, Finsupp.mapDomain_single, ← basisChain_def, cochainEquivChain_symm_basisChain]

/-- Correcting a codimension-one chain: if $\dim E = k + 1$ with $k \ge 2$ and
$(q + 1) 1_K = 0$, then for every $\beta \in C_k(E; K)$ there exists $c \in K$ such that
$|\beta - c\,\partial[E]| \le \frac{2(q+1)^2}{[k]_q} |\partial \beta|$. -/
theorem correcting_codimension_one_chain {Fq K E : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup E] [Module Fq E] [FiniteDimensional Fq E] {k : ℕ} (hk : 2 ≤ k)
    (hE : Module.finrank Fq E = k + 1) (hq : (Nat.card Fq : K) + 1 = 0)
    (β : Chain Fq K E k) :
    ∃ c : K,
      ((β - c • boundaryMap (k + 1) (basisChain (Grassmannian.ofFinrankEq hE))).support.card :
          ℝ) ≤
        (2 * ((Nat.card Fq + 1 : ℕ) : ℝ) ^ 2 / (qInt (Nat.card Fq) k : ℝ)) *
          ((boundaryMap k β).support.card : ℝ) := by
  classical
  let B := stdSymmBilinForm Fq E
  let hB_symm := stdSymmBilinForm_isSymm Fq E
  let hB_nd := stdSymmBilinForm_nondegenerate Fq E
  have hdr1 : Module.finrank Fq E - k = 1 := by omega
  have hdr2 : Module.finrank Fq E - (k - 1) = 2 := by omega
  let eGr1 := perpGrDeg B hB_nd hB_symm hdr1 (by omega)
  let eGr2 := perpGrDeg B hB_nd hB_symm hdr2 (by omega)
  let perp1 : Chain Fq K E k ≃ₗ[K] Cochain Fq K E 1 :=
    perpCochainEquiv B hB_nd hB_symm hdr1 (by omega)
  let perp2 : Chain Fq K E (k - 1) ≃ₗ[K] Cochain Fq K E 2 :=
    perpCochainEquiv B hB_nd hB_symm hdr2 (by omega)
  have hperp1_bd_top :
      perp1 (boundaryMap (k + 1) (basisChain (Grassmannian.ofFinrankEq hE))) =
        coboundary 0 (coordCochain (Grassmannian.defaultZero Fq E)) := by
    refine cochain_ext_basisChain fun U ↦ ?_
    rw [boundaryMap_basisChain, map_sum]
    have hsub : subFinset (Grassmannian.ofFinrankEq hE : Grassmannian Fq (k + 1) E).submodule k =
        univGrFinset Fq E k := by ext W; simp [Grassmannian.ofFinrankEq_submodule]
    rw [hsub, LinearMap.coe_sum, Finset.sum_apply]
    have hL : ∑ W ∈ univGrFinset Fq E k, perp1 (basisChain W) (basisChain U) = (1 : K) := by
      have hterm : ∀ W : Grassmannian Fq k E,
          perp1 (basisChain W) (basisChain U) = if W = eGr1.symm U then (1 : K) else 0 := fun W ↦ by
        rw [perpCochainEquiv_basisChain, coordCochain_apply, basisChain_apply]
        exact if_congr (eq_comm.trans (Equiv.eq_symm_apply eGr1).symm) rfl rfl
      simp [hterm, mem_univGrFinset]
    have hR : coboundary 0 (coordCochain (K := K) (Grassmannian.defaultZero Fq E)) (basisChain U) =
        (1 : K) := by
      rw [coboundary_basisChain, boundaryMap_basisChain, map_sum]
      have hsub0 : subFinset U.submodule 0 = {Grassmannian.defaultZero Fq E} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨mem_subFinset.mpr (by rw [Grassmannian.defaultZero_submodule]; exact bot_le),
          fun P _ ↦ Grassmannian.subsingleton_zero.elim P _⟩
      rw [hsub0, Finset.sum_singleton, coordCochain_apply, basisChain_apply_self]
    exact hL.trans hR.symm
  have hperp2_bd : perp2 (boundaryMap k β) = coboundary 1 (perp1 β) := by
    suffices hbasis : ∀ W : Grassmannian Fq k E,
        perp2 (boundaryMap k (basisChain W)) = coboundary 1 (perp1 (basisChain W)) by
      rw [chain_eq_sum_basisChain β, map_sum, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun W _ ↦ by
        rw [map_smul, map_smul, map_smul, map_smul, hbasis W]
    intro W
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    refine cochain_ext_basisChain fun Y ↦ ?_
    have hL : perp2 (boundaryMap k (basisChain W)) (basisChain Y) =
        if (eGr2.symm Y).submodule ≤ W.submodule then (1 : K) else 0 := by
      have hbd : (boundaryMap k (basisChain W) : Chain Fq K E (k - 1)) =
          ∑ T ∈ subFinset W.submodule (k - 1), basisChain T := by
        subst hr; exact boundaryMap_basisChain W
      rw [hbd, map_sum, LinearMap.coe_sum, Finset.sum_apply]
      have hterm : ∀ T : Grassmannian Fq (k - 1) E,
          perp2 (basisChain T) (basisChain Y) = if T = eGr2.symm Y then (1 : K) else 0 := fun T ↦ by
        rw [perpCochainEquiv_basisChain, coordCochain_apply, basisChain_apply]
        exact if_congr (eq_comm.trans (Equiv.eq_symm_apply eGr2).symm) rfl rfl
      rw [Finset.sum_congr rfl fun T _ ↦ hterm T, Finset.sum_ite_eq']
      simp [mem_subFinset]
    have hR : coboundary 1 (perp1 (basisChain W)) (basisChain Y) =
        if (eGr1 W).submodule ≤ Y.submodule then (1 : K) else 0 := by
      rw [coboundary_basisChain, boundaryMap_basisChain, map_sum, perpCochainEquiv_basisChain]
      change (∑ U ∈ subFinset Y.submodule 1,
        coordCochain (K := K) (eGr1 W) (basisChain U : Chain Fq K E 1)) = _
      simp [coordCochain_apply, basisChain_apply, mem_subFinset]
    have hle_iff : (eGr2.symm Y).submodule ≤ W.submodule ↔ (eGr1 W).submodule ≤ Y.submodule := by
      change B.orthogonal Y.submodule ≤ W.submodule ↔ B.orthogonal W.submodule ≤ Y.submodule
      constructor <;> intro h <;> have h2 := LinearMap.BilinForm.orthogonal_le (B := B) h <;>
        rwa [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_symm.isRefl] at h2
    rw [hL, hR, if_congr hle_iff rfl rfl]
  let α : Cochain Fq K E 1 := perp1 β
  obtain ⟨γ, hγmem, hγdist⟩ := exists_coboundaryDist_eq α
  rw [coboundaries_succ, LinearMap.mem_range] at hγmem
  obtain ⟨ψ, rfl⟩ := hγmem
  let P₀ := Grassmannian.defaultZero Fq E
  let c : K := ψ (basisChain P₀)
  have hψ_eq : ψ = c • coordCochain P₀ := cochain_ext_basisChain fun P ↦ by
    rw [Grassmannian.subsingleton_zero.elim P P₀, LinearMap.smul_apply, coordCochain_apply,
      basisChain_apply_self, smul_eq_mul, mul_one]
  have hγ_eq : coboundary 0 ψ = perp1 (c • boundaryMap (k + 1)
      (basisChain (Grassmannian.ofFinrankEq hE))) := by
    rw [hψ_eq, map_smul, map_smul, ← hperp1_bd_top]
  refine ⟨c, ?_⟩
  have hcard_eq :
      (β - c • boundaryMap (k + 1) (basisChain (Grassmannian.ofFinrankEq hE))).support.card =
        coboundaryDist Fq K E 1 α := by
    rw [← hγdist, hγ_eq, ← map_sub]
    exact (cochainSupportSize_perpCochainEquiv B hB_nd hB_symm hdr1 _ _).symm
  rw [hcard_eq]
  have hexp := (grassmann_coboundary_expansion_coneBound (K := K) hE le_rfl (by omega) hq).1
  have hcb1 : coneBound (Nat.card Fq) 1 = 2 * (Nat.card Fq + 1) := by
    rw [coneBound_succ, coneBound_zero, qInt_two, qInt_one]; ring
  rw [Nat.add_sub_cancel, qInt_two, hcb1] at hexp
  have hhexp_rew : (qInt (Nat.card Fq) k : ℝ) / (2 * ((Nat.card Fq + 1 : ℕ) : ℝ) ^ 2) ≤
      coboundaryExpansion Fq K E 1 := by convert hexp using 2; push_cast; ring
  have hmul := coboundaryExpansion_mul_coboundaryDist_le α
  have hd1_card : cochainSupportSize (coboundary 1 α) = (boundaryMap k β).support.card := by
    dsimp only [α]; rw [← hperp2_bd, cochainSupportSize_perpCochainEquiv]
  rw [hd1_card] at hmul
  have hqint_pos : (0 : ℝ) < (qInt (Nat.card Fq) k : ℝ) :=
    Nat.cast_pos.mpr (qInt_pos (Nat.card Fq) (by omega))
  have hden_pos : (0 : ℝ) < 2 * ((Nat.card Fq + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hbound1 : ((qInt (Nat.card Fq) k : ℝ) / (2 * ((Nat.card Fq + 1 : ℕ) : ℝ) ^ 2)) *
      (coboundaryDist Fq K E 1 α : ℝ) ≤ ((boundaryMap k β).support.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hhexp_rew (Nat.cast_nonneg _)).trans hmul
  have hpos_coef : (0 : ℝ) < 2 * ((Nat.card Fq + 1 : ℕ) : ℝ) ^ 2 / (qInt (Nat.card Fq) k : ℝ) :=
    div_pos hden_pos hqint_pos
  calc (coboundaryDist Fq K E 1 α : ℝ)
      = (2 * ((Nat.card Fq + 1 : ℕ) : ℝ) ^ 2 / (qInt (Nat.card Fq) k : ℝ)) *
          (((qInt (Nat.card Fq) k : ℝ) / (2 * ((Nat.card Fq + 1 : ℕ) : ℝ) ^ 2)) *
            (coboundaryDist Fq K E 1 α : ℝ)) := by field_simp
    _ ≤ (2 * ((Nat.card Fq + 1 : ℕ) : ℝ) ^ 2 / (qInt (Nat.card Fq) k : ℝ)) *
          ((boundaryMap k β).support.card : ℝ) :=
        mul_le_mul_of_nonneg_left hbound1 hpos_coef.le

end CodimensionOneCorrection

end Papers.arxiv_2608_07683

end
