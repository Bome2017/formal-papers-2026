module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi D'Onofrio, "A scalar
   $c_0$-approximation criterion and gap-coordinate preduals for Lipschitz-free spaces",
   arXiv:2606.22577, https://arxiv.org/abs/2606.22577. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzFree.Duality
public import Papers.arxiv_2606_22577.CoordinateFamilies

import Mathlib.Basic.Countable.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# The Proper Discrete Molecular Case

This module formalizes Section 6 of Luigi D'Onofrio's article, treating infinite pointed proper
discrete metric spaces $(M, d, 0)$ via the full family of elementary normalized molecules:

1. **Enumeration of distinct pairs (`DistinctPair`, `nonempty_equiv_distinctPair`)**: on every
   infinite proper discrete metric space $M$, closed balls are finite, $M$ is countable, and the
   type of ordered pairs of distinct points admits a bijection with $\mathbb{N}$.
2. **Molecular $c_0$-coordinate family (`molecularCoordFamily`, `molC0Subspace`,
   `isMetricQuotientCoordFamily_molecularCoordFamily`,
   `lipZeroCompactSupport_le_molC0Subspace`, `isC0Admissible_molecularCoordFamily`)**: any
   enumeration $e : \mathbb{N} \simeq \{(p, q) \in M \times M : p \neq q\}$ defines a
   $c_0$-admissible metric quotient coordinate family $\mu_n = m_{p_n, q_n}$ containing
   $\mathrm{Lip}_{0,c}(M)$ inside $E_{\mathrm{mol}}(M)$.
3. **Canonical preduality, biduality, and agreement with Dalet's predual (`molDualIso`,
   `molBidualIso`, `molC0Subspace_eq_daletPredual`, `proper_discrete_molecular_duality`,
   `proper_discrete_int_witness`)**: canonical linear isometric identifications
   $\mathcal{F}(M) \simeq_{\mathrm{li}} E_{\mathrm{mol}}(M)^*$ and
   $E_{\mathrm{mol}}(M)^{**} \simeq_{\mathrm{li}} \mathrm{Lip}_0(M)$, coincidence
   $E_{\mathrm{mol}}(M) = S(M)$, and non-vacuity on $\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2606_22577.DistinctPair`,
  `Papers.arxiv_2606_22577.nonempty_equiv_distinctPair`,
  `Papers.arxiv_2606_22577.molecularCoordFamily`,
  `Papers.arxiv_2606_22577.molC0Subspace`.
- `Papers.arxiv_2606_22577.isMetricQuotientCoordFamily_molecularCoordFamily`,
  `Papers.arxiv_2606_22577.lipZeroCompactSupport_le_molC0Subspace`,
  `Papers.arxiv_2606_22577.isC0Admissible_molecularCoordFamily`.
- `Papers.arxiv_2606_22577.molDualIso`,
  `Papers.arxiv_2606_22577.molBidualIso`,
  `Papers.arxiv_2606_22577.molBidualIso_spec`,
  `Papers.arxiv_2606_22577.molC0Subspace_eq_daletPredual`,
  `Papers.arxiv_2606_22577.proper_discrete_molecular_duality`,
  `Papers.arxiv_2606_22577.proper_discrete_int_witness`.

## Source correspondence

- `c0_gap_coordinate_article.tex`:
  - `\label{prop:proper-discrete}`: `DistinctPair`, `nonempty_equiv_distinctPair`,
    `molecularCoordFamily`, `molC0Subspace`, `isMetricQuotientCoordFamily_molecularCoordFamily`,
    `lipZeroCompactSupport_le_molC0Subspace`, `isC0Admissible_molecularCoordFamily`, `molDualIso`,
    `molBidualIso`, `molBidualIso_spec`, `molC0Subspace_eq_daletPredual`,
    `proper_discrete_molecular_duality`, `proper_discrete_int_witness`.
- All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2606_22577

/-! ### 1. Distinct pairs and countability of proper discrete spaces -/

section ProperDiscreteCountable

/-- Ordered pairs $(p, q)$ of distinct points of $M$. -/
abbrev DistinctPair (M : Type*) : Type _ := {pq : M × M // pq.1 ≠ pq.2}

private theorem finite_of_isCompact_of_discrete {M : Type*} [TopologicalSpace M]
    [DiscreteTopology M] {s : Set M} (hs : IsCompact s) : s.Finite := by
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun z : M ↦ ({z} : Set M))
    (fun _ ↦ isOpen_discrete _) (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, rfl⟩)
  refine t.finite_toSet.subset fun z hz ↦ ?_
  have hmem := ht hz
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hmem
  rcases hmem with ⟨w, hw, rfl⟩
  exact hw

private theorem finite_closedBall_of_proper_discrete {M : Type*} [MetricSpace M]
    [ProperSpace M] [DiscreteTopology M] (x : M) (r : ℝ) :
    (Metric.closedBall x r).Finite :=
  finite_of_isCompact_of_discrete (isCompact_closedBall x r)

private theorem countable_of_proper_discrete (M : Type*) [MetricSpace M]
    [ProperSpace M] [DiscreteTopology M] [Nonempty M] :
    Countable M := by
  obtain ⟨o⟩ := ‹Nonempty M›
  have huniv : (Set.univ : Set M) = ⋃ k : ℕ, Metric.closedBall o (k : ℝ) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, true_iff]
    exact ⟨⌈dist x o⌉₊, Nat.le_ceil _⟩
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun k ↦ (finite_closedBall_of_proper_discrete o (k : ℝ)).countable

/-- Every infinite proper discrete metric space $M$ admits a bijection between $\mathbb{N}$ and
the type `DistinctPair M` of ordered pairs of distinct points. -/
theorem nonempty_equiv_distinctPair (M : Type*) [MetricSpace M] [ProperSpace M]
    [DiscreteTopology M] [Infinite M] :
    Nonempty (ℕ ≃ DistinctPair M) := by
  have : Countable M := countable_of_proper_discrete M
  obtain ⟨toNat, htoNat⟩ := Countable.exists_injective_nat (DistinctPair M)
  let embM : ℕ ↪ M := Infinite.natEmbedding M
  let fromNat : ℕ → DistinctPair M := fun n ↦
    ⟨(embM 0, embM (n + 1)), fun h ↦ Nat.zero_ne_add_one n (embM.injective h)⟩
  have hfromNat : Function.Injective fromNat := fun a b hab ↦ by
    have hinj : embM (a + 1) = embM (b + 1) := (Prod.mk.inj (Subtype.ext_iff.mp hab)).2
    exact Nat.succ.inj (embM.injective hinj)
  exact Function.Embedding.antisymm ⟨fromNat, hfromNat⟩ ⟨toNat, htoNat⟩

end ProperDiscreteCountable

/-! ### 2. Molecular coordinate family and compact-support admissibility -/

section MolecularCoordinates

/-- The molecular coordinate sequence $\mu_n = m_{p_n, q_n} \in \mathcal{F}(M)$ associated with an
enumeration $e : \mathbb{N} \simeq \mathrm{DistinctPair}\, M$ (`prop:proper-discrete`). -/
def molecularCoordFamily {M : Type*} [MetricSpace M] (o : M) (e : ℕ ≃ DistinctPair M) (n : ℕ) :
    LipschitzFree M o :=
  LipschitzFree.molecule o (e n).1.1 (e n).1.2

/-- Definitional unfolding of `molecularCoordFamily`. -/
theorem molecularCoordFamily_def {M : Type*} [MetricSpace M] (o : M)
    (e : ℕ ≃ DistinctPair M) (n : ℕ) :
    molecularCoordFamily o e n = LipschitzFree.molecule o (e n).1.1 (e n).1.2 := by
  rfl

@[simp]
theorem coe_molecularCoordFamily_apply {M : Type*} [MetricSpace M] (o : M)
    (e : ℕ ≃ DistinctPair M) (n : ℕ) (f : LipZeroMap M o ℝ) :
    ((molecularCoordFamily o e n : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f =
      (dist (e n).1.1 (e n).1.2)⁻¹ * (f (e n).1.1 - f (e n).1.2) := by
  exact LipschitzFree.coe_molecule_apply o (e n).1.1 (e n).1.2 f

/-- The molecular $c_0$-subspace
$E_{\mathrm{mol}}(M) = \{f \in \mathrm{Lip}_0(M) : (\langle f, \mu_n \rangle)_{n \in \mathbb{N}}
\in c_0\}$ (`prop:proper-discrete`). -/
abbrev molC0Subspace (M : Type*) [MetricSpace M] (o : M) (e : ℕ ≃ DistinctPair M) :
    Submodule ℝ (LipZeroMap M o ℝ) :=
  coordC0Subspace M o (molecularCoordFamily o e)

/-- Definitional unfolding of `molC0Subspace M o e`. -/
theorem molC0Subspace_def (M : Type*) [MetricSpace M] (o : M) (e : ℕ ≃ DistinctPair M) :
    molC0Subspace M o e = coordC0Subspace M o (molecularCoordFamily o e) := by
  rfl

/-- Membership characterization for `molC0Subspace M o e`. -/
theorem mem_molC0Subspace_iff {M : Type*} [MetricSpace M] {o : M} {e : ℕ ≃ DistinctPair M}
    {f : LipZeroMap M o ℝ} :
    f ∈ molC0Subspace M o e ↔
      Filter.Tendsto
        (fun n : ℕ ↦ (dist (e n).1.1 (e n).1.2)⁻¹ * (f (e n).1.1 - f (e n).1.2))
        Filter.atTop (nhds 0) := by
  change f ∈ coordC0Subspace M o (molecularCoordFamily o e) ↔ _
  rw [mem_coordC0Subspace_iff]
  simp only [coe_molecularCoordFamily_apply]

/-- For any enumeration $e : \mathbb{N} \simeq \mathrm{DistinctPair}\, M$ on a pointed metric space
$(M, o)$, the sequence of all normalized molecules is a metric quotient coordinate family. -/
theorem isMetricQuotientCoordFamily_molecularCoordFamily {M : Type*} [MetricSpace M] (o : M)
    (e : ℕ ≃ DistinctPair M) :
    IsMetricQuotientCoordFamily o (molecularCoordFamily o e) := by
  have hnorm : ∀ n : ℕ, ‖molecularCoordFamily o e n‖ ≤ 1 := fun n ↦
    LipschitzFree.norm_molecule_le_one o (e n).1.1 (e n).1.2
  refine ⟨hnorm, ?_⟩
  let T := coordSumOperator o (molecularCoordFamily o e) hnorm
  refine ContinuousLinearMap.isMetricQuotient_of_opNorm_le_one_of_norm_le_precomp T
    (norm_coordSumOperator_le_one o (molecularCoordFamily o e) hnorm) fun g ↦ ?_
  let f : LipZeroMap M o ℝ := LipschitzFree.dualEquiv M o g
  have hgnorm : ‖g‖ = ‖f‖ := ((LipschitzFree.dualEquiv M o).norm_map g).symm
  have hgf : (LipschitzFree.dualEquiv M o).symm f = g :=
    (LipschitzFree.dualEquiv M o).symm_apply_apply g
  rw [hgnorm]
  refine (LipZeroMap.norm_le_iff (norm_nonneg _)).mpr fun p q ↦ ?_
  rw [Real.norm_eq_abs]
  rcases eq_or_ne p q with rfl | hpq
  · simp
  · let n : ℕ := e.symm ⟨(p, q), hpq⟩
    have hen : e n = ⟨(p, q), hpq⟩ := e.apply_symm_apply ⟨(p, q), hpq⟩
    have hpq_pos : 0 < dist p q := dist_pos.mpr hpq
    let v : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) one_pos n (1 : ℝ), norm_one]
    have heval : (g.comp T) v = (dist p q)⁻¹ * (f p - f q) := by
      change g (T v) = _
      rw [← hgf]
      dsimp only [T, v]
      rw [coordSumOperator_single, one_smul, molecularCoordFamily_def, hen,
        LipschitzFree.dualEquiv_symm_molecule]
    have hbound : |(dist p q)⁻¹ * (f p - f q)| ≤ ‖g.comp T‖ := by
      calc |(dist p q)⁻¹ * (f p - f q)|
          = ‖(g.comp T) v‖ := by rw [heval, Real.norm_eq_abs]
        _ ≤ ‖g.comp T‖ * ‖v‖ := (g.comp T).le_opNorm v
        _ = ‖g.comp T‖ := by rw [hv_norm, mul_one]
    rw [abs_mul, abs_inv, abs_of_pos hpq_pos] at hbound
    have hmul := mul_le_mul_of_nonneg_right hbound hpq_pos.le
    rwa [mul_right_comm, inv_mul_cancel₀ hpq_pos.ne', one_mul] at hmul

/-- On a proper discrete pointed metric space $(M, o)$, every compactly supported Lipschitz
function belongs to $E_{\mathrm{mol}}(M)$. -/
theorem lipZeroCompactSupport_le_molC0Subspace {M : Type*} [MetricSpace M] [ProperSpace M]
    [DiscreteTopology M] (o : M) (e : ℕ ≃ DistinctPair M) :
    lipZeroCompactSupport M o ≤ molC0Subspace M o e := by
  classical
  intro h hh
  rw [mem_lipZeroCompactSupport_iff] at hh
  rw [mem_molC0Subspace_iff, Metric.tendsto_nhds]
  intro ε hε
  let Fsupp : Finset M := (finite_of_isCompact_of_discrete hh).toFinset
  have hmem_Fsupp : ∀ x : M, h x ≠ 0 → x ∈ Fsupp := fun x hx ↦
    (Set.Finite.mem_toFinset _).mpr (subset_tsupport (h : M → ℝ) (Function.mem_support.mpr hx))
  let R₀ : ℝ := ∑ z ∈ Fsupp, dist z o
  have hR₀_nonneg : 0 ≤ R₀ := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hdist_le_R₀ : ∀ z ∈ Fsupp, dist z o ≤ R₀ := fun z hz ↦
    Finset.single_le_sum (f := fun w ↦ dist w o) (fun _ _ ↦ dist_nonneg) hz
  let B : ℝ := ‖h‖ * R₀
  have hB_nonneg : 0 ≤ B := mul_nonneg (norm_nonneg h) hR₀_nonneg
  have habs_h_le : ∀ x : M, |h x| ≤ B := fun x ↦ by
    by_cases hx : h x = 0
    · rw [hx, abs_zero]
      exact hB_nonneg
    · calc |h x| ≤ ‖h‖ * dist x o := by simpa [Real.norm_eq_abs] using h.norm_apply_le x
        _ ≤ ‖h‖ * R₀ := mul_le_mul_of_nonneg_left (hdist_le_R₀ x (hmem_Fsupp x hx)) (norm_nonneg h)
  let R : ℝ := R₀ + 2 * B / ε
  let Fball : Finset M := (finite_closedBall_of_proper_discrete o R).toFinset
  let Sbad : Set ℕ :=
    {n : ℕ | ε ≤ |(dist (e n).1.1 (e n).1.2)⁻¹ * (h (e n).1.1 - h (e n).1.2)|}
  have hSbad_fin : Sbad.Finite := by
    let pairMap : ℕ → M × M := fun n ↦ (e n).1
    have hinj : Function.Injective pairMap := fun a b hab ↦ e.injective (Subtype.ext hab)
    refine (((Fball ×ˢ Fball).finite_toSet).preimage hinj.injOn).subset fun n hn ↦ ?_
    rw [Set.mem_preimage]
    let p : M := (e n).1.1
    let q : M := (e n).1.2
    have hpq : p ≠ q := (e n).2
    have hpq_pos : 0 < dist p q := dist_pos.mpr hpq
    have hge : ε ≤ (dist p q)⁻¹ * |h p - h q| := by
      simpa only [Sbad, p, q, Set.mem_ofPred_eq, abs_mul, abs_inv, abs_of_pos hpq_pos] using hn
    have hdiff_ge : ε * dist p q ≤ |h p - h q| := by
      have hmul := mul_le_mul_of_nonneg_right hge hpq_pos.le
      rwa [mul_right_comm, inv_mul_cancel₀ hpq_pos.ne', one_mul] at hmul
    have hdiff_le : |h p - h q| ≤ 2 * B := by
      calc |h p - h q| ≤ |h p| + |h q| := abs_sub _ _
        _ ≤ B + B := add_le_add (habs_h_le p) (habs_h_le q)
        _ = 2 * B := by ring
    have hdpq_le : dist p q ≤ 2 * B / ε :=
      (le_div_iff₀ hε).mpr (by linarith)
    have hsupp_or : p ∈ Fsupp ∨ q ∈ Fsupp := by
      by_contra hnot
      push Not at hnot
      have hp0 : h p = 0 := by_contra fun hp0 ↦ hnot.1 (hmem_Fsupp p hp0)
      have hq0 : h q = 0 := by_contra fun hq0 ↦ hnot.2 (hmem_Fsupp q hq0)
      rw [hp0, hq0, sub_self, abs_zero] at hdiff_ge
      linarith [mul_pos hε hpq_pos]
    have hboth : dist p o ≤ R ∧ dist q o ≤ R := by
      rcases hsupp_or with hpF | hqF
      · have hpR₀ : dist p o ≤ R₀ := hdist_le_R₀ p hpF
        have hdiv_nonneg : 0 ≤ 2 * B / ε := div_nonneg (by positivity) hε.le
        have hqR : dist q o ≤ R := by
          calc dist q o ≤ dist q p + dist p o := dist_triangle q p o
            _ = dist p q + dist p o := by rw [dist_comm q p]
            _ ≤ 2 * B / ε + R₀ := add_le_add hdpq_le hpR₀
            _ = R := by dsimp only [R]; ring
        exact ⟨by dsimp only [R]; linarith, hqR⟩
      · have hqR₀ : dist q o ≤ R₀ := hdist_le_R₀ q hqF
        have hdiv_nonneg : 0 ≤ 2 * B / ε := div_nonneg (by positivity) hε.le
        have hpR : dist p o ≤ R := by
          calc dist p o ≤ dist p q + dist q o := dist_triangle p q o
            _ ≤ 2 * B / ε + R₀ := add_le_add hdpq_le hqR₀
            _ = R := by dsimp only [R]; ring
        exact ⟨hpR, by dsimp only [R]; linarith⟩
    dsimp only [pairMap, Fball, p, q]
    rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
      Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Metric.mem_closedBall, Metric.mem_closedBall]
    exact hboth
  rw [← Nat.cofinite_eq_atTop]
  refine Filter.mem_cofinite.mpr (hSbad_fin.subset fun n hn ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hn
  exact hn

/-- On a proper discrete pointed metric space $(M, o)$, the molecular family
`molecularCoordFamily o e` is $c_0$-admissible. -/
theorem isC0Admissible_molecularCoordFamily {M : Type*} [MetricSpace M] [ProperSpace M]
    [DiscreteTopology M] (o : M) (e : ℕ ≃ DistinctPair M) :
    IsC0Admissible o (molecularCoordFamily o e) :=
  isC0Admissible_of_compactSupport_le (lipZeroCompactSupport_le_molC0Subspace o e)

end MolecularCoordinates

/-! ### 3. Canonical preduality, biduality, and Dalet identification (`prop:proper-discrete`) -/

section ProperDiscreteDuality

/-- Canonical linear isometric isomorphism
$\mathcal{F}(M) \simeq_{\mathrm{li}}[\mathbb{R}] E_{\mathrm{mol}}(M)^*$ on a proper discrete
pointed metric space (`prop:proper-discrete`). -/
def molDualIso {M : Type*} [MetricSpace M] [ProperSpace M] [DiscreteTopology M] (o : M)
    (e : ℕ ≃ DistinctPair M) :
    LipschitzFree M o ≃ₗᵢ[ℝ] StrongDual ℝ (molC0Subspace M o e) :=
  coordC0DualIso (isMetricQuotientCoordFamily_molecularCoordFamily o e)
    (isC0Admissible_molecularCoordFamily o e)

@[simp]
theorem molDualIso_apply {M : Type*} [MetricSpace M] [ProperSpace M] [DiscreteTopology M] (o : M)
    (e : ℕ ≃ DistinctPair M) (η : LipschitzFree M o) (g : molC0Subspace M o e) :
    molDualIso o e η g =
      ((η : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) (g : LipZeroMap M o ℝ) := by
  dsimp only [molDualIso, molC0Subspace]
  exact coordC0DualIso_apply _ _ η g

/-- Canonical linear isometric isomorphism
$E_{\mathrm{mol}}(M)^{**} \simeq_{\mathrm{li}}[\mathbb{R}] \mathrm{Lip}_0(M)$ on a proper discrete
pointed metric space (`prop:proper-discrete`). -/
def molBidualIso {M : Type*} [MetricSpace M] [ProperSpace M] [DiscreteTopology M] (o : M)
    (e : ℕ ≃ DistinctPair M) :
    StrongDual ℝ (StrongDual ℝ (molC0Subspace M o e)) ≃ₗᵢ[ℝ] LipZeroMap M o ℝ :=
  coordC0BidualIso (isMetricQuotientCoordFamily_molecularCoordFamily o e)
    (isC0Admissible_molecularCoordFamily o e)

/-- Canonical pairing and inclusion compatibility for `molBidualIso` (`prop:proper-discrete`). -/
theorem molBidualIso_spec {M : Type*} [MetricSpace M] [ProperSpace M] [DiscreteTopology M] (o : M)
    (e : ℕ ≃ DistinctPair M) :
    (∀ (Φ : StrongDual ℝ (StrongDual ℝ (molC0Subspace M o e))) (η : LipschitzFree M o),
      ((η : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) (molBidualIso o e Φ) =
        Φ (molDualIso o e η)) ∧
    (∀ g : molC0Subspace M o e,
      molBidualIso o e (NormedSpace.inclusionInDoubleDual ℝ (molC0Subspace M o e) g) =
        (g : LipZeroMap M o ℝ)) := by
  have hspec := coordC0BidualIso_spec (isMetricQuotientCoordFamily_molecularCoordFamily o e)
    (isC0Admissible_molecularCoordFamily o e)
  refine ⟨fun Φ η ↦ ?_, fun g ↦ hspec.2 g⟩
  have hdual : molDualIso o e η = freeToCoordC0Dual o (molecularCoordFamily o e) η := by
    ext g
    rw [molDualIso_apply, freeToCoordC0Dual_apply]
  rw [hdual]
  exact hspec.1 Φ η

/-- **Identification with Dalet's predual in the proper discrete case** (`prop:proper-discrete`,
final part): on a proper discrete pointed metric space $(M, o)$, the molecular $c_0$-subspace
$E_{\mathrm{mol}}(M)$ coincides with Dalet's predual $S(M)$. -/
theorem molC0Subspace_eq_daletPredual {M : Type*} [MetricSpace M] [ProperSpace M]
    [DiscreteTopology M] (o : M) (e : ℕ ≃ DistinctPair M) :
    molC0Subspace M o e = daletPredual M o := by
  classical
  ext f
  rw [mem_molC0Subspace_iff, mem_daletPredual_iff_forall]
  constructor
  · intro hmol
    rw [Metric.tendsto_atTop] at hmol
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hmol ε hε
      let δ : ℝ := (Finset.range (N + 1)).inf' ⟨0, by simp⟩ fun n ↦ dist (e n).1.1 (e n).1.2
      have hδ_pos : 0 < δ :=
        (Finset.lt_inf'_iff _).mpr fun n _ ↦ dist_pos.mpr (e n).2
      refine ⟨δ, hδ_pos, fun x y hpos hlt ↦ ?_⟩
      have hxy : x ≠ y := dist_ne_zero.mp hpos.ne'
      let n : ℕ := e.symm ⟨(x, y), hxy⟩
      have hen : e n = ⟨(x, y), hxy⟩ := e.apply_symm_apply ⟨(x, y), hxy⟩
      have hn_ge : N ≤ n := by
        by_contra hltN
        have hmem : n ∈ Finset.range (N + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_lt (not_le.mp hltN))
        have hle : δ ≤ dist (e n).1.1 (e n).1.2 := Finset.inf'_le _ hmem
        rw [hen] at hle
        linarith
      have hbound := hN n hn_ge
      rw [Real.dist_eq, sub_zero, hen, abs_mul, abs_inv, abs_of_pos hpos,
        inv_mul_eq_div] at hbound
      exact hbound
    · obtain ⟨N, hN⟩ := hmol ε hε
      let r : ℝ := 1 + ∑ n ∈ Finset.range N, (dist (e n).1.1 o + dist (e n).1.2 o)
      have hr_pos : 0 < r := by
        have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N, (dist (e n).1.1 o + dist (e n).1.2 o) :=
          Finset.sum_nonneg fun _ _ ↦ add_nonneg dist_nonneg dist_nonneg
        linarith
      refine ⟨r, hr_pos, fun x y hxy hout ↦ ?_⟩
      have hpos : 0 < dist x y := dist_pos.mpr hxy
      let n : ℕ := e.symm ⟨(x, y), hxy⟩
      have hen : e n = ⟨(x, y), hxy⟩ := e.apply_symm_apply ⟨(x, y), hxy⟩
      have hn_ge : N ≤ n := by
        by_contra hltN
        have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hltN)
        have hterm_le : dist (e n).1.1 o + dist (e n).1.2 o ≤
            ∑ m ∈ Finset.range N, (dist (e m).1.1 o + dist (e m).1.2 o) :=
          Finset.single_le_sum (f := fun m ↦ dist (e m).1.1 o + dist (e m).1.2 o)
            (fun _ _ ↦ add_nonneg dist_nonneg dist_nonneg) hmem
        rw [hen] at hterm_le
        have hxo : dist x o ≤ r := by dsimp only [r]; linarith [ @dist_nonneg _ _ y o ]
        have hyo : dist y o ≤ r := by dsimp only [r]; linarith [ @dist_nonneg _ _ x o ]
        rcases hout with hx | hy
        · exact hx (Metric.mem_closedBall.mpr hxo)
        · exact hy (Metric.mem_closedBall.mpr hyo)
      have hbound := hN n hn_ge
      rw [Real.dist_eq, sub_zero, hen, abs_mul, abs_inv, abs_of_pos hpos,
        inv_mul_eq_div] at hbound
      exact hbound
  · rintro ⟨-, htail⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r, -, hr⟩ := htail ε hε
    let Fball : Finset M := (finite_closedBall_of_proper_discrete o r).toFinset
    let Sbad : Set ℕ :=
      {n : ℕ | ε ≤ |(dist (e n).1.1 (e n).1.2)⁻¹ * (f (e n).1.1 - f (e n).1.2)|}
    have hSbad_fin : Sbad.Finite := by
      let pairMap : ℕ → M × M := fun n ↦ (e n).1
      have hinj : Function.Injective pairMap := fun a b hab ↦ e.injective (Subtype.ext hab)
      refine (((Fball ×ˢ Fball).finite_toSet).preimage hinj.injOn).subset fun n hn ↦ ?_
      rw [Set.mem_preimage]
      let p : M := (e n).1.1
      let q : M := (e n).1.2
      have hpq : p ≠ q := (e n).2
      have hpq_pos : 0 < dist p q := dist_pos.mpr hpq
      have hge : ε ≤ |f p - f q| / dist p q := by
        simpa only [Sbad, p, q, Set.mem_ofPred_eq, inv_mul_eq_div, abs_div,
          abs_of_pos hpq_pos] using hn
      have hboth : p ∈ Metric.closedBall o r ∧ q ∈ Metric.closedBall o r := by
        by_contra hnot
        rw [not_and_or] at hnot
        linarith [hr p q hpq hnot]
      dsimp only [pairMap, Fball, p, q]
      rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
        Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact hboth
    rw [← Nat.cofinite_eq_atTop]
    refine Filter.mem_cofinite.mpr (hSbad_fin.subset fun n hn ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hn
    exact hn

/-- **Molecular preduality and Dalet identification on proper discrete spaces**
(`prop:proper-discrete`): for every infinite pointed proper discrete metric space $(M, d, o)$, the
distinct pairs admit an enumeration $\mathbb{N} \simeq \mathrm{DistinctPair}\, M$, and for every
such enumeration $e$, the molecular coordinate family is a $c_0$-admissible metric quotient
coordinate family whose canonical restriction map identifies $\mathcal{F}(M)$ isometrically with
$E_{\mathrm{mol}}(M)^*$, whose bidual isomorphism identifies $E_{\mathrm{mol}}(M)^{**}$ canonically
and isometrically with $\mathrm{Lip}_0(M)$, and which satisfies $E_{\mathrm{mol}}(M) = S(M)$. -/
theorem proper_discrete_molecular_duality {M : Type*} [MetricSpace M] [ProperSpace M]
    [DiscreteTopology M] [Infinite M] (o : M) :
    Nonempty (ℕ ≃ DistinctPair M) ∧
      ∀ e : ℕ ≃ DistinctPair M,
        IsMetricQuotientCoordFamily o (molecularCoordFamily o e) ∧
        IsC0Admissible o (molecularCoordFamily o e) ∧
        (Function.Bijective (freeToCoordC0Dual o (molecularCoordFamily o e)) ∧
          Isometry (freeToCoordC0Dual o (molecularCoordFamily o e))) ∧
        ((∀ (Φ : StrongDual ℝ (StrongDual ℝ (molC0Subspace M o e))) (η : LipschitzFree M o),
            ((η : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ))
              (molBidualIso o e Φ) = Φ (molDualIso o e η)) ∧
          ∀ g : molC0Subspace M o e,
            molBidualIso o e (NormedSpace.inclusionInDoubleDual ℝ (molC0Subspace M o e) g) =
              (g : LipZeroMap M o ℝ)) ∧
        molC0Subspace M o e = daletPredual M o :=
  ⟨nonempty_equiv_distinctPair M, fun e ↦
    ⟨isMetricQuotientCoordFamily_molecularCoordFamily o e,
     isC0Admissible_molecularCoordFamily o e,
     freeToCoordC0Dual_bijective_and_isometry
       (isMetricQuotientCoordFamily_molecularCoordFamily o e)
       (isC0Admissible_molecularCoordFamily o e),
     molBidualIso_spec o e,
     molC0Subspace_eq_daletPredual o e⟩⟩

/-- Concrete non-vacuity witness for `prop:proper-discrete` on $\mathbb{Z}$ with basepoint $0$:
$\mathbb{Z}$ is an infinite proper discrete metric space admitting an enumeration
$e : \mathbb{N} \simeq \mathrm{DistinctPair}\,\mathbb{Z}$ with $E_{\mathrm{mol}}(\mathbb{Z}) =
S(\mathbb{Z})$. -/
theorem proper_discrete_int_witness :
    ∃ e : ℕ ≃ DistinctPair ℤ,
      molC0Subspace ℤ (0 : ℤ) e = daletPredual ℤ (0 : ℤ) ∧
        Nonempty (LipschitzFree ℤ (0 : ℤ) ≃ₗᵢ[ℝ] StrongDual ℝ (daletPredual ℤ (0 : ℤ))) := by
  obtain ⟨e⟩ := nonempty_equiv_distinctPair ℤ
  have heq := molC0Subspace_eq_daletPredual (0 : ℤ) e
  refine ⟨e, heq, ?_⟩
  rw [← heq]
  exact ⟨molDualIso (0 : ℤ) e⟩

end ProperDiscreteDuality

end Papers.arxiv_2606_22577
