module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "Multi-point variants of
   the Newton-Raphson-Simpson method arising from organizing a formal zero according to a
   function $ϕ$", arXiv:2608.12384 (v1), https://arxiv.org/abs/2608.12384. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12384.Defs
public import Papers.arxiv_2608_12384.TreeIteration
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum

/-!
# Formal Series over Rooted Plane Trees, Invertibility of `f'(z)`, and `f(Z) = 0`

This module constructs formal power series sums `∑_{T : P T} w(T)` in `FormalRing K d` over
predicates on `TauCeti.ReducedPlanarTree`, establishes their coefficientwise finiteness,
topological `HasSum` convergence in `MvPowerSeries.WithPiTopology`, truncation agreement under
products and powers, invertibility of the derivative `f'(z)` for any series `z` with vanishing
constant term, and the formal zero equation `f(Z) = 0`.

## Main declarations

- `Papers.arxiv_2608_12384.boundedTrees`: the finite set of rooted plane trees with at most `M`
  leaves.
- `Papers.arxiv_2608_12384.treeSeriesSum`: the formal power series `∑_{T : P T} w(T)` in
  `FormalRing K d`, together with `coeff_treeSeriesSum_eq_sum_boundedTrees`,
  `treeSeriesSum_sub_of_imp`, `constantCoeff_treeSeriesSum`, and `hasSum_treeSeriesSum`.
- `Papers.arxiv_2608_12384.formalZero`: the formal zero `Z = ∑_T w(T)` of `formalPoly K d`,
  together with `hasSum_formalZero` and `constantCoeff_formalZero`.
- `Papers.arxiv_2608_12384.coeff_mul_eq_of_coeff_le_eq`,
  `Papers.arxiv_2608_12384.coeff_finset_prod_eq_of_coeff_le_eq`,
  `Papers.arxiv_2608_12384.coeff_pow_eq_of_coeff_le_eq`: coefficient agreement under products
  and powers for series agreeing on all multi-indices `ν ≤ μ`.
- `Papers.arxiv_2608_12384.constantCoeff_eval_derivative_formalPoly`,
  `Papers.arxiv_2608_12384.isUnit_eval_derivative_formalPoly`,
  `Papers.arxiv_2608_12384.eval_derivative_formalPoly_mul_inv`: invertibility of `f'(z)` when
  `constantCoeff z = 0`.
- `Papers.arxiv_2608_12384.formalZero_eq_leaf_add_sum_pow`,
  `Papers.arxiv_2608_12384.formalPoly_eval_formalZero`: the self-consistency relation and
  vanishing identity `f(Z) = 0`.
- `Papers.arxiv_2608_12384.partialFormalZero`: the partial formal zero `Z_N` for `N : ℤ`.

## Source correspondence

Corresponds to `Final_methods.tex` (`arXiv:2608.12384v1`):
- Section 1, Introduction (line 63) and Definition 2 (lines 83–86): `formalZero`,
  `hasSum_formalZero`, `formalZero_eq_leaf_add_sum_pow`, `formalPoly_eval_formalZero`.
- Section 1, Introduction (lines 97–101): well-definedness of formal tree sums (`treeSeriesSum`,
  `hasSum_treeSeriesSum`) and invertibility of `f'(z)` (`isUnit_eval_derivative_formalPoly`).
- Section 2, Definition 5 (lines 133–140): `partialFormalZero`.
-/

public section

namespace Papers.arxiv_2608_12384

open TauCeti

section BoundedTrees

/-- The finite set of all rooted plane trees having at most `M` leaves. -/
noncomputable def boundedTrees (M : ℕ) : Finset ReducedPlanarTree :=
  let _ : Fintype {t : ReducedPlanarTree // t.numLeaves ≤ M} := Fintype.ofFinite _
  (Finset.univ : Finset {t : ReducedPlanarTree // t.numLeaves ≤ M}).map
    (Function.Embedding.subtype _)

theorem boundedTrees_def (M : ℕ) :
    boundedTrees M =
      let _ : Fintype {t : ReducedPlanarTree // t.numLeaves ≤ M} := Fintype.ofFinite _
      (Finset.univ : Finset {t : ReducedPlanarTree // t.numLeaves ≤ M}).map
        (Function.Embedding.subtype _) := by
  rfl

@[simp]
theorem mem_boundedTrees {M : ℕ} {T : ReducedPlanarTree} :
    T ∈ boundedTrees M ↔ T.numLeaves ≤ M := by
  rw [boundedTrees_def]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun h ↦ ⟨⟨T, h⟩, rfl⟩⟩

theorem boundedTrees_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    boundedTrees M₁ ⊆ boundedTrees M₂ := by
  intro T hT
  exact mem_boundedTrees.mpr ((mem_boundedTrees.mp hT).trans h)

end BoundedTrees

section TreeSeriesSum

variable (K : Type*) [Field K]

/-- The formal power series `∑_{T : P T} w(T)` in `FormalRing K d` obtained by summing the tree
weights over all rooted plane trees satisfying `P`. At each multi-index `μ`, only trees with
`T.numLeaves = μ (idxZero d)` can contribute, so the coefficient is a finite sum over
`boundedTrees (μ (idxZero d))`. -/
noncomputable def treeSeriesSum (d : ℕ) (P : ReducedPlanarTree → Prop) : FormalRing K d :=
  fun μ ↦ ∑ᶠ (T : ReducedPlanarTree) (_ : P T), MvPowerSeries.coeff μ (treeWeight K d T)

theorem treeSeriesSum_def (d : ℕ) (P : ReducedPlanarTree → Prop) :
    treeSeriesSum K d P =
      fun μ ↦ ∑ᶠ (T : ReducedPlanarTree) (_ : P T), MvPowerSeries.coeff μ (treeWeight K d T) := by
  rfl

theorem coeff_treeSeriesSum (d : ℕ) (P : ReducedPlanarTree → Prop) (μ : IndetIdx d →₀ ℕ) :
    MvPowerSeries.coeff μ (treeSeriesSum K d P) =
      ∑ᶠ (T : ReducedPlanarTree) (_ : P T), MvPowerSeries.coeff μ (treeWeight K d T) := by
  rfl

theorem coeff_treeSeriesSum_eq_sum_filter {d : ℕ} (hd : 1 ≤ d)
    (P : ReducedPlanarTree → Prop) [DecidablePred P] {μ : IndetIdx d →₀ ℕ} {M : ℕ}
    (hM : μ (idxZero d) ≤ M) :
    MvPowerSeries.coeff μ (treeSeriesSum K d P) =
      ∑ T ∈ (boundedTrees M).filter P, MvPowerSeries.coeff μ (treeWeight K d T) := by
  rw [coeff_treeSeriesSum]
  refine finsum_cond_eq_sum_of_cond_iff _ fun {T} hT ↦ ?_
  rw [Finset.mem_filter, mem_boundedTrees]
  have hleaves : μ (idxZero d) = T.numLeaves := by
    by_contra hne
    exact hT (coeff_treeWeight_eq_zero_of_numLeaves_ne K hd T hne)
  constructor
  · intro hP
    exact ⟨hleaves ▸ hM, hP⟩
  · exact And.right

theorem coeff_treeSeriesSum_eq_sum_boundedTrees {d : ℕ} (hd : 1 ≤ d)
    (P : ReducedPlanarTree → Prop) [DecidablePred P] {M : ℕ} {μ : IndetIdx d →₀ ℕ}
    (hM : μ (idxZero d) ≤ M) :
    MvPowerSeries.coeff μ (treeSeriesSum K d P) =
      MvPowerSeries.coeff μ (∑ T ∈ (boundedTrees M).filter P, treeWeight K d T) := by
  rw [map_sum, coeff_treeSeriesSum_eq_sum_filter K hd P hM]

theorem treeSeriesSum_false (d : ℕ) : treeSeriesSum K d (fun _ ↦ False) = 0 := by
  ext μ
  rw [coeff_treeSeriesSum, map_zero]
  simp

theorem treeSeriesSum_congr {d : ℕ} {P Q : ReducedPlanarTree → Prop}
    (h : ∀ T, P T ↔ Q T) : treeSeriesSum K d P = treeSeriesSum K d Q := by
  ext μ
  rw [coeff_treeSeriesSum, coeff_treeSeriesSum]
  refine finsum_congr fun T ↦ ?_
  exact finsum_congr_Prop (propext (h T)) fun _ ↦ rfl

theorem treeSeriesSum_sub_of_imp {d : ℕ} (hd : 1 ≤ d) {P Q : ReducedPlanarTree → Prop}
    (hQP : ∀ T, Q T → P T) :
    treeSeriesSum K d P - treeSeriesSum K d Q =
      treeSeriesSum K d (fun T ↦ P T ∧ ¬ Q T) := by
  classical
  ext μ
  rw [map_sub, coeff_treeSeriesSum_eq_sum_filter K hd P le_rfl,
    coeff_treeSeriesSum_eq_sum_filter K hd Q le_rfl,
    coeff_treeSeriesSum_eq_sum_filter K hd (fun T ↦ P T ∧ ¬ Q T) le_rfl]
  have hsub : (boundedTrees (μ (idxZero d))).filter Q ⊆
      (boundedTrees (μ (idxZero d))).filter P := by
    intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, hQP T hT.2⟩
  have hsdiff : (boundedTrees (μ (idxZero d))).filter P \
      (boundedTrees (μ (idxZero d))).filter Q =
      (boundedTrees (μ (idxZero d))).filter (fun T ↦ P T ∧ ¬ Q T) := by
    ext T
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [← hsdiff, sub_eq_iff_eq_add, Finset.sum_sdiff hsub]

@[simp]
theorem constantCoeff_treeSeriesSum {d : ℕ} (hd : 1 ≤ d) (P : ReducedPlanarTree → Prop) :
    MvPowerSeries.constantCoeff (treeSeriesSum K d P) = 0 := by
  classical
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_treeSeriesSum_eq_sum_filter K hd P le_rfl]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_treeWeight K hd T

section Topology

open scoped MvPowerSeries.WithPiTopology

/-- In the product topology on `FormalRing K d` induced by any topology on `RatFunc K`,
the family of weights over `{T // P T}` is unconditionally summable with sum
`treeSeriesSum K d P`. -/
theorem hasSum_treeSeriesSum {d : ℕ} (hd : 1 ≤ d) (P : ReducedPlanarTree → Prop)
    [TopologicalSpace (RatFunc K)] :
    HasSum (fun T : {T : ReducedPlanarTree // P T} ↦ treeWeight K d T.1)
      (treeSeriesSum K d P) := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro μ
  let s : Finset {T : ReducedPlanarTree // P T} :=
    ((boundedTrees (μ (idxZero d))).filter P).attach.map
      ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, by
        intro x y hxy
        exact Subtype.ext (Subtype.mk.inj hxy)⟩
  have hzero : ∀ T : {T : ReducedPlanarTree // P T}, T ∉ s →
      MvPowerSeries.coeff μ (treeWeight K d T.1) = 0 := by
    intro T hT
    refine coeff_treeWeight_eq_zero_of_numLeaves_ne K hd T.1 ?_
    intro hleaves
    apply hT
    rw [Finset.mem_map]
    refine ⟨⟨T.1, Finset.mem_filter.mpr ⟨mem_boundedTrees.mpr hleaves.symm.le, T.2⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  have hsum : ∑ T ∈ s, MvPowerSeries.coeff μ (treeWeight K d T.1) =
      MvPowerSeries.coeff μ (treeSeriesSum K d P) := by
    rw [coeff_treeSeriesSum_eq_sum_filter K hd P le_rfl, Finset.sum_map]
    exact Finset.sum_attach ((boundedTrees (μ (idxZero d))).filter P)
      (fun T ↦ MvPowerSeries.coeff μ (treeWeight K d T))
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

end Topology

end TreeSeriesSum

section FormalZero

variable (K : Type*) [Field K]

/-- The formal zero `Z = ∑_{T} w(T)` of `formalPoly K d` in `FormalRing K d`, defined as the sum
of weights over all rooted plane trees. -/
noncomputable def formalZero (d : ℕ) : FormalRing K d :=
  treeSeriesSum K d (fun _ ↦ True)

theorem formalZero_def (d : ℕ) : formalZero K d = treeSeriesSum K d (fun _ ↦ True) := by
  rfl

@[simp]
theorem constantCoeff_formalZero {d : ℕ} (hd : 1 ≤ d) :
    MvPowerSeries.constantCoeff (formalZero K d) = 0 := by
  rw [formalZero_def]
  exact constantCoeff_treeSeriesSum K hd (fun _ ↦ True)

section Topology

open scoped MvPowerSeries.WithPiTopology

/-- In the product topology on `FormalRing K d` induced by any topology on `RatFunc K`,
the family `treeWeight K d` sums unconditionally to `formalZero K d`. -/
theorem hasSum_formalZero {d : ℕ} (hd : 1 ≤ d)
    [TopologicalSpace (RatFunc K)] :
    HasSum (treeWeight K d) (formalZero K d) := by
  rw [formalZero_def]
  have hsub := hasSum_treeSeriesSum K hd (fun _ ↦ True)
  let e : {T : ReducedPlanarTree // True} ≃ ReducedPlanarTree :=
    { toFun := Subtype.val
      invFun := fun T ↦ ⟨T, trivial⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.hasSum_iff).mp hsub

end Topology

end FormalZero

section TruncationAgreement

variable (K : Type*) [Field K]

/-- If two pairs of formal power series agree on all multi-indices `ν ≤ μ`, then their products
agree at `μ`. -/
theorem coeff_mul_eq_of_coeff_le_eq {d : ℕ} {f₁ f₂ g₁ g₂ : FormalRing K d}
    {μ : IndetIdx d →₀ ℕ}
    (hf : ∀ ν ≤ μ, MvPowerSeries.coeff ν f₁ = MvPowerSeries.coeff ν f₂)
    (hg : ∀ ν ≤ μ, MvPowerSeries.coeff ν g₁ = MvPowerSeries.coeff ν g₂) :
    MvPowerSeries.coeff μ (f₁ * g₁) = MvPowerSeries.coeff μ (f₂ * g₂) := by
  classical
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hadd : p.1 + p.2 = μ := Finset.mem_antidiagonal.mp hp
  have hp1 : p.1 ≤ μ := hadd ▸ le_self_add
  have hp2 : p.2 ≤ μ := hadd ▸ le_add_self
  rw [hf p.1 hp1, hg p.2 hp2]

/-- If two families of formal power series agree on all multi-indices `ν ≤ μ` for every index in
`s`, then their finite products over `s` agree at `μ`. -/
theorem coeff_finset_prod_eq_of_coeff_le_eq {ι : Type*} {d : ℕ} (s : Finset ι)
    (f g : ι → FormalRing K d) {μ : IndetIdx d →₀ ℕ}
    (h : ∀ i ∈ s, ∀ ν ≤ μ, MvPowerSeries.coeff ν (f i) = MvPowerSeries.coeff ν (g i)) :
    MvPowerSeries.coeff μ (∏ i ∈ s, f i) = MvPowerSeries.coeff μ (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on generalizing μ with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine coeff_mul_eq_of_coeff_le_eq K
      (fun ν hν ↦ h a (Finset.mem_insert_self a s) ν hν) ?_
    intro ν hν
    exact ih (fun i hi τ hτ ↦ h i (Finset.mem_insert_of_mem hi) τ (hτ.trans hν))

/-- If two formal power series agree on all multi-indices `ν ≤ μ`, then their `n`-th powers agree
at `μ`. -/
theorem coeff_pow_eq_of_coeff_le_eq {d : ℕ} {f g : FormalRing K d} {μ : IndetIdx d →₀ ℕ}
    (n : ℕ) (h : ∀ ν ≤ μ, MvPowerSeries.coeff ν f = MvPowerSeries.coeff ν g) :
    MvPowerSeries.coeff μ (f ^ n) = MvPowerSeries.coeff μ (g ^ n) := by
  induction n generalizing μ with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine coeff_mul_eq_of_coeff_le_eq K (fun ν hν ↦ ih fun τ hτ ↦ h τ (hτ.trans hν)) h

end TruncationAgreement

section DerivativeUnit

variable (K : Type*) [Field K]

/-- For any formal power series `z` with zero constant coefficient, the constant coefficient of
`f'(z)` equals `a_1 = RatFunc.X`. -/
theorem constantCoeff_eval_derivative_formalPoly {d : ℕ} (hd : 1 ≤ d) {z : FormalRing K d}
    (hz : MvPowerSeries.constantCoeff z = 0) :
    MvPowerSeries.constantCoeff ((Polynomial.derivative (formalPoly K d)).eval z) =
      (RatFunc.X : RatFunc K) := by
  have heval :
      MvPowerSeries.constantCoeff ((Polynomial.derivative (formalPoly K d)).eval z) =
        ((Polynomial.derivative (formalPoly K d)).map MvPowerSeries.constantCoeff).eval
          (MvPowerSeries.constantCoeff z) := by
    simp [Polynomial.eval_map]
  rw [heval, hz, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
    Polynomial.coeff_derivative, coeff_formalPoly]
  simp [constantCoeff_indetCoeff_one K hd]

/-- For any formal power series `z` with zero constant coefficient, `f'(z)` is a unit in
`FormalRing K d`. -/
theorem isUnit_eval_derivative_formalPoly {d : ℕ} (hd : 1 ≤ d) {z : FormalRing K d}
    (hz : MvPowerSeries.constantCoeff z = 0) :
    IsUnit ((Polynomial.derivative (formalPoly K d)).eval z) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_eval_derivative_formalPoly K hd hz]
  exact isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero

/-- For any formal power series `z` with zero constant coefficient, `f'(z) * f'(z)⁻¹ = 1`. -/
theorem eval_derivative_formalPoly_mul_inv {d : ℕ} (hd : 1 ≤ d) {z : FormalRing K d}
    (hz : MvPowerSeries.constantCoeff z = 0) :
    (Polynomial.derivative (formalPoly K d)).eval z *
      ((Polynomial.derivative (formalPoly K d)).eval z)⁻¹ = 1 := by
  refine MvPowerSeries.mul_inv_cancel _ ?_
  rw [constantCoeff_eval_derivative_formalPoly K hd hz]
  exact RatFunc.X_ne_zero

end DerivativeUnit

section FormalZeroEquation

variable (K : Type*) [Field K]

private theorem coeff_formalZero_eq_sum_boundedTrees {d : ℕ} (hd : 1 ≤ d) {M : ℕ}
    {μ : IndetIdx d →₀ ℕ} (hM : μ (idxZero d) ≤ M) :
    MvPowerSeries.coeff μ (formalZero K d) =
      MvPowerSeries.coeff μ (∑ T ∈ boundedTrees M, treeWeight K d T) := by
  rw [formalZero_def, coeff_treeSeriesSum_eq_sum_boundedTrees K hd (fun _ ↦ True) hM]
  simp

private theorem coeff_boundedTrees_eq_leaf_add_tuples {d : ℕ} (hd : 1 ≤ d) (M : ℕ)
    {μ : IndetIdx d →₀ ℕ} (hM : μ (idxZero d) = M) :
    MvPowerSeries.coeff μ (∑ T ∈ boundedTrees M, treeWeight K d T) =
      MvPowerSeries.coeff μ (-(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹)) +
        ∑ l ∈ Finset.Icc 2 d,
          MvPowerSeries.coeff μ
            (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
              (∑ T ∈ boundedTrees M, treeWeight K d T) ^ l) := by
  classical
  have hleaf :
      MvPowerSeries.coeff μ (∑ T ∈ boundedTrees M, treeWeight K d T) =
        MvPowerSeries.coeff μ (treeWeight K d .leaf) +
          ∑ T ∈ (boundedTrees M).erase .leaf, MvPowerSeries.coeff μ (treeWeight K d T) := by
    by_cases h1 : 1 ≤ M
    · have hmem : ReducedPlanarTree.leaf ∈ boundedTrees M := by
        rw [mem_boundedTrees, ReducedPlanarTree.numLeaves_leaf]
        exact h1
      rw [← Finset.add_sum_erase _ _ hmem, map_add, map_sum]
    · have hM0 : M = 0 := by omega
      subst hM0
      have hemp : boundedTrees 0 = ∅ := by
        ext T
        simp only [mem_boundedTrees, Finset.notMem_empty, iff_false, not_le]
        exact T.numLeaves_pos
      have hleaf0 : MvPowerSeries.coeff μ (treeWeight K d .leaf) = 0 := by
        refine coeff_treeWeight_eq_zero_of_numLeaves_ne K hd .leaf ?_
        rw [hM, ReducedPlanarTree.numLeaves_leaf]
        omega
      rw [hemp, Finset.erase_empty, Finset.sum_empty, Finset.sum_empty, map_zero, hleaf0,
        add_zero]
  rw [hleaf, treeWeight_leaf]
  congr 1
  let validNodes : Finset ReducedPlanarTree :=
    (boundedTrees M).filter fun T ↦
      ∃ (n : ℕ) (children : Fin (n + 2) → ReducedPlanarTree),
        T = .node n children ∧ n + 2 ≤ d
  have hnodes_eq :
      ∑ T ∈ (boundedTrees M).erase .leaf, MvPowerSeries.coeff μ (treeWeight K d T) =
        ∑ T ∈ validNodes, MvPowerSeries.coeff μ (treeWeight K d T) := by
    refine (Finset.sum_subset (fun T hT ↦ ?_) (fun T hT hnot ↦ ?_)).symm
    · obtain ⟨hTM, n, children, rfl, _⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_erase.mpr ⟨by simp, hTM⟩
    · obtain ⟨hne, hTM⟩ := Finset.mem_erase.mp hT
      cases T with
      | leaf => exact absurd rfl hne
      | node n children =>
        have hgt : d < n + 2 := by
          by_contra hle
          exact hnot (Finset.mem_filter.mpr ⟨hTM, n, children, rfl, Nat.not_lt.mp hle⟩)
        rw [treeWeight_node_of_gt K hgt, map_zero]
  rw [hnodes_eq]
  let validTuples : Finset (Σ l : ℕ, (Fin l → ReducedPlanarTree)) :=
    (Finset.Icc 2 d).sigma fun l ↦
      ((Finset.univ : Finset (Fin l → boundedTrees M)).filter
        (fun c ↦ ∑ i : Fin l, (c i).1.numLeaves ≤ M)).map
        ⟨fun c i ↦ (c i).1, fun c₁ c₂ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)⟩
  have hpow_expand :
      ∑ l ∈ Finset.Icc 2 d,
        MvPowerSeries.coeff μ
          (-(indetCoeff K d l * (indetCoeff K d 1)⁻¹) *
            (∑ T ∈ boundedTrees M, treeWeight K d T) ^ l) =
      ∑ p ∈ validTuples,
        MvPowerSeries.coeff μ
          (-(indetCoeff K d p.1 * (indetCoeff K d 1)⁻¹) *
            ∏ i : Fin p.1, treeWeight K d (p.2 i)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    have hsum_pow :
        (∑ T ∈ boundedTrees M, treeWeight K d T) ^ l =
          ∑ c : Fin l → boundedTrees M, ∏ i : Fin l, treeWeight K d (c i).1 := by
      rw [← Finset.sum_coe_sort (boundedTrees M), Fintype.sum_pow]
    rw [hsum_pow, Finset.mul_sum, map_sum, Finset.sum_map]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun c _ hcnot ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hcnot
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, (Nat.sub_add_cancel hl2).symm⟩
    let T0 : ReducedPlanarTree := .node m (fun i ↦ (c i).1)
    have hT0_leaves : T0.numLeaves = ∑ i : Fin (m + 2), (c i).1.numLeaves :=
      ReducedPlanarTree.numLeaves_node m _
    rw [← treeWeight_node]
    refine coeff_treeWeight_eq_zero_of_numLeaves_ne K hd T0 ?_
    omega
  rw [hpow_expand]
  let toSigma : ReducedPlanarTree → Σ l : ℕ, (Fin l → ReducedPlanarTree)
    | .leaf => ⟨0, fun i ↦ Fin.elim0 i⟩
    | .node n children => ⟨n + 2, children⟩
  let ofSigma : (Σ l : ℕ, (Fin l → ReducedPlanarTree)) → ReducedPlanarTree
    | ⟨l, c⟩ =>
        if hl : 2 ≤ l then
          .node (l - 2) (fun i ↦ c (i.cast (Nat.sub_add_cancel hl)))
        else
          .leaf
  refine Finset.sum_nbij' toSigma ofSigma ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTM, n, children, rfl, hd_le⟩
    rw [mem_boundedTrees, ReducedPlanarTree.numLeaves_node] at hTM
    dsimp only [toSigma]
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_map]
    dsimp only
    refine ⟨⟨by omega, hd_le⟩,
      ⟨fun i ↦ ⟨children i, mem_boundedTrees.mpr
        ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hTM)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTM⟩, rfl⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hl, hc⟩
    have hl2 : 2 ≤ p.1 := (Finset.mem_Icc.mp hl).1
    have hd_le : p.1 ≤ d := (Finset.mem_Icc.mp hl).2
    rcases Finset.mem_map.mp hc with ⟨c, hc_mem, hcp⟩
    have hsum : ∑ i : Fin p.1, (c i).1.numLeaves ≤ M := (Finset.mem_filter.mp hc_mem).2
    rcases p with ⟨l, f⟩
    dsimp only at hl2 hd_le hcp
    rw [← hcp]
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, (Nat.sub_add_cancel hl2).symm⟩
    have hof : ofSigma ⟨m + 2, fun i ↦ (c i).1⟩ = .node m (fun i ↦ (c i).1) := by
      dsimp only [ofSigma]
      rw [dite_eq_left hl2]
      have hm : (m + 2) - 2 = m := Nat.add_sub_cancel m 2
      cases hm
      rfl
    change ofSigma ⟨m + 2, fun i ↦ (c i).1⟩ ∈ validNodes
    rw [hof, Finset.mem_filter, mem_boundedTrees, ReducedPlanarTree.numLeaves_node]
    exact ⟨hsum, m, fun i ↦ (c i).1, rfl, hd_le⟩
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨_, n, children, rfl, _⟩
    dsimp only [toSigma, ofSigma]
    rw [dite_eq_left (by omega : 2 ≤ n + 2)]
    have hn : (n + 2) - 2 = n := Nat.add_sub_cancel n 2
    cases hn
    rfl
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hl, _⟩
    have hl2 : 2 ≤ p.1 := (Finset.mem_Icc.mp hl).1
    rcases p with ⟨l, f⟩
    dsimp only at hl2
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, (Nat.sub_add_cancel hl2).symm⟩
    dsimp only [ofSigma]
    rw [dite_eq_left hl2]
    have hm : (m + 2) - 2 = m := Nat.add_sub_cancel m 2
    cases hm
    rfl
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨_, n, children, rfl, _⟩
    dsimp only [toSigma]
    rw [treeWeight_node]

/-- The formal zero `Z` satisfies the recursive fixed-point equation
`Z = -a_0 / a_1 + ∑_{l=2}^d (-a_l / a_1) Z^l`. -/
theorem formalZero_eq_leaf_add_sum_pow {d : ℕ} (hd : 1 ≤ d) :
    formalZero K d = -(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹) +
      ∑ l ∈ Finset.Icc 2 d,
        -(indetCoeff K d l * (indetCoeff K d 1)⁻¹) * (formalZero K d) ^ l := by
  classical
  ext μ
  set M := μ (idxZero d) with hM_def
  rw [coeff_formalZero_eq_sum_boundedTrees K hd (M := M) le_rfl,
    coeff_boundedTrees_eq_leaf_add_tuples K hd M hM_def.symm, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine coeff_mul_eq_of_coeff_le_eq K (fun _ _ ↦ rfl) ?_
  intro ν hν
  refine coeff_pow_eq_of_coeff_le_eq K l fun τ hτ ↦ ?_
  have hτM : τ (idxZero d) ≤ M := (Finsupp.le_def.mp (hτ.trans hν) (idxZero d)).trans le_rfl
  exact (coeff_formalZero_eq_sum_boundedTrees K hd hτM).symm

/-- The formal zero `Z` is a root of the formal polynomial `f(z) = ∑_{i=0}^d a_i z^i`. -/
theorem formalPoly_eval_formalZero {d : ℕ} (hd : 1 ≤ d) :
    (formalPoly K d).eval (formalZero K d) = 0 := by
  have hZ := formalZero_eq_leaf_add_sum_pow K hd
  rw [formalPoly_eval]
  have hsplit :
      ∑ i ∈ Finset.range (d + 1), indetCoeff K d i * (formalZero K d) ^ i =
        indetCoeff K d 0 + indetCoeff K d 1 * formalZero K d +
          ∑ l ∈ Finset.Icc 2 d, indetCoeff K d l * (formalZero K d) ^ l := by
    have hrange : Finset.range (d + 1) =
        insert 0 (insert 1 (Finset.Icc 2 d)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert, Finset.sum_insert]
    · simp only [pow_zero, mul_one, pow_one, add_assoc]
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
  rw [hsplit]
  have hmul :
      indetCoeff K d 1 * formalZero K d =
        -(indetCoeff K d 0) -
          ∑ l ∈ Finset.Icc 2 d, indetCoeff K d l * (formalZero K d) ^ l := by
    calc
      indetCoeff K d 1 * formalZero K d
          = indetCoeff K d 1 *
              (-(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹) +
                ∑ l ∈ Finset.Icc 2 d,
                  -(indetCoeff K d l * (indetCoeff K d 1)⁻¹) * (formalZero K d) ^ l) := by
            rw [← hZ]
      _ = -(indetCoeff K d 0 * (indetCoeff K d 1 * (indetCoeff K d 1)⁻¹)) +
            ∑ l ∈ Finset.Icc 2 d,
              -(indetCoeff K d l * (indetCoeff K d 1 * (indetCoeff K d 1)⁻¹)) *
                (formalZero K d) ^ l := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun l _ ↦ ?_
              ring
      _ = -(indetCoeff K d 0) -
            ∑ l ∈ Finset.Icc 2 d, indetCoeff K d l * (formalZero K d) ^ l := by
            rw [indetCoeff_one_mul_inv K hd]
            simp only [mul_one, neg_mul, Finset.sum_neg_distrib]
            ring
  rw [hmul]
  ring

end FormalZeroEquation

section PartialFormalZero

variable (K : Type*) [Field K]

/-- The partial formal zero `Z_N = ∑_{iter_φ(T) ≤ N} w(T)` indexed by `N : ℤ` (vanishing
identically when `N < 0`). -/
noncomputable def partialFormalZero (φ : ℕ → ℕ) (d : ℕ) (N : ℤ) : FormalRing K d :=
  treeSeriesSum K d (fun T ↦ (iterPhi φ T : ℤ) ≤ N)

theorem partialFormalZero_def (φ : ℕ → ℕ) (d : ℕ) (N : ℤ) :
    partialFormalZero K φ d N = treeSeriesSum K d (fun T ↦ (iterPhi φ T : ℤ) ≤ N) := by
  rfl

/-- For negative integer index `N < 0`, `Z_N = 0` since `iter_φ(T) ≥ 0` for every tree `T`. -/
@[simp]
theorem partialFormalZero_of_neg (φ : ℕ → ℕ) (d : ℕ) {N : ℤ} (hN : N < 0) :
    partialFormalZero K φ d N = 0 := by
  rw [partialFormalZero_def, ← treeSeriesSum_false K d]
  refine treeSeriesSum_congr K fun T ↦ ?_
  simp only [iff_false, not_le]
  exact lt_of_lt_of_le hN (Int.natCast_nonneg _)

/-- When `φ⁻¹({0}) = {1}` on positive integers, `Z_0 = w(()) = -a_0 / a_1`. -/
theorem partialFormalZero_zero_of_phi {φ : ℕ → ℕ}
    (hφ0 : ∀ r, 1 ≤ r → (φ r = 0 ↔ r = 1)) (d : ℕ) :
    partialFormalZero K φ d 0 = -(indetCoeff K d 0 * (indetCoeff K d 1)⁻¹) := by
  rw [partialFormalZero_def]
  ext μ
  rw [coeff_treeSeriesSum, ← treeWeight_leaf K d]
  have hsingle :
      (∑ᶠ (T : ReducedPlanarTree) (_ : (iterPhi φ T : ℤ) ≤ 0),
        MvPowerSeries.coeff μ (treeWeight K d T)) =
      ∑ᶠ (T : ReducedPlanarTree) (_ : T = .leaf),
        MvPowerSeries.coeff μ (treeWeight K d T) := by
    refine finsum_congr fun T ↦ ?_
    refine finsum_congr_Prop (propext ?_) fun _ ↦ rfl
    have h0 : ((iterPhi φ T : ℤ) ≤ 0) ↔ iterPhi φ T = 0 := by omega
    exact h0.trans (iterPhi_eq_zero_iff_leaf hφ0 T)
  rw [hsingle]
  simp

/-- Adjacent partial formal zeros differ by the sum over trees of exact iteration number `N`:
`Z_N - Z_{N-1} = ∑_{iter_φ(T) = N} w(T)`. -/
theorem partialFormalZero_sub_one {d : ℕ} (hd : 1 ≤ d) (φ : ℕ → ℕ) (N : ℤ) :
    partialFormalZero K φ d N - partialFormalZero K φ d (N - 1) =
      treeSeriesSum K d (fun T ↦ (iterPhi φ T : ℤ) = N) := by
  rw [partialFormalZero_def, partialFormalZero_def,
    treeSeriesSum_sub_of_imp K hd (fun _ h ↦ by omega)]
  refine treeSeriesSum_congr K fun T ↦ ?_
  omega

/-- Every partial formal zero `Z_N` has zero constant coefficient. -/
@[simp]
theorem constantCoeff_partialFormalZero {d : ℕ} (hd : 1 ≤ d) (φ : ℕ → ℕ) (N : ℤ) :
    MvPowerSeries.constantCoeff (partialFormalZero K φ d N) = 0 := by
  rw [partialFormalZero_def]
  exact constantCoeff_treeSeriesSum K hd _

/-- For every `N : ℤ`, `f'(Z_N)` is a unit in `FormalRing K d`. -/
theorem isUnit_eval_derivative_partialFormalZero {d : ℕ} (hd : 1 ≤ d) (φ : ℕ → ℕ) (N : ℤ) :
    IsUnit ((Polynomial.derivative (formalPoly K d)).eval (partialFormalZero K φ d N)) :=
  isUnit_eval_derivative_formalPoly K hd (constantCoeff_partialFormalZero K hd φ N)

end PartialFormalZero

end Papers.arxiv_2608_12384
