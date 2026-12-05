module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Na Zhang, "Basis Rigidity of
   the AES S-box and Generic Rigidity of Inversion under Affine Transformations",
   arXiv:2609.13644 (v1), https://arxiv.org/abs/2609.13644. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13644.InversionEquiv
public import Papers.arxiv_2609_13644.SemilinearConjugacy
public import Papers.arxiv_2609_13644.Centralizers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Generic Basis Rigidity and Refined Finite-Dimensional Bounds

This module formalizes Sections 3.4 and 3.5 of `arXiv:2609.13644v1` under standard Lean axioms:

1. **Probability of nontrivial stabilizers (`subsec:generic-rigidity`)**: for a finite field `F`
   of characteristic `2` and dimension `n = [F : \mathbb{F}_2]`, the exceptional probabilities
   `p_n = \Pr_A(\mathrm{Stab}(A \circ J_n) \neq \{I\})` and
   `\Pr_A(\mathrm{Stab}(F_{A,c}) \neq \{I\})` over uniformly random
   `A \in \mathrm{GL}_{\mathbb{F}_2}(F)` satisfy the semilinear union bound (`\label{equpn}`), the
   super-exponential decay bound `p_n \le (n / c_0)\, 2^{-n^2/2 + n}` for `n \ge 4`
   (`\label{thm:generic-rigidity}`, Theorem 20), and the affine extension (Remark 2).
2. **Refined finite-dimensional bounds (`subsec:refined-bounds`)**: the conjugacy-filtered bound
   `B_n^{\mathrm{conj}}` and uniform degree bound `B_n` satisfy
   `p_n \le B_n^{\mathrm{conj}} \le B_n`, the inverse-Frobenius degree lemma
   (`\label{lem:inverse-frobenius-degree}`, Lemma 21) characterizes when `z^{-1}` lies in the
   Frobenius orbit of `z \in \mathbb{F}_{2^d}^\times`, and Proposition 22
   (`\label{prop:grouped-refined-bound}`) expresses `B_n^{\mathrm{conj}}` in terms of the exact
   degree counts `Q_e`.

## Main declarations

* `Papers.arxiv_2609_13644.exceptionalProb`,
  `Papers.arxiv_2609_13644.exceptionalProbAffine`: exceptional stabilizer probabilities for
  `A \circ J_n` and `F_{A,c}`.
* `Papers.arxiv_2609_13644.exceptionalProb_le_union_bound`: semilinear conjugacy union bound
  (`\label{equpn}`).
* `Papers.arxiv_2609_13644.eulerProductTwo`,
  `Papers.arxiv_2609_13644.multipliable_eulerProductTwo`,
  `Papers.arxiv_2609_13644.eulerProductTwo_pos`,
  `Papers.arxiv_2609_13644.eulerProductTwo_le_finset_prod`: convergence and positivity of the
  infinite Euler product `c_0 = \prod_{j=1}^\infty (1 - 2^{-j})`.
* `Papers.arxiv_2609_13644.natCard_linearEquiv_eq`: cardinality identity
  `|\mathrm{GL}_{\mathbb{F}_2}(F)| = 2^{n^2} \prod_{j=1}^n (1 - 2^{-j})`.
* `Papers.arxiv_2609_13644.generic_rigidity_bound`,
  `Papers.arxiv_2609_13644.exceptionalProbAffine_le_exceptionalProb`,
  `Papers.arxiv_2609_13644.generic_rigidity_affine_bound`: generic rigidity bound
  (`\label{thm:generic-rigidity}`, Theorem 20) and affine translation corollary (Remark 2).
* `Papers.arxiv_2609_13644.refinedConjBound`, `Papers.arxiv_2609_13644.refinedUniformBound`,
  `Papers.arxiv_2609_13644.exceptionalProb_le_refinedConjBound`,
  `Papers.arxiv_2609_13644.refinedConjBound_le_refinedUniformBound`: refined upper bounds
  `B_n^{\mathrm{conj}}` and `B_n`.
* `Papers.arxiv_2609_13644.inv_eq_frobenius_iff_even_half`: inverse-Frobenius degree lemma
  (`\label{lem:inverse-frobenius-degree}`, Lemma 21).
* `Papers.arxiv_2609_13644.exactDegConjCount`, `Papers.arxiv_2609_13644.exactDegConjCount_one`,
  `Papers.arxiv_2609_13644.exactDegConjCount_of_odd`,
  `Papers.arxiv_2609_13644.exactDegConjCount_of_even`,
  `Papers.arxiv_2609_13644.refinedConjBound_eq_grouped`: exact-degree counts `Q_e` and grouped
  formula for `B_n^{\mathrm{conj}}` (`\label{prop:grouped-refined-bound}`, Proposition 22).

## Source correspondence

* `main.tex` (`arXiv:2609.13644v1`):
  * `\label{equpn}`: `exceptionalProb`, `exceptionalProb_le_union_bound`
  * `\label{thm:generic-rigidity}` (Theorem 20): `eulerProductTwo`,
    `multipliable_eulerProductTwo`, `eulerProductTwo_pos`, `eulerProductTwo_le_finset_prod`,
    `natCard_linearEquiv_eq`, `generic_rigidity_bound`
  * Remark 2 (line 1547): `exceptionalProbAffine`,
    `exceptionalProbAffine_le_exceptionalProb`, `generic_rigidity_affine_bound`
  * `\label{lem:inverse-frobenius-degree}` (Lemma 21): `inv_eq_frobenius_iff_even_half`
  * `\label{prop:grouped-refined-bound}` (Proposition 22): `refinedConjBound`,
    `refinedUniformBound`, `exceptionalProb_le_refinedConjBound`,
    `refinedConjBound_le_refinedUniformBound`, `exactDegConjCount`, `exactDegConjCount_one`,
    `exactDegConjCount_of_odd`, `exactDegConjCount_of_even`, `refinedConjBound_eq_grouped`
-/

public section

namespace Papers.arxiv_2609_13644

open scoped IntermediateField

/-! ### 1. Probability of Nontrivial Stabilizers (`subsec:generic-rigidity`) -/

section GenericRigidity

/-- Proportion `p_n = \Pr_A(\mathrm{Stab}(A \circ J_n) \neq \{I\})` of invertible
`\mathbb{F}_2`-linear outer maps `A` for which `A \circ J_n` has a nontrivial linear
stabilizer. -/
noncomputable def exceptionalProb (F : Type*) [Field F] [Algebra (ZMod 2) F] : ℚ :=
  (Nat.card {A : F ≃ₗ[ZMod 2] F // linearStabilizer (transformedInv A 0) ≠ ⊥} : ℚ) /
    (Nat.card (F ≃ₗ[ZMod 2] F) : ℚ)

/-- Definitional expansion of `exceptionalProb F`. -/
theorem exceptionalProb_def (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    exceptionalProb F =
      (Nat.card {A : F ≃ₗ[ZMod 2] F // linearStabilizer (transformedInv A 0) ≠ ⊥} : ℚ) /
        (Nat.card (F ≃ₗ[ZMod 2] F) : ℚ) := by
  unfold exceptionalProb
  rfl

/-- Proportion `\Pr_A(\mathrm{Stab}(F_{A,c}) \neq \{I\})` of invertible `\mathbb{F}_2`-linear
outer maps `A` for which the affine-shifted inversion `F_{A,c}` has a nontrivial linear
stabilizer. -/
noncomputable def exceptionalProbAffine (F : Type*) [Field F] [Algebra (ZMod 2) F] (c : F) : ℚ :=
  (Nat.card {A : F ≃ₗ[ZMod 2] F // linearStabilizer (transformedInv A c) ≠ ⊥} : ℚ) /
    (Nat.card (F ≃ₗ[ZMod 2] F) : ℚ)

/-- Definitional expansion of `exceptionalProbAffine F c`. -/
theorem exceptionalProbAffine_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (c : F) :
    exceptionalProbAffine F c =
      (Nat.card {A : F ≃ₗ[ZMod 2] F // linearStabilizer (transformedInv A c) ≠ ⊥} : ℚ) /
        (Nat.card (F ≃ₗ[ZMod 2] F) : ℚ) := by
  unfold exceptionalProbAffine
  rfl

private lemma finite_linearEquiv_zmod2 (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    Finite (F ≃ₗ[ZMod 2] F) :=
  Finite.of_equiv _ (basisToGL (Module.finBasis (ZMod 2) F)).symm.toEquiv

private lemma semilinearCand_one_zero {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] :
    semilinearCand (1 : Fˣ) 0 = 1 := by
  ext x
  simp

private lemma natCard_groupCentralizer_eq {G : Type*} [Group G] (T : G) :
    Nat.card (groupCentralizer T) = Nat.card {C : G // C * T = T * C} :=
  Nat.card_congr
    { toFun := fun C ↦ ⟨C.1, mem_groupCentralizer_iff.mp C.2⟩
      invFun := fun C ↦ ⟨C.1, mem_groupCentralizer_iff.mpr C.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Semilinear union bound on the exceptional probability (`\label{equpn}`): for `n \ge 4`,
`p_n \le |G|^{-1} \sum_{(a, r) \neq (1, 0)} \mathbf{1}_{T_{a,r} \sim U_{a,r}} |C_G(T_{a,r})|`. -/
theorem exceptionalProb_le_union_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Algebra (ZMod 2) F]
    (hn : 4 ≤ Module.finrank (ZMod 2) F) :
    exceptionalProb F ≤
      (1 / (Nat.card (F ≃ₗ[ZMod 2] F) : ℚ)) *
        ∑ p ∈ (Finset.univ ×ˢ Finset.range (Module.finrank (ZMod 2) F)).filter
            (fun p : Fˣ × ℕ ↦ p ≠ (1, 0)),
          @ite ℚ (IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2))
            (Classical.propDecidable _)
            (Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℚ) 0 := by
  classical
  have _ : Finite (F ≃ₗ[ZMod 2] F) := finite_linearEquiv_zmod2 F
  let _ : Fintype (F ≃ₗ[ZMod 2] F) := Fintype.ofFinite _
  let P : Finset (Fˣ × ℕ) :=
    (Finset.univ ×ˢ Finset.range (Module.finrank (ZMod 2) F)).filter
      (fun p : Fˣ × ℕ ↦ p ≠ (1, 0))
  let S : Finset (F ≃ₗ[ZMod 2] F) :=
    Finset.univ.filter fun A ↦ linearStabilizer (transformedInv A 0) ≠ ⊥
  let U : Finset (F ≃ₗ[ZMod 2] F) :=
    P.biUnion fun p ↦
      (conjugatorSet (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2)).toFinset
  have hsub : S ⊆ U := by
    intro A hA
    have hA' : linearStabilizer (transformedInv A 0) ≠ ⊥ := (Finset.mem_filter.mp hA).2
    obtain ⟨⟨T, hT_mem⟩, hT_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hA'
    have hT_ne' : T ≠ 1 := fun h ↦ hT_ne (Subtype.ext h)
    obtain ⟨a, r, hr, rfl, hconj, _⟩ :=
      (mem_linearStabilizer_transformedInv_iff_semilinear hn A 0 T).mp hT_mem
    have hne10 : (a, r) ≠ (1, 0) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hT_ne' semilinearCand_one_zero
    refine Finset.mem_biUnion.mpr ⟨(a, r), ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_range.mpr hr⟩, hne10⟩
    · exact Set.mem_toFinset.mpr (mem_conjugatorSet.mpr hconj)
  have hcard_S :
      Nat.card {A : F ≃ₗ[ZMod 2] F // linearStabilizer (transformedInv A 0) ≠ ⊥} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_le : S.card ≤
      ∑ p ∈ P, Nat.card (conjugatorSet (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2)) := by
    calc
      S.card ≤ U.card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P,
            ((conjugatorSet (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2)).toFinset).card :=
          Finset.card_biUnion_le
      _ = ∑ p ∈ P,
            Nat.card (conjugatorSet (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  have hterm : ∀ p ∈ P,
      Nat.card (conjugatorSet (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2)) ≤
        if IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) then
          Nat.card (groupCentralizer (semilinearCand p.1 p.2))
        else 0 := by
    intro p _
    by_cases hc : IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2)
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hc).elim)]
      obtain ⟨u, hu⟩ := hc
      have hmem : ((u⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) ∈
          conjugatorSet (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) := by
        rw [mem_conjugatorSet]
        have hu' : ((u : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) * semilinearCand p.1 p.2 =
            semilinearConjCand p.1 p.2 * ((u : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) := hu
        calc
          (((u⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F))⁻¹ * semilinearCand p.1 p.2 *
              ((u⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F)
              = ((u : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) * semilinearCand p.1 p.2 *
                  ((u⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) := by
                rw [Units.val_inv_eq_inv_val, inv_inv]
          _ = semilinearConjCand p.1 p.2 * ((u : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) *
                ((u⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) := by rw [hu']
          _ = semilinearConjCand p.1 p.2 := by
                rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      exact le_of_eq (natCard_conjugatorSet_of_mem hmem).1
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hc h).elim), conjugatorSet_eq_empty_of_not_isConj hc,
        Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
  have hsum_nat :
      Nat.card {A : F ≃ₗ[ZMod 2] F // linearStabilizer (transformedInv A 0) ≠ ⊥} ≤
        ∑ p ∈ P,
          if IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) then
            Nat.card (groupCentralizer (semilinearCand p.1 p.2))
          else 0 := by
    rw [hcard_S]
    exact le_trans hcard_le (Finset.sum_le_sum hterm)
  have hsum_rat :
      (Nat.card {A : F ≃ₗ[ZMod 2] F // linearStabilizer (transformedInv A 0) ≠ ⊥} : ℚ) ≤
        ∑ p ∈ P,
          if IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) then
            (Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℚ)
          else 0 := by
    have hcast :
        ((Nat.card {A : F ≃ₗ[ZMod 2] F // linearStabilizer (transformedInv A 0) ≠ ⊥} : ℕ) : ℚ) ≤
          ((∑ p ∈ P,
            if IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) then
              Nat.card (groupCentralizer (semilinearCand p.1 p.2))
            else 0 : ℕ) : ℚ) := Nat.cast_le.mpr hsum_nat
    simpa [Nat.cast_sum] using hcast
  rw [exceptionalProb_def, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum_rat (Nat.cast_nonneg _)

/-! ### 2. Euler Product Constant `c_0`, `|\mathrm{GL}_n(\mathbb{F}_2)|`, and Theorem 20 -/

/-- The Euler product constant `c_0 = \prod_{j=1}^\infty (1 - 2^{-j}) > 0`. -/
noncomputable def eulerProductTwo : ℝ :=
  ∏' j : ℕ, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ)))

/-- Definitional expansion of `eulerProductTwo`. -/
theorem eulerProductTwo_def :
    eulerProductTwo = ∏' j : ℕ, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) := by
  unfold eulerProductTwo
  rfl

private lemma two_zpow_neg_succ_eq (j : ℕ) :
    (2 : ℝ) ^ (-(j + 1 : ℤ)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
  have hcast : -(j + 1 : ℤ) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, zpow_neg, zpow_natCast, pow_succ', mul_inv, one_div, inv_pow]

private lemma two_zpow_neg_succ_nonneg (j : ℕ) :
    0 ≤ (2 : ℝ) ^ (-(j + 1 : ℤ)) := by
  rw [two_zpow_neg_succ_eq]
  positivity

private lemma two_zpow_neg_succ_le_half (j : ℕ) :
    (2 : ℝ) ^ (-(j + 1 : ℤ)) ≤ 1 / 2 := by
  rw [two_zpow_neg_succ_eq]
  have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- Multipliability of the infinite Euler product `\prod_{j=1}^\infty (1 - 2^{-j})`. -/
theorem multipliable_eulerProductTwo :
    Multipliable (fun j : ℕ ↦ 1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) := by
  apply multipliable_one_sub_of_summable
  have hsum : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
  refine hsum.congr fun j ↦ ?_
  rw [Real.norm_of_nonneg (two_zpow_neg_succ_nonneg j), two_zpow_neg_succ_eq]

private lemma weierstrass_one_sub_prod (a : ℕ → ℝ)
    (ha : ∀ i : ℕ, 0 ≤ a i ∧ a i ≤ 1) (k : ℕ) :
    1 - ∑ i ∈ Finset.range k, a i ≤ ∏ i ∈ Finset.range k, (1 - a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range k, a i :=
      Finset.sum_nonneg fun i _ ↦ (ha i).1
    have h1a : 0 ≤ 1 - a k := sub_nonneg.mpr (ha k).2
    have hmul : (1 - ∑ i ∈ Finset.range k, a i) * (1 - a k) ≤
        (∏ i ∈ Finset.range k, (1 - a i)) * (1 - a k) :=
      mul_le_mul_of_nonneg_right ih h1a
    have hquad : 1 - (∑ i ∈ Finset.range k, a i + a k) ≤
        (1 - ∑ i ∈ Finset.range k, a i) * (1 - a k) := by
      have hprod_nonneg : 0 ≤ (∑ i ∈ Finset.range k, a i) * a k :=
        mul_nonneg hS (ha k).1
      linarith
    exact le_trans hquad hmul

private lemma sum_two_zpow_neg_shift (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 : ℝ) ^ (-(i + 2 : ℤ)) =
      1 / 2 - (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : (2 : ℝ) ^ (-(k + 1 : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) + 1 : ℤ)) := by
      rw [two_zpow_neg_succ_eq, two_zpow_neg_succ_eq, pow_succ']
      ring
    have hidx : -((k : ℤ) + 2) = -(((k + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
    rw [hidx, hstep]
    ring

private lemma quarter_le_eulerPartialProd (N : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) := by
  rcases N with _ | k
  · norm_num
  · rw [Finset.prod_range_succ']
    have hfirst : 1 - (2 : ℝ) ^ (-((0 : ℕ) + 1 : ℤ)) = 1 / 2 := by
      rw [two_zpow_neg_succ_eq]
      norm_num
    rw [hfirst]
    have hshift : ∀ i : ℕ,
        1 - (2 : ℝ) ^ (-((i + 1 : ℕ) + 1 : ℤ)) = 1 - (2 : ℝ) ^ (-(i + 2 : ℤ)) := by
      intro i
      congr 2
    simp_rw [hshift]
    have hw := weierstrass_one_sub_prod (fun i : ℕ ↦ (2 : ℝ) ^ (-(i + 2 : ℤ)))
      (fun i ↦ by
        have heq : (2 : ℝ) ^ (-(i + 2 : ℤ)) = (2 : ℝ) ^ (-((i + 1 : ℕ) + 1 : ℤ)) := by
          congr 1
        rw [heq]
        exact ⟨two_zpow_neg_succ_nonneg _, le_trans (two_zpow_neg_succ_le_half _) (by norm_num)⟩)
      k
    rw [sum_two_zpow_neg_shift] at hw
    have hrem : 0 ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) := two_zpow_neg_succ_nonneg k
    nlinarith

private lemma eulerPartialProd_antitone :
    Antitone (fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ)))) := by
  refine antitone_nat_of_succ_le fun N ↦ ?_
  rw [Finset.prod_range_succ]
  have hpos : 0 ≤ ∏ j ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) :=
    le_trans (by norm_num) (quarter_le_eulerPartialProd N)
  have hle1 : 1 - (2 : ℝ) ^ (-(N + 1 : ℤ)) ≤ 1 := by
    linarith [two_zpow_neg_succ_nonneg N]
  exact mul_le_of_le_one_right hpos hle1

private lemma eulerProductTwo_eq_iInf :
    eulerProductTwo = ⨅ N : ℕ, ∏ j ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) := by
  have ht1 : Filter.Tendsto
      (fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))))
      Filter.atTop (nhds eulerProductTwo) :=
    (multipliable_eulerProductTwo.hasProd_iff_tendsto_nat).mp
      multipliable_eulerProductTwo.hasProd
  have hbdd : BddBelow
      (Set.range fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ)))) :=
    ⟨1 / 4, by rintro _ ⟨N, rfl⟩; exact quarter_le_eulerPartialProd N⟩
  have ht2 : Filter.Tendsto
      (fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))))
      Filter.atTop
      (nhds (⨅ N : ℕ, ∏ j ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))))) :=
    tendsto_atTop_ciInf eulerPartialProd_antitone hbdd
  exact tendsto_nhds_unique ht1 ht2

/-- Positivity `0 < c_0` of the Euler product constant (`c_0 \ge 1/4`). -/
theorem eulerProductTwo_pos : 0 < eulerProductTwo := by
  rw [eulerProductTwo_eq_iInf]
  have hge : (1 / 4 : ℝ) ≤ ⨅ N : ℕ, ∏ j ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) :=
    le_ciInf quarter_le_eulerPartialProd
  linarith

/-- Monotonicity bound `c_0 \le \prod_{j=1}^n (1 - 2^{-j})` comparing the infinite Euler
product to its `n`-th partial product. -/
theorem eulerProductTwo_le_finset_prod (n : ℕ) :
    eulerProductTwo ≤ ∏ j ∈ Finset.range n, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) := by
  rw [eulerProductTwo_eq_iInf]
  have hbdd : BddBelow
      (Set.range fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ)))) :=
    ⟨1 / 4, by rintro _ ⟨N, rfl⟩; exact quarter_le_eulerPartialProd N⟩
  exact ciInf_le hbdd n

/-- Cardinality formula `|\mathrm{GL}_{\mathbb{F}_2}(F)| = 2^{n^2} \prod_{j=1}^n (1 - 2^{-j})`. -/
theorem natCard_linearEquiv_eq (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    (Nat.card (F ≃ₗ[ZMod 2] F) : ℝ) =
      (2 : ℝ) ^ ((Module.finrank (ZMod 2) F) ^ 2) *
        ∏ j ∈ Finset.range (Module.finrank (ZMod 2) F), (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) := by
  let n := Module.finrank (ZMod 2) F
  let b := Module.finBasis (ZMod 2) F
  have hcard_gl : Nat.card (F ≃ₗ[ZMod 2] F) =
      ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ)) := by
    rw [Nat.card_congr (basisToGL b).toEquiv, Matrix.card_GL_field, ZMod.card]
  have hcast_prod : (Nat.card (F ≃ₗ[ZMod 2] F) : ℝ) =
      ∏ i : Fin n, ((2 : ℝ) ^ n - (2 : ℝ) ^ (i : ℕ)) := by
    rw [hcard_gl, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hle : 2 ^ (i : ℕ) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) i.isLt.le
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hfactor : ∀ i : Fin n,
      (2 : ℝ) ^ n - (2 : ℝ) ^ (i : ℕ) =
        (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-((n - 1 - (i : ℕ)) + 1 : ℤ))) := by
    intro i
    have hi : (i : ℕ) + 1 ≤ n := i.isLt
    have hexp : -((n - 1 - (i : ℕ)) + 1 : ℤ) = ((i : ℕ) : ℤ) - (n : ℤ) := by
      omega
    rw [hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp
  rw [hcast_prod]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ← sq]
  congr 1
  refine Finset.prod_bij (fun (i : Fin n) _ ↦ n - 1 - (i : ℕ))
    (fun i _ ↦ Finset.mem_range.mpr (by omega))
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ?_)
    (fun i _ ↦ ?_)
  · have hj' : j < n := Finset.mem_range.mp hj
    refine ⟨⟨n - 1 - j, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · congr 2
    omega

private lemma adjoin_simple_one_eq_bot (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    (ZMod 2)⟮(1 : F)⟯ = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_simple_le_iff]
  exact (⊥ : IntermediateField (ZMod 2) F).one_mem

private lemma two_mul_finrank_centralizer_le_sq {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) (hr : r < Module.finrank (ZMod 2) F)
    (hne : (a, r) ≠ (1, 0)) :
    2 * Module.finrank (ZMod 2) (centralizerAlgebra (semilinearCand a r)) ≤
      (Module.finrank (ZMod 2) F) ^ 2 := by
  let n := Module.finrank (ZMod 2) F
  rw [finrank_centralizerAlgebra_semilinearCand_unified a r hr]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have ha1 : a ≠ 1 := fun ha ↦ hne (Prod.ext ha rfl)
    rw [Nat.gcd_zero_right, candNormDegree_zero, ← sq]
    let e := Module.finrank (ZMod 2) (ZMod 2)⟮(a : F)⟯
    have he_ge2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by
        have hpos : 0 < e := Module.finrank_pos
        omega
      have hbot : (ZMod 2)⟮(a : F)⟯ = ⊥ :=
        (IntermediateField.eq_iff_finrank_eq _ _).mpr
          (he1.trans IntermediateField.finrank_bot.symm)
      have ha_mem : (a : F) ∈ (⊥ : IntermediateField (ZMod 2) F) := by
        rw [← hbot]
        exact IntermediateField.mem_adjoin_simple_self (ZMod 2) (a : F)
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp ha_mem
      rcases c with ⟨_ | _ | m, hm2⟩
      · change algebraMap (ZMod 2) F 0 = (a : F) at hc
        rw [map_zero] at hc
        exact a.ne_zero hc.symm
      · change algebraMap (ZMod 2) F 1 = (a : F) at hc
        rw [map_one] at hc
        exact ha1 (Units.ext hc.symm)
      · simp at hm2
    calc
      2 * (n ^ 2 / e) ≤ e * (n ^ 2 / e) := Nat.mul_le_mul_right _ he_ge2
      _ ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) e
  · set d := Nat.gcd n r
    have hd_dvd : d ∣ n := Nat.gcd_dvd_left n r
    have hd_lt : d < n := lt_of_le_of_lt (Nat.gcd_le_right n hr_pos) hr
    have h2d : 2 * d ≤ n := by
      obtain ⟨q, hq⟩ := hd_dvd
      have hq2 : 2 ≤ q := by
        rcases q with _ | q'
        · rw [hq, mul_zero] at hd_lt
          omega
        · rcases q' with _ | q''
          · rw [hq] at hd_lt
            omega
          · omega
      calc
        2 * d = d * 2 := Nat.mul_comm 2 d
        _ ≤ d * q := Nat.mul_le_mul_left d hq2
        _ = n := hq.symm
    have he_pos : 1 ≤ candNormDegree a r := by
      rw [candNormDegree_def]
      exact Module.finrank_pos
    calc
      2 * (n * d / candNormDegree a r)
          ≤ 2 * (n * d) := Nat.mul_le_mul_left 2 (Nat.div_le_self _ _)
      _ = n * (2 * d) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n h2d
      _ = n ^ 2 := (sq n).symm

/-- Generic basis rigidity bound (`\label{thm:generic-rigidity}`, Theorem 20): for
`n = [F : \mathbb{F}_2] \ge 4`, the proportion `p_n` of linear outer transformations `A`
for which `A \circ J_n` has a nontrivial stabilizer satisfies
`p_n \le (n / c_0)\, 2^{-n^2/2 + n}`. -/
theorem generic_rigidity_bound {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F) :
    (exceptionalProb F : ℝ) ≤
      (Module.finrank (ZMod 2) F : ℝ) / eulerProductTwo *
        (2 : ℝ) ^ (-((Module.finrank (ZMod 2) F : ℝ) ^ 2 / 2) +
          (Module.finrank (ZMod 2) F : ℝ)) := by
  classical
  let _ := Fintype.ofFinite F
  let n := Module.finrank (ZMod 2) F
  let P : Finset (Fˣ × ℕ) :=
    (Finset.univ ×ˢ Finset.range n).filter (fun p : Fˣ × ℕ ↦ p ≠ (1, 0))
  have h1 : (exceptionalProb F : ℝ) ≤
      (1 / (Nat.card (F ≃ₗ[ZMod 2] F) : ℝ)) *
        ∑ p ∈ P,
          if IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) then
            (Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℝ)
          else 0 := by
    refine le_trans (Rat.cast_le (K := ℝ).mpr (exceptionalProb_le_union_bound hn)) ?_
    simp only [n, P, Rat.cast_mul, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, Rat.cast_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by positivity)
    split_ifs <;> simp
  have hterm : ∀ p ∈ P,
      (if IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) then
        (Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℝ)
      else 0) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_ne⟩
    have hr : p.2 < n := Finset.mem_range.mp (Finset.mem_product.mp hp_prod).2
    have hcard_le : (Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2) := by
      have hnat : Nat.card (groupCentralizer (semilinearCand p.1 p.2)) ≤
          2 ^ Module.finrank (ZMod 2) (centralizerAlgebra (semilinearCand p.1 p.2)) := by
        rw [natCard_groupCentralizer_eq]
        exact natCard_groupCentralizer_le_two_pow (semilinearCand p.1 p.2)
      let dZ := Module.finrank (ZMod 2) (centralizerAlgebra (semilinearCand p.1 p.2))
      have hreal1 : (Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℝ) ≤
          (2 : ℝ) ^ (dZ : ℝ) := by
        have hcast : ((Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℕ) : ℝ) ≤
            ((2 ^ dZ : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [Real.rpow_natCast] using hcast
      have hdim : (dZ : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        have h2 := two_mul_finrank_centralizer_le_sq p.1 p.2 hr hp_ne
        have h2r : (2 : ℝ) *
            (Module.finrank (ZMod 2) (centralizerAlgebra (semilinearCand p.1 p.2)) : ℝ) ≤
              (n : ℝ) ^ 2 := by
          exact_mod_cast h2
        linarith
      exact le_trans hreal1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdim)
    split_ifs
    · exact hcard_le
    · exact Real.rpow_nonneg (by norm_num) _
  have hP_card : (P.card : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (n : ℝ) := by
    have hsub : P.card ≤ (Finset.univ ×ˢ Finset.range n).card := Finset.card_filter_le _ _
    have hprod : ((Finset.univ : Finset Fˣ) ×ˢ Finset.range n).card = (2 ^ n - 1) * n := by
      rw [Finset.card_product, Finset.card_univ, Finset.card_range, Fintype.card_units (α := F),
        ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F),
        Nat.card_zmod]
    have hnat_le : P.card ≤ n * 2 ^ n := by
      calc
        P.card ≤ (2 ^ n - 1) * n := hprod ▸ hsub
        _ ≤ 2 ^ n * n := Nat.mul_le_mul_right n (Nat.sub_le _ _)
        _ = n * 2 ^ n := Nat.mul_comm _ _
    have hcast : (P.card : ℝ) ≤ ((n * 2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le
    simpa [Real.rpow_natCast] using hcast
  have hsum :
      (∑ p ∈ P,
        if IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) then
          (Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℝ)
        else 0) ≤ (n : ℝ) * (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2) := by
    calc
      (∑ p ∈ P,
        if IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) then
          (Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℝ)
        else 0)
          ≤ ∑ _p ∈ P, (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2) := Finset.sum_le_sum hterm
      _ = (P.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) * (2 : ℝ) ^ (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hP_card (Real.rpow_nonneg (by norm_num) _)
  have hc0 : 0 < eulerProductTwo := eulerProductTwo_pos
  have h2nsq : 0 < (2 : ℝ) ^ ((n : ℝ) ^ 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hGL_lower : (2 : ℝ) ^ ((n : ℝ) ^ 2) * eulerProductTwo ≤
      (Nat.card (F ≃ₗ[ZMod 2] F) : ℝ) := by
    rw [natCard_linearEquiv_eq F]
    have hpow_eq : (2 : ℝ) ^ (n ^ 2) = (2 : ℝ) ^ ((n : ℝ) ^ 2) := by
      have : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
      rw [← this, Real.rpow_natCast]
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left (eulerProductTwo_le_finset_prod n) h2nsq.le
  have hinv_le : 1 / (Nat.card (F ≃ₗ[ZMod 2] F) : ℝ) ≤
      1 / ((2 : ℝ) ^ ((n : ℝ) ^ 2) * eulerProductTwo) :=
    one_div_le_one_div_of_le (mul_pos h2nsq hc0) hGL_lower
  have hsum_nonneg : 0 ≤ ∑ p ∈ P,
      if IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) then
        (Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℝ)
      else 0 := by
    refine Finset.sum_nonneg fun p _ ↦ ?_
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  calc
    (exceptionalProb F : ℝ)
        ≤ (1 / (Nat.card (F ≃ₗ[ZMod 2] F) : ℝ)) *
            ∑ p ∈ P,
              if IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) then
                (Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℝ)
              else 0 := h1
    _ ≤ (1 / ((2 : ℝ) ^ ((n : ℝ) ^ 2) * eulerProductTwo)) *
          ((n : ℝ) * (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2)) :=
        mul_le_mul hinv_le hsum hsum_nonneg (one_div_nonneg.mpr (mul_pos h2nsq hc0).le)
    _ = ((n : ℝ) / eulerProductTwo) *
          (((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2)) / (2 : ℝ) ^ ((n : ℝ) ^ 2)) := by
        ring
    _ = (n : ℝ) / eulerProductTwo * (2 : ℝ) ^ (-((n : ℝ) ^ 2 / 2) + (n : ℝ)) := by
        congr 1
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring

/-- Inclusion of stabilizers `Stab(F_{A,c}) ≤ Stab(A ∘ J_n)` for any translation `c \in F`
(`arXiv:2609.13644v1`, Remark 2). -/
theorem linearStabilizer_transformedInv_le_zero {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (A : F ≃ₗ[ZMod 2] F) (c : F) :
    linearStabilizer (transformedInv A c) ≤ linearStabilizer (transformedInv A 0) := by
  intro T hT
  rw [mem_linearStabilizer_transformedInv_iff] at hT ⊢
  exact ⟨map_zero T, hT.2⟩

/-- Monotonicity `\Pr_A(\mathrm{Stab}(F_{A,c}) \neq \{I\}) \le p_n` for any fixed translation
`c \in F` (`arXiv:2609.13644v1`, Remark 2). -/
theorem exceptionalProbAffine_le_exceptionalProb {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (c : F) :
    exceptionalProbAffine F c ≤ exceptionalProb F := by
  classical
  have _ : Finite (F ≃ₗ[ZMod 2] F) := finite_linearEquiv_zmod2 F
  let _ : Fintype (F ≃ₗ[ZMod 2] F) := Fintype.ofFinite _
  rw [exceptionalProbAffine_def, exceptionalProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr ?_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  refine Finset.card_le_card fun A hA ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  intro hbot
  apply hA
  exact le_bot_iff.mp (hbot ▸ linearStabilizer_transformedInv_le_zero A c)

/-- Generic rigidity bound for affine-shifted inversion `F_{A,c}` (`arXiv:2609.13644v1`,
Remark 2): for `n \ge 4` and any `c \in F`,
`\Pr_A(\mathrm{Stab}(F_{A,c}) \neq \{I\}) \le (n / c_0)\, 2^{-n^2/2 + n}`. -/
theorem generic_rigidity_affine_bound {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F) (c : F) :
    (exceptionalProbAffine F c : ℝ) ≤
      (Module.finrank (ZMod 2) F : ℝ) / eulerProductTwo *
        (2 : ℝ) ^ (-((Module.finrank (ZMod 2) F : ℝ) ^ 2 / 2) +
          (Module.finrank (ZMod 2) F : ℝ)) :=
  le_trans (Rat.cast_le (K := ℝ).mpr (exceptionalProbAffine_le_exceptionalProb c))
    (generic_rigidity_bound hn)

end GenericRigidity

/-! ### 3. Refined Finite-Dimensional Bounds (`subsec:refined-bounds`) -/

section RefinedBounds

/-- Conjugacy-filtered refined upper bound `B_n^{\mathrm{conj}}` on `p_n`
(`arXiv:2609.13644v1`, Section 3.5). -/
noncomputable def refinedConjBound (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] : ℚ := by
  classical
  exact (1 / (Nat.card (F ≃ₗ[ZMod 2] F) : ℚ)) *
    ∑ p ∈ (Finset.univ ×ˢ Finset.range (Module.finrank (ZMod 2) F)).filter
        (fun p : Fˣ × ℕ ↦ p ≠ (1, 0)),
      if ∃ k < subIndex F p.2, (relNormCandUnit p.1 p.2) ^ (2 ^ k + 1) = 1 then
        (2 : ℚ) ^ (Module.finrank (ZMod 2) F * subIndex F p.2 / candNormDegree p.1 p.2)
      else 0

/-- Definitional expansion of `refinedConjBound F`. -/
theorem refinedConjBound_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] :
    refinedConjBound F =
      (1 / (Nat.card (F ≃ₗ[ZMod 2] F) : ℚ)) *
        ∑ p ∈ (Finset.univ ×ˢ Finset.range (Module.finrank (ZMod 2) F)).filter
            (fun p : Fˣ × ℕ ↦ p ≠ (1, 0)),
          if ∃ k < subIndex F p.2, (relNormCandUnit p.1 p.2) ^ (2 ^ k + 1) = 1 then
            (2 : ℚ) ^ (Module.finrank (ZMod 2) F * subIndex F p.2 / candNormDegree p.1 p.2)
          else 0 := by
  unfold refinedConjBound
  congr 1
  refine Finset.sum_congr ?_ fun p _ ↦ ?_
  · ext p
    simp
  · split_ifs <;> rfl

/-- Unfiltered degree-based upper bound `B_n` on `B_n^{\mathrm{conj}}`
(`arXiv:2609.13644v1`, Section 3.5). -/
noncomputable def refinedUniformBound (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] : ℚ := by
  classical
  exact (1 / (Nat.card (F ≃ₗ[ZMod 2] F) : ℚ)) *
    ∑ p ∈ (Finset.univ ×ˢ Finset.range (Module.finrank (ZMod 2) F)).filter
        (fun p : Fˣ × ℕ ↦ p ≠ (1, 0)),
      (2 : ℚ) ^ (Module.finrank (ZMod 2) F * subIndex F p.2 / candNormDegree p.1 p.2)

/-- Definitional expansion of `refinedUniformBound F`. -/
theorem refinedUniformBound_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] :
    refinedUniformBound F =
      (1 / (Nat.card (F ≃ₗ[ZMod 2] F) : ℚ)) *
        ∑ p ∈ (Finset.univ ×ˢ Finset.range (Module.finrank (ZMod 2) F)).filter
            (fun p : Fˣ × ℕ ↦ p ≠ (1, 0)),
          (2 : ℚ) ^ (Module.finrank (ZMod 2) F * subIndex F p.2 / candNormDegree p.1 p.2) := by
  unfold refinedUniformBound
  congr 1
  refine Finset.sum_congr ?_ fun p _ ↦ rfl
  ext p
  simp

/-- Refined conjugacy bound `p_n \le B_n^{\mathrm{conj}}` for `n \ge 4`. -/
theorem exceptionalProb_le_refinedConjBound {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F) :
    exceptionalProb F ≤ refinedConjBound F := by
  classical
  rw [refinedConjBound_def]
  refine le_trans (exceptionalProb_le_union_bound hn) ?_
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hr : p.2 < Module.finrank (ZMod 2) F :=
    Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hiff : IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2) ↔
      ∃ k < subIndex F p.2, (relNormCandUnit p.1 p.2) ^ (2 ^ k + 1) = 1 :=
    isConj_semilinearCand_iff_pow_eq_one p.1 hr
  by_cases hc : IsConj (semilinearCand p.1 p.2) (semilinearConjCand p.1 p.2)
  · have hc' := hiff.mp hc
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hc).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hc').elim)]
    have hnat : Nat.card (groupCentralizer (semilinearCand p.1 p.2)) ≤
        2 ^ (Module.finrank (ZMod 2) F * subIndex F p.2 / candNormDegree p.1 p.2) := by
      rw [natCard_groupCentralizer_eq, subIndex_def]
      exact natCard_groupCentralizer_semilinearCand_le p.1 p.2 hr
    have hcast : ((Nat.card (groupCentralizer (semilinearCand p.1 p.2)) : ℕ) : ℚ) ≤
        ((2 ^ (Module.finrank (ZMod 2) F * subIndex F p.2 / candNormDegree p.1 p.2) : ℕ) : ℚ) :=
      Nat.cast_le.mpr hnat
    simpa using hcast
  · have hc' : ¬ ∃ k < subIndex F p.2, (relNormCandUnit p.1 p.2) ^ (2 ^ k + 1) = 1 :=
      fun h ↦ hc (hiff.mpr h)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hc h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hc' h).elim)]

/-- Monotonicity `B_n^{\mathrm{conj}} \le B_n` comparing the conjugacy-filtered bound to the
unfiltered bound (`arXiv:2609.13644v1`, Section 3.5). -/
theorem refinedConjBound_le_refinedUniformBound {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] :
    refinedConjBound F ≤ refinedUniformBound F := by
  classical
  rw [refinedConjBound_def, refinedUniformBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs <;> simp [pow_nonneg]

/-- Affine-shifted refined bound `\Pr_A(\mathrm{Stab}(F_{A,c}) \neq \{I\}) \le B_n^{\mathrm{conj}}`
for `n \ge 4` (`arXiv:2609.13644v1`, Remark 2). -/
theorem exceptionalProbAffine_le_refinedConjBound {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F) (c : F) :
    exceptionalProbAffine F c ≤ refinedConjBound F :=
  le_trans (exceptionalProbAffine_le_exceptionalProb c) (exceptionalProb_le_refinedConjBound hn)

private lemma units_pow_two_pow_eq_self_iff_finrank_dvd {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (z : Fˣ) (m : ℕ) :
    z ^ (2 ^ m) = z ↔ Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ ∣ m := by
  have hval : z ^ (2 ^ m) = z ↔ (z : F) ^ (2 ^ m) = (z : F) := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val]
  rw [hval]
  conv_lhs => rw [← Nat.card_zmod (n := 2)]
  rw [← IntermediateField.mem_frobeniusPow,
    ← IntermediateField.adjoin_simple_le_iff, IntermediateField.le_iff_finrank_dvd,
    IntermediateField.finrank_frobeniusPow, Nat.dvd_gcd_iff]
  have hdvd_n : Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ ∣ Module.finrank (ZMod 2) F :=
    ⟨Module.finrank (ZMod 2)⟮(z : F)⟯ F,
      (Module.finrank_mul_finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ F).symm⟩
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hdvd_n⟩⟩

private lemma units_inv_eq_pow_iff_pow_succ_eq_one {G : Type*} [Group G] (z : G) (m : ℕ) :
    z⁻¹ = z ^ m ↔ z ^ (m + 1) = 1 := by
  constructor
  · intro h
    rw [pow_succ, ← h, inv_mul_cancel]
  · intro h
    rw [pow_succ] at h
    exact (eq_inv_of_mul_eq_one_left h).symm

/-- Inverse-Frobenius degree lemma (`\label{lem:inverse-frobenius-degree}`, Lemma 21): for
`z \in F^\times` with `e_z = [\mathbb{F}_2(z) : \mathbb{F}_2] > 1`, `z^{-1} = z^{2^k}` for some
`0 \le k < e_z` if and only if `e_z` is even and `z^{-1} = z^{2^{e_z / 2}}`. -/
theorem inv_eq_frobenius_iff_even_half {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (z : Fˣ)
    (he : 1 < Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯) :
    (∃ k < Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯, z⁻¹ = z ^ (2 ^ k)) ↔
      Even (Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯) ∧
        z⁻¹ = z ^ (2 ^ (Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ / 2)) := by
  set e := Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯
  constructor
  · rintro ⟨k, hk_lt, hk_eq⟩
    have h2k : z ^ (2 ^ (2 * k)) = z := by
      calc
        z ^ (2 ^ (2 * k)) = z ^ (2 ^ k * 2 ^ k) := by rw [two_mul, pow_add]
        _ = (z ^ (2 ^ k)) ^ (2 ^ k) := pow_mul z (2 ^ k) (2 ^ k)
        _ = (z⁻¹) ^ (2 ^ k) := by rw [← hk_eq]
        _ = (z ^ (2 ^ k))⁻¹ := inv_pow z (2 ^ k)
        _ = (z⁻¹)⁻¹ := by rw [← hk_eq]
        _ = z := inv_inv z
    have hdvd_2k : e ∣ 2 * k := (units_pow_two_pow_eq_self_iff_finrank_dvd z (2 * k)).mp h2k
    have hndvd_k : ¬ e ∣ k := by
      intro hdvd_k
      have hzk : z ^ (2 ^ k) = z := (units_pow_two_pow_eq_self_iff_finrank_dvd z k).mpr hdvd_k
      have hz_inv : z⁻¹ = z := hk_eq.trans hzk
      have hz_sq : (z : F) ^ 2 = 1 := by
        have h1 : z * z = 1 := by
          calc
            z * z = z⁻¹ * z := by rw [hz_inv]
            _ = 1 := inv_mul_cancel z
        rw [sq]
        exact congrArg Units.val h1
      have hz_sub_sq : ((z : F) - 1) ^ 2 = 0 := by
        have hexp : ((z : F) - 1) ^ 2 = (z : F) ^ 2 - 2 * (z : F) + 1 := by ring
        have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
        rw [hexp, h2, zero_mul, sub_zero, hz_sq, CharTwo.add_self_eq_zero]
      have hz1 : (z : F) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz_sub_sq)
      have hbot : (ZMod 2)⟮(z : F)⟯ = ⊥ := by
        rw [hz1]
        exact adjoin_simple_one_eq_bot F
      have he1 : e = 1 := by
        dsimp only [e]
        rw [hbot, IntermediateField.finrank_bot]
      omega
    obtain ⟨q, hq⟩ := hdvd_2k
    have hq1 : q = 1 := by
      rcases q with _ | q'
      · rw [mul_zero] at hq
        have hk0 : k = 0 := by omega
        subst hk0
        exact (hndvd_k (dvd_zero e)).elim
      · rcases q' with _ | q''
        · rfl
        · nlinarith
    have he_eq : e = 2 * k := by
      rw [hq, hq1, mul_one]
    have heven : Even e := ⟨k, by omega⟩
    have hhalf : e / 2 = k := by omega
    rw [hhalf]
    exact ⟨heven, hk_eq⟩
  · rintro ⟨_, hhalf_eq⟩
    refine ⟨e / 2, Nat.div_lt_self (by omega) (by decide), hhalf_eq⟩

private lemma inv_eq_frobenius_iff_even_half_pow_eq_one {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (z : Fˣ)
    (he : 1 < Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯) :
    (∃ k < Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯, z⁻¹ = z ^ (2 ^ k)) ↔
      Even (Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯) ∧
        z ^ (2 ^ (Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ / 2) + 1) = 1 := by
  rw [inv_eq_frobenius_iff_even_half z he, units_inv_eq_pow_iff_pow_succ_eq_one]

/-- Exact-degree conjugacy count `Q_e = \#\{z \in F^\times : [\mathbb{F}_2(z) : \mathbb{F}_2] = e
\wedge \exists k < e,\ z^{-1} = z^{2^k}\}` (`arXiv:2609.13644v1`, Section 3.5). -/
noncomputable def exactDegConjCount (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (e : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun z : Fˣ ↦
    Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ = e ∧
      ∃ k < e, z⁻¹ = z ^ (2 ^ k)).card

/-- Definitional expansion of `exactDegConjCount F e`. -/
theorem exactDegConjCount_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (e : ℕ) :
    exactDegConjCount F e =
      (Finset.univ.filter fun z : Fˣ ↦
        Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ = e ∧
          ∃ k < e, z⁻¹ = z ^ (2 ^ k)).card := by
  unfold exactDegConjCount
  congr 1
  ext z
  simp

/-- Base value `Q_1 = 1` (`arXiv:2609.13644v1`, Section 3.5). -/
theorem exactDegConjCount_one (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] :
    exactDegConjCount F 1 = 1 := by
  classical
  rw [exactDegConjCount_def]
  have hfilter :
      (Finset.univ.filter fun z : Fˣ ↦
        Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ = 1 ∧
          ∃ k < 1, z⁻¹ = z ^ (2 ^ k)) = {1} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨he1, _⟩
      have hbot : (ZMod 2)⟮(z : F)⟯ = ⊥ :=
        (IntermediateField.eq_iff_finrank_eq _ _).mpr
          (he1.trans IntermediateField.finrank_bot.symm)
      have hz_mem : (z : F) ∈ (⊥ : IntermediateField (ZMod 2) F) := by
        rw [← hbot]
        exact IntermediateField.mem_adjoin_simple_self (ZMod 2) (z : F)
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hz_mem
      rcases c with ⟨_ | _ | m, hm2⟩
      · change algebraMap (ZMod 2) F 0 = (z : F) at hc
        rw [map_zero] at hc
        exact (z.ne_zero hc.symm).elim
      · change algebraMap (ZMod 2) F 1 = (z : F) at hc
        rw [map_one] at hc
        exact Units.ext hc.symm
      · simp at hm2
    · rintro rfl
      refine ⟨?_, ⟨0, Nat.zero_lt_one, by simp⟩⟩
      rw [Units.val_one, adjoin_simple_one_eq_bot, IntermediateField.finrank_bot]
  rw [hfilter, Finset.card_singleton]

/-- Vanishing `Q_e = 0` for odd degrees `e > 1` (`arXiv:2609.13644v1`, Section 3.5). -/
theorem exactDegConjCount_of_odd {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {e : ℕ} (he1 : 1 < e) (hodd : Odd e) :
    exactDegConjCount F e = 0 := by
  classical
  rw [exactDegConjCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ ⟨he, hex⟩
  have he' : 1 < Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ := he ▸ he1
  rw [← he] at hex
  have heven : Even e := he ▸ ((inv_eq_frobenius_iff_even_half z he').mp hex).1
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- Even-degree formula `Q_e = \#\{z \in F^\times : [\mathbb{F}_2(z) : \mathbb{F}_2] = e \wedge
z^{2^{e/2} + 1} = 1\}` for even `e > 0` (`arXiv:2609.13644v1`, Section 3.5). -/
theorem exactDegConjCount_of_even {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {e : ℕ} (he_pos : 0 < e) (heven : Even e) :
    exactDegConjCount F e =
      (Finset.univ.filter fun z : Fˣ ↦
        Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ = e ∧
          z ^ (2 ^ (e / 2) + 1) = 1).card := by
  classical
  rw [exactDegConjCount_def]
  refine congrArg Finset.card ?_
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨he, hex⟩
    have he1 : 1 < Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ := by
      rcases heven with ⟨m, hm⟩
      omega
    rw [← he] at hex
    have hpow := ((inv_eq_frobenius_iff_even_half_pow_eq_one z he1).mp hex).2
    rw [he] at hpow
    exact ⟨he, hpow⟩
  · rintro ⟨he, hpow⟩
    have he1 : 1 < Module.finrank (ZMod 2) (ZMod 2)⟮(z : F)⟯ := by
      rcases heven with ⟨m, hm⟩
      omega
    refine ⟨he, ?_⟩
    rw [← he]
    refine (inv_eq_frobenius_iff_even_half_pow_eq_one z he1).mpr ⟨he ▸ heven, ?_⟩
    rw [he]
    exact hpow

private lemma finrank_adjoin_coe_normSubfield {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (r : ℕ) (z : (normSubfield F r)ˣ) :
    Module.finrank (ZMod 2)
        (ZMod 2)⟮((Units.map (normSubfield F r).val.toMonoidHom z : Fˣ) : F)⟯ =
      Module.finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯ := by
  let K := normSubfield F r
  have _ : Finite K := Subtype.finite
  have halg1 : IsAlgebraic (ZMod 2) (z : K) :=
    (Algebra.IsAlgebraic.of_finite (ZMod 2) K).isAlgebraic _
  have halg2 : IsAlgebraic (ZMod 2) ((z : K) : F) :=
    (Algebra.IsAlgebraic.of_finite (ZMod 2) F).isAlgebraic _
  let e : (ZMod 2)⟮(z : K)⟯ ≃ₗ[ZMod 2] (ZMod 2)⟮((z : K) : F)⟯ :=
    { toFun := fun x ↦
        ⟨((x.1 : K) : F), by
          have hx : (x.1 : K) ∈ ((ZMod 2)⟮(z : K)⟯).toSubalgebra := x.2
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg1,
            Algebra.adjoin_singleton_eq_range_aeval] at hx
          obtain ⟨p, hp⟩ := hx
          rw [← IntermediateField.mem_toSubalgebra,
            IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg2,
            Algebra.adjoin_singleton_eq_range_aeval]
          refine ⟨p, ?_⟩
          have hp' : (((Polynomial.aeval (z : K) p : K) : F)) = ((x.1 : K) : F) :=
            congrArg (fun u : K ↦ (u : F)) hp
          have haeval : (((Polynomial.aeval (z : K) p : K) : F)) =
              Polynomial.aeval ((z : K) : F) p :=
            (Polynomial.aeval_algebraMap_apply F (z : K) p).symm
          exact haeval.symm.trans hp'⟩
      invFun := fun y ↦
        ⟨⟨y.1, by
          have hy : (y : F) ∈ ((ZMod 2)⟮((z : K) : F)⟯).toSubalgebra := y.2
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg2,
            Algebra.adjoin_singleton_eq_range_aeval] at hy
          obtain ⟨p, hp⟩ := hy
          have hval : ((Polynomial.aeval (z : K) p : K) : F) = y.1 :=
            (Polynomial.aeval_algebraMap_apply F (z : K) p).symm.trans hp
          exact hval ▸ (Polynomial.aeval (z : K) p).2⟩, by
          have hy : (y : F) ∈ ((ZMod 2)⟮((z : K) : F)⟯).toSubalgebra := y.2
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg2,
            Algebra.adjoin_singleton_eq_range_aeval] at hy
          obtain ⟨p, hp⟩ := hy
          rw [← IntermediateField.mem_toSubalgebra,
            IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg1,
            Algebra.adjoin_singleton_eq_range_aeval]
          refine ⟨p, Subtype.ext ?_⟩
          have haeval : (((Polynomial.aeval (z : K) p : K) : F)) =
              Polynomial.aeval ((z : K) : F) p :=
            (Polynomial.aeval_algebraMap_apply F (z : K) p).symm
          exact haeval.trans hp⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq.symm

private lemma finrank_adjoin_normSubfield_dvd {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (r : ℕ) (z : (normSubfield F r)ˣ) :
    Module.finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯ ∣ subIndex F r := by
  have hdvd : Module.finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯ ∣
      Module.finrank (ZMod 2) (normSubfield F r) :=
    ⟨Module.finrank (ZMod 2)⟮(z : normSubfield F r)⟯ (normSubfield F r),
      (Module.finrank_mul_finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯
        (normSubfield F r)).symm⟩
  rwa [finrank_normSubfield F r] at hdvd

private lemma normSubfield_units_pow_two_pow_mod {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {r : ℕ} (z : (normSubfield F r)ˣ) (k : ℕ) :
    z ^ (2 ^ (k % Module.finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯)) =
      z ^ (2 ^ k) := by
  let E := (ZMod 2)⟮(z : normSubfield F r)⟯
  let e := Module.finrank (ZMod 2) E
  have hz : (z : normSubfield F r) ^ (2 ^ e) = (z : normSubfield F r) := by
    have hmem : (z : normSubfield F r) ∈ E :=
      IntermediateField.mem_adjoin_simple_self (ZMod 2) (z : normSubfield F r)
    rw [IntermediateField.mem_iff_pow_natCard_pow_finrank, Nat.card_zmod] at hmem
    exact hmem
  have hmul : ∀ m : ℕ, (z : normSubfield F r) ^ (2 ^ (e * m)) = (z : normSubfield F r) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hz]
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  conv_rhs => rw [← Nat.div_add_mod k e]
  rw [pow_add, pow_mul, hmul]

private lemma card_filter_normSubfield_eq_exactDegConjCount {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (r e : ℕ)
    [Fintype (normSubfield F r)ˣ] (he : e ∈ (subIndex F r).divisors) :
    (Finset.univ.filter fun z : (normSubfield F r)ˣ ↦
      Module.finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯ = e ∧
        ∃ k < subIndex F r, z ^ (2 ^ k + 1) = 1).card =
      exactDegConjCount F e := by
  classical
  rw [exactDegConjCount_def]
  let ι : (normSubfield F r)ˣ →* Fˣ := Units.map (normSubfield F r).val.toMonoidHom
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ h
    ext
    exact congrArg Units.val h
  have hd_pos : 0 < subIndex F r := subIndex_pos F r
  have he_dvd : e ∣ subIndex F r := Nat.dvd_of_mem_divisors he
  have he_le : e ≤ subIndex F r := Nat.le_of_dvd hd_pos he_dvd
  refine Finset.card_bij (fun z _ ↦ ι z) ?_ (fun _ _ _ _ h ↦ hι_inj h) ?_
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨_, hdeg, k, hk_lt, hpow⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [finrank_adjoin_coe_normSubfield, hdeg]
    · have hk_mod : k % e < e := Nat.mod_lt k (hdeg ▸ Module.finrank_pos)
      have hpow_mod : z ^ (2 ^ (k % e) + 1) = 1 := by
        rw [pow_succ, ← hdeg, normSubfield_units_pow_two_pow_mod, ← pow_succ, hpow]
      refine ⟨k % e, hk_mod, ?_⟩
      rw [units_inv_eq_pow_iff_pow_succ_eq_one, ← map_pow, hpow_mod, map_one]
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hdeg, k, hk_lt, hinv⟩
    have hle_sub : (ZMod 2)⟮(w : F)⟯ ≤ normSubfield F r := by
      rw [IntermediateField.le_iff_finrank_dvd, hdeg, finrank_normSubfield F r]
      exact he_dvd
    have hw_mem : (w : F) ∈ normSubfield F r :=
      hle_sub (IntermediateField.mem_adjoin_simple_self (ZMod 2) (w : F))
    let z : (normSubfield F r)ˣ := Units.mk0 ⟨(w : F), hw_mem⟩ (fun h0 ↦
      w.ne_zero (congrArg Subtype.val h0))
    have hιz : ι z = w := Units.ext rfl
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hιz⟩
    · have hdeg' := finrank_adjoin_coe_normSubfield r z
      rw [hιz] at hdeg'
      exact hdeg'.symm.trans hdeg
    · refine ⟨k, lt_of_lt_of_le hk_lt he_le, ?_⟩
      apply hι_inj
      rw [map_pow, map_one, hιz, ← units_inv_eq_pow_iff_pow_succ_eq_one]
      exact hinv

private lemma card_fiber_relNormCandUnit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (r : ℕ) (z : (normSubfield F r)ˣ) :
    ((Finset.univ.filter fun a : Fˣ ↦ relNormCandUnit a r = z).card : ℚ) =
      (2 ^ Module.finrank (ZMod 2) F - 1 : ℚ) / (2 ^ subIndex F r - 1 : ℚ) := by
  classical
  let K := normSubfield F r
  have _ : Finite K := Subtype.finite
  let _ : Fintype {x : F // Algebra.norm K x = (z : K)} := Fintype.ofFinite _
  let e : {a : Fˣ // relNormCandUnit a r = z} ≃ {x : F // Algebra.norm K x = (z : K)} :=
    { toFun := fun a ↦ ⟨(a.1 : F), by
        have ha := congrArg Units.val a.2
        rwa [coe_relNormCandUnit, relNormCand_def] at ha⟩
      invFun := fun x ↦
        have hx0 : x.1 ≠ 0 := by
          intro hx_eq
          have hnorm := x.2
          rw [hx_eq, Algebra.norm_zero] at hnorm
          exact z.ne_zero hnorm.symm
        ⟨Units.mk0 x.1 hx0, by
          ext
          rw [coe_relNormCandUnit, relNormCand_def]
          exact congrArg Subtype.val x.2⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hcard_eq : (Finset.univ.filter fun a : Fˣ ↦ relNormCandUnit a r = z).card =
      Nat.card {x : F // Algebra.norm K x = (z : K)} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective e.bijective, Fintype.card_subtype]
  rw [hcard_eq, FiniteField.natCard_norm_fiber_of_ne_zero z.ne_zero,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_zmod, natCard_normSubfield]
  set n := Module.finrank (ZMod 2) F
  set d := subIndex F r
  have hd_pos : 0 < d := subIndex_pos F r
  have hqd_gt1 : 1 < 2 ^ d := Nat.one_lt_two_pow hd_pos.ne'
  have hqd_pos : 0 < 2 ^ d - 1 := Nat.sub_pos_of_lt hqd_gt1
  have hqn_ge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hqd_ge1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ := subIndex_dvd_finrank F r
  change n = d * m at hm
  have hdvd : 2 ^ d - 1 ∣ 2 ^ n - 1 := by
    rw [hm, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2 ^ d) 1 m
  rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hqd_pos.ne'), Nat.cast_sub hqn_ge1,
    Nat.cast_sub hqd_ge1, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Grouped exact-degree formula for the refined conjugacy bound
(`\label{prop:grouped-refined-bound}`, Proposition 22). -/
theorem refinedConjBound_eq_grouped {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] :
    refinedConjBound F =
      (1 / (Nat.card (F ≃ₗ[ZMod 2] F) : ℚ)) *
        ((∑ r ∈ Finset.range (Module.finrank (ZMod 2) F),
          ((2 ^ Module.finrank (ZMod 2) F - 1 : ℚ) / (2 ^ subIndex F r - 1 : ℚ)) *
            ∑ e ∈ (subIndex F r).divisors,
              (exactDegConjCount F e : ℚ) *
                (2 : ℚ) ^ (Module.finrank (ZMod 2) F * subIndex F r / e)) -
          (2 : ℚ) ^ ((Module.finrank (ZMod 2) F) ^ 2)) := by
  classical
  let n := Module.finrank (ZMod 2) F
  rw [refinedConjBound_def]
  congr 1
  let f : Fˣ × ℕ → ℚ := fun p ↦
    if ∃ k < subIndex F p.2, (relNormCandUnit p.1 p.2) ^ (2 ^ k + 1) = 1 then
      (2 : ℚ) ^ (n * subIndex F p.2 / candNormDegree p.1 p.2)
    else 0
  have hmem10 : (1, 0) ∈ (Finset.univ ×ˢ Finset.range n : Finset (Fˣ × ℕ)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr Module.finrank_pos⟩
  have hf10 : f (1, 0) = (2 : ℚ) ^ (n ^ 2) := by
    have hcond : ∃ k < subIndex F 0, (relNormCandUnit (1 : Fˣ) 0) ^ (2 ^ k + 1) = 1 := by
      refine ⟨0, subIndex_pos F 0, ?_⟩
      ext
      simp [coe_relNormCandUnit, relNormCand_def]
    have hdeg10 : candNormDegree (1 : Fˣ) 0 = 1 := by
      rw [candNormDegree_zero, Units.val_one, adjoin_simple_one_eq_bot,
        IntermediateField.finrank_bot]
    dsimp only [f]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), hdeg10, subIndex_def,
      Nat.gcd_zero_right, Nat.div_one, sq]
  have hsplit :
      (∑ p ∈ (Finset.univ ×ˢ Finset.range n).filter (fun p : Fˣ × ℕ ↦ p ≠ (1, 0)), f p) =
        (∑ p ∈ Finset.univ ×ˢ Finset.range n, f p) - (2 : ℚ) ^ (n ^ 2) := by
    have hsum_add := Finset.sum_filter_add_sum_filter_not
      (Finset.univ ×ˢ Finset.range n) (fun p : Fˣ × ℕ ↦ p ≠ (1, 0)) f
    have hfilter_eq :
        (Finset.univ ×ˢ Finset.range n).filter (fun p : Fˣ × ℕ ↦ ¬ p ≠ (1, 0)) = {(1, 0)} := by
      ext p
      simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem10, h⟩⟩
    rw [hfilter_eq, Finset.sum_singleton, hf10] at hsum_add
    linarith
  rw [hsplit]
  congr 1
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let d := subIndex F r
  let g : (normSubfield F r)ˣ → ℚ := fun z ↦
    if ∃ k < d, z ^ (2 ^ k + 1) = 1 then
      (2 : ℚ) ^ (n * d / Module.finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯)
    else 0
  have hfa : ∀ a : Fˣ, f (a, r) = g (relNormCandUnit a r) := by
    intro a
    dsimp only [f, g, d]
    have hdeg : candNormDegree a r =
        Module.finrank (ZMod 2) (ZMod 2)⟮(relNormCandUnit a r : normSubfield F r)⟯ := by
      rw [candNormDegree_def, coe_relNormCandUnit, relNormCand_def, normSubfield_def, subIndex_def]
    rw [hdeg]
  simp_rw [hfa]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun a : Fˣ ↦ relNormCandUnit a r)
    (t := (Finset.univ : Finset (normSubfield F r)ˣ))
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ z : (normSubfield F r)ˣ,
      (∑ a ∈ Finset.univ.filter (fun a : Fˣ ↦ relNormCandUnit a r = z), g (relNormCandUnit a r)) =
        ((2 ^ n - 1 : ℚ) / (2 ^ d - 1 : ℚ)) * g z := by
    intro z
    have hcongr :
        (∑ a ∈ Finset.univ.filter (fun a : Fˣ ↦ relNormCandUnit a r = z), g (relNormCandUnit a r)) =
          ∑ _a ∈ Finset.univ.filter (fun a : Fˣ ↦ relNormCandUnit a r = z), g z :=
      Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_fiber_relNormCandUnit r z]
  simp_rw [hfib, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun z : (normSubfield F r)ˣ ↦
      Module.finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯)
    (t := d.divisors)
    (fun z _ ↦ Nat.mem_divisors.mpr ⟨finrank_adjoin_normSubfield_dvd r z, (subIndex_pos F r).ne'⟩)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hinner :
      (∑ z ∈ Finset.univ.filter (fun z : (normSubfield F r)ˣ ↦
          Module.finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯ = e), g z) =
        (∑ _z ∈ Finset.univ.filter (fun z : (normSubfield F r)ˣ ↦
            Module.finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯ = e ∧
              ∃ k < d, z ^ (2 ^ k + 1) = 1),
          (2 : ℚ) ^ (n * d / e)) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [g]
    by_cases hdeg : Module.finrank (ZMod 2) (ZMod 2)⟮(z : normSubfield F r)⟯ = e
    · by_cases hcond : ∃ k < d, z ^ (2 ^ k + 1) = 1
      · simp [hdeg, hcond]
      · simp [hdeg, hcond]
    · simp [hdeg]
  rw [hinner, Finset.sum_const, nsmul_eq_mul,
    card_filter_normSubfield_eq_exactDegConjCount r e he]

end RefinedBounds

end Papers.arxiv_2609_13644
