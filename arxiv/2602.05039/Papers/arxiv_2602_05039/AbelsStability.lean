module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Complex.Basic
public import Papers.arxiv_2602_05039.AbelsGroup
public import Papers.arxiv_2602_05039.AbelsGroupProperties
public import Papers.arxiv_2602_05039.Defs
public import Papers.arxiv_2602_05039.GroupAlgebraStability
public import Papers.arxiv_2602_05039.SoficGroupApprox
public import Papers.arxiv_2602_05039.WeakStability

import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abels' Group Algebra: Weakly Stable but Not Rank Stable (`subsec:abels`)

This module formalizes Subsection 6.1 (`\label{subsec:abels}`, lines 882–908) and the concluding
example referenced in the introduction (lines 161–164) of Benjamin Bachner,
*Linear sofic representations of amenable algebras* (`arXiv:2602.05039v3`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weak stability of `MonoidAlgebra K (AbelsGroup p)`**
   (`isWeaklyStable_monoidAlgebra_abelsGroup`,
   `isWeaklyStable_monoidAlgebra_abelsGroup_of_adjoin`):
   since `AbelsGroup p` is a finitely generated solvable amenable residually finite group and
   `MonoidAlgebra K (AbelsGroup p)` is a domain for every field `K` and prime `p`, the group
   algebra `MonoidAlgebra K (AbelsGroup p)` is weakly stable over every field `K`.
2. **Failure of rank stability (`not_isRankStableOn_abelsGroup`,
   `not_isRankStable_monoidAlgebra_abelsGroup`, `not_isRankStable_complex_abelsGroup`)**:
   pulling back a sequential sofic representation of the non-residually-finite quotient
   `AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)` produces a unital asymptotic homomorphism
   `φ k : MonoidAlgebra K (AbelsGroup p) →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K` sending
   `of (abelsCenterOne p)` to `1` while keeping `(φ k (of (abelsCenterInvP p)) - 1).normRank ≥ 1/3`
   asymptotically, whereas any true representation `ψ k` satisfies
   `(ψ k (of (abelsCenterInvP p)) - ψ k 1).rank ≤ (ψ k (of (abelsCenterOne p)) - ψ k 1).rank`
   via Mal'cev residual finiteness (`rank_abelsCenterInvP_sub_one_le`). Hence
   `MonoidAlgebra K (AbelsGroup p)` is not rank stable for any field `K` (and in particular for
   `K = ℂ`, resolving the Subsection 6.1 example).

## Main declarations

- `Papers.«arxiv-2602.05039».isWeaklyStable_monoidAlgebra_abelsGroup_of_adjoin`,
  `Papers.«arxiv-2602.05039».isWeaklyStable_monoidAlgebra_abelsGroup`
- `Papers.«arxiv-2602.05039».not_isRankStableOn_abelsGroup`,
  `Papers.«arxiv-2602.05039».not_isRankStable_monoidAlgebra_abelsGroup`,
  `Papers.«arxiv-2602.05039».not_isRankStable_complex_abelsGroup`,
  `Papers.«arxiv-2602.05039».exists_weaklyStable_not_isRankStable_complex`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`:
- Introduction (lines 161–164) and Subsection 6.1 (`\label{subsec:abels}`, lines 882–908):
  `isWeaklyStable_monoidAlgebra_abelsGroup`, `isWeaklyStable_monoidAlgebra_abelsGroup_of_adjoin`,
  `not_isRankStableOn_abelsGroup`, `not_isRankStable_monoidAlgebra_abelsGroup`,
  `not_isRankStable_complex_abelsGroup`, `exists_weaklyStable_not_isRankStable_complex`.
-/

public section

namespace Papers.arxiv_2602_05039

open Matrix

/-! ### 1. Weak Stability of `MonoidAlgebra K (AbelsGroup p)` -/

section AbelsWeakStability

/-- For every field `K` and prime `p`, the group algebra `MonoidAlgebra K (AbelsGroup p)` is
weakly stable with respect to any finite `K`-algebra generating set `S`. -/
theorem isWeaklyStable_monoidAlgebra_abelsGroup_of_adjoin
    (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    {S : Finset (MonoidAlgebra K (AbelsGroup p))}
    (hS : Algebra.adjoin K (S : Set (MonoidAlgebra K (AbelsGroup p))) = ⊤) :
    IsWeaklyStable K S := by
  let _ : TopologicalSpace (AbelsGroup p) := ⊥
  have _ : DiscreteTopology (AbelsGroup p) := discreteTopology_bot (AbelsGroup p)
  have _ : TauCeti.Amenable (AbelsGroup p) := amenable_abelsGroup p
  exact (isWeaklyStable_monoidAlgebra_iff_residuallyFinite K hS).mpr inferInstance

/-- For every field `K` and prime `p`, `MonoidAlgebra K (AbelsGroup p)` is weakly stable with
respect to its canonical finite generating set `abelsGenFinset K p`. -/
theorem isWeaklyStable_monoidAlgebra_abelsGroup
    (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    IsWeaklyStable K (abelsGenFinset K p) :=
  isWeaklyStable_monoidAlgebra_abelsGroup_of_adjoin K p (adjoin_abelsGenFinset_eq_top K p)

end AbelsWeakStability

/-! ### 2. Failure of Rank Stability for `MonoidAlgebra K (AbelsGroup p)` -/

section AbelsNotRankStable

private lemma isUnitalAsymptoticHom_permLinearExtension_quot
    (K : Type*) [Field K] {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]
    [DecidableEq (Γ ⧸ N)] {n : ℕ → ℕ} (σ : ∀ k, Γ ⧸ N → Equiv.Perm (Fin (n k)))
    (hσ : IsSoficApproxSeq σ) :
    let q : Γ →* Γ ⧸ N := QuotientGroup.mk' N
    let τ : ∀ k, Γ → Equiv.Perm (Fin (n k)) := fun k g ↦ if q g = 1 then 1 else σ k (q g)
    IsUnitalAsymptoticHom n (fun k ↦ permLinearExtension K (τ k)) := by
  classical
  intro q τ
  rw [isUnitalAsymptoticHom_iff, isAsymptoticHom_iff]
  refine ⟨?_, fun a b ↦ ?_⟩
  · have hconst : ∀ k, permLinearExtension K (τ k) 1 - 1 = 0 := fun k ↦ by
      rw [MonoidAlgebra.one_def, ← MonoidAlgebra.of_apply, permLinearExtension_of]
      have hτ1 : τ k 1 = 1 := by simp [τ]
      rw [hτ1, permRepMatrix_one, sub_self]
    refine tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [hconst k, Matrix.normRank_zero]
  · let P : Finset (Γ × Γ) := a.coeff.support ×ˢ b.coeff.support
    have hmul_expand : ∀ k,
        permLinearExtension K (τ k) (a * b) -
          permLinearExtension K (τ k) a * permLinearExtension K (τ k) b =
        ∑ p ∈ P, (a.coeff p.1 * b.coeff p.2) •
          (permRepMatrix K (τ k (p.1 * p.2)) -
            permRepMatrix K (τ k p.1 * τ k p.2)) := by
      intro k
      have ha_eq : a = ∑ g ∈ a.coeff.support, MonoidAlgebra.single g (a.coeff g) := by
        simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single a).symm
      have hb_eq : b = ∑ h ∈ b.coeff.support, MonoidAlgebra.single h (b.coeff h) := by
        simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single b).symm
      conv_lhs =>
        rw [ha_eq, hb_eq, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_sum, Matrix.mul_sum, MonoidAlgebra.single_mul_single,
        permLinearExtension_single, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← permRepMatrix_mul]
      rw [← Finset.sum_sub_distrib]
      symm
      dsimp only [P]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [smul_sub, Finset.sum_sub_distrib]
    have hsum_norm : ∀ (k : ℕ) (s : Finset (Γ × Γ))
        (M : Γ × Γ → Matrix (Fin (n k)) (Fin (n k)) K),
        (∑ p ∈ s, M p).normRank ≤ ∑ p ∈ s, (M p).normRank := by
      intro k s M
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        rw [Finset.sum_insert hp, Finset.sum_insert hp]
        exact (Matrix.normRank_add_le _ _).trans (add_le_add_right ih _)
    have hbound : ∀ k,
        (permLinearExtension K (τ k) (a * b) -
          permLinearExtension K (τ k) a * permLinearExtension K (τ k) b).normRank ≤
        ∑ p ∈ P, (τ k (p.1 * p.2)).normHammingDist (τ k p.1 * τ k p.2) := fun k ↦ by
      rw [hmul_expand k]
      refine (hsum_norm k P _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      refine (Matrix.normRank_smul_le _ _).trans ?_
      exact normRank_permRepMatrix_sub_le K _ _
    have hterm_tend : ∀ g h : Γ,
        Filter.Tendsto (fun k ↦ (τ k (g * h)).normHammingDist (τ k g * τ k h))
          Filter.atTop (nhds 0) := by
      intro g h
      have hsub : ∀ k, (τ k (g * h)).normHammingDist (τ k g * τ k h) ≤
          (σ k (q (g * h))).normHammingDist (σ k (q g) * σ k (q h)) +
            ((σ k 1).normHammingDist 1) * 3 := by
        intro k
        have htri := Equiv.Perm.normHammingDist_triangle (τ k (g * h))
          (σ k (q (g * h))) (τ k g * τ k h)
        have htri2 := Equiv.Perm.normHammingDist_triangle (σ k (q (g * h)))
          (σ k (q g) * σ k (q h)) (τ k g * τ k h)
        have h1 : (τ k (g * h)).normHammingDist (σ k (q (g * h))) ≤
            (σ k 1).normHammingDist 1 := by
          by_cases hgh1 : q (g * h) = 1
          · simp [τ, hgh1, Equiv.Perm.normHammingDist_comm]
          · simp only [τ, ite_eq_right hgh1, Equiv.Perm.normHammingDist_self]
            exact Equiv.Perm.normHammingDist_nonneg _ _
        have h2 : (σ k (q g) * σ k (q h)).normHammingDist (τ k g * τ k h) ≤
            (σ k 1).normHammingDist 1 + (σ k 1).normHammingDist 1 := by
          have htri_m := Equiv.Perm.normHammingDist_triangle (σ k (q g) * σ k (q h))
            (τ k g * σ k (q h)) (τ k g * τ k h)
          have hl : (σ k (q g) * σ k (q h)).normHammingDist (τ k g * σ k (q h)) ≤
              (σ k 1).normHammingDist 1 := by
            rw [Equiv.Perm.normHammingDist_mul_right]
            by_cases hg1 : q g = 1
            · simp [τ, hg1]
            · simp only [τ, ite_eq_right hg1, Equiv.Perm.normHammingDist_self]
              exact Equiv.Perm.normHammingDist_nonneg _ _
          have hr : (τ k g * σ k (q h)).normHammingDist (τ k g * τ k h) ≤
              (σ k 1).normHammingDist 1 := by
            rw [Equiv.Perm.normHammingDist_mul_left]
            by_cases hh1 : q h = 1
            · simp [τ, hh1]
            · simp only [τ, ite_eq_right hh1, Equiv.Perm.normHammingDist_self]
              exact Equiv.Perm.normHammingDist_nonneg _ _
          linarith
        linarith
      have hmul_zero : Filter.Tendsto
          (fun k ↦ (σ k (q (g * h))).normHammingDist (σ k (q g) * σ k (q h)))
          Filter.atTop (nhds 0) := by
        have hfun :
            (fun k ↦ (σ k (q (g * h))).normHammingDist (σ k (q g) * σ k (q h))) =
            (fun k ↦ (σ k (q g) * σ k (q h)).normHammingDist (σ k (q g * q h))) :=
          funext fun k ↦ by rw [map_mul, Equiv.Perm.normHammingDist_comm]
        rw [hfun]
        exact hσ.tendsto_normHammingDist_mul (q g) (q h)
      have h1_zero : Filter.Tendsto (fun k ↦ (σ k 1).normHammingDist 1) Filter.atTop (nhds 0) := by
        have hbound1 : ∀ k, (σ k 1).normHammingDist 1 ≤
            (σ k 1 * σ k 1).normHammingDist (σ k (1 * 1)) := fun k ↦ by
          have h := Equiv.Perm.normHammingDist_mul_right (σ k 1) 1 (σ k 1)
          rw [one_mul] at h ⊢
          exact h.symm.le
        exact squeeze_zero (fun k ↦ Equiv.Perm.normHammingDist_nonneg _ _) hbound1
          (hσ.tendsto_normHammingDist_mul 1 1)
      exact squeeze_zero (fun k ↦ Equiv.Perm.normHammingDist_nonneg _ _) hsub
        (by simpa using hmul_zero.add (h1_zero.mul_const 3))
    have hsum_tend : Filter.Tendsto
        (fun k ↦ ∑ p ∈ P, (τ k (p.1 * p.2)).normHammingDist (τ k p.1 * τ k p.2))
        Filter.atTop (nhds 0) := by
      clear hmul_expand hsum_norm hbound
      induction P using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        simp_rw [Finset.sum_insert hp]
        simpa using (hterm_tend p.1 p.2).add ih
    exact squeeze_zero (fun k ↦ Matrix.normRank_nonneg _) hbound hsum_tend

/-- For every field `K` and prime `p`, `MonoidAlgebra K (AbelsGroup p)` is not rank stable even
when restricted to unital asymptotic homomorphisms evaluated on `abelsGenFinset K p`. -/
theorem not_isRankStableOn_abelsGroup
    (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    ¬ IsRankStableOn K (abelsGenFinset K p) := by
  intro hRS
  let z : AbelsGroup p := abelsCenterOne p
  let z₁ : AbelsGroup p := abelsCenterInvP p
  let N : Subgroup (AbelsGroup p) := Subgroup.zpowers z
  let Q := AbelsGroup p ⧸ N
  let q : AbelsGroup p →* Q := QuotientGroup.mk' N
  have _ : Countable (AbelsGroup p) := Group.FG.countable (AbelsGroup p)
  have _ : Countable Q := (QuotientGroup.mk_surjective (s := N)).countable
  obtain ⟨n, σ, hσ⟩ := IsSoficApproxSeq.exists_of_isSofic (Γ := Q)
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  let τ : ∀ k, AbelsGroup p → Equiv.Perm (Fin (n k)) :=
    fun k g ↦ if q g = 1 then 1 else σ k (q g)
  let φ : ∀ k, MonoidAlgebra K (AbelsGroup p) →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K :=
    fun k ↦ permLinearExtension K (τ k)
  have hφ : IsUnitalAsymptoticHom n φ :=
    isUnitalAsymptoticHom_permLinearExtension_quot K N σ hσ
  obtain ⟨ψ, hψ⟩ :=
    isRankStableOn_forall_of_one_mem (adjoin_abelsGenFinset_eq_top K p)
      (one_mem_abelsGenFinset K p) hRS φ hφ
  have hqz : q z = 1 :=
    (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)
  have hqz₁ : q z₁ ≠ 1 := fun h1 ↦
    abelsCenterInvP_not_mem_zpowers p ((QuotientGroup.eq_one_iff z₁).mp h1)
  have hφ_z : ∀ k, φ k (MonoidAlgebra.of K (AbelsGroup p) z) = 1 := fun k ↦ by
    simp [φ, τ, hqz]
  have hφ_1 : ∀ k, φ k 1 = 1 := fun k ↦ by
    rw [MonoidAlgebra.one_def, ← MonoidAlgebra.of_apply, permLinearExtension_of]
    simp [τ]
  have hψ_rank_le : ∀ k,
      (ψ k (MonoidAlgebra.of K (AbelsGroup p) z₁) - ψ k 1).normRank ≤
        (ψ k (MonoidAlgebra.of K (AbelsGroup p) z) - ψ k 1).normRank := fun k ↦ by
    let ρ := nonUnitalGroupRepToGL (ψ k)
    have hmal := rank_abelsCenterInvP_sub_one_le ρ
    rw [rank_nonUnitalGroupRepToGL_sub_one_eq, rank_nonUnitalGroupRepToGL_sub_one_eq] at hmal
    rw [Matrix.normRank_def, Matrix.normRank_def]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmal) (Nat.cast_nonneg (n k))
  have hψ_z_1 : Filter.Tendsto
      (fun k ↦ (ψ k (MonoidAlgebra.of K (AbelsGroup p) z) - ψ k 1).normRank)
      Filter.atTop (nhds 0) := by
    have hbound : ∀ k,
        (ψ k (MonoidAlgebra.of K (AbelsGroup p) z) - ψ k 1).normRank ≤
          (φ k (MonoidAlgebra.of K (AbelsGroup p) z) -
            ψ k (MonoidAlgebra.of K (AbelsGroup p) z)).normRank +
          (φ k 1 - ψ k 1).normRank := fun k ↦ by
      have hid : ψ k (MonoidAlgebra.of K (AbelsGroup p) z) - ψ k 1 =
          -(φ k (MonoidAlgebra.of K (AbelsGroup p) z) -
            ψ k (MonoidAlgebra.of K (AbelsGroup p) z)) + (φ k 1 - ψ k 1) := by
        rw [hφ_z k, hφ_1 k]; abel
      rw [hid]
      exact (Matrix.normRank_add_le _ _).trans (by rw [Matrix.normRank_neg])
    exact squeeze_zero (fun k ↦ Matrix.normRank_nonneg _) hbound
      (by simpa using (hψ (MonoidAlgebra.of K (AbelsGroup p) z)).add (hψ 1))
  have hψ_z₁_0 : Filter.Tendsto
      (fun k ↦ (ψ k (MonoidAlgebra.of K (AbelsGroup p) z₁) - ψ k 1).normRank)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun k ↦ Matrix.normRank_nonneg _) hψ_rank_le hψ_z_1
  have hφ_z₁_0 : Filter.Tendsto
      (fun k ↦ (φ k (MonoidAlgebra.of K (AbelsGroup p) z₁) - 1).normRank)
      Filter.atTop (nhds 0) := by
    have hbound : ∀ k,
        (φ k (MonoidAlgebra.of K (AbelsGroup p) z₁) - 1).normRank ≤
          (φ k (MonoidAlgebra.of K (AbelsGroup p) z₁) -
            ψ k (MonoidAlgebra.of K (AbelsGroup p) z₁)).normRank +
          (ψ k (MonoidAlgebra.of K (AbelsGroup p) z₁) - ψ k 1).normRank +
          (φ k 1 - ψ k 1).normRank := fun k ↦ by
      have hid : φ k (MonoidAlgebra.of K (AbelsGroup p) z₁) - 1 =
          (φ k (MonoidAlgebra.of K (AbelsGroup p) z₁) -
            ψ k (MonoidAlgebra.of K (AbelsGroup p) z₁)) +
          (ψ k (MonoidAlgebra.of K (AbelsGroup p) z₁) - ψ k 1) - (φ k 1 - ψ k 1) := by
        rw [hφ_1 k]; abel
      rw [hid]
      exact (Matrix.normRank_sub_le _ _).trans
        (add_le_add (Matrix.normRank_add_le _ _) le_rfl)
    exact squeeze_zero (fun k ↦ Matrix.normRank_nonneg _) hbound
      (by simpa using ((hψ (MonoidAlgebra.of K (AbelsGroup p) z₁)).add hψ_z₁_0).add (hψ 1))
  have hφ_z₁_ge : ∀ k, (1 - (σ k (q z₁)).permTrace) / 3 ≤
      (φ k (MonoidAlgebra.of K (AbelsGroup p) z₁) - 1).normRank := fun k ↦ by
    have hτ : φ k (MonoidAlgebra.of K (AbelsGroup p) z₁) = permRepMatrix K (σ k (q z₁)) := by
      simp [φ, τ, hqz₁]
    rw [hτ]
    exact normRank_permRepMatrix_sub_one_ge K (σ k (q z₁))
  have hthird : Filter.Tendsto (fun k ↦ (1 - (σ k (q z₁)).permTrace) / 3)
      Filter.atTop (nhds ((1 - 0) / 3)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hσ.tendsto_permTrace_zero hqz₁)).div_const 3
  have hle : (1 - 0 : ℝ) / 3 ≤ 0 := le_of_tendsto_of_tendsto hthird hφ_z₁_0
    (Filter.Eventually.of_forall hφ_z₁_ge)
  linarith

/-- For every field `K` and prime `p`, the group algebra `MonoidAlgebra K (AbelsGroup p)` is not
rank stable (`¬ IsRankStable K (MonoidAlgebra K (AbelsGroup p))`). -/
theorem not_isRankStable_monoidAlgebra_abelsGroup
    (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    ¬ IsRankStable K (MonoidAlgebra K (AbelsGroup p)) :=
  fun h ↦ not_isRankStableOn_abelsGroup K p (h.isRankStableOn (abelsGenFinset K p))

/-- Explicit specialization to `K = ℂ` (`\label{subsec:abels}`, TeX lines 904–907):
for every prime `p`, `MonoidAlgebra ℂ (AbelsGroup p)` is weakly stable (on `abelsGenFinset ℂ p`)
but not rank stable. -/
theorem not_isRankStable_complex_abelsGroup (p : ℕ) [Fact p.Prime] :
    IsWeaklyStable ℂ (abelsGenFinset ℂ p) ∧
      ¬ IsRankStable ℂ (MonoidAlgebra ℂ (AbelsGroup p)) :=
  ⟨isWeaklyStable_monoidAlgebra_abelsGroup ℂ p,
    not_isRankStable_monoidAlgebra_abelsGroup ℂ p⟩

/-- Existence of a finitely generated amenable `ℂ`-algebra without zero divisors (`ℂ[A_2]`) that
is weakly stable with respect to a finite generating set `S` containing `1`, yet not rank stable
(TeX lines 161–164 and Subsection 6.1 lines 882–908). -/
theorem exists_weaklyStable_not_isRankStable_complex :
    ∃ (A : Type) (_ : Ring A) (_ : IsDomain A) (_ : Algebra ℂ A) (S : Finset A),
      Algebra.adjoin ℂ (S : Set A) = ⊤ ∧ (1 : A) ∈ S ∧
      IsAmenableAlgebra ℂ A ∧ IsWeaklyStable ℂ S ∧ ¬ IsRankStable ℂ A :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨MonoidAlgebra ℂ (AbelsGroup 2), inferInstance, inferInstance, inferInstance,
    abelsGenFinset ℂ 2, adjoin_abelsGenFinset_eq_top ℂ 2, one_mem_abelsGenFinset ℂ 2,
    isAmenableAlgebra_monoidAlgebra_abelsGroup ℂ 2,
    isWeaklyStable_monoidAlgebra_abelsGroup ℂ 2,
    not_isRankStable_monoidAlgebra_abelsGroup ℂ 2⟩

end AbelsNotRankStable

end Papers.arxiv_2602_05039
