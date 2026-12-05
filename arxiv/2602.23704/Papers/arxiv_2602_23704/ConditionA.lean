module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tauheed, Akhlad Iqbal, Amir Suhail,
   "Interval-Valued Optimization Problems for Strongly LU-E-Invex and Strongly LU-E-Preinvex
   Functions", arXiv:2602.23704v1, https://arxiv.org/abs/2602.23704v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23704.Invexity
public import Papers.arxiv_2602_23704.Preinvexity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Condition A, Degeneracy, and Weak-to-SLUEP Bridges

Formalization of Iqbal--Hussain's Condition A, its degeneracy forcing `S ⊆ {0}` (and hence
vacuity on every nonempty open subset of `ℝ^n` for `n > 0`), the literal Theorem 3.10 bridge,
and two non-vacuous repairs connecting weak generalized invexity to interval-valued
preinvexity from Section 3 of `arXiv:2602.23704v1`, verified under standard Lean axioms.

## Main declarations

- **Condition A, Mohan--Neogy Condition C, and general directional cancellation**:
  - `IsConditionABifun`, `isConditionABifun_def`, `isConditionABifun_iff`,
    `IsConditionABifun.isStronglyEInvexSet`, `IsConditionABifun.surjOn`
  - `IsConditionCBifun`, `isConditionCBifun_def`, `isConditionCBifun_iff`,
    `IsConditionCBifun.isEInvexSet`, `IsConditionCBifun.surjOn`,
    `IsConditionABifun.isConditionCBifun`
  - `IsGeneralCancellationBifun`, `isGeneralCancellationBifun_def`,
    `isGeneralCancellationBifun_iff`, `IsGeneralCancellationBifun.isStronglyEInvexSet`,
    `IsConditionABifun.isGeneralCancellationBifun`
- **Degeneracy of Condition A**:
  - `subsingleton_of_isConditionABifun`, `IsConditionABifun.subsingleton`,
    `not_exists_open_nonempty_isConditionABifun`
- **Weak-to-preinvex bridges and non-vacuous open-domain witnesses**:
  - `theorem3_10_of_conditionA`
  - `isLUEPreinvexOn_of_weaklyEInvexOn_conditionC`,
    `isLUEPreinvexOn_of_weaklySEInvexOn_conditionC`, `example_conditionC_nonvacuous`
  - `isSLUEPreinvexOn_of_weaklySEInvexOn_cancellation`, `example_cancellation_nonvacuous`

## Source correspondence

Read against `main.tex` (`arXiv:2602.23704v1`, lines 1386--1498):

- Condition A (`main.tex` L1386--1401): `IsConditionABifun`,
  `subsingleton_of_isConditionABifun`, `not_exists_open_nonempty_isConditionABifun`.
- Mohan--Neogy Condition C remark (`main.tex` L1406): `IsConditionCBifun`,
  `IsConditionABifun.isConditionCBifun`, `isLUEPreinvexOn_of_weaklyEInvexOn_conditionC`,
  `isLUEPreinvexOn_of_weaklySEInvexOn_conditionC`, `example_conditionC_nonvacuous`.
- Theorem 3.10 (`main.tex` L1411--1498): `theorem3_10_of_conditionA`,
  `IsGeneralCancellationBifun`, `isSLUEPreinvexOn_of_weaklySEInvexOn_cancellation`,
  `example_cancellation_nonvacuous`.

## Formalization notes

- Condition A and Theorem 3.10 (`main.tex` L1386--1498): the stray
  $\alpha \bar{\delta}$ term appearing in both $\Psi$-equations of Condition A forces every
  element $\delta \in \mathcal{S}$ to equal $0$ (`subsingleton_of_isConditionABifun`), so
  Condition A cannot hold on any nonempty open subset of $\mathbb{R}^n$ when $n > 0$
  (`not_exists_open_nonempty_isConditionABifun`), despite the theorem statement assuming
  $\mathcal{S}$ is open. Setting $\alpha = 0$ recovers Mohan--Neogy's Condition C and yields a
  non-vacuous bridge to `IsLUEPreinvexOn` (`IsConditionCBifun`,
  `isLUEPreinvexOn_of_weaklyEInvexOn_conditionC`, `example_conditionC_nonvacuous`); dropping the
  stray $\alpha \bar{\delta}$ term directly in the convex-combination cancellation equation yields
  a non-vacuous general-$\alpha$ bridge to `IsSLUEPreinvexOn` (`IsGeneralCancellationBifun`,
  `isSLUEPreinvexOn_of_weaklySEInvexOn_cancellation`, `example_cancellation_nonvacuous`).
-/

public section

namespace Papers.arxiv_2602_23704

open scoped NonemptyInterval

/-! ### Condition A, Condition C, and directional cancellation bifunctions -/

section ConditionDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Literal Condition A of Iqbal--Hussain for `(E, Ψ)` on `S`: `S` is strongly `E`-invex with
respect to `Ψ`, `E` is surjective on `S`, and for all `ζ, δ ∈ S` and `α, lam ∈ [0, 1]` there
exists `δbar ∈ S` realizing the `E`-preinvex point and both `Ψ`-identities with the `α • δbar`
shift. -/
def IsConditionABifun (E : V → V) (Ψ : V → V → V) (S : Set V) : Prop :=
  IsStronglyEInvexSet E Ψ S ∧ Set.SurjOn E S S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        ∃ δbar ∈ S,
          E δbar = α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ∧
          Ψ (α • δ + E δ) (α • δbar + E δbar) =
            -lam • (α • δbar + Ψ (α • ζ + E ζ) (α • δ + E δ)) ∧
          Ψ (α • ζ + E ζ) (α • δbar + E δbar) =
            (1 - lam) • (α • δbar + Ψ (α • ζ + E ζ) (α • δ + E δ))

theorem isConditionABifun_def (E : V → V) (Ψ : V → V → V) (S : Set V) :
    IsConditionABifun E Ψ S =
      (IsStronglyEInvexSet E Ψ S ∧ Set.SurjOn E S S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            ∃ δbar ∈ S,
              E δbar = α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ∧
              Ψ (α • δ + E δ) (α • δbar + E δbar) =
                -lam • (α • δbar + Ψ (α • ζ + E ζ) (α • δ + E δ)) ∧
              Ψ (α • ζ + E ζ) (α • δbar + E δbar) =
                (1 - lam) • (α • δbar + Ψ (α • ζ + E ζ) (α • δ + E δ))) :=
  (rfl)

@[simp, grind =]
theorem isConditionABifun_iff {E : V → V} {Ψ : V → V → V} {S : Set V} :
    IsConditionABifun E Ψ S ↔
      IsStronglyEInvexSet E Ψ S ∧ Set.SurjOn E S S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            ∃ δbar ∈ S,
              E δbar = α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ∧
              Ψ (α • δ + E δ) (α • δbar + E δbar) =
                -lam • (α • δbar + Ψ (α • ζ + E ζ) (α • δ + E δ)) ∧
              Ψ (α • ζ + E ζ) (α • δbar + E δbar) =
                (1 - lam) • (α • δbar + Ψ (α • ζ + E ζ) (α • δ + E δ)) :=
  Iff.rfl

/-- Extract strong `E`-invexity of `S` from `IsConditionABifun`. -/
theorem IsConditionABifun.isStronglyEInvexSet {E : V → V} {Ψ : V → V → V} {S : Set V}
    (hA : IsConditionABifun E Ψ S) : IsStronglyEInvexSet E Ψ S :=
  hA.1

/-- Extract surjectivity of `E` on `S` from `IsConditionABifun`. -/
theorem IsConditionABifun.surjOn {E : V → V} {Ψ : V → V → V} {S : Set V}
    (hA : IsConditionABifun E Ψ S) : Set.SurjOn E S S :=
  hA.2.1

/-- The `α = 0` specialization of Condition A (Mohan--Neogy Condition C adapted to `E`): `S` is
`E`-invex with respect to `Ψ`, `E` is surjective on `S`, and for all `ζ, δ ∈ S` and `lam ∈ [0, 1]`
there exists `δbar ∈ S` with `E δbar = E δ + lam • Ψ (E ζ) (E δ)`,
`Ψ (E δ) (E δbar) = -lam • Ψ (E ζ) (E δ)`, and `Ψ (E ζ) (E δbar) = (1 - lam) • Ψ (E ζ) (E δ)`. -/
def IsConditionCBifun (E : V → V) (Ψ : V → V → V) (S : Set V) : Prop :=
  IsEInvexSet E Ψ S ∧ Set.SurjOn E S S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
      ∃ δbar ∈ S,
        E δbar = E δ + lam • Ψ (E ζ) (E δ) ∧
        Ψ (E δ) (E δbar) = -lam • Ψ (E ζ) (E δ) ∧
        Ψ (E ζ) (E δbar) = (1 - lam) • Ψ (E ζ) (E δ)

theorem isConditionCBifun_def (E : V → V) (Ψ : V → V → V) (S : Set V) :
    IsConditionCBifun E Ψ S =
      (IsEInvexSet E Ψ S ∧ Set.SurjOn E S S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          ∃ δbar ∈ S,
            E δbar = E δ + lam • Ψ (E ζ) (E δ) ∧
            Ψ (E δ) (E δbar) = -lam • Ψ (E ζ) (E δ) ∧
            Ψ (E ζ) (E δbar) = (1 - lam) • Ψ (E ζ) (E δ)) :=
  (rfl)

@[simp, grind =]
theorem isConditionCBifun_iff {E : V → V} {Ψ : V → V → V} {S : Set V} :
    IsConditionCBifun E Ψ S ↔
      IsEInvexSet E Ψ S ∧ Set.SurjOn E S S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          ∃ δbar ∈ S,
            E δbar = E δ + lam • Ψ (E ζ) (E δ) ∧
            Ψ (E δ) (E δbar) = -lam • Ψ (E ζ) (E δ) ∧
            Ψ (E ζ) (E δbar) = (1 - lam) • Ψ (E ζ) (E δ) :=
  Iff.rfl

/-- Extract `E`-invexity of `S` from `IsConditionCBifun`. -/
theorem IsConditionCBifun.isEInvexSet {E : V → V} {Ψ : V → V → V} {S : Set V}
    (hC : IsConditionCBifun E Ψ S) : IsEInvexSet E Ψ S :=
  hC.1

/-- Extract surjectivity of `E` on `S` from `IsConditionCBifun`. -/
theorem IsConditionCBifun.surjOn {E : V → V} {Ψ : V → V → V} {S : Set V}
    (hC : IsConditionCBifun E Ψ S) : Set.SurjOn E S S :=
  hC.2.1

/-- Condition A implies Mohan--Neogy Condition C upon specializing `α = 0`. -/
theorem IsConditionABifun.isConditionCBifun {E : V → V} {Ψ : V → V → V} {S : Set V}
    (hA : IsConditionABifun E Ψ S) : IsConditionCBifun E Ψ S := by
  refine ⟨hA.1.isEInvexSet, hA.2.1, fun ζ hζ δ hδ lam hlam ↦ ?_⟩
  obtain ⟨δbar, hδbar, hE, h1, h2⟩ := hA.2.2 hζ hδ ⟨le_rfl, zero_le_one⟩ hlam
  refine ⟨δbar, hδbar, ?_, ?_, ?_⟩
  · simpa only [zero_smul, zero_add] using hE
  · simpa only [zero_smul, zero_add] using h1
  · simpa only [zero_smul, zero_add] using h2

/-- Direct directional cancellation condition for general `α ∈ [0, 1]`, dropping the stray
`α • δbar` shift from Condition A and isolating the exact convex-combination cancellation used in
the weak-to-SLUEP bridge. -/
def IsGeneralCancellationBifun (E : V → V) (Ψ : V → V → V) (S : Set V) : Prop :=
  IsStronglyEInvexSet E Ψ S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        ∃ δbar ∈ S,
          E δbar = α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ∧
          lam • Ψ (α • ζ + E ζ) (α • δbar + E δbar) +
            (1 - lam) • Ψ (α • δ + E δ) (α • δbar + E δbar) = 0

theorem isGeneralCancellationBifun_def (E : V → V) (Ψ : V → V → V) (S : Set V) :
    IsGeneralCancellationBifun E Ψ S =
      (IsStronglyEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            ∃ δbar ∈ S,
              E δbar = α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ∧
              lam • Ψ (α • ζ + E ζ) (α • δbar + E δbar) +
                (1 - lam) • Ψ (α • δ + E δ) (α • δbar + E δbar) = 0) :=
  (rfl)

@[simp, grind =]
theorem isGeneralCancellationBifun_iff {E : V → V} {Ψ : V → V → V} {S : Set V} :
    IsGeneralCancellationBifun E Ψ S ↔
      IsStronglyEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            ∃ δbar ∈ S,
              E δbar = α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ∧
              lam • Ψ (α • ζ + E ζ) (α • δbar + E δbar) +
                (1 - lam) • Ψ (α • δ + E δ) (α • δbar + E δbar) = 0 :=
  Iff.rfl

/-- Extract strong `E`-invexity of `S` from `IsGeneralCancellationBifun`. -/
theorem IsGeneralCancellationBifun.isStronglyEInvexSet {E : V → V} {Ψ : V → V → V} {S : Set V}
    (hG : IsGeneralCancellationBifun E Ψ S) : IsStronglyEInvexSet E Ψ S :=
  hG.1

/-- Condition A implies `IsGeneralCancellationBifun`: the two `Ψ`-identities cancel in the convex
combination `lam • · + (1 - lam) • ·`. -/
theorem IsConditionABifun.isGeneralCancellationBifun {E : V → V} {Ψ : V → V → V} {S : Set V}
    (hA : IsConditionABifun E Ψ S) : IsGeneralCancellationBifun E Ψ S := by
  refine ⟨hA.1, fun ζ hζ δ hδ α hα lam hlam ↦ ?_⟩
  obtain ⟨δbar, hδbar, hE, h1, h2⟩ := hA.2.2 hζ hδ hα hlam
  refine ⟨δbar, hδbar, hE, ?_⟩
  rw [h2, h1, smul_smul, smul_smul, ← add_smul]
  have hcoeff : lam * (1 - lam) + (1 - lam) * -lam = 0 := by ring
  rw [hcoeff, zero_smul]

end ConditionDefs

/-! ### Degeneracy of Condition A -/

section Degeneracy

/-- Condition A forces `S ⊆ {0}`: every element `δ ∈ S` satisfies `δ = 0`. -/
theorem subsingleton_of_isConditionABifun {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : V → V} {Ψ : V → V → V} {S : Set V} (hA : IsConditionABifun E Ψ S) :
    ∀ δ ∈ S, δ = 0 := by
  have hdiag : ∀ u ∈ S, Ψ u u = 0 := by
    intro u hu
    obtain ⟨δ, hδ, rfl⟩ := hA.surjOn hu
    obtain ⟨δbar, _, hE, h1, _⟩ :=
      hA.2.2 hδ hδ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
    have hE' : E δbar = E δ := by simpa only [zero_smul, zero_add, add_zero] using hE
    have h1' : Ψ (E δ) (E δbar) = 0 := by simpa only [zero_smul, zero_add, neg_zero] using h1
    rwa [hE'] at h1'
  have hE0 : ∀ δ ∈ S, ∀ α ∈ Set.Ioc (0 : ℝ) 1, E 0 = α • δ + E δ := by
    intro δ hδ α hα
    have hαIcc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
    have hmem : α • δ + E δ ∈ S := by
      simpa only [zero_smul, add_zero] using
        (isStronglyEInvexSet_iff.mp hA.isStronglyEInvexSet) hδ hδ hαIcc ⟨le_rfl, zero_le_one⟩
    obtain ⟨δbar, _, hE, h1, h2⟩ := hA.2.2 hδ hδ hαIcc ⟨le_rfl, zero_le_one⟩
    have hE' : E δbar = α • δ + E δ := by simpa only [zero_smul, add_zero] using hE
    have h1' : Ψ (α • δ + E δ) (α • δbar + E δbar) = 0 := by
      simpa only [neg_zero, zero_smul] using h1
    have h2' : Ψ (α • δ + E δ) (α • δbar + E δbar) =
        α • δbar + Ψ (α • δ + E δ) (α • δ + E δ) := by
      simpa only [sub_zero, one_smul] using h2
    have hsmul : α • δbar = 0 := by
      rw [h1', hdiag (α • δ + E δ) hmem, add_zero] at h2'
      exact h2'.symm
    have hbar0 : δbar = 0 := by
      calc
        δbar = α⁻¹ • (α • δbar) := by rw [smul_smul, inv_mul_cancel₀ hα.1.ne', one_smul]
        _ = 0 := by rw [hsmul, smul_zero]
    rw [← hbar0, hE']
  intro δ hδ
  have h1 : E 0 = (1 : ℝ) • δ + E δ := hE0 δ hδ 1 ⟨zero_lt_one, le_rfl⟩
  have hhalf : E 0 = (1 / 2 : ℝ) • δ + E δ := hE0 δ hδ (1 / 2) ⟨by norm_num, by norm_num⟩
  have hdiff : (1 : ℝ) • δ + E δ = (1 / 2 : ℝ) • δ + E δ := h1.symm.trans hhalf
  have hsmul_eq : (1 : ℝ) • δ = (1 / 2 : ℝ) • δ := add_right_cancel hdiff
  have hhalf_zero : (1 / 2 : ℝ) • δ = 0 := by
    have : (1 - 1 / 2 : ℝ) • δ = 0 := by rw [sub_smul, hsmul_eq, sub_self]
    simpa only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using this
  calc
    δ = (2 : ℝ) • ((1 / 2 : ℝ) • δ) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [hhalf_zero, smul_zero]

/-- In particular, any set satisfying Condition A is a subsingleton. -/
theorem IsConditionABifun.subsingleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : V → V} {Ψ : V → V → V} {S : Set V} (hA : IsConditionABifun E Ψ S) :
    S.Subsingleton := fun x hx y hy ↦ by
  rw [subsingleton_of_isConditionABifun hA x hx, subsingleton_of_isConditionABifun hA y hy]

/-- No nonempty open subset of `ℝ^n` (`n > 0`) can satisfy Condition A. -/
theorem not_exists_open_nonempty_isConditionABifun {n : ℕ} (hn : 0 < n) :
    ¬ ∃ (S : Set (EuclideanSpace ℝ (Fin n)))
      (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      S.Nonempty ∧ IsOpen S ∧ IsConditionABifun E Ψ S := by
  rintro ⟨S, E, Ψ, ⟨x₀, hx₀⟩, hopen, hA⟩
  have hx₀0 : x₀ = 0 := subsingleton_of_isConditionABifun hA x₀ hx₀
  subst hx₀0
  obtain ⟨r, hr0, hrball⟩ := Metric.isOpen_iff.mp hopen 0 hx₀
  let idx : Fin n := ⟨0, hn⟩
  let y : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx (r / 2)
  have hnorm : ‖y‖ = r / 2 := by
    change ‖(PiLp.single 2 idx (r / 2) : EuclideanSpace ℝ (Fin n))‖ = r / 2
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
  have hyball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    linarith
  have hy0 : y = 0 := subsingleton_of_isConditionABifun hA y (hrball hyball)
  have hyidx : y idx = 0 := by rw [hy0]; simp
  have hval : y idx = r / 2 := by simp [y]
  linarith

end Degeneracy

/-! ### Weak-to-SLUEP and weak-to-LUEP bridges -/

section WeakToPreinvexBridges

private lemma domLe_convexCombo_of_cancellation {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {u v y w₁ w₂ : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hcancel : lam • w₁ + (1 - lam) • w₂ = 0)
    (hL₁ : inner ℝ w₁ (gradient (fun x ↦ (h x).fst) y) ≤ (h u).fst - (h y).fst)
    (hU₁ : inner ℝ w₁ (gradient (fun x ↦ (h x).snd) y) ≤ (h u).snd - (h y).snd)
    (hL₂ : inner ℝ w₂ (gradient (fun x ↦ (h x).fst) y) ≤ (h v).fst - (h y).fst)
    (hU₂ : inner ℝ w₂ (gradient (fun x ↦ (h x).snd) y) ≤ (h v).snd - (h y).snd) :
    (h y).domLe ((h u).smulReal lam + (h v).smulReal (1 - lam)) := by
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hzeroL : 0 ≤ lam * ((h u).fst - (h y).fst) +
      (1 - lam) * ((h v).fst - (h y).fst) := by
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hL₁ hlam0)
      (mul_le_mul_of_nonneg_left hL₂ hlam1)
    have hinner : lam * inner ℝ w₁ (gradient (fun x ↦ (h x).fst) y) +
        (1 - lam) * inner ℝ w₂ (gradient (fun x ↦ (h x).fst) y) = 0 := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hcancel,
        inner_zero_left]
    linarith
  have hzeroU : 0 ≤ lam * ((h u).snd - (h y).snd) +
      (1 - lam) * ((h v).snd - (h y).snd) := by
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hU₁ hlam0)
      (mul_le_mul_of_nonneg_left hU₂ hlam1)
    have hinner : lam * inner ℝ w₁ (gradient (fun x ↦ (h x).snd) y) +
        (1 - lam) * inner ℝ w₂ (gradient (fun x ↦ (h x).snd) y) = 0 := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hcancel,
        inner_zero_left]
    linarith
  rw [NonemptyInterval.domLe_iff, NonemptyInterval.fst_add, NonemptyInterval.snd_add,
    NonemptyInterval.fst_smulReal_of_nonneg hlam0,
    NonemptyInterval.snd_smulReal_of_nonneg hlam0,
    NonemptyInterval.fst_smulReal_of_nonneg hlam1,
    NonemptyInterval.snd_smulReal_of_nonneg hlam1]
  exact ⟨by linarith, by linarith⟩

/-- Repaired general-`α` bridge: every weakly strongly `E`-invex interval function whose
bifunction satisfies `IsGeneralCancellationBifun` on `S` is strongly LU-`E`-preinvex on `S`. -/
theorem isSLUEPreinvexOn_of_weaklySEInvexOn_cancellation {n : ℕ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hw : IsWeaklySEInvexOn E Ψ S h) (hG : IsGeneralCancellationBifun E Ψ S) :
    IsSLUEPreinvexOn E Ψ S h := by
  rw [isSLUEPreinvexOn_iff]
  have hw' := isWeaklySEInvexOn_iff.mp hw
  refine ⟨hw'.1, fun ζ hζ δ hδ α hα lam hlam ↦ ?_⟩
  obtain ⟨δbar, hδbar, hE, hcancel⟩ := hG.2 hζ hδ hα hlam
  rw [← hE]
  have h1 := hw'.2.2 hζ hδbar hα
  have h2 := hw'.2.2 hδ hδbar hα
  exact domLe_convexCombo_of_cancellation hlam hcancel h1.1 h1.2 h2.1 h2.2

/-- Literal unnumbered bridge theorem (`main.tex` L1411--1498): if `h` is weakly strongly
`E`-invex on `S` and `(E, Ψ)` satisfies Condition A on `S`, then `h` is strongly
LU-`E`-preinvex on `S`. -/
theorem theorem3_10_of_conditionA {n : ℕ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hw : IsWeaklySEInvexOn E Ψ S h) (hA : IsConditionABifun E Ψ S) :
    IsSLUEPreinvexOn E Ψ S h :=
  isSLUEPreinvexOn_of_weaklySEInvexOn_cancellation hw hA.isGeneralCancellationBifun

/-- Repaired `α = 0` bridge (Mohan--Neogy Condition C): every weakly `E`-invex interval function
whose `(E, Ψ)` satisfies `IsConditionCBifun` on `S` is LU-`E`-preinvex on `S`. -/
theorem isLUEPreinvexOn_of_weaklyEInvexOn_conditionC {n : ℕ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hw : IsWeaklyEInvexOn E Ψ S h) (hC : IsConditionCBifun E Ψ S) :
    IsLUEPreinvexOn E Ψ S h := by
  rw [isLUEPreinvexOn_iff]
  have hw' := isWeaklyEInvexOn_iff.mp hw
  refine ⟨hw'.1, fun ζ hζ δ hδ lam hlam ↦ ?_⟩
  obtain ⟨δbar, hδbar, hE, h1, h2⟩ := hC.2.2 hζ hδ hlam
  have hcancel :
      lam • Ψ (E ζ) (E δbar) + (1 - lam) • Ψ (E δ) (E δbar) = 0 := by
    rw [h2, h1, smul_smul, smul_smul, ← add_smul]
    have hcoeff : lam * (1 - lam) + (1 - lam) * -lam = 0 := by ring
    rw [hcoeff, zero_smul]
  rw [← hE]
  have hineq1 := hw'.2.2 hζ hδbar
  have hineq2 := hw'.2.2 hδ hδbar
  exact domLe_convexCombo_of_cancellation hlam hcancel hineq1.1 hineq1.2 hineq2.1 hineq2.2

/-- Corollary: every weakly strongly `E`-invex interval function whose `(E, Ψ)` satisfies
`IsConditionCBifun` on `S` is LU-`E`-preinvex on `S`. -/
theorem isLUEPreinvexOn_of_weaklySEInvexOn_conditionC {n : ℕ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hw : IsWeaklySEInvexOn E Ψ S h) (hC : IsConditionCBifun E Ψ S) :
    IsLUEPreinvexOn E Ψ S h :=
  isLUEPreinvexOn_of_weaklyEInvexOn_conditionC hw.isWeaklyEInvexOn hC

end WeakToPreinvexBridges

/-! ### Non-vacuous open-domain witnesses for the repaired bridges -/

section NonvacuousWitnesses

/-- Non-vacuous `n`-dimensional open-domain witness for Mohan--Neogy Condition C on
`Set.univ : Set (EuclideanSpace ℝ (Fin n))`: `E = id`, `Ψ u v = u - v`, and
`h x = [‖x‖^2, 2 * ‖x‖^2 + 1]` simultaneously satisfy `IsWeaklyEInvexOn`, `IsConditionCBifun`,
and `IsLUEPreinvexOn`. -/
theorem example_conditionC_nonvacuous (n : ℕ) :
    let E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := id
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun u v ↦ u - v
    let h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ := fun x ↦
      ⟨(‖x‖ ^ 2, 2 * ‖x‖ ^ 2 + 1), by nlinarith [sq_nonneg ‖x‖]⟩
    IsWeaklyEInvexOn E Ψ Set.univ h ∧ IsConditionCBifun E Ψ Set.univ ∧
      IsLUEPreinvexOn E Ψ Set.univ h := by
  intro E Ψ h
  have hgradL : ∀ x : EuclideanSpace ℝ (Fin n),
      HasGradientAt (fun z ↦ (h z).fst) ((2 : ℝ) • x) x := fun x ↦ by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) _ x
    refine (hasFDerivAt_id x).norm_sq.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hgradU : ∀ x : EuclideanSpace ℝ (Fin n),
      HasGradientAt (fun z ↦ (h z).snd) ((4 : ℝ) • x) x := fun x ↦ by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ 2 * ‖z‖ ^ 2 + 1) _ x
    refine (((hasFDerivAt_id x).norm_sq.const_mul (2 : ℝ)).add_const (1 : ℝ)).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    ring
  have hw : IsWeaklyEInvexOn E Ψ Set.univ h := by
    rw [isWeaklyEInvexOn_iff]
    refine ⟨isStronglyEInvexSet_univ.isEInvexSet, fun ζ _ ↦ ?_, fun ζ _ δ _ ↦ ?_⟩
    · exact NonemptyInterval.isWeaklyDifferentiableAt_iff.mpr
        ⟨(hgradL (E ζ)).differentiableAt, (hgradU (E ζ)).differentiableAt⟩
    · rw [(hgradL (E δ)).gradient, (hgradU (E δ)).gradient]
      dsimp [E, Ψ, h]
      rw [real_inner_smul_right, real_inner_smul_right, inner_sub_left,
        real_inner_self_eq_norm_sq]
      have hsq : 0 ≤ ‖ζ - δ‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq
      constructor <;> linarith
  have hC : IsConditionCBifun E Ψ Set.univ := by
    refine ⟨isStronglyEInvexSet_univ.isEInvexSet, Set.surjOn_id Set.univ,
      fun ζ _ δ _ lam _ ↦ ?_⟩
    refine ⟨δ + lam • (ζ - δ), trivial, rfl, ?_, ?_⟩
    · dsimp [E, Ψ]; rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
    · dsimp [E, Ψ]; module
  exact ⟨hw, hC, isLUEPreinvexOn_of_weaklyEInvexOn_conditionC hw hC⟩

/-- Non-vacuous `n`-dimensional open-domain witness for `IsGeneralCancellationBifun` on
`Set.univ : Set (EuclideanSpace ℝ (Fin n))`, showing that dropping the stray `α • δbar` shift
restores satisfiability on open domains for every `n : ℕ`. -/
theorem example_cancellation_nonvacuous (n : ℕ) :
    let E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := id
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun _ _ ↦ 0
    let h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ := fun _ ↦
      ⟨(0, 1), by norm_num⟩
    IsWeaklySEInvexOn E Ψ Set.univ h ∧ IsGeneralCancellationBifun E Ψ Set.univ ∧
      IsSLUEPreinvexOn E Ψ Set.univ h := by
  intro E Ψ h
  have hw : IsWeaklySEInvexOn E Ψ Set.univ h := by
    rw [isWeaklySEInvexOn_iff]
    refine ⟨isStronglyEInvexSet_univ, fun ζ _ ↦ ?_, fun ζ _ δ _ α _ ↦ ?_⟩
    · exact NonemptyInterval.isWeaklyDifferentiableAt_iff.mpr
        ⟨differentiableAt_const _, differentiableAt_const _⟩
    · dsimp [Ψ, h]; simp
  have hG : IsGeneralCancellationBifun E Ψ Set.univ := by
    refine ⟨isStronglyEInvexSet_univ, fun ζ _ δ _ α _ lam _ ↦ ?_⟩
    refine ⟨α • δ + E δ, trivial, ?_, ?_⟩
    · dsimp [E, Ψ]; simp
    · dsimp [Ψ]; simp
  exact ⟨hw, hG, isSLUEPreinvexOn_of_weaklySEInvexOn_cancellation hw hG⟩

end NonvacuousWitnesses

end Papers.arxiv_2602_23704
