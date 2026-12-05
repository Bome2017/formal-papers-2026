module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
import Mathlib.Tactic.Abel

/-!
# $\delta$-Derivations and Lie Subalgebras of $\mathrm{Der}_\delta(A)$

Formalization of the $\delta$-derivation Lie subalgebra results in Remark 2.9 (L243–261) of
Zeyu Hao and Liangyun Chen, *Local derivations is a Lie algebra* (`arXiv:2609.09198`, Israel J.
Math., 2026):
- the commutator inclusion
  $[\mathrm{Der}_{\delta_1}(A), \mathrm{Der}_{\delta_2}(A)] \subseteq
  \mathrm{Der}_{\delta_1 \delta_2}(A)$;
- the Lie subalgebras $\mathrm{Der}(A) + \mathrm{Der}_{-1}(A)$ and
  $\sum_{\delta \in R} \mathrm{Der}_\delta(A)$ under the commutator bracket.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_09198.lie_mem_deltaDerivationSubmodule_mul`
- `Papers.arxiv_2609_09198.lieTriple_mem_antiDerivationSubmodule`
- `Papers.arxiv_2609_09198.derAddAntiDerLieSubalgebra`
- `Papers.arxiv_2609_09198.toSubmodule_derAddAntiDerLieSubalgebra`
- `Papers.arxiv_2609_09198.derAddAntiDerLieSubalgebra_toSubmodule_eq_sup_derivationLieAlgebra`
- `Papers.arxiv_2609_09198.sumDeltaDerLieSubalgebra`
- `Papers.arxiv_2609_09198.toSubmodule_sumDeltaDerLieSubalgebra`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Remark 2.9 (unlabeled `\begin{rem}`, Section 2.2, L243–257) —
    `lie_mem_deltaDerivationSubmodule_mul`, `lieTriple_mem_antiDerivationSubmodule`,
    `derAddAntiDerLieSubalgebra`, `sumDeltaDerLieSubalgebra`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. $\delta$-derivations and commutator Lie subalgebras -/

section DeltaDerivations

/-- The commutator of a $\delta_1$-derivation and a $\delta_2$-derivation is a
$(\delta_1 \delta_2)$-derivation:
$[\mathrm{Der}_{\delta_1}(A), \mathrm{Der}_{\delta_2}(A)] \subseteq
\mathrm{Der}_{\delta_1 \delta_2}(A)$. -/
theorem lie_mem_deltaDerivationSubmodule_mul {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {δ₁ δ₂ : R}
    {D₁ D₂ : Module.End R A}
    (h₁ : D₁ ∈ NonAssocRing.deltaDerivationSubmodule R A δ₁)
    (h₂ : D₂ ∈ NonAssocRing.deltaDerivationSubmodule R A δ₂) :
    ⁅D₁, D₂⁆ ∈ NonAssocRing.deltaDerivationSubmodule R A (δ₁ * δ₂) := by
  rw [NonAssocRing.mem_deltaDerivationSubmodule_iff, NonAssocRing.isDeltaDerivation_iff] at h₁ h₂ ⊢
  intro x y
  change D₁ (D₂ (x * y)) - D₂ (D₁ (x * y)) =
    (δ₁ * δ₂) • ((D₁ (D₂ x) - D₂ (D₁ x)) * y + x * (D₁ (D₂ y) - D₂ (D₁ y)))
  have h12 : D₁ (D₂ (x * y)) =
      (δ₁ * δ₂) • (D₁ (D₂ x) * y + D₂ x * D₁ y + (D₁ x * D₂ y + x * D₁ (D₂ y))) := by
    rw [h₂ x y, map_smul, map_add, h₁ (D₂ x) y, h₁ x (D₂ y), ← smul_add, smul_smul, mul_comm]
  have h21 : D₂ (D₁ (x * y)) =
      (δ₁ * δ₂) • (D₂ (D₁ x) * y + D₁ x * D₂ y + (D₂ x * D₁ y + x * D₂ (D₁ y))) := by
    rw [h₁ x y, map_smul, map_add, h₂ (D₁ x) y, h₂ x (D₁ y), ← smul_add, smul_smul]
  rw [h12, h21, ← smul_sub]
  congr 1
  rw [sub_mul, mul_sub]
  abel

/-- Antiderivations $\mathrm{Der}_{-1}(A)$ form a Lie triple system under
$[D_1, D_2, D_3] = [[D_1, D_2], D_3]$. -/
theorem lieTriple_mem_antiDerivationSubmodule {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {D₁ D₂ D₃ : Module.End R A}
    (h₁ : D₁ ∈ NonAssocRing.deltaDerivationSubmodule R A (-1))
    (h₂ : D₂ ∈ NonAssocRing.deltaDerivationSubmodule R A (-1))
    (h₃ : D₃ ∈ NonAssocRing.deltaDerivationSubmodule R A (-1)) :
    ⁅⁅D₁, D₂⁆, D₃⁆ ∈ NonAssocRing.deltaDerivationSubmodule R A (-1) := by
  have h12 := lie_mem_deltaDerivationSubmodule_mul h₁ h₂
  have h123 := lie_mem_deltaDerivationSubmodule_mul h12 h₃
  simpa using h123

/-- The sum $\mathrm{Der}(A) + \mathrm{Der}_{-1}(A)$ as a Lie subalgebra of
$\mathrm{End}_R(A)$. -/
def derAddAntiDerLieSubalgebra (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    LieSubalgebra R (Module.End R A) where
  toSubmodule :=
    NonAssocRing.deltaDerivationSubmodule R A 1 ⊔ NonAssocRing.deltaDerivationSubmodule R A (-1)
  lie_mem' {f g} hf hg := by
    rw [Submodule.mem_carrier, SetLike.mem_coe] at hf hg ⊢
    rw [Submodule.mem_sup] at hf hg
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hf
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hg
    rw [add_lie, lie_add, lie_add]
    have h11 : ⁅f₁, g₁⁆ ∈ NonAssocRing.deltaDerivationSubmodule R A 1 := by
      simpa using lie_mem_deltaDerivationSubmodule_mul hf₁ hg₁
    have h12 : ⁅f₁, g₂⁆ ∈ NonAssocRing.deltaDerivationSubmodule R A (-1) := by
      simpa using lie_mem_deltaDerivationSubmodule_mul hf₁ hg₂
    have h21 : ⁅f₂, g₁⁆ ∈ NonAssocRing.deltaDerivationSubmodule R A (-1) := by
      simpa using lie_mem_deltaDerivationSubmodule_mul hf₂ hg₁
    have h22 : ⁅f₂, g₂⁆ ∈ NonAssocRing.deltaDerivationSubmodule R A 1 := by
      simpa using lie_mem_deltaDerivationSubmodule_mul hf₂ hg₂
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.mem_sup_left h11) (Submodule.mem_sup_right h12))
      (Submodule.add_mem _ (Submodule.mem_sup_right h21) (Submodule.mem_sup_left h22))

/-- Underlying submodule of `derAddAntiDerLieSubalgebra`. -/
theorem toSubmodule_derAddAntiDerLieSubalgebra (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (derAddAntiDerLieSubalgebra R A).toSubmodule =
      NonAssocRing.deltaDerivationSubmodule R A 1 ⊔
        NonAssocRing.deltaDerivationSubmodule R A (-1) :=
  (rfl)

/-- Underlying submodule of `derAddAntiDerLieSubalgebra` expressed via
`TauCeti.derivationLieAlgebra`. -/
theorem derAddAntiDerLieSubalgebra_toSubmodule_eq_sup_derivationLieAlgebra
    (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] :
    (derAddAntiDerLieSubalgebra R A).toSubmodule =
      (TauCeti.derivationLieAlgebra R A).toSubmodule ⊔
        NonAssocRing.deltaDerivationSubmodule R A (-1) := by
  rw [toSubmodule_derAddAntiDerLieSubalgebra,
    NonAssocRing.deltaDerivationSubmodule_one_eq_derivationLieAlgebra]

/-- The sum $\sum_{\delta \in R} \mathrm{Der}_\delta(A)$ as a Lie subalgebra of
$\mathrm{End}_R(A)$. -/
def sumDeltaDerLieSubalgebra (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    LieSubalgebra R (Module.End R A) where
  toSubmodule := ⨆ δ : R, NonAssocRing.deltaDerivationSubmodule R A δ
  lie_mem' {f g} hf hg := by
    rw [Submodule.mem_carrier, SetLike.mem_coe] at hf hg ⊢
    let T : Submodule R (Module.End R A) := ⨆ δ : R, NonAssocRing.deltaDerivationSubmodule R A δ
    have hleft : ∀ δ₂ : R, ∀ g₂ ∈ NonAssocRing.deltaDerivationSubmodule R A δ₂,
        ∀ f' ∈ T, ⁅f', g₂⁆ ∈ T := by
      intro δ₂ g₂ hg₂
      let S : Submodule R (Module.End R A) :=
        { carrier := {f' | ⁅f', g₂⁆ ∈ T}
          zero_mem' := by change ⁅(0 : Module.End R A), g₂⁆ ∈ T; simp [T]
          add_mem' := fun {a b} ha hb ↦ by
            change ⁅a + b, g₂⁆ ∈ T; rw [add_lie]; exact T.add_mem ha hb
          smul_mem' := fun c {a} ha ↦ by
            change ⁅c • a, g₂⁆ ∈ T; rw [smul_lie]; exact T.smul_mem c ha }
      have hle : T ≤ S := iSup_le fun δ₁ f₁ hf₁ ↦
        Submodule.mem_iSup_of_mem (δ₁ * δ₂) (lie_mem_deltaDerivationSubmodule_mul hf₁ hg₂)
      exact fun f' hf' ↦ hle hf'
    let S' : Submodule R (Module.End R A) :=
      { carrier := {g' | ∀ f' ∈ T, ⁅f', g'⁆ ∈ T}
        zero_mem' := fun f' _ ↦ by change ⁅f', (0 : Module.End R A)⁆ ∈ T; simp [T]
        add_mem' := fun {a b} ha hb f' hf' ↦ by
          change ⁅f', a + b⁆ ∈ T; rw [lie_add]; exact T.add_mem (ha f' hf') (hb f' hf')
        smul_mem' := fun c {a} ha f' hf' ↦ by
          change ⁅f', c • a⁆ ∈ T; rw [lie_smul]; exact T.smul_mem c (ha f' hf') }
    have hle' : T ≤ S' := iSup_le fun δ₂ g₂ hg₂ ↦ hleft δ₂ g₂ hg₂
    exact hle' hg f hf

/-- Underlying submodule of `sumDeltaDerLieSubalgebra`. -/
theorem toSubmodule_sumDeltaDerLieSubalgebra (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (sumDeltaDerLieSubalgebra R A).toSubmodule =
      ⨆ δ : R, NonAssocRing.deltaDerivationSubmodule R A δ :=
  (rfl)

end DeltaDerivations

end Papers.arxiv_2609_09198
