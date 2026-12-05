module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.EliminationClaims

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Variable Elimination for Fold and Cusp Bifurcations

Formalization of Section 3.5 (*Eliminating variables*, Proposition `\label{prop:elimination}`)
and Appendix A.2 (Bifurcation condition equivalences, Claim 6 characteristic polynomial
factorization, and symmetric first-component reduction) of Murad Banaji, *"On the computation of
fold and cusp bifurcations in mass action networks via dual equations"* (`arXiv:2609.07265`),
inside `namespace Papers.arxiv_2609_07265`, under standard Lean axioms.

## Main declarations
- `elimination_satisfiesB0`, `elimination_reduced_satisfiesB0`, `elimination_satisfiesB2`–
  `elimination_satisfiesB5`, `elimination_reduced_satisfiesB2`–`elimination_reduced_satisfiesB5`,
  `elimination_satisfiesB3By`, `elimination_reduced_satisfiesB3By`, `elimination_satisfiesB5By`,
  `elimination_reduced_satisfiesB5By`: three-way equivalences of Conditions B0 and B2–B5 across
  $\hat{F}$, $F$, and $f$.
- `elimination_charpoly_triangular`, `elimination_satisfiesB1_triangular_iff`,
  `elimination_triangular_fold_cusp`, `elimination_fold_cusp`: **Appendix A.2 Claim 6**
  characteristic polynomial factorization $\chi_J(X) = \chi_{J^{(f)}}(X)(X - 1)^{\dim E_2}$,
  Condition B1 equivalence, and **Proposition `\label{prop:elimination}`**.
- `elimination_fst_satisfiesB0`, `elimination_fst_satisfiesB2`–`elimination_fst_satisfiesB5`,
  `elimination_fst_satisfiesB3By`, `elimination_fst_satisfiesB5By`, `elimination_fst_fold_cusp`:
  symmetric first-component variable elimination deduced by state-factor transposition.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 3.5,
  Proposition `\label{prop:elimination}` (lines 378–401), and Appendix A.2 (lines 1262–1310).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_07265

open Filter Polynomial Set Topology
open scoped ContDiff

/-! ### Part 1: Three-Way Equivalences of B0 and B2–B5 -/

section SecondComponentElimination

section BifurcationEquivalences

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : ℕ}
  {f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁} {g_hat : (E₁ × E₂) × (Fin m → ℝ) → E₂}
  {φ : E₁ × (Fin m → ℝ) → E₂} {x₀ : E₁} {y₀ : E₂} {β₀ : Fin m → ℝ} {e_gy : E₂ ≃L[ℝ] E₂}
  (hf_hat : ContDiffAt ℝ 3 f_hat ((x₀, y₀), β₀))
  (hg_hat : ContDiffAt ℝ 3 g_hat ((x₀, y₀), β₀))
  (hφ : ContDiffAt ℝ 3 φ (x₀, β₀))
  (hφ0 : φ (x₀, β₀) = y₀)
  (hg_phi : ∀ᶠ q in 𝓝 (x₀, β₀), g_hat ((q.1, φ q), q.2) = 0)
  (he_gy : e_gy.toContinuousLinearMap = fderiv ℝ (fun y ↦ g_hat ((x₀, y), β₀)) y₀)

include hf_hat hg_hat hφ hφ0 hg_phi he_gy

/-- Three-way equivalence of Condition B0 across $\hat{F}$ at $p_0$, $F$ at $p_0$, and $f$ at
$p_0'$. -/
theorem elimination_satisfiesB0 :
    (SatisfiesB0 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        SatisfiesB0 (elimTriangular f_hat φ) ((x₀, y₀), β₀)) ∧
      (SatisfiesB0 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        SatisfiesB0 (elimReduced f_hat φ) (x₀, β₀)) ∧
      (SatisfiesB0 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        SatisfiesB0 (elimReduced f_hat φ) (x₀, β₀)) := by
  have hrk₁ : Module.finrank ℝ
        (LinearMap.ker (stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀)).toLinearMap) =
      Module.finrank ℝ
        (LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap) := by
    have hker : LinearMap.ker (stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀)).toLinearMap =
        LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap := by
      ext q; exact (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).1
    rw [hker]
  have hrk₂ : Module.finrank ℝ
        (LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap) =
      Module.finrank ℝ
        (LinearMap.ker (stateJac (elimReduced f_hat φ) (x₀, β₀)).toLinearMap) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun q ↦ ⟨q.1.1,
          ((elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q.1).2.mp q.2).1⟩
        invFun := fun q₁ ↦ ⟨(q₁.1, stateJac φ (x₀, β₀) q₁.1),
          (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy _).2.mpr ⟨q₁.2, rfl⟩⟩
        left_inv := fun q ↦ Subtype.ext (Prod.ext rfl
          ((elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q.1).2.mp q.2).2.symm)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have h12 : SatisfiesB0 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB0 (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
    rw [satisfiesB0_iff, satisfiesB0_iff, hrk₁]
  have h23 : SatisfiesB0 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
      SatisfiesB0 (elimReduced f_hat φ) (x₀, β₀) := by
    rw [satisfiesB0_iff, satisfiesB0_iff, hrk₂]
  exact ⟨h12, h23, h12.trans h23⟩

/-- Direct Condition B0 equivalence between $\hat{F}$ at $p_0$ and $f$ at $p_0'$. -/
theorem elimination_reduced_satisfiesB0 :
    SatisfiesB0 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB0 (elimReduced f_hat φ) (x₀, β₀) :=
  (elimination_satisfiesB0 hf_hat hg_hat hφ hφ0 hg_phi he_gy).2.2

/-- **Appendix A.2 Claims 1 & 7 (Condition B2)**: three-way equivalence of `SatisfiesB2` across
$\hat{F}$ at $p_0$, $F$ at $p_0$, and $f$ at $p_0'$. -/
theorem elimination_satisfiesB2 :
    (SatisfiesB2 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        SatisfiesB2 (elimTriangular f_hat φ) ((x₀, y₀), β₀)) ∧
      (SatisfiesB2 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        SatisfiesB2 (elimReduced f_hat φ) (x₀, β₀)) ∧
      (SatisfiesB2 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        SatisfiesB2 (elimReduced f_hat φ) (x₀, β₀)) := by
  have h12 : SatisfiesB2 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB2 (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
    rw [satisfiesB2_iff, satisfiesB2_iff]
    refine ⟨fun h q hqk hqn ↦ ?_, fun h q hqk hqn ↦ ?_⟩
    · rw [elimination_quadForm_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy hqk,
        elimination_range_mul_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy]
      exact h q ((elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).1.mpr hqk) hqn
    · rw [← elimination_range_mul_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy]
      have hqk' := (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).1.mp hqk
      rw [← elimination_quadForm_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy hqk']
      exact h q hqk' hqn
  have h23 : SatisfiesB2 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
      SatisfiesB2 (elimReduced f_hat φ) (x₀, β₀) := by
    rw [satisfiesB2_iff, satisfiesB2_iff]
    refine ⟨fun h q₁ hq₁k hq₁n ↦ ?_, fun h q hqk hqn ↦ ?_⟩
    · let q : E₁ × E₂ := (q₁, stateJac φ (x₀, β₀) q₁)
      have hqk : q ∈ LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap :=
        (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).2.mpr ⟨hq₁k, rfl⟩
      have hqn : q ≠ 0 := fun h0 ↦ hq₁n (congrArg Prod.fst h0)
      have hm := h q hqk hqn
      rwa [elimination_quadForm_triangular hf_hat hφ hφ0 q q,
        elimination_range_triangular_iff hf_hat hφ hφ0] at hm
    · obtain ⟨hq₁k, hq₂⟩ := (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).2.mp hqk
      have hq₁n : q.1 ≠ 0 := fun h0 ↦ hqn (Prod.ext h0 (by rw [hq₂, h0, map_zero]; rfl))
      rw [elimination_quadForm_triangular hf_hat hφ hφ0 q q,
        elimination_range_triangular_iff hf_hat hφ hφ0]
      exact h q.1 hq₁k hq₁n
  exact ⟨h12, h23, h12.trans h23⟩

/-- Direct Condition B2 equivalence between $\hat{F}$ at $p_0$ and $f$ at $p_0'$. -/
theorem elimination_reduced_satisfiesB2 :
    SatisfiesB2 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB2 (elimReduced f_hat φ) (x₀, β₀) :=
  (elimination_satisfiesB2 hf_hat hg_hat hφ hφ0 hg_phi he_gy).2.2

/-- **Appendix A.2 Claims 2 & 8 (`SatisfiesB3By`)**: three-way equivalence of `SatisfiesB3By`
for each parameter index $i$. -/
theorem elimination_satisfiesB3By (i : Fin m) :
    (SatisfiesB3By (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i ↔
        SatisfiesB3By (elimTriangular f_hat φ) ((x₀, y₀), β₀) i) ∧
      (SatisfiesB3By (elimTriangular f_hat φ) ((x₀, y₀), β₀) i ↔
        SatisfiesB3By (elimReduced f_hat φ) (x₀, β₀) i) ∧
      (SatisfiesB3By (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i ↔
        SatisfiesB3By (elimReduced f_hat φ) (x₀, β₀) i) := by
  have h12 : SatisfiesB3By (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i ↔
      SatisfiesB3By (elimTriangular f_hat φ) ((x₀, y₀), β₀) i := by
    rw [satisfiesB3By_iff, satisfiesB3By_iff,
      elimination_paramPartial_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy i,
      elimination_range_mul_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy]
  have h23 : SatisfiesB3By (elimTriangular f_hat φ) ((x₀, y₀), β₀) i ↔
      SatisfiesB3By (elimReduced f_hat φ) (x₀, β₀) i := by
    rw [satisfiesB3By_iff, satisfiesB3By_iff,
      elimination_paramPartial_triangular hf_hat hφ hφ0 i,
      elimination_range_triangular_iff hf_hat hφ hφ0]
  exact ⟨h12, h23, h12.trans h23⟩

/-- Direct `SatisfiesB3By` equivalence between $\hat{F}$ at $p_0$ and $f$ at $p_0'$. -/
theorem elimination_reduced_satisfiesB3By (i : Fin m) :
    SatisfiesB3By (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i ↔
      SatisfiesB3By (elimReduced f_hat φ) (x₀, β₀) i :=
  (elimination_satisfiesB3By hf_hat hg_hat hφ hφ0 hg_phi he_gy i).2.2

/-- **Appendix A.2 Claims 2 & 8 (Condition B3)**: three-way equivalence of `SatisfiesB3` across
$\hat{F}$ at $p_0$, $F$ at $p_0$, and $f$ at $p_0'$. -/
theorem elimination_satisfiesB3 :
    (SatisfiesB3 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        SatisfiesB3 (elimTriangular f_hat φ) ((x₀, y₀), β₀)) ∧
      (SatisfiesB3 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        SatisfiesB3 (elimReduced f_hat φ) (x₀, β₀)) ∧
      (SatisfiesB3 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        SatisfiesB3 (elimReduced f_hat φ) (x₀, β₀)) := by
  have h12 : SatisfiesB3 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB3 (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
    simp only [satisfiesB3_iff,
      (elimination_satisfiesB3By hf_hat hg_hat hφ hφ0 hg_phi he_gy _).1]
  have h23 : SatisfiesB3 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
      SatisfiesB3 (elimReduced f_hat φ) (x₀, β₀) := by
    simp only [satisfiesB3_iff,
      (elimination_satisfiesB3By hf_hat hg_hat hφ hφ0 hg_phi he_gy _).2.1]
  exact ⟨h12, h23, h12.trans h23⟩

/-- Direct Condition B3 equivalence between $\hat{F}$ at $p_0$ and $f$ at $p_0'$. -/
theorem elimination_reduced_satisfiesB3 :
    SatisfiesB3 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB3 (elimReduced f_hat φ) (x₀, β₀) :=
  (elimination_satisfiesB3 hf_hat hg_hat hφ hφ0 hg_phi he_gy).2.2

/-- **Appendix A.2 Claims 3 & 9 (Condition B4)**: three-way equivalence of `SatisfiesB4` across
$\hat{F}$ at $p_0$, $F$ at $p_0$, and $f$ at $p_0'$. -/
theorem elimination_satisfiesB4 :
    (SatisfiesB4 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        SatisfiesB4 (elimTriangular f_hat φ) ((x₀, y₀), β₀)) ∧
      (SatisfiesB4 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        SatisfiesB4 (elimReduced f_hat φ) (x₀, β₀)) ∧
      (SatisfiesB4 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        SatisfiesB4 (elimReduced f_hat φ) (x₀, β₀)) := by
  let M := elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy
  have h12 : SatisfiesB4 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB4 (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
    rw [satisfiesB4_iff, satisfiesB4_iff]
    refine ⟨fun hB4 q hqk hqn h hh ↦ ?_, fun hB4 q hqk hqn h hh ↦ ?_⟩
    · have hh_hat : stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) h =
          quadForm (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) q q := by
        apply M.injective
        have hh' := hh
        rwa [elimination_stateJac_triangular_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy,
          elimination_quadForm_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy hqk] at hh'
      rw [elimination_cuspDiff_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy hqk hh,
        elimination_range_mul_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy]
      exact hB4 q ((elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).1.mpr hqk) hqn h
        hh_hat
    · have hqk' := (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).1.mp hqk
      have hh' : stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) h =
          quadForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q q := by
        rw [elimination_stateJac_triangular_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy,
          elimination_quadForm_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy hqk']
        exact congrArg M hh
      rw [← elimination_range_mul_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy,
        ← elimination_cuspDiff_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy hqk' hh']
      exact hB4 q hqk' hqn h hh'
  have h23 : SatisfiesB4 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
      SatisfiesB4 (elimReduced f_hat φ) (x₀, β₀) := by
    rw [satisfiesB4_iff, satisfiesB4_iff]
    refine ⟨fun hB4 q₁ hq₁k hq₁n h₁ hh₁ ↦ ?_, fun hB4 q hqk hqn h hh ↦ ?_⟩
    · let q : E₁ × E₂ := (q₁, stateJac φ (x₀, β₀) q₁)
      let h : E₁ × E₂ := (h₁, stateJac φ (x₀, β₀) h₁ - quadForm φ (x₀, β₀) q₁ q₁)
      have hqk : q ∈ LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap :=
        (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).2.mpr ⟨hq₁k, rfl⟩
      have hqn : q ≠ 0 := fun h0 ↦ hq₁n (congrArg Prod.fst h0)
      have hh : stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) h =
          quadForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q q := by
        rw [elimination_stateJac_triangular_apply hf_hat hφ hφ0 h,
          elimination_quadForm_triangular hf_hat hφ hφ0 q q]
        exact Prod.ext hh₁ (by simp [h, q])
      have hnot := hB4 q hqk hqn h hh
      rwa [elimination_cuspDiff_triangular hf_hat hφ hφ0 q h,
        elimination_range_triangular_iff hf_hat hφ hφ0] at hnot
    · obtain ⟨hq₁k, hq₂⟩ := (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).2.mp hqk
      have hq₁n : q.1 ≠ 0 := fun h0 ↦ hqn (Prod.ext h0 (by rw [hq₂, h0, map_zero]; rfl))
      have hh₁ : stateJac (elimReduced f_hat φ) (x₀, β₀) h.1 =
          quadForm (elimReduced f_hat φ) (x₀, β₀) q.1 q.1 := by
        have hh' := hh
        rw [elimination_stateJac_triangular_apply hf_hat hφ hφ0 h,
          elimination_quadForm_triangular hf_hat hφ hφ0 q q] at hh'
        exact congrArg Prod.fst hh'
      rw [elimination_cuspDiff_triangular hf_hat hφ hφ0 q h,
        elimination_range_triangular_iff hf_hat hφ hφ0]
      exact hB4 q.1 hq₁k hq₁n h.1 hh₁
  exact ⟨h12, h23, h12.trans h23⟩

/-- Direct Condition B4 equivalence between $\hat{F}$ at $p_0$ and $f$ at $p_0'$. -/
theorem elimination_reduced_satisfiesB4 :
    SatisfiesB4 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB4 (elimReduced f_hat φ) (x₀, β₀) :=
  (elimination_satisfiesB4 hf_hat hg_hat hφ hφ0 hg_phi he_gy).2.2

/-- **Appendix A.2 Claims 4 & 10 (`SatisfiesB5By`)**: three-way equivalence of `SatisfiesB5By`
for each pair of parameter indices $i, j$. -/
theorem elimination_satisfiesB5By (i j : Fin m) :
    (SatisfiesB5By (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i j ↔
        SatisfiesB5By (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j) ∧
      (SatisfiesB5By (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j ↔
        SatisfiesB5By (elimReduced f_hat φ) (x₀, β₀) i j) ∧
      (SatisfiesB5By (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i j ↔
        SatisfiesB5By (elimReduced f_hat φ) (x₀, β₀) i j) := by
  let M := elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy
  have h12 : SatisfiesB5By (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i j ↔
      SatisfiesB5By (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j := by
    rw [satisfiesB5By_iff, satisfiesB5By_iff]
    refine forall₃_congr fun K₁ K₂ _ ↦ ?_
    have hD : dirParamDeriv (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i j K₁ K₂ ∈
          LinearMap.range (stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀)).toLinearMap ↔
        dirParamDeriv (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j K₁ K₂ ∈
          LinearMap.range (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap := by
      rw [elimination_dirParamDeriv_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy i j K₁ K₂,
        elimination_range_mul_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy]
    refine or_congr (not_congr hD) (and_congr hD ⟨fun hB5 q hqk hqn h_tilde hh ↦ ?_,
      fun hB5 q hqk hqn h_tilde hh ↦ ?_⟩)
    · have hh_hat : stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) h_tilde =
          dirParamDeriv (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i j K₁ K₂ := by
        apply M.injective
        have hh' := hh
        rwa [elimination_stateJac_triangular_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy,
          elimination_dirParamDeriv_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy i j K₁ K₂] at hh'
      rw [elimination_cuspTransversality_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy i j K₁ K₂
          hqk hh,
        elimination_range_mul_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy]
      exact hB5 q ((elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).1.mpr hqk) hqn
        h_tilde hh_hat
    · have hqk' := (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).1.mp hqk
      have hh' : stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) h_tilde =
          dirParamDeriv (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j K₁ K₂ := by
        rw [elimination_stateJac_triangular_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy,
          elimination_dirParamDeriv_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy i j K₁ K₂]
        exact congrArg M hh
      rw [← elimination_range_mul_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy,
        ← elimination_cuspTransversality_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy i j K₁ K₂
          hqk' hh']
      exact hB5 q hqk' hqn h_tilde hh'
  have h23 : SatisfiesB5By (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j ↔
      SatisfiesB5By (elimReduced f_hat φ) (x₀, β₀) i j := by
    rw [satisfiesB5By_iff, satisfiesB5By_iff]
    refine forall₃_congr fun K₁ K₂ _ ↦ ?_
    have hD : dirParamDeriv (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j K₁ K₂ ∈
          LinearMap.range (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap ↔
        dirParamDeriv (elimReduced f_hat φ) (x₀, β₀) i j K₁ K₂ ∈
          LinearMap.range (stateJac (elimReduced f_hat φ) (x₀, β₀)).toLinearMap := by
      rw [elimination_dirParamDeriv_triangular hf_hat hφ hφ0 i j K₁ K₂,
        elimination_range_triangular_iff hf_hat hφ hφ0]
    refine or_congr (not_congr hD) (and_congr hD ⟨fun hB5 q₁ hq₁k hq₁n h₁ hh₁ ↦ ?_,
      fun hB5 q hqk hqn h_tilde hh ↦ ?_⟩)
    · let q : E₁ × E₂ := (q₁, stateJac φ (x₀, β₀) q₁)
      let h_tilde : E₁ × E₂ :=
        (h₁, stateJac φ (x₀, β₀) h₁ - dirParamDeriv φ (x₀, β₀) i j K₁ K₂)
      have hqk : q ∈ LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap :=
        (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).2.mpr ⟨hq₁k, rfl⟩
      have hqn : q ≠ 0 := fun h0 ↦ hq₁n (congrArg Prod.fst h0)
      have hh : stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) h_tilde =
          dirParamDeriv (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j K₁ K₂ := by
        rw [elimination_stateJac_triangular_apply hf_hat hφ hφ0 h_tilde,
          elimination_dirParamDeriv_triangular hf_hat hφ hφ0 i j K₁ K₂]
        exact Prod.ext hh₁ (by simp [h_tilde])
      have hnot := hB5 q hqk hqn h_tilde hh
      rwa [elimination_cuspTransversality_triangular hf_hat hφ hφ0 i j K₁ K₂ q h_tilde,
        elimination_range_triangular_iff hf_hat hφ hφ0] at hnot
    · obtain ⟨hq₁k, hq₂⟩ := (elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).2.mp hqk
      have hq₁n : q.1 ≠ 0 := fun h0 ↦ hqn (Prod.ext h0 (by rw [hq₂, h0, map_zero]; rfl))
      have hh₁ : stateJac (elimReduced f_hat φ) (x₀, β₀) h_tilde.1 =
          dirParamDeriv (elimReduced f_hat φ) (x₀, β₀) i j K₁ K₂ := by
        have hh' := hh
        rw [elimination_stateJac_triangular_apply hf_hat hφ hφ0 h_tilde,
          elimination_dirParamDeriv_triangular hf_hat hφ hφ0 i j K₁ K₂] at hh'
        exact congrArg Prod.fst hh'
      rw [elimination_cuspTransversality_triangular hf_hat hφ hφ0 i j K₁ K₂ q h_tilde,
        elimination_range_triangular_iff hf_hat hφ hφ0]
      exact hB5 q.1 hq₁k hq₁n h_tilde.1 hh₁
  exact ⟨h12, h23, h12.trans h23⟩

/-- Direct `SatisfiesB5By` equivalence between $\hat{F}$ at $p_0$ and $f$ at $p_0'$. -/
theorem elimination_reduced_satisfiesB5By (i j : Fin m) :
    SatisfiesB5By (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i j ↔
      SatisfiesB5By (elimReduced f_hat φ) (x₀, β₀) i j :=
  (elimination_satisfiesB5By hf_hat hg_hat hφ hφ0 hg_phi he_gy i j).2.2

/-- **Appendix A.2 Claims 4 & 10 (Condition B5)**: three-way equivalence of `SatisfiesB5` across
$\hat{F}$ at $p_0$, $F$ at $p_0$, and $f$ at $p_0'$. -/
theorem elimination_satisfiesB5 :
    (SatisfiesB5 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        SatisfiesB5 (elimTriangular f_hat φ) ((x₀, y₀), β₀)) ∧
      (SatisfiesB5 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        SatisfiesB5 (elimReduced f_hat φ) (x₀, β₀)) ∧
      (SatisfiesB5 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        SatisfiesB5 (elimReduced f_hat φ) (x₀, β₀)) := by
  have h12 : SatisfiesB5 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB5 (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
    simp only [satisfiesB5_iff,
      (elimination_satisfiesB5By hf_hat hg_hat hφ hφ0 hg_phi he_gy _ _).1]
  have h23 : SatisfiesB5 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
      SatisfiesB5 (elimReduced f_hat φ) (x₀, β₀) := by
    simp only [satisfiesB5_iff,
      (elimination_satisfiesB5By hf_hat hg_hat hφ hφ0 hg_phi he_gy _ _).2.1]
  exact ⟨h12, h23, h12.trans h23⟩

/-- Direct Condition B5 equivalence between $\hat{F}$ at $p_0$ and $f$ at $p_0'$. -/
theorem elimination_reduced_satisfiesB5 :
    SatisfiesB5 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB5 (elimReduced f_hat φ) (x₀, β₀) :=
  (elimination_satisfiesB5 hf_hat hg_hat hφ hφ0 hg_phi he_gy).2.2

end BifurcationEquivalences

/-! ### Part 2: Finite-Dimensional Claim 6 and Proposition `\label{prop:elimination}` -/

section EliminationFiniteDim

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {m : ℕ}
  {f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁} {g_hat : (E₁ × E₂) × (Fin m → ℝ) → E₂}
  {φ : E₁ × (Fin m → ℝ) → E₂} {x₀ : E₁} {y₀ : E₂} {β₀ : Fin m → ℝ} {e_gy : E₂ ≃L[ℝ] E₂}

/-- **Appendix A.2 Claim 6 characteristic polynomial factorization**:
$\chi_{J(p_0)}(X) = \chi_{J^{(f)}(p_0')}(X) \cdot (X - 1)^{\dim E_2}$. -/
theorem elimination_charpoly_triangular
    (hf_hat : ContDiffAt ℝ 3 f_hat ((x₀, y₀), β₀))
    (hφ : ContDiffAt ℝ 3 φ (x₀, β₀)) (hφ0 : φ (x₀, β₀) = y₀) :
    (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap.charpoly =
      (stateJac (elimReduced f_hat φ) (x₀, β₀)).toLinearMap.charpoly *
        (Polynomial.X - 1) ^ Module.finrank ℝ E₂ := by
  let A : E₁ →ₗ[ℝ] E₁ := (stateJac (elimReduced f_hat φ) (x₀, β₀)).toLinearMap
  let C : E₁ →ₗ[ℝ] E₂ := -(stateJac φ (x₀, β₀)).toLinearMap
  let T : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ := (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap
  let b₁ := Module.finBasis ℝ E₁
  let b₂ := Module.finBasis ℝ E₂
  let b := b₁.prod b₂
  have hT_mat : LinearMap.toMatrix b b T =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ A) 0 (LinearMap.toMatrix b₁ b₂ C) 1 := by
    ext r c
    rw [LinearMap.toMatrix_apply]
    have hb_apply : ∀ idx, T (b idx) = (A (b idx).1, (b idx).2 + C (b idx).1) := fun idx ↦ by
      change stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) (b idx) = _
      rw [elimination_stateJac_triangular_apply hf_hat hφ hφ0 (b idx)]
      exact Prod.ext rfl (sub_eq_add_neg _ _)
    rw [hb_apply]
    cases r with
    | inl i =>
      cases c with
      | inl j => simp [b, LinearMap.toMatrix_apply]
      | inr j => simp [b]
    | inr i =>
      cases c with
      | inl j => simp [b, LinearMap.toMatrix_apply]
      | inr j =>
        simp [b, Matrix.one_apply, b₂.repr_self, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.charpoly_toMatrix T b, hT_mat, Matrix.charpoly_fromBlocks_zero₁₂,
    LinearMap.charpoly_toMatrix A b₁, Matrix.charpoly_one, Fintype.card_fin]

/-- **Appendix A.2 Claim 6 (Condition B1)**: $p_0$ is a simply degenerate point of $F$ if and
only if $p_0'$ is a simply degenerate point of $f$. -/
theorem elimination_satisfiesB1_triangular_iff
    (hf_hat : ContDiffAt ℝ 3 f_hat ((x₀, y₀), β₀))
    (hφ : ContDiffAt ℝ 3 φ (x₀, β₀)) (hφ0 : φ (x₀, β₀) = y₀) :
    SatisfiesB1 (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
      SatisfiesB1 (elimReduced f_hat φ) (x₀, β₀) := by
  let Q := (stateJac (elimReduced f_hat φ) (x₀, β₀)).toLinearMap.charpoly
  let d := Module.finrank ℝ E₂
  have hcp := elimination_charpoly_triangular hf_hat hφ hφ0
  have hQ_ne : Q ≠ 0 := (stateJac (elimReduced f_hat φ) (x₀, β₀)).toLinearMap.charpoly_monic.ne_zero
  have hX1_ne : (Polynomial.X - 1 : ℝ[X]) ^ d ≠ 0 :=
    (Polynomial.monic_X_sub_C (1 : ℝ) |>.pow d).ne_zero
  have hrm0 : Polynomial.rootMultiplicity 0 ((Polynomial.X - 1 : ℝ[X]) ^ d) = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero fun hroot ↦ ?_
    have hev : Polynomial.eval (0 : ℝ) ((Polynomial.X - 1 : ℝ[X]) ^ d) = (-1 : ℝ) ^ d := by simp
    have h0 : (-1 : ℝ) ^ d = 0 := hev ▸ hroot
    exact pow_ne_zero d (by norm_num : (-1 : ℝ) ≠ 0) h0
  have hrm : Polynomial.rootMultiplicity 0 (Q * (Polynomial.X - 1) ^ d) =
      Polynomial.rootMultiplicity 0 Q := by
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hQ_ne hX1_ne), hrm0, add_zero]
  have haeval : ∀ w : ℝ,
      (Polynomial.aeval (Complex.I * (w : ℂ)) (Q * (Polynomial.X - 1) ^ d) ≠ 0 ↔
        Polynomial.aeval (Complex.I * (w : ℂ)) Q ≠ 0) := fun w ↦ by
    rw [map_mul, map_pow, map_sub, Polynomial.aeval_X, map_one, mul_ne_zero_iff]
    have hne1 : Complex.I * (w : ℂ) - 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp at hre
    exact and_iff_left (pow_ne_zero d hne1)
  rw [satisfiesB1_iff, satisfiesB1_iff, hcp, hrm]
  exact and_congr Iff.rfl (forall₂_congr fun w _ ↦ haeval w)

/-- Unconditional equivalence of all fold and cusp bifurcation predicates between the
triangularised map $F$ at $p_0$ and the reduced map $f$ at $p_0'$ (**Appendix A.2 Claims 5–10**). -/
theorem elimination_triangular_fold_cusp
    (hf_hat : ContDiffAt ℝ 3 f_hat ((x₀, y₀), β₀))
    (hg_hat : ContDiffAt ℝ 3 g_hat ((x₀, y₀), β₀))
    (hφ : ContDiffAt ℝ 3 φ (x₀, β₀)) (hφ0 : φ (x₀, β₀) = y₀)
    (hg_phi : ∀ᶠ q in 𝓝 (x₀, β₀), g_hat ((q.1, φ q), q.2) = 0)
    (he_gy : e_gy.toContinuousLinearMap = fderiv ℝ (fun y ↦ g_hat ((x₀, y), β₀)) y₀) :
    (HasNondegenerateFoldAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        HasNondegenerateFoldAt (elimReduced f_hat φ) (x₀, β₀)) ∧
      (∀ i : Fin m,
        HasUnfoldedFoldByAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) i ↔
          HasUnfoldedFoldByAt (elimReduced f_hat φ) (x₀, β₀) i) ∧
      (HasUnfoldedFoldAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        HasUnfoldedFoldAt (elimReduced f_hat φ) (x₀, β₀)) ∧
      (IsPotentialCuspPointAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        IsPotentialCuspPointAt (elimReduced f_hat φ) (x₀, β₀)) ∧
      (HasNondegenerateCuspAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        HasNondegenerateCuspAt (elimReduced f_hat φ) (x₀, β₀)) ∧
      (∀ i j : Fin m,
        HasUnfoldedCuspByAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j ↔
          HasUnfoldedCuspByAt (elimReduced f_hat φ) (x₀, β₀) i j) ∧
      (HasUnfoldedCuspAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        HasUnfoldedCuspAt (elimReduced f_hat φ) (x₀, β₀)) := by
  have h0 : elimTriangular f_hat φ ((x₀, y₀), β₀) = 0 ↔ elimReduced f_hat φ (x₀, β₀) = 0 := by
    simp [elimTriangular_apply, elimGraph_apply, hφ0]
  have hB1 := elimination_satisfiesB1_triangular_iff hf_hat hφ hφ0
  have hB2 := (elimination_satisfiesB2 hf_hat hg_hat hφ hφ0 hg_phi he_gy).2.1
  have hB3 := (elimination_satisfiesB3 hf_hat hg_hat hφ hφ0 hg_phi he_gy).2.1
  have hB4 := (elimination_satisfiesB4 hf_hat hg_hat hφ hφ0 hg_phi he_gy).2.1
  have hB5 := (elimination_satisfiesB5 hf_hat hg_hat hφ hφ0 hg_phi he_gy).2.1
  have hfold : HasNondegenerateFoldAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
      HasNondegenerateFoldAt (elimReduced f_hat φ) (x₀, β₀) := by
    rw [hasNondegenerateFoldAt_iff, hasNondegenerateFoldAt_iff, h0, hB1, hB2]
  have hpot : IsPotentialCuspPointAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
      IsPotentialCuspPointAt (elimReduced f_hat φ) (x₀, β₀) := by
    rw [isPotentialCuspPointAt_iff, isPotentialCuspPointAt_iff, h0, hB1, hB2]
  have hcusp : HasNondegenerateCuspAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
      HasNondegenerateCuspAt (elimReduced f_hat φ) (x₀, β₀) := by
    rw [hasNondegenerateCuspAt_iff, hasNondegenerateCuspAt_iff, hpot, hB4]
  exact ⟨hfold,
    fun i ↦ by rw [hasUnfoldedFoldByAt_iff, hasUnfoldedFoldByAt_iff, hfold,
      (elimination_satisfiesB3By hf_hat hg_hat hφ hφ0 hg_phi he_gy i).2.1],
    by rw [hasUnfoldedFoldAt_iff, hasUnfoldedFoldAt_iff, hfold, hB3],
    hpot, hcusp,
    fun i j ↦ by rw [hasUnfoldedCuspByAt_iff, hasUnfoldedCuspByAt_iff, hcusp,
      (elimination_satisfiesB5By hf_hat hg_hat hφ hφ0 hg_phi he_gy i j).2.1],
    by rw [hasUnfoldedCuspAt_iff, hasUnfoldedCuspAt_iff, hcusp, hB5]⟩

/-- **Proposition `\label{prop:elimination}`**: when $p_0$ is a simply degenerate point of both
$\hat{F}$ and $F$ (hence $p_0'$ is a simply degenerate point of $f$), all nondegenerate and
unfolded fold and cusp bifurcation predicates are three-way equivalent across (a) $\hat{F}$ at
$p_0$, (b) $F$ at $p_0$, and (c) $f$ at $p_0'$. -/
theorem elimination_fold_cusp
    (hf_hat : ContDiffAt ℝ 3 f_hat ((x₀, y₀), β₀))
    (hg_hat : ContDiffAt ℝ 3 g_hat ((x₀, y₀), β₀))
    (hφ : ContDiffAt ℝ 3 φ (x₀, β₀)) (hφ0 : φ (x₀, β₀) = y₀)
    (hg_phi : ∀ᶠ q in 𝓝 (x₀, β₀), g_hat ((q.1, φ q), q.2) = 0)
    (he_gy : e_gy.toContinuousLinearMap = fderiv ℝ (fun y ↦ g_hat ((x₀, y), β₀)) y₀)
    (hB1_hat : SatisfiesB1 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀))
    (hB1_F : SatisfiesB1 (elimTriangular f_hat φ) ((x₀, y₀), β₀)) :
    ((HasNondegenerateFoldAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasNondegenerateFoldAt (elimTriangular f_hat φ) ((x₀, y₀), β₀)) ∧
      (HasNondegenerateFoldAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        HasNondegenerateFoldAt (elimReduced f_hat φ) (x₀, β₀)) ∧
      (HasNondegenerateFoldAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasNondegenerateFoldAt (elimReduced f_hat φ) (x₀, β₀))) ∧
    ((HasUnfoldedFoldAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasUnfoldedFoldAt (elimTriangular f_hat φ) ((x₀, y₀), β₀)) ∧
      (HasUnfoldedFoldAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        HasUnfoldedFoldAt (elimReduced f_hat φ) (x₀, β₀)) ∧
      (HasUnfoldedFoldAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasUnfoldedFoldAt (elimReduced f_hat φ) (x₀, β₀))) ∧
    ((HasNondegenerateCuspAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasNondegenerateCuspAt (elimTriangular f_hat φ) ((x₀, y₀), β₀)) ∧
      (HasNondegenerateCuspAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        HasNondegenerateCuspAt (elimReduced f_hat φ) (x₀, β₀)) ∧
      (HasNondegenerateCuspAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasNondegenerateCuspAt (elimReduced f_hat φ) (x₀, β₀))) ∧
    ((HasUnfoldedCuspAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasUnfoldedCuspAt (elimTriangular f_hat φ) ((x₀, y₀), β₀)) ∧
      (HasUnfoldedCuspAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) ↔
        HasUnfoldedCuspAt (elimReduced f_hat φ) (x₀, β₀)) ∧
      (HasUnfoldedCuspAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasUnfoldedCuspAt (elimReduced f_hat φ) (x₀, β₀))) := by
  have hg0 : g_hat ((x₀, y₀), β₀) = 0 := by simpa [hφ0] using hg_phi.self_of_nhds
  have h0_ab : (f_hat ((x₀, y₀), β₀), g_hat ((x₀, y₀), β₀)) = 0 ↔
      elimTriangular f_hat φ ((x₀, y₀), β₀) = 0 := by
    simp [elimTriangular_apply, elimReduced_apply, elimGraph_apply, hφ0, hg0]
  have hB1_ab : SatisfiesB1 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB1 (elimTriangular f_hat φ) ((x₀, y₀), β₀) := ⟨fun _ ↦ hB1_F, fun _ ↦ hB1_hat⟩
  have hB2_ab := (elimination_satisfiesB2 hf_hat hg_hat hφ hφ0 hg_phi he_gy).1
  have hB3_ab := (elimination_satisfiesB3 hf_hat hg_hat hφ hφ0 hg_phi he_gy).1
  have hB4_ab := (elimination_satisfiesB4 hf_hat hg_hat hφ hφ0 hg_phi he_gy).1
  have hB5_ab := (elimination_satisfiesB5 hf_hat hg_hat hφ hφ0 hg_phi he_gy).1
  have hbc := elimination_triangular_fold_cusp hf_hat hg_hat hφ hφ0 hg_phi he_gy
  have hfold_ab : HasNondegenerateFoldAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      HasNondegenerateFoldAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
    rw [hasNondegenerateFoldAt_iff, hasNondegenerateFoldAt_iff, h0_ab, hB1_ab, hB2_ab]
  have hufold_ab : HasUnfoldedFoldAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      HasUnfoldedFoldAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
    rw [hasUnfoldedFoldAt_iff, hasUnfoldedFoldAt_iff, hfold_ab, hB3_ab]
  have hpot_ab : IsPotentialCuspPointAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      IsPotentialCuspPointAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
    rw [isPotentialCuspPointAt_iff, isPotentialCuspPointAt_iff, h0_ab, hB1_ab, hB2_ab]
  have hcusp_ab : HasNondegenerateCuspAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      HasNondegenerateCuspAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
    rw [hasNondegenerateCuspAt_iff, hasNondegenerateCuspAt_iff, hpot_ab, hB4_ab]
  have hucusp_ab : HasUnfoldedCuspAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      HasUnfoldedCuspAt (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
    rw [hasUnfoldedCuspAt_iff, hasUnfoldedCuspAt_iff, hcusp_ab, hB5_ab]
  exact ⟨⟨hfold_ab, hbc.1, hfold_ab.trans hbc.1⟩,
    ⟨hufold_ab, hbc.2.2.1, hufold_ab.trans hbc.2.2.1⟩,
    ⟨hcusp_ab, hbc.2.2.2.2.1, hcusp_ab.trans hbc.2.2.2.2.1⟩,
    ⟨hucusp_ab, hbc.2.2.2.2.2.2, hucusp_ab.trans hbc.2.2.2.2.2.2⟩⟩

end EliminationFiniteDim

end SecondComponentElimination

/-! ### Part 3: Symmetric First-Component Variable Elimination Wrappers -/

section FirstComponentElimination

section GeneralFst

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : ℕ}
  {f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁} {g_hat : (E₁ × E₂) × (Fin m → ℝ) → E₂}
  {φ : E₂ × (Fin m → ℝ) → E₁} {x₀ : E₁} {y₀ : E₂} {β₀ : Fin m → ℝ} {e_fx : E₁ ≃L[ℝ] E₁}
  (hf_hat : ContDiffAt ℝ 3 f_hat ((x₀, y₀), β₀))
  (hg_hat : ContDiffAt ℝ 3 g_hat ((x₀, y₀), β₀))
  (hφ : ContDiffAt ℝ 3 φ (y₀, β₀))
  (hφ0 : φ (y₀, β₀) = x₀)
  (hf_phi : ∀ᶠ q in 𝓝 (y₀, β₀), f_hat ((φ q, q.1), q.2) = 0)
  (he_fx : e_fx.toContinuousLinearMap = fderiv ℝ (fun x ↦ f_hat ((x, y₀), β₀)) x₀)

private lemma fst_swap_setup
    (hf : ContDiffAt ℝ 3 f_hat ((x₀, y₀), β₀)) (hg : ContDiffAt ℝ 3 g_hat ((x₀, y₀), β₀)) :
    let sw := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
    (∀ᶠ p in 𝓝 ((y₀, x₀), β₀),
        (fun q : (E₂ × E₁) × (Fin m → ℝ) ↦
          (g_hat (sw q.1, q.2), f_hat (sw q.1, q.2))) p =
          sw.symm ((fun r ↦ (f_hat r, g_hat r)) (sw p.1, p.2))) ∧
      ContDiffAt ℝ 3 (fun p : (E₂ × E₁) × (Fin m → ℝ) ↦ g_hat (sw p.1, p.2)) ((y₀, x₀), β₀) ∧
      ContDiffAt ℝ 3 (fun p : (E₂ × E₁) × (Fin m → ℝ) ↦ f_hat (sw p.1, p.2)) ((y₀, x₀), β₀) := by
  intro sw
  have hsw : ContDiffAt ℝ 3 (fun p : (E₂ × E₁) × (Fin m → ℝ) ↦ (sw p.1, p.2)) ((y₀, x₀), β₀) :=
    (sw.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  exact ⟨Filter.Eventually.of_forall fun _ ↦ rfl,
    hg.comp ((y₀, x₀), β₀) hsw, hf.comp ((y₀, x₀), β₀) hsw⟩

private lemma elimReduced_swap_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : ℕ}
    (g_hat : (E₁ × E₂) × (Fin m → ℝ) → E₂) (φ : E₂ × (Fin m → ℝ) → E₁) :
    elimReduced (fun p : (E₂ × E₁) × (Fin m → ℝ) ↦
        g_hat (ContinuousLinearEquiv.prodComm ℝ E₂ E₁ p.1, p.2)) φ =
      elimReducedFst g_hat φ := by
  rw [elimReduced_def, elimReducedFst_def]
  ext q; rfl

include hf_hat hg_hat hφ hφ0 hf_phi he_fx

/-- Condition B0 equivalence when eliminating the first state variable $x = \phi(y, \beta)$. -/
theorem elimination_fst_satisfiesB0 :
    SatisfiesB0 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB0 (elimReducedFst g_hat φ) (y₀, β₀) := by
  obtain ⟨heq, hg_sw, hf_sw⟩ := fst_swap_setup hf_hat hg_hat
  let sw := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
  have h := (clmEquiv_satisfiesB0 (e₁ := sw) (e₂ := sw.symm)
    (f := fun r ↦ (f_hat r, g_hat r)) heq).symm.trans
    (elimination_reduced_satisfiesB0 hg_sw hf_sw hφ hφ0 hf_phi he_fx)
  rwa [elimReduced_swap_eq] at h

/-- Condition B2 equivalence when eliminating the first state variable $x = \phi(y, \beta)$. -/
theorem elimination_fst_satisfiesB2 :
    SatisfiesB2 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB2 (elimReducedFst g_hat φ) (y₀, β₀) := by
  obtain ⟨heq, hg_sw, hf_sw⟩ := fst_swap_setup hf_hat hg_hat
  let sw := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
  have h := (clmEquiv_satisfiesB2 (e₁ := sw) (e₂ := sw.symm)
    (f := fun r ↦ (f_hat r, g_hat r)) heq).symm.trans
    (elimination_reduced_satisfiesB2 hg_sw hf_sw hφ hφ0 hf_phi he_fx)
  rwa [elimReduced_swap_eq] at h

/-- `SatisfiesB3By` equivalence when eliminating the first state variable $x = \phi(y, \beta)$. -/
theorem elimination_fst_satisfiesB3By (i : Fin m) :
    SatisfiesB3By (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i ↔
      SatisfiesB3By (elimReducedFst g_hat φ) (y₀, β₀) i := by
  obtain ⟨heq, hg_sw, hf_sw⟩ := fst_swap_setup hf_hat hg_hat
  let sw := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
  have h := (clmEquiv_satisfiesB3By (e₁ := sw) (e₂ := sw.symm)
    (f := fun r ↦ (f_hat r, g_hat r)) heq i).symm.trans
    (elimination_reduced_satisfiesB3By hg_sw hf_sw hφ hφ0 hf_phi he_fx i)
  rwa [elimReduced_swap_eq] at h

/-- Condition B3 equivalence when eliminating the first state variable $x = \phi(y, \beta)$. -/
theorem elimination_fst_satisfiesB3 :
    SatisfiesB3 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB3 (elimReducedFst g_hat φ) (y₀, β₀) := by
  obtain ⟨heq, hg_sw, hf_sw⟩ := fst_swap_setup hf_hat hg_hat
  let sw := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
  have h := (clmEquiv_satisfiesB3 (e₁ := sw) (e₂ := sw.symm)
    (f := fun r ↦ (f_hat r, g_hat r)) heq).symm.trans
    (elimination_reduced_satisfiesB3 hg_sw hf_sw hφ hφ0 hf_phi he_fx)
  rwa [elimReduced_swap_eq] at h

/-- Condition B4 equivalence when eliminating the first state variable $x = \phi(y, \beta)$. -/
theorem elimination_fst_satisfiesB4 :
    SatisfiesB4 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB4 (elimReducedFst g_hat φ) (y₀, β₀) := by
  obtain ⟨heq, hg_sw, hf_sw⟩ := fst_swap_setup hf_hat hg_hat
  let sw := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
  have h := (clmEquiv_satisfiesB4 (e₁ := sw) (e₂ := sw.symm)
    (f := fun r ↦ (f_hat r, g_hat r)) heq).symm.trans
    (elimination_reduced_satisfiesB4 hg_sw hf_sw hφ hφ0 hf_phi he_fx)
  rwa [elimReduced_swap_eq] at h

/-- `SatisfiesB5By` equivalence when eliminating the first state variable $x = \phi(y, \beta)$. -/
theorem elimination_fst_satisfiesB5By (i j : Fin m) :
    SatisfiesB5By (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i j ↔
      SatisfiesB5By (elimReducedFst g_hat φ) (y₀, β₀) i j := by
  obtain ⟨heq, hg_sw, hf_sw⟩ := fst_swap_setup hf_hat hg_hat
  let sw := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
  have h := (clmEquiv_satisfiesB5By (e₁ := sw) (e₂ := sw.symm)
    (f := fun r ↦ (f_hat r, g_hat r)) heq i j).symm.trans
    (elimination_reduced_satisfiesB5By hg_sw hf_sw hφ hφ0 hf_phi he_fx i j)
  rwa [elimReduced_swap_eq] at h

/-- Condition B5 equivalence when eliminating the first state variable $x = \phi(y, \beta)$. -/
theorem elimination_fst_satisfiesB5 :
    SatisfiesB5 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
      SatisfiesB5 (elimReducedFst g_hat φ) (y₀, β₀) := by
  obtain ⟨heq, hg_sw, hf_sw⟩ := fst_swap_setup hf_hat hg_hat
  let sw := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
  have h := (clmEquiv_satisfiesB5 (e₁ := sw) (e₂ := sw.symm)
    (f := fun r ↦ (f_hat r, g_hat r)) heq).symm.trans
    (elimination_reduced_satisfiesB5 hg_sw hf_sw hφ hφ0 hf_phi he_fx)
  rwa [elimReduced_swap_eq] at h

end GeneralFst

section FiniteDimFst

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {m : ℕ}
  {f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁} {g_hat : (E₁ × E₂) × (Fin m → ℝ) → E₂}
  {φ : E₂ × (Fin m → ℝ) → E₁} {x₀ : E₁} {y₀ : E₂} {β₀ : Fin m → ℝ} {e_fx : E₁ ≃L[ℝ] E₁}

/-- Fold and cusp bifurcation equivalence when eliminating the first state variable
$x = \phi(y, \beta)$ at a point that is simply degenerate for both $(\hat{f}, \hat{g})$ and the
reduced map $g(y, \beta) = \hat{g}((\phi(y, \beta), y), \beta)$. -/
theorem elimination_fst_fold_cusp
    (hf_hat : ContDiffAt ℝ 3 f_hat ((x₀, y₀), β₀))
    (hg_hat : ContDiffAt ℝ 3 g_hat ((x₀, y₀), β₀))
    (hφ : ContDiffAt ℝ 3 φ (y₀, β₀)) (hφ0 : φ (y₀, β₀) = x₀)
    (hf_phi : ∀ᶠ q in 𝓝 (y₀, β₀), f_hat ((φ q, q.1), q.2) = 0)
    (he_fx : e_fx.toContinuousLinearMap = fderiv ℝ (fun x ↦ f_hat ((x, y₀), β₀)) x₀)
    (hB1_hat : SatisfiesB1 (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀))
    (hB1_red : SatisfiesB1 (elimReducedFst g_hat φ) (y₀, β₀)) :
    (HasNondegenerateFoldAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasNondegenerateFoldAt (elimReducedFst g_hat φ) (y₀, β₀)) ∧
      (HasUnfoldedFoldAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasUnfoldedFoldAt (elimReducedFst g_hat φ) (y₀, β₀)) ∧
      (HasNondegenerateCuspAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasNondegenerateCuspAt (elimReducedFst g_hat φ) (y₀, β₀)) ∧
      (HasUnfoldedCuspAt (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) ↔
        HasUnfoldedCuspAt (elimReducedFst g_hat φ) (y₀, β₀)) := by
  obtain ⟨heq, hg_sw, hf_sw⟩ := fst_swap_setup hf_hat hg_hat
  let sw := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
  have hB1_sw : SatisfiesB1 (fun p : (E₂ × E₁) × (Fin m → ℝ) ↦
      (g_hat (sw p.1, p.2), f_hat (sw p.1, p.2))) ((y₀, x₀), β₀) :=
    (clmConj_satisfiesB1 (e := sw) (f := fun r ↦ (f_hat r, g_hat r)) heq).mpr hB1_hat
  have hB1_tri : SatisfiesB1 (elimTriangular
      (fun p : (E₂ × E₁) × (Fin m → ℝ) ↦ g_hat (sw p.1, p.2)) φ) ((y₀, x₀), β₀) := by
    refine (elimination_satisfiesB1_triangular_iff hg_sw hφ hφ0).mpr ?_
    rwa [elimReduced_swap_eq]
  have hconj := clmConj_fold_cusp (e := sw) (f := fun r ↦ (f_hat r, g_hat r)) heq
  have helim := elimination_fold_cusp hg_sw hf_sw hφ hφ0 hf_phi he_fx hB1_sw hB1_tri
  rw [elimReduced_swap_eq] at helim
  exact ⟨hconj.1.symm.trans helim.1.2.2, hconj.2.2.1.symm.trans helim.2.1.2.2,
    hconj.2.2.2.2.1.symm.trans helim.2.2.1.2.2,
    hconj.2.2.2.2.2.2.symm.trans helim.2.2.2.2.2⟩

end FiniteDimFst

end FirstComponentElimination

end Papers.arxiv_2609_07265
