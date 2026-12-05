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

public import Papers.arxiv_2609_07265.BifurcationConditions

import PaperLib.Analysis.ODE.PowerLawKinetics
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Coordinate Changes for Fold and Cusp Bifurcations

Formalization of continuous linear isomorphism invariance and Section 3.5 (*Changing coordinates*)
together with Appendix A.1 of Murad Banaji, *"On the computation of fold and cusp bifurcations in
mass action networks via dual equations"* (`arXiv:2609.07265`), inside
`namespace Papers.arxiv_2609_07265`, under standard Lean axioms.

## Main declarations
- `clmEquiv_stateJac`–`clmEquiv_dirParamStateJac`, `clmEquiv_satisfiesB0`–`clmEquiv_satisfiesB5`,
  `clmEquiv_satisfiesB3By`, `clmEquiv_satisfiesB5By`, `clmConj_satisfiesB1`, `clmConj_fold_cusp`:
  invariance of Taylor forms and bifurcation conditions under continuous linear equivalences on
  state and target spaces.
- `coord_stateJac`, `coord_quadForm_general`, `coord_quadForm_diag`, `coord_paramPartial`,
  `coord_cuspDiff`, `coord_dirParamDeriv`, `coord_cuspTransversality`,
  `coord_satisfiesB0`–`coord_satisfiesB5`, `coord_satisfiesB3By`, `coord_satisfiesB5By`,
  `coord_fold_cusp`: invariance of Conditions B0–B5 and fold/cusp bifurcations under smooth
  parameter-dependent changes of state coordinates.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 3.5,
  Proposition `\label{prop:coord}` (lines 365–376), and Appendix A.1 (lines 1231–1260).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_07265

open Filter Polynomial Set Topology
open scoped ContDiff

/-! ### Part 0: Continuous Linear Isomorphism Invariance -/

section CLMEquiv

section GeneralCLMEquiv

variable {E₁ E₁' E₂ E₂' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁']
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂']
  {m : ℕ} {e₁ : E₁' ≃L[ℝ] E₁} {e₂ : E₂ ≃L[ℝ] E₂'}
  {f : E₁ × (Fin m → ℝ) → E₂} {f' : E₁' × (Fin m → ℝ) → E₂'} {y₀' : E₁'} {β₀ : Fin m → ℝ}

private lemma clmEquiv_slices (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) :
    ((fun y' ↦ f' (y', β₀)) =ᶠ[𝓝 y₀'] fun y' ↦ e₂ (f (e₁ y', β₀))) ∧
      ((fun β ↦ f' (y₀', β)) =ᶠ[𝓝 β₀] fun β ↦ e₂ (f (e₁ y₀', β))) ∧
      ∀ᶠ β in 𝓝 β₀, (fun y' ↦ f' (y', β)) =ᶠ[𝓝 y₀'] fun y' ↦ e₂ (f (e₁ y', β)) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp heq
  exact ⟨Filter.mem_of_superset hU fun _ hy' ↦ hUV (mk_mem_prod hy' (mem_of_mem_nhds hV)),
    Filter.mem_of_superset hV fun _ hβ ↦ hUV (mk_mem_prod (mem_of_mem_nhds hU) hβ),
    Filter.mem_of_superset hV fun _ hβ ↦ Filter.mem_of_superset hU fun _ hy' ↦
      hUV (mk_mem_prod hy' hβ)⟩

/-- Transformation of `stateJac` under continuous linear equivalences on domain and codomain. -/
theorem clmEquiv_stateJac (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) :
    stateJac f' (y₀', β₀) =
      e₂.toContinuousLinearMap.comp
        ((stateJac f (e₁ y₀', β₀)).comp e₁.toContinuousLinearMap) := by
  rw [stateJac_def, stateJac_def, (clmEquiv_slices heq).1.fderiv_eq]
  change fderiv ℝ (e₂ ∘ (fun y ↦ f (y, β₀)) ∘ e₁) y₀' = _
  rw [e₂.comp_fderiv, e₁.comp_right_fderiv]

/-- Transformation of `paramDeriv` under continuous linear equivalences on domain and codomain. -/
theorem clmEquiv_paramDeriv (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) :
    paramDeriv f' (y₀', β₀) = e₂.toContinuousLinearMap.comp (paramDeriv f (e₁ y₀', β₀)) := by
  rw [paramDeriv_def, paramDeriv_def, (clmEquiv_slices heq).2.1.fderiv_eq]
  change fderiv ℝ (e₂ ∘ fun β ↦ f (e₁ y₀', β)) β₀ = _; rw [e₂.comp_fderiv]

/-- Transformation of `paramPartial` under continuous linear equivalences. -/
theorem clmEquiv_paramPartial (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2)))
    (i : Fin m) :
    paramPartial f' (y₀', β₀) i = e₂ (paramPartial f (e₁ y₀', β₀) i) := by
  rw [paramPartial_def, paramPartial_def, clmEquiv_paramDeriv heq]; rfl

/-- Transformation of `dirParamDeriv` under continuous linear equivalences. -/
theorem clmEquiv_dirParamDeriv (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2)))
    (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv f' (y₀', β₀) i j K₁ K₂ = e₂ (dirParamDeriv f (e₁ y₀', β₀) i j K₁ K₂) := by
  rw [dirParamDeriv_def, dirParamDeriv_def, clmEquiv_paramPartial heq, clmEquiv_paramPartial heq,
    map_add, map_smul, map_smul]

/-- Transformation of `quadForm` under continuous linear equivalences. -/
theorem clmEquiv_quadForm (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) (u' v' : E₁') :
    quadForm f' (y₀', β₀) u' v' = e₂ (quadForm f (e₁ y₀', β₀) (e₁ u') (e₁ v')) := by
  rw [quadForm_def, quadForm_def, ((clmEquiv_slices heq).1.iteratedFDeriv ℝ 2).self_of_nhds]
  change iteratedFDeriv ℝ 2 (e₂ ∘ ((fun y ↦ f (y, β₀)) ∘ e₁)) y₀' ![u', v'] = _
  rw [e₂.iteratedFDeriv_comp_left, e₁.iteratedFDeriv_comp_right]
  have hvec : (fun i : Fin 2 ↦ e₁ (![u', v'] i)) = ![e₁ u', e₁ v'] := by ext i; fin_cases i <;> rfl
  simp [hvec]

/-- Transformation of `cubicForm` under continuous linear equivalences. -/
theorem clmEquiv_cubicForm (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2)))
    (u₁' u₂' u₃' : E₁') :
    cubicForm f' (y₀', β₀) u₁' u₂' u₃' =
      e₂ (cubicForm f (e₁ y₀', β₀) (e₁ u₁') (e₁ u₂') (e₁ u₃')) := by
  rw [cubicForm_def, cubicForm_def, ((clmEquiv_slices heq).1.iteratedFDeriv ℝ 3).self_of_nhds]
  change iteratedFDeriv ℝ 3 (e₂ ∘ ((fun y ↦ f (y, β₀)) ∘ e₁)) y₀' ![u₁', u₂', u₃'] = _
  rw [e₂.iteratedFDeriv_comp_left, e₁.iteratedFDeriv_comp_right]
  have hvec : (fun i : Fin 3 ↦ e₁ (![u₁', u₂', u₃'] i)) = ![e₁ u₁', e₁ u₂', e₁ u₃'] := by
    ext i; fin_cases i <;> rfl
  simp [hvec]

/-- Transformation of `dirParamStateJac` under continuous linear equivalences. -/
theorem clmEquiv_dirParamStateJac (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2)))
    (i j : Fin m) (K₁ K₂ : ℝ) (q' : E₁') :
    dirParamStateJac f' (y₀', β₀) i j K₁ K₂ q' =
      e₂ (dirParamStateJac f (e₁ y₀', β₀) i j K₁ K₂ (e₁ q')) := by
  have hev : (fun β ↦ stateJac f' (y₀', β) q') =ᶠ[𝓝 β₀]
      fun β ↦ e₂ (stateJac f (e₁ y₀', β) (e₁ q')) := by
    filter_upwards [(clmEquiv_slices heq).2.2] with β hβ
    rw [stateJac_apply, stateJac_apply, hβ.fderiv_eq]
    change fderiv ℝ (e₂ ∘ (fun y ↦ f (y, β)) ∘ e₁) y₀' q' = _
    rw [e₂.comp_fderiv, e₁.comp_right_fderiv]; rfl
  rw [dirParamStateJac_eq_fderiv, dirParamStateJac_eq_fderiv, hev.fderiv_eq]
  change fderiv ℝ (e₂ ∘ fun β ↦ stateJac f (e₁ y₀', β) (e₁ q')) β₀ _ = _; rw [e₂.comp_fderiv]; rfl

private lemma clmEquiv_ker_range (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) :
    (∀ q', q' ∈ LinearMap.ker (stateJac f' (y₀', β₀)).toLinearMap ↔
        e₁ q' ∈ LinearMap.ker (stateJac f (e₁ y₀', β₀)).toLinearMap) ∧
      (∀ w, e₂ w ∈ LinearMap.range (stateJac f' (y₀', β₀)).toLinearMap ↔
        w ∈ LinearMap.range (stateJac f (e₁ y₀', β₀)).toLinearMap) := by
  refine ⟨fun q' ↦ by simp [LinearMap.mem_ker, clmEquiv_stateJac heq], fun w ↦ ?_⟩
  rw [clmEquiv_stateJac heq]
  exact ⟨fun ⟨u', hu'⟩ ↦ ⟨e₁ u', e₂.injective hu'⟩,
    fun ⟨u, hu⟩ ↦ ⟨e₁.symm u, by have hu0 : stateJac f (e₁ y₀', β₀) u = w := hu; simp [hu0]⟩⟩

/-- Equivalence of kernel `finrank` under continuous linear equivalences. -/
theorem clmEquiv_finrank_ker (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) :
    Module.finrank ℝ (LinearMap.ker (stateJac f' (y₀', β₀)).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (stateJac f (e₁ y₀', β₀)).toLinearMap) := by
  have hk := (clmEquiv_ker_range heq).1
  exact LinearEquiv.finrank_eq
    { toFun := fun q' ↦ ⟨e₁ q'.1, (hk q'.1).mp q'.2⟩
      invFun := fun q ↦ ⟨e₁.symm q.1, (hk (e₁.symm q.1)).mpr (by simp [q.2])⟩
      left_inv := fun q' ↦ Subtype.ext (e₁.symm_apply_apply q'.1)
      right_inv := fun q ↦ Subtype.ext (e₁.apply_symm_apply q.1)
      map_add' := fun a b ↦ Subtype.ext (map_add e₁ a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul e₁ c a.1) }

/-- Invariance of Condition B0 under continuous linear equivalences. -/
theorem clmEquiv_satisfiesB0 (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) :
    SatisfiesB0 f' (y₀', β₀) ↔ SatisfiesB0 f (e₁ y₀', β₀) := by
  rw [satisfiesB0_iff, satisfiesB0_iff, clmEquiv_finrank_ker heq]

/-- Invariance of Condition B2 under continuous linear equivalences. -/
theorem clmEquiv_satisfiesB2 (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) :
    SatisfiesB2 f' (y₀', β₀) ↔ SatisfiesB2 f (e₁ y₀', β₀) := by
  obtain ⟨hk, hr⟩ := clmEquiv_ker_range heq
  rw [satisfiesB2_iff, satisfiesB2_iff]
  refine ⟨fun h q hqk hqn ↦ ?_, fun h q' hq'k hq'n ↦ ?_⟩
  · have hm := h (e₁.symm q) ((hk _).mpr (by simp [hqk])) (by simpa using hqn)
    rw [clmEquiv_quadForm heq, e₁.apply_symm_apply, hr] at hm; exact hm
  · rw [clmEquiv_quadForm heq, hr]; exact h (e₁ q') ((hk q').mp hq'k) (by simpa using hq'n)

/-- Invariance of `SatisfiesB3By` under continuous linear equivalences. -/
theorem clmEquiv_satisfiesB3By (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2)))
    (i : Fin m) :
    SatisfiesB3By f' (y₀', β₀) i ↔ SatisfiesB3By f (e₁ y₀', β₀) i := by
  rw [satisfiesB3By_iff, satisfiesB3By_iff, clmEquiv_paramPartial heq, (clmEquiv_ker_range heq).2]

/-- Invariance of Condition B3 under continuous linear equivalences. -/
theorem clmEquiv_satisfiesB3 (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) :
    SatisfiesB3 f' (y₀', β₀) ↔ SatisfiesB3 f (e₁ y₀', β₀) := by
  simp only [satisfiesB3_iff, clmEquiv_satisfiesB3By heq]

/-- Invariance of Condition B4 under continuous linear equivalences. -/
theorem clmEquiv_satisfiesB4 (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) :
    SatisfiesB4 f' (y₀', β₀) ↔ SatisfiesB4 f (e₁ y₀', β₀) := by
  obtain ⟨hk, hr⟩ := clmEquiv_ker_range heq
  rw [satisfiesB4_iff, satisfiesB4_iff]
  refine ⟨fun hB4 q hqk hqn h hh ↦ ?_, fun hB4 q' hq'k hq'n h' hh' ↦ ?_⟩
  · have hnot := hB4 (e₁.symm q) ((hk _).mpr (by simp [hqk])) (by simpa using hqn) (e₁.symm h)
      (by rw [clmEquiv_stateJac heq, clmEquiv_quadForm heq]; simp [hh])
    rw [clmEquiv_cubicForm heq, clmEquiv_quadForm heq, e₁.apply_symm_apply, e₁.apply_symm_apply,
      ← map_nsmul, ← map_sub, hr] at hnot; exact hnot
  · rw [clmEquiv_cubicForm heq, clmEquiv_quadForm heq, ← map_nsmul, ← map_sub, hr]
    exact hB4 (e₁ q') ((hk q').mp hq'k) (by simpa using hq'n) (e₁ h')
      (e₂.injective (by simpa [clmEquiv_stateJac heq, clmEquiv_quadForm heq] using hh'))

/-- Invariance of `SatisfiesB5By` under continuous linear equivalences. -/
theorem clmEquiv_satisfiesB5By (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2)))
    (i j : Fin m) :
    SatisfiesB5By f' (y₀', β₀) i j ↔ SatisfiesB5By f (e₁ y₀', β₀) i j := by
  obtain ⟨hk, hr⟩ := clmEquiv_ker_range heq
  rw [satisfiesB5By_iff, satisfiesB5By_iff]
  refine forall₃_congr fun K₁ K₂ _ ↦ ?_
  have hD : dirParamDeriv f' (y₀', β₀) i j K₁ K₂ ∈
        LinearMap.range (stateJac f' (y₀', β₀)).toLinearMap ↔
      dirParamDeriv f (e₁ y₀', β₀) i j K₁ K₂ ∈
        LinearMap.range (stateJac f (e₁ y₀', β₀)).toLinearMap := by
    rw [clmEquiv_dirParamDeriv heq, hr]
  refine or_congr (not_congr hD) (and_congr hD ⟨fun h q hqk hqn w hw ↦ ?_,
    fun h q' hq'k hq'n w' hw' ↦ ?_⟩)
  · have hnot := h (e₁.symm q) ((hk _).mpr (by simp [hqk])) (by simpa using hqn) (e₁.symm w)
      (by rw [clmEquiv_stateJac heq, clmEquiv_dirParamDeriv heq]; simp [hw])
    rw [clmEquiv_dirParamStateJac heq, clmEquiv_quadForm heq, e₁.apply_symm_apply,
      e₁.apply_symm_apply, ← map_sub, hr] at hnot; exact hnot
  · rw [clmEquiv_dirParamStateJac heq, clmEquiv_quadForm heq, ← map_sub, hr]
    exact h (e₁ q') ((hk q').mp hq'k) (by simpa using hq'n) (e₁ w')
      (e₂.injective (by simpa [clmEquiv_stateJac heq, clmEquiv_dirParamDeriv heq] using hw'))

/-- Invariance of Condition B5 under continuous linear equivalences. -/
theorem clmEquiv_satisfiesB5 (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e₂ (f (e₁ p.1, p.2))) :
    SatisfiesB5 f' (y₀', β₀) ↔ SatisfiesB5 f (e₁ y₀', β₀) := by
  simp only [satisfiesB5_iff, clmEquiv_satisfiesB5By heq]

end GeneralCLMEquiv

section CLMConj

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {m : ℕ}
  {e : E' ≃L[ℝ] E} {f : E × (Fin m → ℝ) → E} {f' : E' × (Fin m → ℝ) → E'}
  {y₀' : E'} {β₀ : Fin m → ℝ}

/-- Invariance of Condition B1 under conjugation by a continuous linear equivalence
$e : E' \simeq_L E$. -/
theorem clmConj_satisfiesB1 (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e.symm (f (e p.1, p.2))) :
    SatisfiesB1 f' (y₀', β₀) ↔ SatisfiesB1 f (e y₀', β₀) :=
  satisfiesB1_conj_equiv e.symm (by rw [clmEquiv_stateJac heq]; ext v; rfl)

/-- Full equivalence of fold and cusp bifurcation predicates under conjugation by a continuous
linear equivalence $e : E' \simeq_L E$. -/
theorem clmConj_fold_cusp (heq : ∀ᶠ p in 𝓝 (y₀', β₀), f' p = e.symm (f (e p.1, p.2))) :
    (HasNondegenerateFoldAt f' (y₀', β₀) ↔ HasNondegenerateFoldAt f (e y₀', β₀)) ∧
      (∀ i : Fin m,
        HasUnfoldedFoldByAt f' (y₀', β₀) i ↔ HasUnfoldedFoldByAt f (e y₀', β₀) i) ∧
      (HasUnfoldedFoldAt f' (y₀', β₀) ↔ HasUnfoldedFoldAt f (e y₀', β₀)) ∧
      (IsPotentialCuspPointAt f' (y₀', β₀) ↔ IsPotentialCuspPointAt f (e y₀', β₀)) ∧
      (HasNondegenerateCuspAt f' (y₀', β₀) ↔ HasNondegenerateCuspAt f (e y₀', β₀)) ∧
      (∀ i j : Fin m,
        HasUnfoldedCuspByAt f' (y₀', β₀) i j ↔ HasUnfoldedCuspByAt f (e y₀', β₀) i j) ∧
      (HasUnfoldedCuspAt f' (y₀', β₀) ↔ HasUnfoldedCuspAt f (e y₀', β₀)) := by
  have h0 : f' (y₀', β₀) = 0 ↔ f (e y₀', β₀) = 0 := by
    rw [heq.self_of_nhds]; exact e.symm.map_eq_zero_iff
  have hB1 := clmConj_satisfiesB1 heq; have hB2 := clmEquiv_satisfiesB2 heq
  have hfold : HasNondegenerateFoldAt f' (y₀', β₀) ↔ HasNondegenerateFoldAt f (e y₀', β₀) := by
    rw [hasNondegenerateFoldAt_iff, hasNondegenerateFoldAt_iff, h0, hB1, hB2]
  have hpot : IsPotentialCuspPointAt f' (y₀', β₀) ↔ IsPotentialCuspPointAt f (e y₀', β₀) := by
    rw [isPotentialCuspPointAt_iff, isPotentialCuspPointAt_iff, h0, hB1, hB2]
  have hcusp : HasNondegenerateCuspAt f' (y₀', β₀) ↔ HasNondegenerateCuspAt f (e y₀', β₀) := by
    rw [hasNondegenerateCuspAt_iff, hasNondegenerateCuspAt_iff, hpot, clmEquiv_satisfiesB4 heq]
  exact ⟨hfold, fun i ↦ by rw [hasUnfoldedFoldByAt_iff, hasUnfoldedFoldByAt_iff, hfold,
      clmEquiv_satisfiesB3By heq i],
    by rw [hasUnfoldedFoldAt_iff, hasUnfoldedFoldAt_iff, hfold, clmEquiv_satisfiesB3 heq],
    hpot, hcusp, fun i j ↦ by rw [hasUnfoldedCuspByAt_iff, hasUnfoldedCuspByAt_iff, hcusp,
      clmEquiv_satisfiesB5By heq i j],
    by rw [hasUnfoldedCuspAt_iff, hasUnfoldedCuspAt_iff, hcusp, clmEquiv_satisfiesB5 heq]⟩

end CLMConj

end CLMEquiv

/-! ### Higher-Order Calculus Helpers -/

section CalculusHelpers

private lemma hasFDerivAt_clm_apply_of_eq_zero {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : X → Y →L[ℝ] Z} {u : X → Y} {u' : X →L[ℝ] Y} {x₀ : X}
    (hA : ContinuousAt A x₀) (hu : HasFDerivAt u u' x₀) (hu0 : u x₀ = 0) :
    HasFDerivAt (fun x ↦ A x (u x)) ((A x₀).comp u') x₀ := by
  have h0 : HasFDerivAt (fun q : Y × X ↦ A q.2 q.1)
      ((A x₀).comp (ContinuousLinearMap.fst ℝ Y X)) (u x₀, x₀) := by
    rw [hu0]; exact hA.hasFDerivAt_clm_apply_zero
  simpa [Function.comp_def, ContinuousLinearMap.comp_assoc] using
    h0.comp (f := fun x ↦ (u x, x)) x₀ (hu.prodMk (hasFDerivAt_id x₀))

private lemma contDiffAt_stateJac {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {m : ℕ} {k : ℕ∞ω} {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ (k + 1) f p₀) : ContDiffAt ℝ k (stateJac f) p₀ := by
  have hev : stateJac f =ᶠ[𝓝 p₀] fun z ↦ (fderiv ℝ f z).comp (.inl ℝ E₁ (Fin m → ℝ)) := by
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ k + 1)).eventually (by simp)] with z hz
    exact stateJac_eq_fderiv_comp_inl (hz.differentiableAt one_ne_zero)
  exact ((hf.fderiv_right le_rfl).clm_comp contDiffAt_const).congr_of_eventuallyEq hev

private lemma fderiv_stateJac_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {m : ℕ} {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 2 f p₀) (q u : E₁) (v : Fin m → ℝ) :
    DifferentiableAt ℝ (fun z ↦ stateJac f z q) p₀ ∧
      fderiv ℝ (fun z ↦ stateJac f z q) p₀ (u, v) =
        quadForm f p₀ u q + fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2 v := by
  have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
  have hdiff : DifferentiableAt ℝ (fun z ↦ stateJac f z q) p₀ :=
    ((contDiffAt_stateJac (k := 1) (h2 ▸ hf)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const q)
  refine ⟨hdiff, ?_⟩
  rw [show (u, v) = (u, 0) + (0, v) by simp, map_add]
  have hinl : fderiv ℝ (fun z ↦ stateJac f z q) p₀ (u, 0) =
      fderiv ℝ (fun y ↦ stateJac f (y, p₀.2) q) p₀.1 u := by
    have hcomp := (hdiff.hasFDerivAt.comp p₀.1
      (hasFDerivAt_prodMk_left p₀.1 p₀.2 : HasFDerivAt _ (.inl ℝ E₁ (Fin m → ℝ)) p₀.1)).fderiv
    exact (DFunLike.congr_fun hcomp u).symm
  have hinr : fderiv ℝ (fun z ↦ stateJac f z q) p₀ (0, v) =
      fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2 v := by
    have hcomp := (hdiff.hasFDerivAt.comp p₀.2
      (hasFDerivAt_prodMk_right p₀.1 p₀.2 : HasFDerivAt _ (.inr ℝ E₁ (Fin m → ℝ)) p₀.2)).fderiv
    exact (DFunLike.congr_fun hcomp v).symm
  have hy_cd : ContDiffAt ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1 :=
    hf.comp p₀.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hy_eq : fderiv ℝ (fun y ↦ stateJac f (y, p₀.2) q) p₀.1 u = quadForm f p₀ u q := by
    have hfun : (fun y ↦ stateJac f (y, p₀.2) q) = fun y ↦ fderiv ℝ (fun y' ↦ f (y', p₀.2)) y q :=
      funext fun y ↦ stateJac_apply f (y, p₀.2) q
    rw [hfun, (hy_cd.hasFDerivAt_fderiv_apply le_rfl q).fderiv, ContinuousLinearMap.flip_apply,
      quadForm_eq_fderiv_fderiv]
  rw [hinl, hinr, hy_eq]

private lemma iteratedDeriv_three_comp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {γ : ℝ → X} (hg : ContDiffAt ℝ 3 g (γ 0)) (hγ : ContDiffAt ℝ 3 γ 0) :
    iteratedDeriv 3 (g ∘ γ) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ 0) (_root_.deriv γ 0) (_root_.deriv γ 0)
          (_root_.deriv γ 0) +
        3 • fderiv ℝ (fderiv ℝ g) (γ 0) (_root_.deriv γ 0) (iteratedDeriv 2 γ 0) +
        fderiv ℝ g (γ 0) (iteratedDeriv 3 γ 0) := by
  have hev2 : iteratedDeriv 2 (g ∘ γ) =ᶠ[𝓝 0] fun t ↦
      fderiv ℝ (fderiv ℝ g) (γ t) (_root_.deriv γ t) (_root_.deriv γ t) +
        fderiv ℝ g (γ t) (iteratedDeriv 2 γ t) := by
    filter_upwards [hγ.continuousAt.eventually
        ((hg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)),
      (hγ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)] with t hgt hγt
    exact TauCeti.iteratedDeriv_two_comp hgt hγt
  have hγ_d0 : HasDerivAt γ (_root_.deriv γ 0) 0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hd1_cd : ContDiffAt ℝ 2 (_root_.deriv γ) 0 :=
    (hγ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hd1_has : HasDerivAt (_root_.deriv γ) (iteratedDeriv 2 γ 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd1_cd.differentiableAt (by norm_num)).hasDerivAt
  have hd2_eq : iteratedDeriv 2 γ = fun t ↦ fderiv ℝ (_root_.deriv γ) t 1 := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
  have hd2_has : HasDerivAt (iteratedDeriv 2 γ) (iteratedDeriv 3 γ 0) 0 := by
    have hcd : ContDiffAt ℝ 1 (iteratedDeriv 2 γ) 0 := by
      rw [hd2_eq]; exact (hd1_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have h0 := (hcd.differentiableAt one_ne_zero).hasDerivAt
    rwa [← iteratedDeriv_succ] at h0
  have hDg : HasDerivAt (fun t ↦ fderiv ℝ g (γ t))
      (fderiv ℝ (fderiv ℝ g) (γ 0) (_root_.deriv γ 0)) 0 :=
    (hg.hasFDerivAt_fderiv (by norm_num)).comp_hasDerivAt 0 hγ_d0
  have hD2g : HasDerivAt (fun t ↦ fderiv ℝ (fderiv ℝ g) (γ t))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ 0) (_root_.deriv γ 0)) 0 :=
    ((hg.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).comp_hasDerivAt 0 hγ_d0
  have htot := ((hD2g.clm_apply hd1_has).clm_apply hd1_has).fun_add (hDg.clm_apply hd2_has)
  have hsymm : fderiv ℝ (fderiv ℝ g) (γ 0) (iteratedDeriv 2 γ 0) (_root_.deriv γ 0) =
      fderiv ℝ (fderiv ℝ g) (γ 0) (_root_.deriv γ 0) (iteratedDeriv 2 γ 0) :=
    ((hg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).isSymmSndFDerivAt (by simp)).eq _ _
  rw [iteratedDeriv_succ, hev2.deriv_eq, htot.deriv, add_apply, hsymm,
    show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]; abel

private lemma differentiableAt_iteratedFDeriv_two_clm_apply_of_eq_zero {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : X → Y →L[ℝ] Z} {R : X → Y} {w : X → Z} {x₀ : X}
    (hA : ContDiffAt ℝ 2 A x₀) (hR : ContDiffAt ℝ 3 R x₀) (hR0 : R x₀ = 0)
    (hw : w =ᶠ[𝓝 x₀] fun x ↦ A x (R x)) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ 2 w) x₀ ∧
      ∀ u : X, iteratedFDeriv ℝ 3 w x₀ ![u, u, u] =
        iteratedDeriv 3 (fun t : ℝ ↦ w (x₀ + t • u)) 0 := by
  have hw_cd2 : ContDiffAt ℝ 2 w x₀ :=
    (hA.clm_apply (hR.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))).congr_of_eventuallyEq hw
  have hDR_cd2 : ContDiffAt ℝ 2 (fderiv ℝ R) x₀ := hR.fderiv_right (m := 2) (by norm_num)
  have hA1 : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 A x :=
    (hA.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)
  have hR1 : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 R x :=
    (hR.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)
  let flipA := (ContinuousLinearMap.flipₗᵢ ℝ X Y Z).toContinuousLinearEquiv
  let L : X → Y →L[ℝ] X →L[ℝ] Z := fun x ↦ flipA (fderiv ℝ A x)
  have hL_cd1 : ContDiffAt ℝ 1 L x₀ :=
    flipA.contDiff.contDiffAt.comp x₀ (hA.fderiv_right (m := 1) (by norm_num))
  let S₁ : X → X →L[ℝ] Z := fun x ↦ (A x).comp (fderiv ℝ R x)
  let S₂ : X → X →L[ℝ] Z := fun x ↦ L x (R x)
  have hS₁_cd2 : ContDiffAt ℝ 2 S₁ x₀ := hA.clm_comp hDR_cd2
  have hS₁_diff : DifferentiableAt ℝ (fderiv ℝ S₁) x₀ :=
    (hS₁_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hS₂_ev : fderiv ℝ S₂ =ᶠ[𝓝 x₀]
      fun x ↦ (L x).comp (fderiv ℝ R x) + (fderiv ℝ L x).flip (R x) := by
    filter_upwards [hL_cd1.eventually (by simp), hR1] with x hLx hRx
    exact fderiv_clm_apply (hLx.differentiableAt one_ne_zero) (hRx.differentiableAt one_ne_zero)
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ X Y (X →L[ℝ] Z)).toContinuousLinearEquiv
  have hS₂b_diff : DifferentiableAt ℝ (fun x ↦ (fderiv ℝ L x).flip (R x)) x₀ := by
    have hcont : ContinuousAt (fun x ↦ flipL (fderiv ℝ L x)) x₀ :=
      flipL.continuousAt.comp (hL_cd1.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (hasFDerivAt_clm_apply_of_eq_zero hcont
      (hR.differentiableAt (by norm_num)).hasFDerivAt hR0).differentiableAt
  have hS₂_diff : DifferentiableAt ℝ (fderiv ℝ S₂) x₀ :=
    (((hL_cd1.clm_comp (hDR_cd2.of_le (by norm_num))).differentiableAt one_ne_zero).fun_add
      hS₂b_diff).congr_of_eventuallyEq hS₂_ev
  have hfw_ev : fderiv ℝ w =ᶠ[𝓝 x₀] S₁ + S₂ := by
    filter_upwards [(hw.fderiv : fderiv ℝ w =ᶠ[𝓝 x₀] _), hA1, hR1] with x hx hAx hRx
    rw [hx, fderiv_clm_apply (hAx.differentiableAt one_ne_zero) (hRx.differentiableAt one_ne_zero)]
    rfl
  have hf2w_ev : fderiv ℝ (fderiv ℝ w) =ᶠ[𝓝 x₀] fderiv ℝ S₁ + fderiv ℝ S₂ := by
    filter_upwards [(hfw_ev.fderiv : fderiv ℝ (fderiv ℝ w) =ᶠ[𝓝 x₀] _),
      (hS₁_cd2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp),
      (hL_cd1.clm_apply (hR.of_le (by norm_num))).eventually (by simp)] with x hx hd1 hd2
    rw [hx]
    exact fderiv_fun_add (hd1.differentiableAt one_ne_zero) (hd2.differentiableAt one_ne_zero)
  have hf2w_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ w)) x₀ :=
    (hS₁_diff.fun_add hS₂_diff).congr_of_eventuallyEq hf2w_ev
  let curry2 := (TauCeti.continuousMultilinearCurryFin2 ℝ X Z).toContinuousLinearEquiv
  have hit2_eq : iteratedFDeriv ℝ 2 w = fun x ↦ curry2.symm (fderiv ℝ (fderiv ℝ w) x) := by
    ext x m
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two w x]
    exact DFunLike.congr_fun (curry2.symm_apply_apply (iteratedFDeriv ℝ 2 w x)).symm m
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 w) x₀ := by
    rw [hit2_eq]; exact curry2.symm.differentiableAt.comp x₀ hf2w_diff
  refine ⟨hd2, fun u ↦ ?_⟩
  let φ : X → Z := fun y ↦ iteratedFDeriv ℝ 2 w y ![u, u]
  let γ : ℝ → X := fun t ↦ x₀ + t • u
  have htail : Fin.tail ![u, u, u] = ![u, u] := by ext i; fin_cases i <;> rfl
  have hφ_diff : DifferentiableAt ℝ φ x₀ := by
    change DifferentiableAt ℝ
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ X) Z ![u, u]) ∘ iteratedFDeriv ℝ 2 w) x₀
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ X) Z ![u, u])
      |>.differentiableAt.comp x₀ hd2
  have hγ_d0 : HasDerivAt γ u 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₀
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hev_it : iteratedDeriv 2 (w ∘ γ) =ᶠ[𝓝 0] φ ∘ γ := by
    filter_upwards [hγ_d0.continuousAt.eventually
      (show ∀ᶠ y in 𝓝 (γ 0), ContDiffAt ℝ 2 w y by
        simpa [hγ0] using hw_cd2.eventually (by simp))] with t hwt
    change iteratedDeriv 2 (w ∘ γ) t = iteratedFDeriv ℝ 2 w (γ t) ![u, u]
    rw [← show (fun _ : Fin 2 ↦ u) = ![u, u] by ext i; fin_cases i <;> rfl,
      ← ODE.iteratedDeriv_comp_add_smul_zero (n := 2) (u := u) hwt,
      show (fun s : ℝ ↦ w (γ t + s • u)) = fun s ↦ (w ∘ γ) (t + s) by
        ext s; simp [γ, add_assoc, add_smul], iteratedDeriv_comp_const_add]; simp
  rw [hd2.iteratedFDeriv_succ_apply_left', htail]
  change fderiv ℝ φ x₀ u = iteratedDeriv 3 (w ∘ γ) 0
  have hφ_at : HasFDerivAt φ (fderiv ℝ φ x₀) (γ 0) := by rw [hγ0]; exact hφ_diff.hasFDerivAt
  have hcomp_d : HasDerivAt (φ ∘ γ) (fderiv ℝ φ x₀ u) 0 := hφ_at.comp_hasDerivAt 0 hγ_d0
  rw [iteratedDeriv_succ, hev_it.deriv_eq, hcomp_d.deriv]

end CalculusHelpers

/-! ### Part 1: Changing Coordinates -/

section CoordChange

section CoordClaims

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ}
  {f f_hat Ψ Ψ_inv : E × (Fin m → ℝ) → E} {p₀_hat p₀ : E × (Fin m → ℝ)}
  (hp₀ : p₀ = (Ψ p₀_hat, p₀_hat.2)) (hf0 : f p₀ = 0)
  (hf : ContDiffAt ℝ 3 f p₀) (hΨ : ContDiffAt ℝ 3 Ψ p₀_hat) (hΨ_inv : ContDiffAt ℝ 2 Ψ_inv p₀)
  (hinv₁ : ∀ᶠ p in 𝓝 p₀_hat, Ψ_inv (Ψ p, p.2) = p.1)
  (hinv₂ : ∀ᶠ p in 𝓝 p₀, Ψ (Ψ_inv p, p.2) = p.1)
  (hf_hat : ∀ᶠ p in 𝓝 p₀_hat, f_hat p = stateJac Ψ_inv (Ψ p, p.2) (f (Ψ p, p.2)))

include hp₀ hΨ hΨ_inv hinv₁ hinv₂ in
omit [CompleteSpace E] in
private lemma coord_stateJac_comp_eventually :
    ∀ᶠ p in 𝓝 p₀_hat,
      (stateJac Ψ_inv (Ψ p, p.2)).comp (stateJac Ψ p) = ContinuousLinearMap.id ℝ E ∧
        (stateJac Ψ p).comp (stateJac Ψ_inv (Ψ p, p.2)) = ContinuousLinearMap.id ℝ E := by
  have hΨ_diff : ∀ᶠ p in 𝓝 p₀_hat, DifferentiableAt ℝ Ψ p :=
    ((hΨ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono
      fun _ hp ↦ hp.differentiableAt one_ne_zero
  have hΨi_diff : ∀ᶠ z in 𝓝 p₀, DifferentiableAt ℝ Ψ_inv z :=
    ((hΨ_inv.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
      fun _ hz ↦ hz.differentiableAt one_ne_zero
  have hmap_cont : ContinuousAt (fun p : E × (Fin m → ℝ) ↦ (Ψ p, p.2)) p₀_hat :=
    hΨ.continuousAt.prodMk continuousAt_snd
  have hpt_inv : (Ψ_inv p₀, p₀.2) = p₀_hat :=
    Prod.ext (by rw [hp₀]; exact hinv₁.self_of_nhds) (by rw [hp₀])
  have h1_open : ∀ᶠ p in 𝓝 p₀_hat, (fun y ↦ Ψ_inv (Ψ (y, p.2), p.2)) =ᶠ[𝓝 p.1] id := by
    obtain ⟨W, hW_eq, hW_open, hW_mem⟩ := eventually_nhds_iff.mp hinv₁
    exact eventually_nhds_iff.mpr ⟨W, fun p hpW ↦ eventually_nhds_iff.mpr ⟨(·, p.2) ⁻¹' W,
      fun y hy ↦ hW_eq (y, p.2) hy, hW_open.preimage (Continuous.prodMk_left p.2), hpW⟩,
      hW_open, hW_mem⟩
  have h2_open : ∀ᶠ z in 𝓝 p₀,
      (stateJac Ψ (Ψ_inv z, z.2)).comp (stateJac Ψ_inv z) = ContinuousLinearMap.id ℝ E := by
    obtain ⟨W, hW_eq, hW_open, hW_mem⟩ := eventually_nhds_iff.mp hinv₂
    have hΨ_at_inv : ∀ᶠ z in 𝓝 p₀, DifferentiableAt ℝ Ψ (Ψ_inv z, z.2) :=
      (hΨ_inv.continuousAt.prodMk continuousAt_snd).eventually
        (show ∀ᶠ q in 𝓝 (Ψ_inv p₀, p₀.2), DifferentiableAt ℝ Ψ q from hpt_inv.symm ▸ hΨ_diff)
    filter_upwards [eventually_nhds_iff.mpr ⟨W, fun _ hz ↦ hz, hW_open, hW_mem⟩,
      hΨi_diff, hΨ_at_inv] with z hzW hz_d hΨz_d
    have hsl : (fun y ↦ Ψ (Ψ_inv (y, z.2), z.2)) =ᶠ[𝓝 z.1] id :=
      eventually_nhds_iff.mpr ⟨(·, z.2) ⁻¹' W, fun y hy ↦ hW_eq (y, z.2) hy,
        hW_open.preimage (Continuous.prodMk_left z.2), hzW⟩
    have h1 : HasFDerivAt (fun y ↦ Ψ_inv (y, z.2)) (stateJac Ψ_inv z) z.1 := by
      rw [stateJac_eq_fderiv_comp_inl hz_d]
      exact hz_d.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)
    have hinner : HasFDerivAt (fun y ↦ (Ψ_inv (y, z.2), z.2))
        ((ContinuousLinearMap.inl ℝ E (Fin m → ℝ)).comp (stateJac Ψ_inv z)) z.1 := by
      convert h1.prodMk (hasFDerivAt_const z.2 z.1) using 1; ext v <;> simp
    have hch := hΨz_d.hasFDerivAt.comp (f := fun y ↦ (Ψ_inv (y, z.2), z.2)) z.1 hinner
    rw [← ContinuousLinearMap.comp_assoc, ← stateJac_eq_fderiv_comp_inl hΨz_d] at hch
    refine hch.fderiv.symm.trans ?_
    change fderiv ℝ (fun y ↦ Ψ (Ψ_inv (y, z.2), z.2)) z.1 = _
    rw [hsl.fderiv_eq, fderiv_id]
  filter_upwards [hinv₁, h1_open, hΨ_diff,
    hmap_cont.eventually (show ∀ᶠ q in 𝓝 (Ψ p₀_hat, p₀_hat.2), DifferentiableAt ℝ Ψ_inv q from
      hp₀ ▸ hΨi_diff),
    hmap_cont.eventually (show ∀ᶠ q in 𝓝 (Ψ p₀_hat, p₀_hat.2),
      (stateJac Ψ (Ψ_inv q, q.2)).comp (stateJac Ψ_inv q) = ContinuousLinearMap.id ℝ E from
      hp₀ ▸ h2_open)] with p hp1 hp1_sl hpΨ hpΨi hp2
  refine ⟨?_, by simpa [hp1] using hp2⟩
  have h1 : HasFDerivAt (fun y ↦ Ψ (y, p.2)) (stateJac Ψ p) p.1 := by
    rw [stateJac_eq_fderiv_comp_inl hpΨ]
    exact hpΨ.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  have hinner : HasFDerivAt (fun y ↦ (Ψ (y, p.2), p.2))
      ((ContinuousLinearMap.inl ℝ E (Fin m → ℝ)).comp (stateJac Ψ p)) p.1 := by
    convert h1.prodMk (hasFDerivAt_const p.2 p.1) using 1; ext v <;> simp
  have hch := hpΨi.hasFDerivAt.comp (f := fun y ↦ (Ψ (y, p.2), p.2)) p.1 hinner
  rw [← ContinuousLinearMap.comp_assoc, ← stateJac_eq_fderiv_comp_inl hpΨi] at hch
  refine hch.fderiv.symm.trans ?_
  change fderiv ℝ (fun y ↦ Ψ_inv (Ψ (y, p.2), p.2)) p.1 = _
  rw [hp1_sl.fderiv_eq, fderiv_id]

include hp₀ hΨ hΨ_inv hinv₁ hinv₂ in
omit [CompleteSpace E] in
private noncomputable def coordEquiv : E ≃L[ℝ] E :=
  have hc := (coord_stateJac_comp_eventually hp₀ hΨ hΨ_inv hinv₁ hinv₂).self_of_nhds
  ContinuousLinearEquiv.equivOfInverse (stateJac Ψ p₀_hat) (stateJac Ψ_inv p₀)
    (fun x ↦ by simpa [← hp₀] using DFunLike.congr_fun hc.1 x)
    (fun x ↦ by simpa [← hp₀] using DFunLike.congr_fun hc.2 x)

include hp₀ hΨ hΨ_inv hinv₁ hinv₂ hf_hat in
omit [CompleteSpace E] in
private lemma coord_mul_eq_eventually :
    ∀ᶠ p in 𝓝 p₀_hat, stateJac Ψ p (f_hat p) = f (Ψ p, p.2) := by
  filter_upwards [coord_stateJac_comp_eventually hp₀ hΨ hΨ_inv hinv₁ hinv₂, hf_hat] with p hp hfh
  rw [hfh]; exact DFunLike.congr_fun hp.2 _

include hp₀ hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat in
private lemma coord_contDiffAt_two_f_hat :
    ContDiffAt ℝ 2 (fun p ↦ stateJac Ψ_inv (Ψ p, p.2)) p₀_hat ∧ ContDiffAt ℝ 2 f_hat p₀_hat := by
  let M := coordEquiv hp₀ hΨ hΨ_inv hinv₁ hinv₂
  have h3 : (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 := by norm_num
  have hinv_cd : ContDiffAt ℝ 2 ContinuousLinearMap.inverse (stateJac Ψ p₀_hat) :=
    contDiffAt_map_inverse M
  have hev_inv : (fun p ↦ stateJac Ψ_inv (Ψ p, p.2)) =ᶠ[𝓝 p₀_hat]
      fun p ↦ ContinuousLinearMap.inverse (stateJac Ψ p) :=
    (coord_stateJac_comp_eventually hp₀ hΨ hΨ_inv hinv₁ hinv₂).mono fun _ hp ↦
      (ContinuousLinearMap.inverse_eq hp.2 hp.1).symm
  have hA : ContDiffAt ℝ 2 (fun p ↦ stateJac Ψ_inv (Ψ p, p.2)) p₀_hat :=
    (hinv_cd.comp p₀_hat (contDiffAt_stateJac (k := 2) (h3 ▸ hΨ))).congr_of_eventuallyEq hev_inv
  have hf_comp : ContDiffAt ℝ 3 (fun p : E × (Fin m → ℝ) ↦ f (Ψ p, p.2)) p₀_hat :=
    (hp₀ ▸ hf).comp p₀_hat (hΨ.prodMk contDiffAt_snd)
  exact ⟨hA, (hA.clm_apply (hf_comp.of_le (by norm_num))).congr_of_eventuallyEq hf_hat⟩

include hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat

/-- **Appendix A.1 Claim 1**: under a coordinate change $\Psi$, the state Jacobian transforms by
conjugation $J^{(\hat{f})}(\hat{p}_0) = \Psi_y^{-1}(p_0) J^{(f)}(p_0) \Psi_{\hat{y}}(\hat{p}_0)$. -/
theorem coord_stateJac :
    stateJac f_hat p₀_hat =
      (stateJac Ψ_inv p₀).comp ((stateJac f p₀).comp (stateJac Ψ p₀_hat)) := by
  obtain ⟨hA_cd, _⟩ := coord_contDiffAt_two_f_hat hp₀ hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hf_hat
  have hsl : (fun y ↦ f_hat (y, p₀_hat.2)) =ᶠ[𝓝 p₀_hat.1]
      fun y ↦ stateJac Ψ_inv (Ψ (y, p₀_hat.2), p₀_hat.2) (f (Ψ (y, p₀_hat.2), p₀_hat.2)) :=
    Filter.mem_of_superset hU fun _ hy ↦ hUV (mk_mem_prod hy (mem_of_mem_nhds hV))
  have hA_cont : ContinuousAt (fun y ↦ stateJac Ψ_inv (Ψ (y, p₀_hat.2), p₀_hat.2)) p₀_hat.1 :=
    hA_cd.continuousAt.comp (f := fun y ↦ (y, p₀_hat.2))
      (continuousAt_id.prodMk continuousAt_const)
  have hΨ_sl : HasFDerivAt (fun y ↦ Ψ (y, p₀_hat.2)) (stateJac Ψ p₀_hat) p₀_hat.1 := by
    rw [stateJac_eq_fderiv_comp_inl (hΨ.differentiableAt (by norm_num))]
    exact (hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp p₀_hat.1
      (hasFDerivAt_prodMk_left p₀_hat.1 p₀_hat.2)
  have hf_d : DifferentiableAt ℝ f (Ψ p₀_hat, p₀_hat.2) := hp₀ ▸ hf.differentiableAt (by norm_num)
  have hf_sl : HasFDerivAt (fun y ↦ f (Ψ (y, p₀_hat.2), p₀_hat.2))
      ((stateJac f p₀).comp (stateJac Ψ p₀_hat)) p₀_hat.1 := by
    have hcomp := hf_d.hasFDerivAt.comp (f := fun y ↦ (Ψ (y, p₀_hat.2), p₀_hat.2)) p₀_hat.1
      (hΨ_sl.prodMk (hasFDerivAt_const p₀_hat.2 p₀_hat.1))
    rwa [show (fderiv ℝ f (Ψ p₀_hat, p₀_hat.2)).comp ((stateJac Ψ p₀_hat).prod 0) =
      (stateJac f p₀).comp (stateJac Ψ p₀_hat) by
      rw [hp₀, stateJac_eq_fderiv_comp_inl hf_d]; ext v; simp] at hcomp
  rw [stateJac_def, hsl.fderiv_eq]
  simpa [← hp₀] using (hasFDerivAt_clm_apply_of_eq_zero hA_cont hf_sl (hp₀ ▸ hf0)).fderiv

private lemma coord_ker_range :
    (∀ q_hat, q_hat ∈ LinearMap.ker (stateJac f_hat p₀_hat).toLinearMap ↔
        stateJac Ψ p₀_hat q_hat ∈ LinearMap.ker (stateJac f p₀).toLinearMap) ∧
      (∀ w_hat, w_hat ∈ LinearMap.range (stateJac f_hat p₀_hat).toLinearMap ↔
        stateJac Ψ p₀_hat w_hat ∈ LinearMap.range (stateJac f p₀).toLinearMap) := by
  let M := coordEquiv hp₀ hΨ hΨ_inv hinv₁ hinv₂
  have hSJ := coord_stateJac hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  refine ⟨fun q_hat ↦ ?_, fun w_hat ↦ ?_⟩
  · change stateJac f_hat p₀_hat q_hat = 0 ↔ stateJac f p₀ (M q_hat) = 0
    rw [hSJ]; exact M.symm.map_eq_zero_iff
  · rw [hSJ]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨M u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨M.symm u, ?_⟩⟩
    · have hu0 : M.symm (stateJac f p₀ (M u)) = w_hat := hu
      change stateJac f p₀ (M u) = M w_hat; rw [← hu0, M.apply_symm_apply]
    · have hu0 : stateJac f p₀ u = M w_hat := hu
      change M.symm (stateJac f p₀ (M (M.symm u))) = w_hat
      rw [M.apply_symm_apply, hu0, M.symm_apply_apply]

/-- Invariance of Condition B0 under a parameter-dependent coordinate change $\Psi$. -/
theorem coord_satisfiesB0 : SatisfiesB0 f p₀ ↔ SatisfiesB0 f_hat p₀_hat := by
  let M := coordEquiv hp₀ hΨ hΨ_inv hinv₁ hinv₂
  have hk := (coord_ker_range hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat).1
  have hrk : Module.finrank ℝ (LinearMap.ker (stateJac f_hat p₀_hat).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (stateJac f p₀).toLinearMap) :=
    LinearEquiv.finrank_eq
      { toFun := fun q ↦ ⟨M q.1, (hk q.1).mp q.2⟩
        invFun := fun q ↦ ⟨M.symm q.1, (hk _).mpr (by
          change M (M.symm q.1) ∈ _; rw [M.apply_symm_apply]; exact q.2)⟩
        left_inv := fun q ↦ Subtype.ext (M.symm_apply_apply q.1)
        right_inv := fun q ↦ Subtype.ext (M.apply_symm_apply q.1)
        map_add' := fun a b ↦ Subtype.ext (map_add M a.1 b.1)
        map_smul' := fun c a ↦ Subtype.ext (map_smul M c a.1) }
  rw [satisfiesB0_iff, satisfiesB0_iff, hrk]

/-- Second-order identity relating `quadForm f`, `quadForm f_hat`, and `quadForm Ψ` for arbitrary
directions $\hat{u}, \hat{v} \in E$. -/
theorem coord_quadForm_general (u_hat v_hat : E) :
    quadForm f p₀ (stateJac Ψ p₀_hat u_hat) (stateJac Ψ p₀_hat v_hat) =
      stateJac Ψ p₀_hat (quadForm f_hat p₀_hat u_hat v_hat) +
        quadForm Ψ p₀_hat u_hat (stateJac f_hat p₀_hat v_hat) +
        quadForm Ψ p₀_hat v_hat (stateJac f_hat p₀_hat u_hat) -
        stateJac f p₀ (quadForm Ψ p₀_hat u_hat v_hat) := by
  obtain ⟨_, hfh_cd⟩ := coord_contDiffAt_two_f_hat hp₀ hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (coord_mul_eq_eventually hp₀ hΨ hΨ_inv hinv₁ hinv₂ hf_hat)
  let G : E → E := fun y ↦ f_hat (y, p₀_hat.2)
  let ψ : E → E := fun y ↦ Ψ (y, p₀_hat.2)
  let My : E → E →L[ℝ] E := fderiv ℝ ψ
  let g : E → E := fun y ↦ f (y, p₀.2)
  have hG0 : G p₀_hat.1 = 0 := by
    change f_hat p₀_hat = 0; rw [hf_hat.self_of_nhds, ← hp₀, hf0, map_zero]
  have hG_cd : ContDiffAt ℝ 2 G p₀_hat.1 :=
    hfh_cd.comp p₀_hat.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hψ_cd : ContDiffAt ℝ 3 ψ p₀_hat.1 :=
    hΨ.comp p₀_hat.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hMy_cd : ContDiffAt ℝ 2 My p₀_hat.1 := hψ_cd.fderiv_right (m := 2) (by norm_num)
  have hpt1 : ψ p₀_hat.1 = p₀.1 := congrArg Prod.fst hp₀.symm
  have hpt2 : p₀.2 = p₀_hat.2 := by rw [hp₀]
  have hg_cd : ContDiffAt ℝ 3 g (ψ p₀_hat.1) :=
    (show (ψ p₀_hat.1, p₀.2) = p₀ by rw [hp₀] ▸ hf).comp (ψ p₀_hat.1)
      (contDiffAt_id.prodMk contDiffAt_const)
  have hev_sl : (fun y ↦ My y (G y)) =ᶠ[𝓝 p₀_hat.1] (g ∘ ψ) :=
    Filter.mem_of_superset hU fun y hy ↦ by
      simpa [My, G, g, ψ, stateJac_def, hpt2] using hUV (mk_mem_prod hy (mem_of_mem_nhds hV))
  have hrhs : fderiv ℝ (fderiv ℝ (g ∘ ψ)) p₀_hat.1 u_hat v_hat =
      quadForm f p₀ (stateJac Ψ p₀_hat u_hat) (stateJac Ψ p₀_hat v_hat) +
        stateJac f p₀ (quadForm Ψ p₀_hat u_hat v_hat) := by
    rw [TauCeti.fderiv_fderiv_comp_apply (hg_cd.of_le (by norm_num)) (hψ_cd.of_le (by norm_num))]
    simp only [quadForm_eq_fderiv_fderiv, stateJac_def, g, ψ, hpt1, hpt2]
  have h1 := (hMy_cd.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hG_cd.hasFDerivAt_fderiv_apply le_rfl v_hat)
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ My y v_hat (G y))
      ((fderiv ℝ My p₀_hat.1 v_hat).comp (fderiv ℝ G p₀_hat.1)) p₀_hat.1 :=
    hasFDerivAt_clm_apply_of_eq_zero
      ((hMy_cd.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := v_hat))).continuousAt
      (hG_cd.differentiableAt (by norm_num)).hasFDerivAt hG0
  have happ_ev : (fun y ↦ fderiv ℝ (fun y' ↦ My y' (G y')) y v_hat) =ᶠ[𝓝 p₀_hat.1]
      fun y ↦ My y (fderiv ℝ G y v_hat) + fderiv ℝ My y v_hat (G y) := by
    filter_upwards [(hMy_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp),
      (hG_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with y hMy_y hG_y
    exact DFunLike.congr_fun (fderiv_clm_apply (hMy_y.differentiableAt one_ne_zero)
      (hG_y.differentiableAt one_ne_zero)) v_hat
  have htot : fderiv ℝ (fderiv ℝ fun y ↦ My y (G y)) p₀_hat.1 u_hat v_hat =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ My y' (G y')) y v_hat) p₀_hat.1 u_hat := by
    have hd := ((hMy_cd.clm_apply hG_cd).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
    rw [fderiv_clm_apply hd (differentiableAt_const v_hat)]; simp
  have heq : fderiv ℝ (fderiv ℝ fun y ↦ My y (G y)) p₀_hat.1 u_hat v_hat =
      fderiv ℝ (fderiv ℝ (g ∘ ψ)) p₀_hat.1 u_hat v_hat := by rw [hev_sl.fderiv.fderiv_eq]
  rw [htot, happ_ev.fderiv_eq, (h1.fun_add h2).fderiv] at heq
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    My, G, ψ] at heq
  simp only [← quadForm_eq_fderiv_fderiv, ← stateJac_apply] at heq
  rw [hrhs] at heq
  exact eq_sub_of_add_eq heq.symm

/-- **Appendix A.1 Claim 2**: for $\hat{q} \in \ker J^{(\hat{f})}(\hat{p}_0)$ with
$q = \Psi_{\hat{y}}(\hat{p}_0)\hat{q}$,
$B^{(f)}(q, q) = \Psi_{\hat{y}}(\hat{p}_0) B^{(\hat{f})}(\hat{q}, \hat{q}) -
J^{(f)}(p_0) B^{(\Psi)}(\hat{q}, \hat{q})$. -/
theorem coord_quadForm_diag {q_hat : E}
    (hq_hat : q_hat ∈ LinearMap.ker (stateJac f_hat p₀_hat).toLinearMap) :
    quadForm f p₀ (stateJac Ψ p₀_hat q_hat) (stateJac Ψ p₀_hat q_hat) =
      stateJac Ψ p₀_hat (quadForm f_hat p₀_hat q_hat q_hat) -
        stateJac f p₀ (quadForm Ψ p₀_hat q_hat q_hat) := by
  have hq0 : stateJac f_hat p₀_hat q_hat = 0 := hq_hat
  rw [coord_quadForm_general hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat q_hat q_hat, hq0,
    quadForm_zero_right, add_zero, add_zero]

/-- **Appendix A.1 Claim 2 (Condition B2)**: invariance of `SatisfiesB2` under a coordinate
change $\Psi$. -/
theorem coord_satisfiesB2 : SatisfiesB2 f p₀ ↔ SatisfiesB2 f_hat p₀_hat := by
  let M := coordEquiv hp₀ hΨ hΨ_inv hinv₁ hinv₂
  obtain ⟨hk, hr⟩ := coord_ker_range hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  rw [satisfiesB2_iff, satisfiesB2_iff]
  refine ⟨fun hB2 q_hat hqk hqn ↦ ?_, fun hB2 q hqk hqn ↦ ?_⟩
  · rw [hr,
      eq_add_of_sub_eq (coord_quadForm_diag hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat hqk).symm]
    exact Submodule.add_mem _ (hB2 (M q_hat) ((hk q_hat).mp hqk) (by simpa using hqn)) ⟨_, rfl⟩
  · let q_hat := M.symm q
    have hMq : stateJac Ψ p₀_hat q_hat = q := M.apply_symm_apply q
    have hqk_hat := (hk q_hat).mpr (hMq.symm ▸ hqk)
    rw [← hMq, coord_quadForm_diag hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat hqk_hat]
    exact Submodule.sub_mem _ ((hr _).mp (hB2 q_hat hqk_hat (by simpa [q_hat] using hqn))) ⟨_, rfl⟩

/-- **Appendix A.1 Claim 3**: parameter partial derivative transformation
$f_{\beta_i}(p_0) = \Psi_{\hat{y}}(\hat{p}_0) \hat{f}_{\beta_i}(\hat{p}_0) -
J^{(f)}(p_0) \Psi_{\beta_i}(\hat{p}_0)$. -/
theorem coord_paramPartial (i : Fin m) :
    paramPartial f p₀ i =
      stateJac Ψ p₀_hat (paramPartial f_hat p₀_hat i) -
        stateJac f p₀ (paramPartial Ψ p₀_hat i) := by
  obtain ⟨_, hfh_cd⟩ := coord_contDiffAt_two_f_hat hp₀ hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (coord_mul_eq_eventually hp₀ hΨ hΨ_inv hinv₁ hinv₂ hf_hat)
  have hsl : (fun β ↦ stateJac Ψ (p₀_hat.1, β) (f_hat (p₀_hat.1, β))) =ᶠ[𝓝 p₀_hat.2]
      fun β ↦ f (Ψ (p₀_hat.1, β), β) :=
    Filter.mem_of_superset hV fun _ hβ ↦ hUV (mk_mem_prod (mem_of_mem_nhds hU) hβ)
  have h3 : (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 := by norm_num
  have hM_cont : ContinuousAt (fun β ↦ stateJac Ψ (p₀_hat.1, β)) p₀_hat.2 :=
    (contDiffAt_stateJac (k := 2) (h3 ▸ hΨ)).continuousAt.comp (f := fun β ↦ (p₀_hat.1, β))
      (continuousAt_const.prodMk continuousAt_id)
  have hfh_β : HasFDerivAt (fun β ↦ f_hat (p₀_hat.1, β)) (paramDeriv f_hat p₀_hat) p₀_hat.2 := by
    rw [paramDeriv_eq_fderiv_comp_inr (hfh_cd.differentiableAt (by norm_num))]
    exact (hfh_cd.differentiableAt (by norm_num)).hasFDerivAt.comp p₀_hat.2
      (hasFDerivAt_prodMk_right p₀_hat.1 p₀_hat.2)
  have hlhs := hasFDerivAt_clm_apply_of_eq_zero hM_cont hfh_β
    (show f_hat p₀_hat = 0 by rw [hf_hat.self_of_nhds, ← hp₀, hf0, map_zero])
  have hΨ_β : HasFDerivAt (fun β ↦ Ψ (p₀_hat.1, β)) (paramDeriv Ψ p₀_hat) p₀_hat.2 := by
    rw [paramDeriv_eq_fderiv_comp_inr (hΨ.differentiableAt (by norm_num))]
    exact (hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp p₀_hat.2
      (hasFDerivAt_prodMk_right p₀_hat.1 p₀_hat.2)
  have hf_d : DifferentiableAt ℝ f (Ψ p₀_hat, p₀_hat.2) := hp₀ ▸ hf.differentiableAt (by norm_num)
  have hrhs : HasFDerivAt (fun β ↦ f (Ψ (p₀_hat.1, β), β))
      ((stateJac f p₀).comp (paramDeriv Ψ p₀_hat) + paramDeriv f p₀) p₀_hat.2 := by
    have hcomp := hf_d.hasFDerivAt.comp (f := fun β ↦ (Ψ (p₀_hat.1, β), β)) p₀_hat.2
      (hΨ_β.prodMk (hasFDerivAt_id p₀_hat.2))
    rwa [show (fderiv ℝ f (Ψ p₀_hat, p₀_hat.2)).comp
      ((paramDeriv Ψ p₀_hat).prod (.id ℝ (Fin m → ℝ))) =
      (stateJac f p₀).comp (paramDeriv Ψ p₀_hat) + paramDeriv f p₀ by
      rw [← hp₀, fderiv_eq_coprod_stateJac_paramDeriv (hp₀ ▸ hf_d)]; ext w; simp] at hcomp
  have happ := DFunLike.congr_fun (hlhs.fderiv.symm.trans (hsl.fderiv_eq.trans hrhs.fderiv))
    (Pi.single i 1)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ← paramPartial_def] at happ
  exact eq_sub_of_add_eq' happ.symm

/-- **Appendix A.1 Claim 3 (`SatisfiesB3By`)**: parameter-wise fold transversality invariance
under a coordinate change $\Psi$. -/
theorem coord_satisfiesB3By (i : Fin m) : SatisfiesB3By f p₀ i ↔ SatisfiesB3By f_hat p₀_hat i := by
  rw [satisfiesB3By_iff, satisfiesB3By_iff,
    (coord_ker_range hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat).2,
    coord_paramPartial hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat i]
  exact not_congr ⟨fun h ↦ by simpa using Submodule.add_mem _ h ⟨paramPartial Ψ p₀_hat i, rfl⟩,
    fun h ↦ Submodule.sub_mem _ h ⟨paramPartial Ψ p₀_hat i, rfl⟩⟩

/-- **Appendix A.1 Claim 3 (Condition B3)**: invariance of `SatisfiesB3` under a coordinate
change $\Psi$. -/
theorem coord_satisfiesB3 : SatisfiesB3 f p₀ ↔ SatisfiesB3 f_hat p₀_hat := by
  simp only [satisfiesB3_iff, coord_satisfiesB3By hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat]

/-- **Appendix A.1 Claim 4**: third-order cusp identity under a coordinate change $\Psi$. -/
theorem coord_cuspDiff {q_hat h_hat : E}
    (hq_hat : q_hat ∈ LinearMap.ker (stateJac f_hat p₀_hat).toLinearMap)
    (hh_hat : stateJac f_hat p₀_hat h_hat = quadForm f_hat p₀_hat q_hat q_hat) :
    let q := stateJac Ψ p₀_hat q_hat
    let h := stateJac Ψ p₀_hat h_hat - quadForm Ψ p₀_hat q_hat q_hat
    cubicForm f p₀ q q q - 3 • quadForm f p₀ q h =
      stateJac Ψ p₀_hat (cubicForm f_hat p₀_hat q_hat q_hat q_hat -
          3 • quadForm f_hat p₀_hat q_hat h_hat) -
        stateJac f p₀ (cubicForm Ψ p₀_hat q_hat q_hat q_hat -
          3 • quadForm Ψ p₀_hat q_hat h_hat) := by
  intro q h
  obtain ⟨hA_cd, hfh_cd⟩ := coord_contDiffAt_two_f_hat hp₀ hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩ := mem_nhds_prod_iff.mp hf_hat
  obtain ⟨U₂, hU₂, V₂, hV₂, hUV₂⟩ := mem_nhds_prod_iff.mp
    (coord_mul_eq_eventually hp₀ hΨ hΨ_inv hinv₁ hinv₂ hf_hat)
  let G : E → E := fun y ↦ f_hat (y, p₀_hat.2)
  let γ_line : ℝ → E := fun t ↦ p₀_hat.1 + t • q_hat
  let m_curve : ℝ → E →L[ℝ] E := fun t ↦ stateJac Ψ (γ_line t, p₀_hat.2)
  let g_curve : ℝ → E := fun t ↦ G (γ_line t)
  have hΨ_sl : ContDiffAt ℝ 3 (fun y ↦ Ψ (y, p₀_hat.2)) p₀_hat.1 :=
    hΨ.comp p₀_hat.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hG_cd : ContDiffAt ℝ 2 G p₀_hat.1 :=
    hfh_cd.comp p₀_hat.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hA_sl : ContDiffAt ℝ 2 (fun y ↦ stateJac Ψ_inv (Ψ (y, p₀_hat.2), p₀_hat.2)) p₀_hat.1 :=
    hA_cd.comp (f := fun y ↦ (y, p₀_hat.2)) p₀_hat.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hR_sl : ContDiffAt ℝ 3 (fun y ↦ f (Ψ (y, p₀_hat.2), p₀_hat.2)) p₀_hat.1 :=
    (show ContDiffAt ℝ 3 f (Ψ (p₀_hat.1, p₀_hat.2), p₀_hat.2) by simpa [← hp₀] using hf).comp
      (f := fun y ↦ (Ψ (y, p₀_hat.2), p₀_hat.2)) p₀_hat.1 (hΨ_sl.prodMk contDiffAt_const)
  obtain ⟨hit2_diff, hcG⟩ := differentiableAt_iteratedFDeriv_two_clm_apply_of_eq_zero hA_sl hR_sl
    (by simpa [← hp₀] using hf0)
    (Filter.mem_of_superset hU₁ fun _ hy ↦ hUV₁ (mk_mem_prod hy (mem_of_mem_nhds hV₁)))
  have hcub_fh : cubicForm f_hat p₀_hat q_hat q_hat q_hat = iteratedDeriv 3 g_curve 0 := by
    rw [cubicForm_def]; exact hcG q_hat
  have hline_cd : ContDiff ℝ 3 γ_line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_d0 : HasDerivAt γ_line q_hat 0 := by
    simpa [γ_line] using ((hasDerivAt_id (0 : ℝ)).smul_const q_hat).const_add p₀_hat.1
  have h3 : (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 := by norm_num
  have hm_cd : ContDiffAt ℝ 2 m_curve 0 :=
    (show ContDiffAt ℝ 2 (stateJac Ψ) (γ_line 0, p₀_hat.2) by
      simpa [γ_line] using contDiffAt_stateJac (k := 2) (h3 ▸ hΨ)).comp
      (f := fun t ↦ (γ_line t, p₀_hat.2)) 0 ((hline_cd.contDiffAt.of_le (by norm_num)).prodMk
      contDiffAt_const)
  have hg_cd2 : ContDiffAt ℝ 2 g_curve 0 :=
    (show ContDiffAt ℝ 2 G (γ_line 0) by simpa [γ_line] using hG_cd).comp (f := γ_line) 0
      (hline_cd.contDiffAt.of_le (by norm_num))
  have hg0 : g_curve 0 = 0 := by simp [g_curve, G, γ_line, hf_hat.self_of_nhds, ← hp₀, hf0]
  have hq0 : stateJac f_hat p₀_hat q_hat = 0 := hq_hat
  have hdg0 : _root_.deriv g_curve 0 = 0 := by
    have hGd : HasFDerivAt G (stateJac f_hat p₀_hat) (γ_line 0) := by
      simpa [G, γ_line, stateJac_def] using (hG_cd.differentiableAt (by norm_num)).hasFDerivAt
    simpa [g_curve, Function.comp_def, hq0] using (hGd.comp_hasDerivAt 0 hline_d0).deriv
  have hdm_apply : ∀ w : E, _root_.deriv m_curve 0 w = quadForm Ψ p₀_hat q_hat w := fun w ↦ by
    have hD : HasFDerivAt (fun y ↦ stateJac Ψ (y, p₀_hat.2) w)
        ((fderiv ℝ (fderiv ℝ fun y ↦ Ψ (y, p₀_hat.2)) (γ_line 0)).flip w) (γ_line 0) := by
      rw [show (fun y ↦ stateJac Ψ (y, p₀_hat.2) w) =
        fun y ↦ fderiv ℝ (fun y' ↦ Ψ (y', p₀_hat.2)) y w from funext fun y ↦ stateJac_apply _ _ _]
      exact (show ContDiffAt ℝ 2 (fun y ↦ Ψ (y, p₀_hat.2)) (γ_line 0) by
        simpa [γ_line] using hΨ_sl.of_le (by norm_num)).hasFDerivAt_fderiv_apply le_rfl w
    have hm_w : _root_.deriv (fun t ↦ m_curve t w) 0 = _root_.deriv m_curve 0 w := by
      simpa using ((hm_cd.differentiableAt (by norm_num)).hasDerivAt.clm_apply
        (hasDerivAt_const 0 w)).deriv
    rw [← hm_w]; simpa [m_curve, Function.comp_def, γ_line, quadForm_eq_fderiv_fderiv] using
      (hD.comp_hasDerivAt 0 hline_d0).deriv
  have hlhs_3 : iteratedDeriv 3 (fun t ↦ m_curve t (g_curve t)) 0 =
      stateJac Ψ p₀_hat (cubicForm f_hat p₀_hat q_hat q_hat q_hat) +
        3 • quadForm Ψ p₀_hat q_hat (quadForm f_hat p₀_hat q_hat q_hat) := by
    have hdm_cd1 : ContDiffAt ℝ 1 (_root_.deriv m_curve) 0 :=
      (hm_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hdg_cd1 : ContDiffAt ℝ 1 (_root_.deriv g_curve) 0 :=
      (hg_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hd1_ev : _root_.deriv (fun t ↦ m_curve t (g_curve t)) =ᶠ[𝓝 0]
        fun t ↦ m_curve t (_root_.deriv g_curve t) + _root_.deriv m_curve t (g_curve t) := by
      filter_upwards [hm_cd.eventually (by simp), hg_cd2.eventually (by simp)] with t hmt hgt
      rw [((hmt.differentiableAt (by norm_num)).hasDerivAt.clm_apply
        (hgt.differentiableAt (by norm_num)).hasDerivAt).deriv, add_comm]
    have hd2_ev : iteratedDeriv 2 (fun t ↦ m_curve t (g_curve t)) =ᶠ[𝓝 0]
        fun t ↦ m_curve t (iteratedDeriv 2 g_curve t) +
          (_root_.deriv m_curve t (_root_.deriv g_curve t) +
            _root_.deriv m_curve t (_root_.deriv g_curve t)) +
          _root_.deriv (_root_.deriv m_curve) t (g_curve t) := by
      have h1 : iteratedDeriv 2 (fun t ↦ m_curve t (g_curve t)) =ᶠ[𝓝 0]
          _root_.deriv (fun t ↦ m_curve t (_root_.deriv g_curve t) +
            _root_.deriv m_curve t (g_curve t)) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd1_ev.deriv
      filter_upwards [h1, hm_cd.eventually (by simp), hg_cd2.eventually (by simp),
        hdm_cd1.eventually (by simp), hdg_cd1.eventually (by simp)] with t ht hmt hgt hdmt hdgt
      rw [ht, (((hmt.differentiableAt (by norm_num)).hasDerivAt.clm_apply
        (hdgt.differentiableAt one_ne_zero).hasDerivAt).fun_add
        ((hdmt.differentiableAt one_ne_zero).hasDerivAt.clm_apply
          (hgt.differentiableAt (by norm_num)).hasDerivAt)).deriv,
        iteratedDeriv_succ, iteratedDeriv_one]; abel
    have hd_it2g : DifferentiableAt ℝ (iteratedDeriv 2 g_curve) 0 := by
      have hev_it : iteratedDeriv 2 g_curve =ᶠ[𝓝 0]
          fun t ↦ iteratedFDeriv ℝ 2 G (γ_line t) ![q_hat, q_hat] := by
        filter_upwards [hline_d0.continuousAt.eventually
          (show ∀ᶠ y in 𝓝 (γ_line 0), ContDiffAt ℝ 2 G y by
            simpa [γ_line] using hG_cd.eventually (by simp))] with t hGt
        rw [← show (fun _ : Fin 2 ↦ q_hat) = ![q_hat, q_hat] by ext i; fin_cases i <;> rfl,
          ← ODE.iteratedDeriv_comp_add_smul_zero (n := 2) (u := q_hat) hGt,
          show (fun s : ℝ ↦ G (γ_line t + s • q_hat)) = fun s ↦ g_curve (t + s) by
            ext s; simp [g_curve, γ_line, add_assoc, add_smul], iteratedDeriv_comp_const_add]; simp
      have h0 : DifferentiableAt ℝ
          (fun y ↦ iteratedFDeriv ℝ 2 G y ![q_hat, q_hat]) (γ_line 0) := by
        have hcomp : DifferentiableAt ℝ
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) E ![q_hat, q_hat]) ∘
              iteratedFDeriv ℝ 2 G) p₀_hat.1 :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) E ![q_hat, q_hat])
            |>.differentiableAt.comp p₀_hat.1 hit2_diff
        simpa [γ_line, Function.comp_def] using hcomp
      exact (h0.comp (f := γ_line) 0 hline_d0.differentiableAt).congr_of_eventuallyEq hev_it
    have hit2g_has : HasDerivAt (iteratedDeriv 2 g_curve)
        (cubicForm f_hat p₀_hat q_hat q_hat q_hat) 0 := by
      have h0 := hd_it2g.hasDerivAt; rwa [← iteratedDeriv_succ, ← hcub_fh] at h0
    have hdg_has : HasDerivAt (_root_.deriv g_curve) (iteratedDeriv 2 g_curve 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdg_cd1.differentiableAt one_ne_zero).hasDerivAt
    have ht2 := (hdm_cd1.differentiableAt one_ne_zero).hasDerivAt.clm_apply hdg_has
    have ht3 : HasDerivAt (fun t ↦ _root_.deriv (_root_.deriv m_curve) t (g_curve t))
        (_root_.deriv (_root_.deriv m_curve) 0 (_root_.deriv g_curve 0)) 0 := by
      have hcont : ContinuousAt (_root_.deriv (_root_.deriv m_curve)) 0 :=
        ((hdm_cd1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
      simpa using (hasFDerivAt_clm_apply_of_eq_zero hcont
        ((hg_cd2.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt) hg0).hasDerivAt
    have hsum := (((hm_cd.differentiableAt (by norm_num)).hasDerivAt.clm_apply hit2g_has).fun_add
      (ht2.fun_add ht2)).fun_add ht3
    rw [iteratedDeriv_succ, hd2_ev.deriv_eq, hsum.deriv, hdg0, map_zero, add_zero,
      (quadForm_diag_eq_iteratedDeriv_two hG_cd q_hat).symm, hdm_apply,
      show m_curve 0 = stateJac Ψ p₀_hat by simp [m_curve, γ_line],
      show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]; abel
  let ψ_curve : ℝ → E := fun t ↦ Ψ (γ_line t, p₀_hat.2)
  let f_sl : E → E := fun y ↦ f (y, p₀.2)
  have hψ_cd3 : ContDiffAt ℝ 3 ψ_curve 0 :=
    (show ContDiffAt ℝ 3 (fun y ↦ Ψ (y, p₀_hat.2)) (γ_line 0) by simpa [γ_line] using hΨ_sl).comp
      (f := γ_line) 0 hline_cd.contDiffAt
  have hf_sl_cd3 : ContDiffAt ℝ 3 f_sl (ψ_curve 0) :=
    (show (ψ_curve 0, p₀.2) = p₀ by simp [ψ_curve, γ_line, hp₀] ▸ hf).comp (ψ_curve 0)
      (contDiffAt_id.prodMk contDiffAt_const)
  have hd_ψ0 : _root_.deriv ψ_curve 0 = q := by
    have hΨd : HasFDerivAt (fun y ↦ Ψ (y, p₀_hat.2)) (stateJac Ψ p₀_hat) (γ_line 0) := by
      simpa [γ_line, stateJac_def] using (hΨ_sl.differentiableAt (by norm_num)).hasFDerivAt
    simpa [ψ_curve, Function.comp_def, q] using (hΨd.comp_hasDerivAt 0 hline_d0).deriv
  have hrhs_3 : iteratedDeriv 3 (f_sl ∘ ψ_curve) 0 =
      cubicForm f p₀ q q q + 3 • quadForm f p₀ q (quadForm Ψ p₀_hat q_hat q_hat) +
        stateJac f p₀ (cubicForm Ψ p₀_hat q_hat q_hat q_hat) := by
    rw [iteratedDeriv_three_comp hf_sl_cd3 hψ_cd3, hd_ψ0,
      (quadForm_diag_eq_iteratedDeriv_two (hΨ_sl.of_le (by norm_num)) q_hat).symm,
      (cubicForm_diag_eq_iteratedDeriv_three hΨ_sl q_hat).symm]
    have hpt1 : ψ_curve 0 = p₀.1 := by simp [ψ_curve, γ_line, hp₀]
    rw [hpt1, ← cubicForm_eq_fderiv_fderiv_fderiv (hpt1 ▸ hf_sl_cd3), ← quadForm_eq_fderiv_fderiv,
      ← stateJac_apply]
  have hev_curve : (fun t ↦ m_curve t (g_curve t)) =ᶠ[𝓝 0] (f_sl ∘ ψ_curve) := by
    filter_upwards [hline_d0.continuousAt.eventually
      (show U₂ ∈ 𝓝 (γ_line 0) by simpa [γ_line] using hU₂)] with t ht
    simpa [m_curve, g_curve, f_sl, ψ_curve, G, show p₀.2 = p₀_hat.2 by rw [hp₀]] using
      hUV₂ (mk_mem_prod ht (mem_of_mem_nhds hV₂))
  have heq3 : stateJac Ψ p₀_hat (cubicForm f_hat p₀_hat q_hat q_hat q_hat) +
        3 • quadForm Ψ p₀_hat q_hat (quadForm f_hat p₀_hat q_hat q_hat) =
      cubicForm f p₀ q q q + 3 • quadForm f p₀ q (quadForm Ψ p₀_hat q_hat q_hat) +
        stateJac f p₀ (cubicForm Ψ p₀_hat q_hat q_hat q_hat) := by
    rw [← hlhs_3, ← hrhs_3, (hev_curve.iteratedDeriv 3).self_of_nhds]
  have hgen := coord_quadForm_general hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat q_hat h_hat
  rw [hq0, hh_hat, quadForm_zero_right, add_zero] at hgen
  have hB_qh : quadForm f p₀ q h =
      stateJac Ψ p₀_hat (quadForm f_hat p₀_hat q_hat h_hat) +
        quadForm Ψ p₀_hat q_hat (quadForm f_hat p₀_hat q_hat q_hat) -
        stateJac f p₀ (quadForm Ψ p₀_hat q_hat h_hat) -
        quadForm f p₀ q (quadForm Ψ p₀_hat q_hat q_hat) := by
    simp only [h, quadForm_sub_right, q, hgen]
  rw [hB_qh, eq_sub_of_add_eq (eq_sub_of_add_eq heq3.symm), map_sub, map_nsmul, map_sub, map_nsmul]
  abel

/-- **Appendix A.1 Claim 4 (Condition B4)**: invariance of `SatisfiesB4` under a coordinate
change $\Psi$. -/
theorem coord_satisfiesB4 : SatisfiesB4 f p₀ ↔ SatisfiesB4 f_hat p₀_hat := by
  let M := coordEquiv hp₀ hΨ hΨ_inv hinv₁ hinv₂
  obtain ⟨hk, hr⟩ := coord_ker_range hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  have hM_conj : ∀ v : E, stateJac Ψ p₀_hat (stateJac f_hat p₀_hat v) =
      stateJac f p₀ (stateJac Ψ p₀_hat v) := fun v ↦ by
    rw [coord_stateJac hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat]; exact M.apply_symm_apply _
  rw [satisfiesB4_iff, satisfiesB4_iff]
  refine ⟨fun hB4 q_hat hqk hqn h_hat hh_hat ↦ ?_, fun hB4 q hqk hqn h hh ↦ ?_⟩
  · rw [hr]
    have hh : stateJac f p₀ (stateJac Ψ p₀_hat h_hat - quadForm Ψ p₀_hat q_hat q_hat) =
        quadForm f p₀ (stateJac Ψ p₀_hat q_hat) (stateJac Ψ p₀_hat q_hat) := by
      rw [map_sub, ← hM_conj h_hat, hh_hat,
        ← coord_quadForm_diag hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat hqk]
    have hnot := hB4 (stateJac Ψ p₀_hat q_hat) ((hk q_hat).mp hqk)
      (show M q_hat ≠ 0 by simpa using hqn) _ hh
    intro hm; apply hnot
    rw [coord_cuspDiff hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat hqk hh_hat]
    exact Submodule.sub_mem _ hm ⟨_, rfl⟩
  · let q_hat := M.symm q; let h_hat := M.symm (h + quadForm Ψ p₀_hat q_hat q_hat)
    have hMq : stateJac Ψ p₀_hat q_hat = q := M.apply_symm_apply q
    have hqk_hat := (hk q_hat).mpr (hMq.symm ▸ hqk)
    have hh_hat : stateJac f_hat p₀_hat h_hat = quadForm f_hat p₀_hat q_hat q_hat := by
      apply M.injective
      change stateJac Ψ p₀_hat _ = stateJac Ψ p₀_hat _
      rw [hM_conj h_hat, show stateJac Ψ p₀_hat h_hat = h + quadForm Ψ p₀_hat q_hat q_hat from
        M.apply_symm_apply _, map_add, hh, ← hMq,
        coord_quadForm_diag hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat hqk_hat, sub_add_cancel]
    have hnot := mt (hr _).mpr (hB4 q_hat hqk_hat (by simpa [q_hat] using hqn) h_hat hh_hat)
    have hdiff := coord_cuspDiff hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat hqk_hat hh_hat
    rw [hMq, show stateJac Ψ p₀_hat h_hat - quadForm Ψ p₀_hat q_hat q_hat = h by
      change M h_hat - _ = h; simp [h_hat]] at hdiff
    intro hm; apply hnot
    have hmem : stateJac Ψ p₀_hat (cubicForm f_hat p₀_hat q_hat q_hat q_hat -
          3 • quadForm f_hat p₀_hat q_hat h_hat) -
        stateJac f p₀ (cubicForm Ψ p₀_hat q_hat q_hat q_hat -
          3 • quadForm Ψ p₀_hat q_hat h_hat) ∈ LinearMap.range (stateJac f p₀).toLinearMap :=
      hdiff ▸ hm
    have hadd := Submodule.add_mem _ hmem
      (⟨cubicForm Ψ p₀_hat q_hat q_hat q_hat - 3 • quadForm Ψ p₀_hat q_hat h_hat, rfl⟩ :
        stateJac f p₀ _ ∈ LinearMap.range (stateJac f p₀).toLinearMap)
    rwa [sub_add_cancel] at hadd

/-- **Appendix A.1 Claim 5(i)**: directional parameter derivative transformation
$\mathcal{D}f(p_0) = \Psi_{\hat{y}}(\hat{p}_0) \mathcal{D}\hat{f}(\hat{p}_0) -
J^{(f)}(p_0) \mathcal{D}\Psi(\hat{p}_0)$. -/
theorem coord_dirParamDeriv (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv f p₀ i j K₁ K₂ =
      stateJac Ψ p₀_hat (dirParamDeriv f_hat p₀_hat i j K₁ K₂) -
        stateJac f p₀ (dirParamDeriv Ψ p₀_hat i j K₁ K₂) := by
  rw [dirParamDeriv_def, dirParamDeriv_def, dirParamDeriv_def,
    coord_paramPartial hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat i,
    coord_paramPartial hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat j]
  simp only [map_add, map_smul, smul_sub]; abel

/-- **Appendix A.1 Claim 5(ii)**: cusp transversality expression transformation under a coordinate
change $\Psi$. -/
theorem coord_cuspTransversality (i j : Fin m) (K₁ K₂ : ℝ) {q_hat h_hat : E}
    (hq_hat : q_hat ∈ LinearMap.ker (stateJac f_hat p₀_hat).toLinearMap)
    (hh_hat : stateJac f_hat p₀_hat h_hat = dirParamDeriv f_hat p₀_hat i j K₁ K₂) :
    let q := stateJac Ψ p₀_hat q_hat
    let h := stateJac Ψ p₀_hat h_hat - dirParamDeriv Ψ p₀_hat i j K₁ K₂
    dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h =
      stateJac Ψ p₀_hat (dirParamStateJac f_hat p₀_hat i j K₁ K₂ q_hat -
          quadForm f_hat p₀_hat q_hat h_hat) -
        stateJac f p₀ (dirParamStateJac Ψ p₀_hat i j K₁ K₂ q_hat -
          quadForm Ψ p₀_hat q_hat h_hat) := by
  intro q h
  obtain ⟨_, hfh_cd⟩ := coord_contDiffAt_two_f_hat hp₀ hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (coord_mul_eq_eventually hp₀ hΨ hΨ_inv hinv₁ hinv₂ hf_hat)
  obtain ⟨UΨ, hUΨ, VΨ, hVΨ, hUVΨ⟩ := mem_nhds_prod_iff.mp
    ((hΨ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp))
  obtain ⟨Ufh, hUfh, Vfh, hVfh, hUVfh⟩ := mem_nhds_prod_iff.mp
    ((hfh_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
  have hmap_cont : ContinuousAt (fun β ↦ (Ψ (p₀_hat.1, β), β)) p₀_hat.2 :=
    (hΨ.continuousAt.comp (f := fun β ↦ (p₀_hat.1, β))
      (continuousAt_const.prodMk continuousAt_id)).prodMk continuousAt_id
  have hf_ev_β : ∀ᶠ β in 𝓝 p₀_hat.2, DifferentiableAt ℝ f (Ψ (p₀_hat.1, β), β) :=
    hmap_cont.eventually (show ∀ᶠ z in 𝓝 (Ψ (p₀_hat.1, p₀_hat.2), p₀_hat.2),
      DifferentiableAt ℝ f z from hp₀ ▸
      ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono
        fun _ hz ↦ hz.differentiableAt one_ne_zero)
  have hsl_y : (fun β ↦ stateJac Ψ (p₀_hat.1, β) (stateJac f_hat (p₀_hat.1, β) q_hat) +
          quadForm Ψ (p₀_hat.1, β) q_hat (f_hat (p₀_hat.1, β))) =ᶠ[𝓝 p₀_hat.2]
      fun β ↦ stateJac f (Ψ (p₀_hat.1, β), β) (stateJac Ψ (p₀_hat.1, β) q_hat) := by
    filter_upwards [hV, hVΨ, hVfh, hf_ev_β] with β hβ hβΨ hβfh hfβ
    have hev_y : (fun y ↦ stateJac Ψ (y, β) (f_hat (y, β))) =ᶠ[𝓝 p₀_hat.1]
        fun y ↦ f (Ψ (y, β), β) := Filter.mem_of_superset hU fun _ hy ↦ hUV (mk_mem_prod hy hβ)
    have hΨ_sl : ContDiffAt ℝ 2 (fun y ↦ Ψ (y, β)) p₀_hat.1 :=
      (hUVΨ (mk_mem_prod (mem_of_mem_nhds hUΨ) hβΨ)).comp p₀_hat.1
        (contDiffAt_id.prodMk contDiffAt_const)
    have hfh_sl : DifferentiableAt ℝ (fun y ↦ f_hat (y, β)) p₀_hat.1 :=
      ((hUVfh (mk_mem_prod (mem_of_mem_nhds hUfh) hβfh)).comp p₀_hat.1
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
    have hSJ_d : HasFDerivAt (fun y ↦ stateJac Ψ (y, β))
        (fderiv ℝ (fderiv ℝ fun y ↦ Ψ (y, β)) p₀_hat.1) p₀_hat.1 := by
      rw [show (fun y ↦ stateJac Ψ (y, β)) = fderiv ℝ (fun y ↦ Ψ (y, β)) from
        funext fun y ↦ stateJac_def _ _]; exact hΨ_sl.hasFDerivAt_fderiv le_rfl
    have hΨ_d : HasFDerivAt (fun y ↦ Ψ (y, β)) (stateJac Ψ (p₀_hat.1, β)) p₀_hat.1 := by
      rw [stateJac_def]; exact (hΨ_sl.differentiableAt (by norm_num)).hasFDerivAt
    have hrhs : HasFDerivAt (fun y ↦ f (Ψ (y, β), β))
        ((stateJac f (Ψ (p₀_hat.1, β), β)).comp (stateJac Ψ (p₀_hat.1, β))) p₀_hat.1 := by
      have hc := hfβ.hasFDerivAt.comp (f := fun y ↦ (Ψ (y, β), β)) p₀_hat.1
        (hΨ_d.prodMk (hasFDerivAt_const β p₀_hat.1))
      rwa [show (fderiv ℝ f (Ψ (p₀_hat.1, β), β)).comp ((stateJac Ψ (p₀_hat.1, β)).prod 0) =
        (stateJac f (Ψ (p₀_hat.1, β), β)).comp (stateJac Ψ (p₀_hat.1, β)) by
        rw [stateJac_eq_fderiv_comp_inl hfβ]; ext w; simp] at hc
    simpa [stateJac_def, quadForm_eq_fderiv_fderiv, add_comm] using DFunLike.congr_fun
      ((hSJ_d.clm_apply hfh_sl.hasFDerivAt).fderiv.symm.trans
        (hev_y.fderiv_eq.trans hrhs.fderiv)) q_hat
  let v : Fin m → ℝ := K₁ • Pi.single i 1 + K₂ • Pi.single j 1
  have hq0 : stateJac f_hat p₀_hat q_hat = 0 := hq_hat
  have hfh0 : f_hat p₀_hat = 0 := by rw [hf_hat.self_of_nhds, ← hp₀, hf0, map_zero]
  have h3 : (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 := by norm_num
  have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
  have hlhs1 : HasFDerivAt
      (fun β ↦ stateJac Ψ (p₀_hat.1, β) (stateJac f_hat (p₀_hat.1, β) q_hat))
      ((stateJac Ψ p₀_hat).comp (fderiv ℝ (fun β ↦ stateJac f_hat (p₀_hat.1, β) q_hat) p₀_hat.2))
      p₀_hat.2 :=
    hasFDerivAt_clm_apply_of_eq_zero
      ((contDiffAt_stateJac (k := 2) (h3 ▸ hΨ)).continuousAt.comp (f := fun β ↦ (p₀_hat.1, β))
        (continuousAt_const.prodMk continuousAt_id))
      (((fderiv_stateJac_apply hfh_cd q_hat 0 0).1).comp (f := fun β ↦ (p₀_hat.1, β)) p₀_hat.2
        ((differentiableAt_const p₀_hat.1).prodMk differentiableAt_id)).hasFDerivAt hq0
  have hBΨ_cont : ContinuousAt
      (fun β ↦ fderiv ℝ (fderiv ℝ fun y ↦ Ψ (y, β)) p₀_hat.1 q_hat) p₀_hat.2 := by
    let BΨ : E × (Fin m → ℝ) → E →L[ℝ] E := fun p ↦ fderiv ℝ (stateJac Ψ) p (q_hat, 0)
    have hBΨ_cd : ContDiffAt ℝ 1 BΨ p₀_hat :=
      ((contDiffAt_stateJac (k := 2) (h3 ▸ hΨ)).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const
    have hev_B : (fun β ↦ fderiv ℝ (fderiv ℝ fun y ↦ Ψ (y, β)) p₀_hat.1 q_hat) =ᶠ[𝓝 p₀_hat.2]
        fun β ↦ BΨ (p₀_hat.1, β) := by
      filter_upwards [hVΨ] with β hβΨ; ext w
      have hp_cd := hUVΨ (mk_mem_prod (mem_of_mem_nhds hUΨ) hβΨ)
      have hbw : BΨ (p₀_hat.1, β) w =
          fderiv ℝ (fun z ↦ stateJac Ψ z w) (p₀_hat.1, β) (q_hat, 0) := by
        have hSJ1 := (contDiffAt_stateJac (k := 1) (h2 ▸ hp_cd)).differentiableAt one_ne_zero
        rw [(hSJ1.hasFDerivAt.clm_apply (hasFDerivAt_const w (p₀_hat.1, β))).fderiv]
        simp [BΨ]
      rw [hbw, (fderiv_stateJac_apply hp_cd w q_hat 0).2, map_zero, add_zero,
        quadForm_eq_fderiv_fderiv]
    exact (hBΨ_cd.continuousAt.comp (f := fun β ↦ (p₀_hat.1, β))
      (continuousAt_const.prodMk continuousAt_id)).congr hev_B.symm
  have hfh_β : HasFDerivAt (fun β ↦ f_hat (p₀_hat.1, β)) (paramDeriv f_hat p₀_hat) p₀_hat.2 := by
    rw [paramDeriv_eq_fderiv_comp_inr (hfh_cd.differentiableAt (by norm_num))]
    exact (hfh_cd.differentiableAt (by norm_num)).hasFDerivAt.comp p₀_hat.2
      (hasFDerivAt_prodMk_right p₀_hat.1 p₀_hat.2)
  have hlhs2 : HasFDerivAt (fun β ↦ quadForm Ψ (p₀_hat.1, β) q_hat (f_hat (p₀_hat.1, β)))
      ((fderiv ℝ (fderiv ℝ fun y ↦ Ψ (y, p₀_hat.2)) p₀_hat.1 q_hat).comp
        (paramDeriv f_hat p₀_hat)) p₀_hat.2 := by
    rw [show (fun β ↦ quadForm Ψ (p₀_hat.1, β) q_hat (f_hat (p₀_hat.1, β))) =
      fun β ↦ fderiv ℝ (fderiv ℝ fun y ↦ Ψ (y, β)) p₀_hat.1 q_hat (f_hat (p₀_hat.1, β)) from
      funext fun β ↦ quadForm_eq_fderiv_fderiv _ _ _ _]
    exact hasFDerivAt_clm_apply_of_eq_zero hBΨ_cont hfh_β hfh0
  have hSJf_cd1 : ContDiffAt ℝ 1 (stateJac f) p₀ :=
    contDiffAt_stateJac (k := 1) (h2 ▸ (hf.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)))
  have hΨ_β : HasFDerivAt (fun β ↦ Ψ (p₀_hat.1, β)) (paramDeriv Ψ p₀_hat) p₀_hat.2 := by
    rw [paramDeriv_eq_fderiv_comp_inr (hΨ.differentiableAt (by norm_num))]
    exact (hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp p₀_hat.2
      (hasFDerivAt_prodMk_right p₀_hat.1 p₀_hat.2)
  have hSJf_comp : HasFDerivAt (fun β ↦ stateJac f (Ψ (p₀_hat.1, β), β))
      ((fderiv ℝ (stateJac f) p₀).comp
        ((paramDeriv Ψ p₀_hat).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) p₀_hat.2 :=
    (show HasFDerivAt (stateJac f) (fderiv ℝ (stateJac f) p₀)
      (Ψ (p₀_hat.1, p₀_hat.2), p₀_hat.2) by
      simpa [← hp₀] using (hSJf_cd1.differentiableAt one_ne_zero).hasFDerivAt).comp
      (f := fun β ↦ (Ψ (p₀_hat.1, β), β)) p₀_hat.2 (hΨ_β.prodMk (hasFDerivAt_id p₀_hat.2))
  have hSJΨ_q : HasFDerivAt (fun β ↦ stateJac Ψ (p₀_hat.1, β) q_hat)
      (fderiv ℝ (fun β ↦ stateJac Ψ (p₀_hat.1, β) q_hat) p₀_hat.2) p₀_hat.2 :=
    (((fderiv_stateJac_apply (hΨ.of_le (by norm_num)) q_hat 0 0).1).comp
      (f := fun β ↦ (p₀_hat.1, β)) p₀_hat.2
      ((differentiableAt_const p₀_hat.1).prodMk differentiableAt_id)).hasFDerivAt
  have heq_v := DFunLike.congr_fun
    ((hlhs1.fun_add hlhs2).fderiv.symm.trans
      (hsl_y.fderiv_eq.trans (hSJf_comp.clm_apply hSJΨ_q).fderiv)) v
  have hrhs_eval : fderiv ℝ (stateJac f) p₀ (dirParamDeriv Ψ p₀_hat i j K₁ K₂, v) q =
      quadForm f p₀ (dirParamDeriv Ψ p₀_hat i j K₁ K₂) q +
        dirParamStateJac f p₀ i j K₁ K₂ q := by
    have h2' : fderiv ℝ (fun z ↦ stateJac f z q) p₀ (dirParamDeriv Ψ p₀_hat i j K₁ K₂, v) =
        fderiv ℝ (stateJac f) p₀ (dirParamDeriv Ψ p₀_hat i j K₁ K₂, v) q := by
      rw [((hSJf_cd1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const q p₀)).fderiv]; simp
    rw [← h2', (fderiv_stateJac_apply (hf.of_le (by norm_num)) q _ v).2,
      ← dirParamStateJac_eq_fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, ← hp₀,
    show paramDeriv Ψ p₀_hat v = dirParamDeriv Ψ p₀_hat i j K₁ K₂ from
      (dirParamDeriv_eq_paramDeriv _ _ _ _ _ _).symm] at heq_v
  rw [hrhs_eval] at heq_v
  have hlhs_eval : stateJac Ψ p₀_hat (dirParamStateJac f_hat p₀_hat i j K₁ K₂ q_hat) +
        quadForm Ψ p₀_hat q_hat (dirParamDeriv f_hat p₀_hat i j K₁ K₂) =
      stateJac f p₀ (dirParamStateJac Ψ p₀_hat i j K₁ K₂ q_hat) +
        (quadForm f p₀ q (dirParamDeriv Ψ p₀_hat i j K₁ K₂) +
          dirParamStateJac f p₀ i j K₁ K₂ q) := by
    rw [quadForm_comm ((hf.of_le (by norm_num)).comp p₀.1 (contDiffAt_id.prodMk contDiffAt_const))]
    simpa [v, dirParamStateJac_eq_fderiv, ← dirParamDeriv_eq_paramDeriv,
      quadForm_eq_fderiv_fderiv, q] using heq_v
  have hgen := coord_quadForm_general hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat q_hat h_hat
  rw [hq0, hh_hat, quadForm_zero_right, add_zero] at hgen
  have hB_qh : quadForm f p₀ q h =
      stateJac Ψ p₀_hat (quadForm f_hat p₀_hat q_hat h_hat) +
        quadForm Ψ p₀_hat q_hat (dirParamDeriv f_hat p₀_hat i j K₁ K₂) -
        stateJac f p₀ (quadForm Ψ p₀_hat q_hat h_hat) -
        quadForm f p₀ q (dirParamDeriv Ψ p₀_hat i j K₁ K₂) := by
    simp only [h, quadForm_sub_right, q, hgen]
  rw [eq_sub_of_add_eq' (eq_sub_of_add_eq' hlhs_eval.symm), hB_qh, map_sub, map_sub]; abel

/-- **Appendix A.1 Claim 5 (`SatisfiesB5By`)**: pair-wise cusp transversality invariance under a
coordinate change $\Psi$. -/
theorem coord_satisfiesB5By (i j : Fin m) :
    SatisfiesB5By f p₀ i j ↔ SatisfiesB5By f_hat p₀_hat i j := by
  let M := coordEquiv hp₀ hΨ hΨ_inv hinv₁ hinv₂
  obtain ⟨hk, hr⟩ := coord_ker_range hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  have hM_conj : ∀ v : E, stateJac Ψ p₀_hat (stateJac f_hat p₀_hat v) =
      stateJac f p₀ (stateJac Ψ p₀_hat v) := fun v ↦ by
    rw [coord_stateJac hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat]; exact M.apply_symm_apply _
  rw [satisfiesB5By_iff, satisfiesB5By_iff]
  refine forall₃_congr fun K₁ K₂ _ ↦ ?_
  have hD : dirParamDeriv f p₀ i j K₁ K₂ ∈ LinearMap.range (stateJac f p₀).toLinearMap ↔
      dirParamDeriv f_hat p₀_hat i j K₁ K₂ ∈
        LinearMap.range (stateJac f_hat p₀_hat).toLinearMap := by
    rw [hr, coord_dirParamDeriv hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat i j K₁ K₂]
    exact ⟨fun h ↦ by simpa using Submodule.add_mem _ h ⟨dirParamDeriv Ψ p₀_hat i j K₁ K₂, rfl⟩,
      fun h ↦ Submodule.sub_mem _ h ⟨dirParamDeriv Ψ p₀_hat i j K₁ K₂, rfl⟩⟩
  refine or_congr (not_congr hD) (and_congr hD ⟨fun hB5 q_hat hqk hqn h_hat hh_hat ↦ ?_,
    fun hB5 q hqk hqn h hh ↦ ?_⟩)
  · rw [hr]
    have hh : stateJac f p₀ (stateJac Ψ p₀_hat h_hat - dirParamDeriv Ψ p₀_hat i j K₁ K₂) =
        dirParamDeriv f p₀ i j K₁ K₂ := by
      rw [map_sub, ← hM_conj h_hat, hh_hat,
        ← coord_dirParamDeriv hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat i j K₁ K₂]
    have hnot := hB5 (stateJac Ψ p₀_hat q_hat) ((hk q_hat).mp hqk)
      (show M q_hat ≠ 0 by simpa using hqn) _ hh
    intro hm; apply hnot
    rw [coord_cuspTransversality hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat i j K₁ K₂ hqk hh_hat]
    exact Submodule.sub_mem _ hm ⟨_, rfl⟩
  · let q_hat := M.symm q; let h_hat := M.symm (h + dirParamDeriv Ψ p₀_hat i j K₁ K₂)
    have hMq : stateJac Ψ p₀_hat q_hat = q := M.apply_symm_apply q
    have hqk_hat := (hk q_hat).mpr (hMq.symm ▸ hqk)
    have hh_hat : stateJac f_hat p₀_hat h_hat = dirParamDeriv f_hat p₀_hat i j K₁ K₂ := by
      apply M.injective
      change stateJac Ψ p₀_hat _ = stateJac Ψ p₀_hat _
      rw [hM_conj h_hat, show stateJac Ψ p₀_hat h_hat = h + dirParamDeriv Ψ p₀_hat i j K₁ K₂ from
        M.apply_symm_apply _, map_add, hh,
        coord_dirParamDeriv hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat i j K₁ K₂, sub_add_cancel]
    have hnot := mt (hr _).mpr (hB5 q_hat hqk_hat (by simpa [q_hat] using hqn) h_hat hh_hat)
    have htr := coord_cuspTransversality hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat i j K₁ K₂
      hqk_hat hh_hat
    rw [hMq, show stateJac Ψ p₀_hat h_hat - dirParamDeriv Ψ p₀_hat i j K₁ K₂ = h by
      change M h_hat - _ = h; simp [h_hat]] at htr
    intro hm; apply hnot
    have hmem : _ ∈ LinearMap.range (stateJac f p₀).toLinearMap := htr ▸ hm
    simpa using Submodule.add_mem _ hmem
      (⟨dirParamStateJac Ψ p₀_hat i j K₁ K₂ q_hat - quadForm Ψ p₀_hat q_hat h_hat, rfl⟩ :
        stateJac f p₀ _ ∈ LinearMap.range (stateJac f p₀).toLinearMap)

/-- **Appendix A.1 Claim 5 (Condition B5)**: invariance of `SatisfiesB5` under a coordinate
change $\Psi$. -/
theorem coord_satisfiesB5 : SatisfiesB5 f p₀ ↔ SatisfiesB5 f_hat p₀_hat := by
  simp only [satisfiesB5_iff, coord_satisfiesB5By hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat]

end CoordClaims

section CoordFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
  {f f_hat Ψ Ψ_inv : E × (Fin m → ℝ) → E} {p₀_hat p₀ : E × (Fin m → ℝ)}
  (hp₀ : p₀ = (Ψ p₀_hat, p₀_hat.2)) (hf0 : f p₀ = 0)
  (hf : ContDiffAt ℝ 3 f p₀) (hΨ : ContDiffAt ℝ 3 Ψ p₀_hat) (hΨ_inv : ContDiffAt ℝ 2 Ψ_inv p₀)
  (hinv₁ : ∀ᶠ p in 𝓝 p₀_hat, Ψ_inv (Ψ p, p.2) = p.1)
  (hinv₂ : ∀ᶠ p in 𝓝 p₀, Ψ (Ψ_inv p, p.2) = p.1)
  (hf_hat : ∀ᶠ p in 𝓝 p₀_hat, f_hat p = stateJac Ψ_inv (Ψ p, p.2) (f (Ψ p, p.2)))

include hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat

/-- **Appendix A.1 Claim 1 (Condition B1)**: invariance of `SatisfiesB1` under a coordinate
change $\Psi$. -/
theorem coord_satisfiesB1 : SatisfiesB1 f p₀ ↔ SatisfiesB1 f_hat p₀_hat := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine (satisfiesB1_conj_equiv (coordEquiv hp₀ hΨ hΨ_inv hinv₁ hinv₂).symm ?_).symm
  rw [coord_stateJac hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat]; ext v; rfl

/-- Full equivalence of Conditions B1–B5 and fold and cusp bifurcation predicates under a
smooth parameter-dependent change of state coordinates $\Psi$. -/
theorem coord_fold_cusp :
    (SatisfiesB1 f p₀ ↔ SatisfiesB1 f_hat p₀_hat) ∧
      (SatisfiesB2 f p₀ ↔ SatisfiesB2 f_hat p₀_hat) ∧
      (SatisfiesB3 f p₀ ↔ SatisfiesB3 f_hat p₀_hat) ∧
      (SatisfiesB4 f p₀ ↔ SatisfiesB4 f_hat p₀_hat) ∧
      (SatisfiesB5 f p₀ ↔ SatisfiesB5 f_hat p₀_hat) ∧
      (HasNondegenerateFoldAt f p₀ ↔ HasNondegenerateFoldAt f_hat p₀_hat) ∧
      (∀ i : Fin m, HasUnfoldedFoldByAt f p₀ i ↔ HasUnfoldedFoldByAt f_hat p₀_hat i) ∧
      (HasUnfoldedFoldAt f p₀ ↔ HasUnfoldedFoldAt f_hat p₀_hat) ∧
      (IsPotentialCuspPointAt f p₀ ↔ IsPotentialCuspPointAt f_hat p₀_hat) ∧
      (HasNondegenerateCuspAt f p₀ ↔ HasNondegenerateCuspAt f_hat p₀_hat) ∧
      (∀ i j : Fin m, HasUnfoldedCuspByAt f p₀ i j ↔ HasUnfoldedCuspByAt f_hat p₀_hat i j) ∧
      (HasUnfoldedCuspAt f p₀ ↔ HasUnfoldedCuspAt f_hat p₀_hat) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hfh0 : f_hat p₀_hat = 0 := by rw [hf_hat.self_of_nhds, ← hp₀, hf0, map_zero]
  have hB1 := coord_satisfiesB1 hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  have hB2 := coord_satisfiesB2 hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  have hB3 := coord_satisfiesB3 hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  have hB4 := coord_satisfiesB4 hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  have hB5 := coord_satisfiesB5 hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat
  have hfold : HasNondegenerateFoldAt f p₀ ↔ HasNondegenerateFoldAt f_hat p₀_hat := by
    rw [hasNondegenerateFoldAt_iff, hasNondegenerateFoldAt_iff, hf0, hfh0, hB1, hB2]
  have hpot : IsPotentialCuspPointAt f p₀ ↔ IsPotentialCuspPointAt f_hat p₀_hat := by
    rw [isPotentialCuspPointAt_iff, isPotentialCuspPointAt_iff, hf0, hfh0, hB1, hB2]
  have hcusp : HasNondegenerateCuspAt f p₀ ↔ HasNondegenerateCuspAt f_hat p₀_hat := by
    rw [hasNondegenerateCuspAt_iff, hasNondegenerateCuspAt_iff, hpot, hB4]
  exact ⟨hB1, hB2, hB3, hB4, hB5, hfold,
    fun i ↦ by rw [hasUnfoldedFoldByAt_iff, hasUnfoldedFoldByAt_iff, hfold,
      coord_satisfiesB3By hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat i],
    by rw [hasUnfoldedFoldAt_iff, hasUnfoldedFoldAt_iff, hfold, hB3], hpot, hcusp,
    fun i j ↦ by rw [hasUnfoldedCuspByAt_iff, hasUnfoldedCuspByAt_iff, hcusp,
      coord_satisfiesB5By hp₀ hf0 hf hΨ hΨ_inv hinv₁ hinv₂ hf_hat i j],
    by rw [hasUnfoldedCuspAt_iff, hasUnfoldedCuspAt_iff, hcusp, hB5]⟩

end CoordFiniteDim

end CoordChange

end Papers.arxiv_2609_07265
