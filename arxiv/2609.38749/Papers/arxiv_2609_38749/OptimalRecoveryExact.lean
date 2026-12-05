module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.NumericalAnalysis.OptimalRecovery.ChebyshevCenter
public import PaperLib.NumericalAnalysis.OptimalRecovery.InformationRadius
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Optimal Recovery from Accurate Observations in Hilbert Spaces

This module formalizes Section 1.2 and the Hilbert-space Optimal Recovery foundations of Section 3
(`\label{SecORExact}`) of Foucart and Shao, *Worst-Case Completion of Tensors with Approximately
Few ANOVA Terms* (`arXiv:2609.38749`), bridging hyperellipsoidal optimal recovery directly to
canonical `PaperLib` carriers under standard Lean axioms. Finite-dimensional S-lemma block
formulations (`\eqref{LWCE^2}`), Chebyshev radius eigenvalue formulas (`\eqref{CheRadEigMax}`),
and Gramian/cross-Gramian and tensor-completion constructions (`\eqref{FlaGram}`, representer
program) live in `Papers.«arxiv-2609.38749».ExactOptimalRecoveryMatrix`.

## Main declarations

- **Hyperellipsoidal model set & worst-case errors**: `hyperellipsoid`, `exactGWCE`, `exactLWCE`,
  `isOptimalRecovery_and_locallyOptimal_of_forall_isChebyshevCenter`.
- **Fixed linear global worst-case error (`\label{GWCE^2}`)**: `exactGWCE_sq_eq_sInf`,
  `forall_sq_norm_le_iff_adjoint`, `posSemidef_sub_gram_iff_fromBlocks_posSemidef`,
  `exactGWCE_matrix_sq_eq_sInf_posSemidef`, `exactGWCE_matrix_sq_eq_sInf_fromBlocks`,
  `exactGWCE_of_continuousLinearEquiv`.
- **Minimal-norm interpolant (`\label{CheCenterViaOpt}`) & Chebyshev center optimality**:
  `IsMinNormInterp`, `isMinNormInterp_iff_ker_inner_zero`, `chebLinearMap`, `chebMap`,
  `chebMapOfCoercive`, `chebMap_eq_of_continuousLinearEquiv`,
  `two_smul_sub_mem_infoFiber_of_isMinNormInterp`,
  `isChebyshevCenter_targetValueSet_of_isMinNormInterp`, `isOptimalRecovery_comp_chebMap`.

## Source correspondence

Corresponds to `OR_ANOVA.tex` (`arXiv:2609.38749`),
Section 1.2 (L387–441) and Section 3 (`\label{SecORExact}`, L1018–1143):
- Global & local worst-case errors: `exactGWCE`, `exactLWCE`.
- `\eqref{GWCE^2}` (L1031–1101) and Footnote 2 (L1042).
- `\eqref{CheCenterViaOpt}` (L1052–1054, L1128–1143).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38749

open Matrix NumericalAnalysis.OptimalRecovery Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

/-! ### Section 1: Hyperellipsoidal Model Set and Worst-Case Errors -/

section ModelAndErrors

variable {F H Y G : Type*}
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G]

/-- The hyperellipsoidal model set $\mathcal{C}_T = \{f \in F : \|T f\| \le 1\}$. -/
def hyperellipsoid (T : F →L[ℝ] H) : Set F :=
  {f : F | ‖T f‖ ≤ 1}

/-- Definitional expansion of `hyperellipsoid`. -/
theorem hyperellipsoid_def (T : F →L[ℝ] H) :
    hyperellipsoid T = {f : F | ‖T f‖ ≤ 1} := by
  rfl

/-- Membership characterization for `hyperellipsoid`. -/
@[simp, grind =]
theorem mem_hyperellipsoid_iff (T : F →L[ℝ] H) (f : F) :
    f ∈ hyperellipsoid T ↔ ‖T f‖ ≤ 1 := by
  rfl

/-- `hyperellipsoid T` agrees with the canonical `PaperLib` sublevel set. -/
theorem hyperellipsoid_eq_sublevelSet (T : F →L[ℝ] H) :
    hyperellipsoid T = sublevelSet (T : F →ₗ[ℝ] H) := by
  rfl

/-- `hyperellipsoid T` is an admissible set in the sense of `IsAdmissibleSet`. -/
theorem isAdmissibleSet_hyperellipsoid (T : F →L[ℝ] H) :
    IsAdmissibleSet (hyperellipsoid T) :=
  isAdmissibleSet_sublevelSet (T : F →ₗ[ℝ] H)

/-- Zero always belongs to `hyperellipsoid T`. -/
theorem zero_mem_hyperellipsoid (T : F →L[ℝ] H) : (0 : F) ∈ hyperellipsoid T := by
  simp

/-- `hyperellipsoid T` is symmetric under negation. -/
theorem neg_mem_hyperellipsoid {T : F →L[ℝ] H} {f : F} (hf : f ∈ hyperellipsoid T) :
    -f ∈ hyperellipsoid T := by
  simpa using hf

/-- `hyperellipsoid T` is convex. -/
theorem convex_hyperellipsoid (T : F →L[ℝ] H) : Convex ℝ (hyperellipsoid T) :=
  (isAdmissibleSet_hyperellipsoid T).convex

/-- Exact global worst-case error $\mathrm{gwce}(\Delta)$ of a recovery map `Δ : Y → G`
over `hyperellipsoid T`, defined via canonical `realRecoveryError`. -/
def exactGWCE (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (Δ : Y → G) : ℝ :=
  realRecoveryError Γ Λ (hyperellipsoid T) Δ

/-- Definitional expansion of `exactGWCE`. -/
theorem exactGWCE_def (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (Δ : Y → G) :
    exactGWCE T Λ Γ Δ = realRecoveryError Γ Λ (hyperellipsoid T) Δ := by
  rfl

/-- Nonnegativity of `exactGWCE`. -/
theorem exactGWCE_nonneg (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (Δ : Y → G) :
    0 ≤ exactGWCE T Λ Γ Δ :=
  realRecoveryError_nonneg Γ Λ (hyperellipsoid T) Δ

private lemma toReal_iSup_ofReal_eq_sSup {α : Type*} (S : Set α) (φ : α → ℝ)
    (hφ : ∀ a ∈ S, 0 ≤ φ a) :
    (⨆ a ∈ S, ENNReal.ofReal (φ a)).toReal = sSup {r : ℝ | ∃ a ∈ S, φ a = r} := by
  by_cases hS : S.Nonempty
  · by_cases hbdd : BddAbove {r : ℝ | ∃ a ∈ S, φ a = r}
    · have hne : ({r : ℝ | ∃ a ∈ S, φ a = r} : Set ℝ).Nonempty := by
        obtain ⟨a₀, ha₀⟩ := hS
        exact ⟨φ a₀, a₀, ha₀, rfl⟩
      have hsup_eq : (⨆ a ∈ S, ENNReal.ofReal (φ a)) =
          ENNReal.ofReal (sSup {r : ℝ | ∃ a ∈ S, φ a = r}) := by
        refine le_antisymm ?_ ?_
        · exact iSup₂_le fun a ha ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨a, ha, rfl⟩)
        · rw [ENNReal.ofReal_le_iff_le_toReal]
          · refine csSup_le hne ?_
            rintro r ⟨a, ha, rfl⟩
            have hlt : (⨆ a' ∈ S, ENNReal.ofReal (φ a')) < ⊤ := by
              obtain ⟨M, hM⟩ := hbdd
              exact (iSup₂_le fun a' ha' ↦
                ENNReal.ofReal_le_ofReal (hM ⟨a', ha', rfl⟩)).trans_lt ENNReal.ofReal_lt_top
            have hle := ENNReal.toReal_mono hlt.ne
              (le_iSup₂ (f := fun a' _ ↦ ENNReal.ofReal (φ a')) a ha)
            rwa [ENNReal.toReal_ofReal (hφ a ha)] at hle
          · obtain ⟨M, hM⟩ := hbdd
            exact ((iSup₂_le fun a ha ↦
              ENNReal.ofReal_le_ofReal (hM ⟨a, ha, rfl⟩)).trans_lt ENNReal.ofReal_lt_top).ne
      rw [hsup_eq, ENNReal.toReal_ofReal]
      obtain ⟨a₀, ha₀⟩ := hS
      exact (hφ a₀ ha₀).trans (le_csSup hbdd ⟨a₀, ha₀, rfl⟩)
    · have htop : (⨆ a ∈ S, ENNReal.ofReal (φ a)) = ⊤ := by
        rw [iSup_eq_top]
        intro b hb
        rcases eq_or_ne b ⊤ with rfl | hb_ne
        · exact absurd rfl hb.ne
        · obtain ⟨r, ⟨a, ha, rfl⟩, hr⟩ := not_bddAbove_iff.mp hbdd b.toReal
          refine ⟨a, ?_⟩
          rw [iSup_pos ha]
          have hφ_pos : 0 < φ a := lt_of_le_of_lt ENNReal.toReal_nonneg hr
          calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb_ne).symm
            _ < ENNReal.ofReal (φ a) := (ENNReal.ofReal_lt_ofReal_iff hφ_pos).mpr hr
      rw [htop, ENNReal.toReal_top, Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp

/-- `exactGWCE` equals the real supremum of `‖Γ f - Δ (Λ f)‖` over `f ∈ hyperellipsoid T`. -/
theorem exactGWCE_eq_sSup (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (Δ : Y → G) :
    exactGWCE T Λ Γ Δ = sSup {r : ℝ | ∃ f ∈ hyperellipsoid T, ‖Γ f - Δ (Λ f)‖ = r} := by
  rw [exactGWCE_def, realRecoveryError_def, recoveryError_def]
  have hrew : (⨆ u ∈ hyperellipsoid T, edist (Γ u) (Δ (Λ u))) =
      ⨆ u ∈ hyperellipsoid T, ENNReal.ofReal ‖Γ u - Δ (Λ u)‖ := by
    refine iSup_congr fun u ↦ iSup_congr fun _ ↦ ?_
    rw [edist_dist, dist_eq_norm]
  rw [hrew]
  exact toReal_iSup_ofReal_eq_sSup (hyperellipsoid T) (fun f ↦ ‖Γ f - Δ (Λ f)‖)
    fun _ _ ↦ norm_nonneg _

/-- Upper bound on `exactGWCE` from a uniform pointwise bound on `hyperellipsoid T`. -/
theorem exactGWCE_le_of_forall {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y} {Γ : F →L[ℝ] G} {Δ : Y → G}
    {M : ℝ} (_hM : 0 ≤ M) (h : ∀ f ∈ hyperellipsoid T, ‖Γ f - Δ (Λ f)‖ ≤ M) :
    exactGWCE T Λ Γ Δ ≤ M := by
  rw [exactGWCE_eq_sSup]
  refine csSup_le ⟨‖Γ 0 - Δ (Λ 0)‖, 0, zero_mem_hyperellipsoid T, rfl⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  exact h f hf

/-- Pointwise bound by `exactGWCE` whenever the global error is bounded above. -/
theorem norm_sub_le_exactGWCE {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y} {Γ : F →L[ℝ] G} {Δ : Y → G}
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ hyperellipsoid T, ‖Γ f - Δ (Λ f)‖ = r})
    {f : F} (hf : f ∈ hyperellipsoid T) :
    ‖Γ f - Δ (Λ f)‖ ≤ exactGWCE T Λ Γ Δ := by
  rw [exactGWCE_eq_sSup]
  exact le_csSup hbdd ⟨f, hf, rfl⟩

/-- Boundedness of the image error set is equivalent to finiteness of `recoveryError`. -/
theorem bddAbove_exactGWCE_iff_recoveryError_ne_top (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y → G) :
    BddAbove {r : ℝ | ∃ f ∈ hyperellipsoid T, ‖Γ f - Δ (Λ f)‖ = r} ↔
      recoveryError Γ Λ (hyperellipsoid T) Δ ≠ ⊤ := by
  constructor
  · rintro ⟨M, hM⟩
    have hle : recoveryError Γ Λ (hyperellipsoid T) Δ ≤ ENNReal.ofReal M := by
      rw [recoveryError_def]
      refine iSup₂_le fun f hf ↦ ?_
      rw [edist_dist, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal (hM ⟨f, hf, rfl⟩)
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  · intro hne
    refine ⟨exactGWCE T Λ Γ Δ, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    have hle : edist (Γ f) (Δ (Λ f)) ≤ recoveryError Γ Λ (hyperellipsoid T) Δ := by
      rw [recoveryError_def]
      exact le_iSup₂ (f := fun u _ ↦ edist (Γ u) (Δ (Λ u))) f hf
    have hreal := ENNReal.toReal_mono hne hle
    rwa [edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hreal

/-- Exact local worst-case error $\mathrm{lwce}_y(g)$ at observation `y` and candidate `g`,
defined via `chebyshevEccentricity` of `targetValueSet Γ Λ (hyperellipsoid T) y`. -/
def exactLWCE (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (y : Y) (g : G) : ℝ :=
  (chebyshevEccentricity (targetValueSet Γ Λ (hyperellipsoid T) y) g).toReal

/-- Definitional expansion of `exactLWCE`. -/
theorem exactLWCE_def (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (y : Y) (g : G) :
    exactLWCE T Λ Γ y g =
      (chebyshevEccentricity (targetValueSet Γ Λ (hyperellipsoid T) y) g).toReal := by
  rfl

/-- Nonnegativity of `exactLWCE`. -/
theorem exactLWCE_nonneg (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (y : Y) (g : G) :
    0 ≤ exactLWCE T Λ Γ y g :=
  ENNReal.toReal_nonneg

/-- `exactLWCE` equals the real supremum of `‖Γ f - g‖` over the admissible fiber
`{f ∈ hyperellipsoid T | Λ f = y}`. -/
theorem exactLWCE_eq_sSup (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (y : Y) (g : G) :
    exactLWCE T Λ Γ y g =
      sSup {r : ℝ | ∃ f ∈ hyperellipsoid T, Λ f = y ∧ ‖Γ f - g‖ = r} := by
  rw [exactLWCE_def, chebyshevEccentricity_def]
  have h1 : (⨆ w ∈ targetValueSet Γ Λ (hyperellipsoid T) y, edist g w) =
      ⨆ f ∈ infoFiber Λ (hyperellipsoid T) y, ENNReal.ofReal ‖Γ f - g‖ := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun w hw ↦ ?_
      obtain ⟨f, hfT, hfΛ, rfl⟩ := mem_targetValueSet_iff.mp hw
      rw [edist_dist, dist_comm, dist_eq_norm]
      exact le_iSup₂ (f := fun f _ ↦ ENNReal.ofReal ‖Γ f - g‖) f ⟨hfT, hfΛ⟩
    · refine iSup₂_le fun f hf ↦ ?_
      have hmem : Γ f ∈ targetValueSet Γ Λ (hyperellipsoid T) y :=
        mem_targetValueSet_iff.mpr ⟨f, hf.1, hf.2, rfl⟩
      rw [← dist_eq_norm, dist_comm, ← edist_dist]
      exact le_iSup₂ (f := fun w _ ↦ edist g w) (Γ f) hmem
  rw [h1, toReal_iSup_ofReal_eq_sSup (infoFiber Λ (hyperellipsoid T) y) (fun f ↦ ‖Γ f - g‖)
    (fun _ _ ↦ norm_nonneg _)]
  congr 1
  ext r
  simp [mem_infoFiber_iff, and_assoc]

/-- `exactLWCE` equals `chebyshevRadius` at any Chebyshev center. -/
theorem chebyshevRadius_eq_exactLWCE {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y} {Γ : F →L[ℝ] G}
    {y : Y} {c : G} (hc : IsChebyshevCenter (targetValueSet Γ Λ (hyperellipsoid T) y) c) :
    chebyshevRadius (targetValueSet Γ Λ (hyperellipsoid T) y) = exactLWCE T Λ Γ y c := by
  rw [chebyshevRadius_def, exactLWCE_def, (isChebyshevCenter_def _ _).mp hc]

/-- Local-to-global optimal recovery bridge: any map `Δ` selecting a Chebyshev center of
`targetValueSet Γ Λ (hyperellipsoid T) y` for every `y ∈ Λ '' hyperellipsoid T` is both locally
optimal and globally optimal (`IsOptimalRecovery`). -/
theorem isOptimalRecovery_and_locallyOptimal_of_forall_isChebyshevCenter
    {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y} {Γ : F →L[ℝ] G} {Δ : Y → G}
    (hΔ : ∀ y ∈ Λ '' hyperellipsoid T,
      IsChebyshevCenter (targetValueSet Γ Λ (hyperellipsoid T) y) (Δ y)) :
    IsOptimalRecovery Γ Λ (hyperellipsoid T) Δ ∧
      recoveryError Γ Λ (hyperellipsoid T) Δ = infoERadius Γ Λ (hyperellipsoid T) ∧
      (∀ y ∈ Λ '' hyperellipsoid T, ∀ g : G,
        chebyshevEccentricity (targetValueSet Γ Λ (hyperellipsoid T) y) (Δ y) ≤
          chebyshevEccentricity (targetValueSet Γ Λ (hyperellipsoid T) y) g) ∧
      (∀ (y : Y) (_ : y ∈ Λ '' hyperellipsoid T) (g : G),
        Bornology.IsBounded (targetValueSet Γ Λ (hyperellipsoid T) y) →
        exactLWCE T Λ Γ y (Δ y) ≤ exactLWCE T Λ Γ y g) ∧
      (∀ Δ' : Y → G, recoveryError Γ Λ (hyperellipsoid T) Δ' ≠ ⊤ →
        exactGWCE T Λ Γ Δ ≤ exactGWCE T Λ Γ Δ') := by
  obtain ⟨hopt, herr⟩ := isOptimalRecovery_of_forall_isChebyshevCenter hΔ
  refine ⟨hopt, herr, ?_, ?_, ?_⟩
  · intro y hy g
    exact isChebyshevCenter_iff_forall_le.mp (hΔ y hy) g
  · intro y hy g hbdd
    rw [exactLWCE_def, exactLWCE_def]
    exact ENNReal.toReal_mono (chebyshevEccentricity_lt_top_of_isBounded hbdd g).ne
      (isChebyshevCenter_iff_forall_le.mp (hΔ y hy) g)
  · intro Δ' hfin
    rw [exactGWCE_def, exactGWCE_def, realRecoveryError_def, realRecoveryError_def]
    have hle : recoveryError Γ Λ (hyperellipsoid T) Δ ≤
        recoveryError Γ Λ (hyperellipsoid T) Δ' := by
      rw [herr]
      exact infoERadius_le_recoveryError Γ Λ (hyperellipsoid T) Δ'
    exact ENNReal.toReal_mono hfin hle

end ModelAndErrors

/-! ### Section 2: Fixed Linear Global Worst-Case Error (`\label{GWCE^2}`) -/

section FixedLinearGWCE

variable {F H Y G : Type*}
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G]

private lemma norm_eq_zero_of_norm_smul_le {E : Type*} [SeminormedAddCommGroup E]
    {M : ℝ} (hM : 0 ≤ M) {v : E} (hv : ∀ t : ℝ, |t| * ‖v‖ ≤ M) : ‖v‖ = 0 := by
  by_contra hne
  have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hne)
  have h1 := hv ((M + 1) / ‖v‖)
  rw [abs_of_pos (div_pos (by linarith) hpos), div_mul_cancel₀ _ hpos.ne'] at h1
  linarith

private lemma sq_norm_sub_le_exactGWCE_sq (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y →L[ℝ] G)
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ hyperellipsoid T, ‖Γ f - Δ (Λ f)‖ = r}) (f : F) :
    ‖(Γ - Δ.comp Λ) f‖ ^ 2 ≤ (exactGWCE T Λ Γ Δ) ^ 2 * ‖T f‖ ^ 2 := by
  have hM : 0 ≤ exactGWCE T Λ Γ Δ := exactGWCE_nonneg T Λ Γ Δ
  by_cases hTf : ‖T f‖ = 0
  · have hzero : ‖(Γ - Δ.comp Λ) f‖ = 0 := by
      refine norm_eq_zero_of_norm_smul_le hM fun t ↦ ?_
      have hmem : t • f ∈ hyperellipsoid T := by
        rw [mem_hyperellipsoid_iff, map_smul, norm_smul, hTf, mul_zero]
        exact zero_le_one
      have hle := norm_sub_le_exactGWCE hbdd hmem
      have heq : Γ (t • f) - Δ (Λ (t • f)) = t • (Γ - Δ.comp Λ) f := by
        simp [sub_apply, ContinuousLinearMap.comp_apply, map_smul, smul_sub]
      rwa [heq, norm_smul, Real.norm_eq_abs] at hle
    rw [hzero, hTf]
    simp
  · have hpos : 0 < ‖T f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTf)
    have hmem : (‖T f‖⁻¹) • f ∈ hyperellipsoid T := by
      rw [mem_hyperellipsoid_iff, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := norm_sub_le_exactGWCE hbdd hmem
    have hle' : ‖T f‖⁻¹ * ‖(Γ - Δ.comp Λ) f‖ ≤ exactGWCE T Λ Γ Δ := by
      have heq : Γ ((‖T f‖⁻¹) • f) - Δ (Λ ((‖T f‖⁻¹) • f)) =
          (‖T f‖⁻¹) • (Γ - Δ.comp Λ) f := by
        simp [sub_apply, ContinuousLinearMap.comp_apply, map_smul, smul_sub]
      rwa [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hle
    have hmul : ‖(Γ - Δ.comp Λ) f‖ ≤ exactGWCE T Λ Γ Δ * ‖T f‖ := by
      calc ‖(Γ - Δ.comp Λ) f‖
          = ‖T f‖ * (‖T f‖⁻¹ * ‖(Γ - Δ.comp Λ) f‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        _ ≤ ‖T f‖ * exactGWCE T Λ Γ Δ := mul_le_mul_of_nonneg_left hle' hpos.le
        _ = exactGWCE T Λ Γ Δ * ‖T f‖ := mul_comm _ _
    have hsq := mul_self_le_mul_self (norm_nonneg _) hmul
    nlinarith

/-- For linear `Δ : Y →L[ℝ] G`, boundedness of the global worst-case error is equivalent to
existence of `c ≥ 0` such that `‖(Γ - Δ.comp Λ) f‖^2 ≤ c * ‖T f‖^2` for all `f : F`. -/
theorem bddAbove_exactGWCE_iff_exists_sq_le (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y →L[ℝ] G) :
    BddAbove {r : ℝ | ∃ f ∈ hyperellipsoid T, ‖Γ f - Δ (Λ f)‖ = r} ↔
      {c : ℝ | 0 ≤ c ∧ ∀ f : F, ‖(Γ - Δ.comp Λ) f‖ ^ 2 ≤ c * ‖T f‖ ^ 2}.Nonempty := by
  constructor
  · intro hbdd
    exact ⟨(exactGWCE T Λ Γ Δ) ^ 2, sq_nonneg _, sq_norm_sub_le_exactGWCE_sq T Λ Γ Δ hbdd⟩
  · rintro ⟨c, hc, hle⟩
    refine ⟨Real.sqrt c, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    have hsq : ‖Γ f - Δ (Λ f)‖ ^ 2 ≤ c := by
      have hf1 : ‖T f‖ ^ 2 ≤ 1 := by
        have h1 : ‖T f‖ ≤ 1 := (mem_hyperellipsoid_iff T f).mp hf
        nlinarith [norm_nonneg (T f)]
      have h2 := hle f
      simp only [sub_apply, ContinuousLinearMap.comp_apply] at h2
      exact h2.trans (mul_le_of_le_one_right hc hf1)
    exact Real.le_sqrt_of_sq_le hsq

/-- **Squared fixed linear global worst-case error (`\eqref{GWCE^2}`)**:
when `{c ≥ 0 | ∀ f, ‖(Γ - Δ ∘ Λ) f‖^2 ≤ c ‖T f‖^2}` is nonempty, `(exactGWCE T Λ Γ Δ) ^ 2`
is its least element. -/
theorem isLeast_exactGWCE_sq (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (Δ : Y →L[ℝ] G)
    (hne : {c : ℝ | 0 ≤ c ∧ ∀ f : F, ‖(Γ - Δ.comp Λ) f‖ ^ 2 ≤ c * ‖T f‖ ^ 2}.Nonempty) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ f : F, ‖(Γ - Δ.comp Λ) f‖ ^ 2 ≤ c * ‖T f‖ ^ 2}
      ((exactGWCE T Λ Γ Δ) ^ 2) := by
  have hbdd := (bddAbove_exactGWCE_iff_exists_sq_le T Λ Γ Δ).mpr hne
  refine ⟨⟨sq_nonneg _, sq_norm_sub_le_exactGWCE_sq T Λ Γ Δ hbdd⟩, ?_⟩
  rintro c ⟨hc, hle⟩
  have hgwce : exactGWCE T Λ Γ Δ ≤ Real.sqrt c := by
    refine exactGWCE_le_of_forall (Real.sqrt_nonneg c) fun f hf ↦ ?_
    have hf1 : ‖T f‖ ^ 2 ≤ 1 := by
      have h1 : ‖T f‖ ≤ 1 := (mem_hyperellipsoid_iff T f).mp hf
      nlinarith [norm_nonneg (T f)]
    have h2 := hle f
    simp only [sub_apply, ContinuousLinearMap.comp_apply] at h2
    exact Real.le_sqrt_of_sq_le (h2.trans (mul_le_of_le_one_right hc hf1))
  have hsq := mul_self_le_mul_self (exactGWCE_nonneg T Λ Γ Δ) hgwce
  rw [Real.mul_self_sqrt hc] at hsq
  simpa [sq] using hsq

/-- Infimum formula for `(exactGWCE T Λ Γ Δ) ^ 2` (`\eqref{GWCE^2}`). -/
theorem exactGWCE_sq_eq_sInf (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (Δ : Y →L[ℝ] G)
    (hne : {c : ℝ | 0 ≤ c ∧ ∀ f : F, ‖(Γ - Δ.comp Λ) f‖ ^ 2 ≤ c * ‖T f‖ ^ 2}.Nonempty) :
    (exactGWCE T Λ Γ Δ) ^ 2 =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ f : F, ‖(Γ - Δ.comp Λ) f‖ ^ 2 ≤ c * ‖T f‖ ^ 2} :=
  (isLeast_exactGWCE_sq T Λ Γ Δ hne).csInf_eq.symm

/-- Invertible-`T` specialization (Footnote 2, L1042): when `T : F ≃L[ℝ] H`,
`exactGWCE T Λ Γ Δ` equals the operator norm of `(Γ - Δ ∘ Λ) ∘ T⁻¹`. -/
theorem exactGWCE_of_continuousLinearEquiv (T : F ≃L[ℝ] H) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (Δ : Y →L[ℝ] G) :
    exactGWCE (T : F →L[ℝ] H) Λ Γ Δ =
      ‖(Γ - Δ.comp Λ).comp (T.symm : H →L[ℝ] F)‖ := by
  let A : H →L[ℝ] G := (Γ - Δ.comp Λ).comp (T.symm : H →L[ℝ] F)
  have hle : exactGWCE (T : F →L[ℝ] H) Λ Γ Δ ≤ ‖A‖ := by
    refine exactGWCE_le_of_forall (norm_nonneg A) fun f hf ↦ ?_
    have hTf : ‖T f‖ ≤ 1 := (mem_hyperellipsoid_iff (T : F →L[ℝ] H) f).mp hf
    have hEq : Γ f - Δ (Λ f) = A (T f) := by simp [A, ContinuousLinearMap.comp_apply]
    rw [hEq]
    exact (A.le_opNorm (T f)).trans (mul_le_of_le_one_right (norm_nonneg A) hTf)
  have hge : ‖A‖ ≤ exactGWCE (T : F →L[ℝ] H) Λ Γ Δ := by
    have hbdd : BddAbove
        {r : ℝ | ∃ f ∈ hyperellipsoid (T : F →L[ℝ] H), ‖Γ f - Δ (Λ f)‖ = r} := by
      refine ⟨‖A‖, ?_⟩
      rintro r ⟨f, hf, rfl⟩
      have hTf : ‖T f‖ ≤ 1 := (mem_hyperellipsoid_iff (T : F →L[ℝ] H) f).mp hf
      have hEq : Γ f - Δ (Λ f) = A (T f) := by simp [A, ContinuousLinearMap.comp_apply]
      rw [hEq]
      exact (A.le_opNorm (T f)).trans (mul_le_of_le_one_right (norm_nonneg A) hTf)
    refine A.opNorm_le_bound (exactGWCE_nonneg _ _ _ _) fun h ↦ ?_
    by_cases hh : ‖h‖ = 0
    · have hAh : ‖A h‖ = 0 :=
        le_antisymm ((A.le_opNorm h).trans (by rw [hh, mul_zero])) (norm_nonneg _)
      rw [hAh]
      exact mul_nonneg (exactGWCE_nonneg (T : F →L[ℝ] H) Λ Γ Δ) (norm_nonneg h)
    · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh)
      let f : F := T.symm ((‖h‖⁻¹) • h)
      have hf : f ∈ hyperellipsoid (T : F →L[ℝ] H) := by
        rw [mem_hyperellipsoid_iff]
        change ‖T (T.symm ((‖h‖⁻¹) • h))‖ ≤ 1
        rw [T.apply_symm_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have hnorm := norm_sub_le_exactGWCE hbdd hf
      have hEq : Γ f - Δ (Λ f) = ‖h‖⁻¹ • A h := by
        change Γ (T.symm ((‖h‖⁻¹) • h)) - Δ (Λ (T.symm ((‖h‖⁻¹) • h))) =
          ‖h‖⁻¹ • (Γ (T.symm h) - Δ (Λ (T.symm h)))
        rw [map_smul, map_smul, map_smul, map_smul, smul_sub]
      rw [hEq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hnorm
      calc ‖A h‖ = ‖h‖ * (‖h‖⁻¹ * ‖A h‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        _ ≤ ‖h‖ * exactGWCE (T : F →L[ℝ] H) Λ Γ Δ := mul_le_mul_of_nonneg_left hnorm hpos.le
        _ = exactGWCE (T : F →L[ℝ] H) Λ Γ Δ * ‖h‖ := mul_comm _ _
  exact le_antisymm hle hge

end FixedLinearGWCE

section FixedLinearGWCEHilbert

variable {F H Y G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Operator-adjoint reformulation of the quadratic dominance constraint in `\eqref{GWCE^2}`. -/
theorem forall_sq_norm_le_iff_adjoint (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (Δ : Y →L[ℝ] G) (c : ℝ) :
    (∀ f : F, ‖(Γ - Δ.comp Λ) f‖ ^ 2 ≤ c * ‖T f‖ ^ 2) ↔
      ∀ f : F,
        0 ≤ ⟪f, (c • (T.adjoint ∘L T) -
          (Γ - Δ.comp Λ).adjoint ∘L (Γ - Δ.comp Λ)) f⟫_ℝ := by
  refine forall_congr' fun f ↦ ?_
  have h1 : ⟪f, (T.adjoint ∘L T) f⟫_ℝ = ‖T f‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  have h2 : ⟪f, ((Γ - Δ.comp Λ).adjoint ∘L (Γ - Δ.comp Λ)) f⟫_ℝ =
      ‖(Γ - Δ.comp Λ) f‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  simp only [sub_apply, smul_apply, inner_sub_right,
    inner_smul_right, h1, h2, sub_nonneg]

end FixedLinearGWCEHilbert

section FixedLinearGWCEMatrix

variable {n h m g : Type*}

/-- Bridge between a rectangular real matrix `M : Matrix m n ℝ` and the corresponding
`ContinuousLinearMap` between `EuclideanSpace ℝ n` and `EuclideanSpace ℝ m`. -/
def matCLM [Fintype n] [DecidableEq n] [Fintype m] (M : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  M.toEuclideanLin.toContinuousLinearMap

/-- Definitional expansion of `matCLM`. -/
theorem matCLM_def [Fintype n] [DecidableEq n] [Fintype m] (M : Matrix m n ℝ) :
    matCLM M = M.toEuclideanLin.toContinuousLinearMap := by
  rfl

/-- Evaluation formula for `matCLM`. -/
@[simp, grind =]
theorem matCLM_apply [Fintype n] [DecidableEq n] [Fintype m] (M : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : matCLM M x = M.toEuclideanLin x := by
  rfl

private lemma norm_sq_toEuclideanLin_eq_dotProduct [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖M.toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, Matrix.toLpLin_apply]
  have hinner : ⟪WithLp.toLp 2 (M *ᵥ x.ofLp), WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ =
      (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
    rw [PiLp.inner_apply]
    simp [dotProduct, sq]
  rw [hinner]
  calc (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp)
      = ((M *ᵥ x.ofLp) ᵥ* M) ⬝ᵥ x.ofLp := dotProduct_mulVec (M *ᵥ x.ofLp) M x.ofLp
    _ = x.ofLp ⬝ᵥ ((M *ᵥ x.ofLp) ᵥ* M) := dotProduct_comm _ _
    _ = x.ofLp ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ x.ofLp)) := by rw [Matrix.mulVec_transpose]
    _ = x.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ x.ofLp := by rw [← mulVec_mulVec]

/-- Block Schur complement reformulation (L1094–1101) via
`posSemidef_fromBlocks_iff_quadOverLin_le`:
`c • (Tᵀ * T) - (Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)` is PSD iff the block matrix
`[[1, Γ - Δ * Λ], [(Γ - Δ * Λ)ᵀ, c • (Tᵀ * T)]]` is PSD. -/
theorem posSemidef_sub_gram_iff_fromBlocks_posSemidef [Fintype h] [Fintype m] [Fintype g]
    [DecidableEq g] [Finite n] (T : Matrix h n ℝ) (Λ : Matrix m n ℝ) (Γ : Matrix g n ℝ)
    (Δ : Matrix g m ℝ) (c : ℝ) :
    (c • (Tᵀ * T) - (Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)).PosSemidef ↔
      (Matrix.fromBlocks (1 : Matrix g g ℝ) (Γ - Δ * Λ) (Γ - Δ * Λ)ᵀ
        (c • (Tᵀ * T))).PosSemidef := by
  have h1 : (1 : Matrix g g ℝ).PosDef := Matrix.PosDef.one
  have hconj : (Γ - Δ * Λ)ᴴ = (Γ - Δ * Λ)ᵀ := conjTranspose_eq_transpose_of_trivial _
  have hschur := h1.posSemidef_fromBlocks_iff_quadOverLin_le (Γ - Δ * Λ) (c • (Tᵀ * T))
  rw [hconj, quadOverLin_one_right, hconj, Matrix.le_iff] at hschur
  exact hschur.symm

/-- Matrix Loewner PSD formula `\eqref{GWCE^2}` for `exactGWCE` on `EuclideanSpace`. -/
theorem exactGWCE_matrix_sq_eq_sInf_posSemidef [Fintype n] [DecidableEq n] [Fintype h]
    [Fintype m] [DecidableEq m] [Fintype g] (T : Matrix h n ℝ) (Λ : Matrix m n ℝ)
    (Γ : Matrix g n ℝ) (Δ : Matrix g m ℝ)
    (hne : {c : ℝ | 0 ≤ c ∧ (c • (Tᵀ * T) - (Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)).PosSemidef}.Nonempty) :
    (exactGWCE (matCLM T) (matCLM Λ) (matCLM Γ) (matCLM Δ)) ^ 2 =
      sInf {c : ℝ | 0 ≤ c ∧ (c • (Tᵀ * T) - (Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)).PosSemidef} := by
  have hset : {c : ℝ | 0 ≤ c ∧ ∀ f : EuclideanSpace ℝ n,
      ‖(matCLM Γ - (matCLM Δ).comp (matCLM Λ)) f‖ ^ 2 ≤ c * ‖matCLM T f‖ ^ 2} =
      {c : ℝ | 0 ≤ c ∧ (c • (Tᵀ * T) - (Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)).PosSemidef} := by
    ext c
    refine and_congr_right fun _ ↦ ?_
    have hsymm : (c • (Tᵀ * T) - (Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)).IsSymm :=
      (by rw [IsSymm, transpose_smul, transpose_mul, transpose_transpose] :
        (c • (Tᵀ * T)).IsSymm).sub (by rw [IsSymm, transpose_mul, transpose_transpose])
    rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, and_iff_right hsymm]
    have hlin : ∀ x : EuclideanSpace ℝ n,
        (matCLM Γ - (matCLM Δ).comp (matCLM Λ)) x = (Γ - Δ * Λ).toEuclideanLin x := fun x ↦ by
      ext i
      simp only [sub_apply, ContinuousLinearMap.comp_apply, matCLM_apply]
      rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
      simp [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    have hsub : ∀ v : n → ℝ, v ⬝ᵥ (c • (Tᵀ * T) - (Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)) *ᵥ v =
        c * (v ⬝ᵥ (Tᵀ * T) *ᵥ v) - v ⬝ᵥ ((Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)) *ᵥ v := fun v ↦ by
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    constructor
    · intro h v
      have hf := h (WithLp.toLp 2 v)
      rw [hlin, matCLM_apply, norm_sq_toEuclideanLin_eq_dotProduct,
        norm_sq_toEuclideanLin_eq_dotProduct] at hf
      rw [star_trivial, hsub v]
      exact sub_nonneg.mpr hf
    · intro h x
      have hf := h x.ofLp
      rw [hlin, matCLM_apply, norm_sq_toEuclideanLin_eq_dotProduct,
        norm_sq_toEuclideanLin_eq_dotProduct]
      rw [star_trivial, hsub x.ofLp] at hf
      exact sub_nonneg.mp hf
  rw [← hset]
  exact exactGWCE_sq_eq_sInf (matCLM T) (matCLM Λ) (matCLM Γ) (matCLM Δ) (hset ▸ hne)

/-- Block-matrix PSD formula (L1094–1101) for `exactGWCE` on `EuclideanSpace`. -/
theorem exactGWCE_matrix_sq_eq_sInf_fromBlocks [Fintype n] [DecidableEq n] [Fintype h]
    [Fintype m] [DecidableEq m] [Fintype g] [DecidableEq g] (T : Matrix h n ℝ)
    (Λ : Matrix m n ℝ) (Γ : Matrix g n ℝ) (Δ : Matrix g m ℝ)
    (hne : {c : ℝ | 0 ≤ c ∧
      (Matrix.fromBlocks (1 : Matrix g g ℝ) (Γ - Δ * Λ) (Γ - Δ * Λ)ᵀ
        (c • (Tᵀ * T))).PosSemidef}.Nonempty) :
    (exactGWCE (matCLM T) (matCLM Λ) (matCLM Γ) (matCLM Δ)) ^ 2 =
      sInf {c : ℝ | 0 ≤ c ∧
        (Matrix.fromBlocks (1 : Matrix g g ℝ) (Γ - Δ * Λ) (Γ - Δ * Λ)ᵀ
          (c • (Tᵀ * T))).PosSemidef} := by
  have hrew : {c : ℝ | 0 ≤ c ∧ (c • (Tᵀ * T) - (Γ - Δ * Λ)ᵀ * (Γ - Δ * Λ)).PosSemidef} =
      {c : ℝ | 0 ≤ c ∧
        (Matrix.fromBlocks (1 : Matrix g g ℝ) (Γ - Δ * Λ) (Γ - Δ * Λ)ᵀ
          (c • (Tᵀ * T))).PosSemidef} := by
    ext c
    exact and_congr_right fun _ ↦ posSemidef_sub_gram_iff_fromBlocks_posSemidef T Λ Γ Δ c
  rw [← hrew]
  exact exactGWCE_matrix_sq_eq_sInf_posSemidef T Λ Γ Δ (hrew ▸ hne)

end FixedLinearGWCEMatrix

/-! ### Section 3: Minimal-Norm Interpolant, Spline Algorithm, and Chebyshev Optimality -/

section MinNormInterp

variable {F H Y G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Minimal-norm interpolant predicate (`\eqref{CheCenterViaOpt}`): `f₀` satisfies `Λ f₀ = y`
and minimizes `‖T f‖` over the affine fiber `{f : F | Λ f = y}`. -/
def IsMinNormInterp (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (y : Y) (f₀ : F) : Prop :=
  Λ f₀ = y ∧ ∀ f : F, Λ f = y → ‖T f₀‖ ≤ ‖T f‖

/-- Definitional expansion of `IsMinNormInterp`. -/
theorem isMinNormInterp_def (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (y : Y) (f₀ : F) :
    IsMinNormInterp T Λ y f₀ ↔ Λ f₀ = y ∧ ∀ f : F, Λ f = y → ‖T f₀‖ ≤ ‖T f‖ := by
  rfl

theorem IsMinNormInterp.apply_eq {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y} {y : Y} {f₀ : F}
    (h : IsMinNormInterp T Λ y f₀) : Λ f₀ = y :=
  h.1

theorem IsMinNormInterp.norm_le {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y} {y : Y} {f₀ : F}
    (h : IsMinNormInterp T Λ y f₀) {f : F} (hf : Λ f = y) : ‖T f₀‖ ≤ ‖T f‖ :=
  h.2 f hf

/-- **Euler–Lagrange characterization**: `f₀` is a minimal-norm interpolant for `(T, Λ, y)`
if and only if `Λ f₀ = y` and `⟪T f₀, T h⟫_ℝ = 0` for all `h ∈ LinearMap.ker Λ.toLinearMap`. -/
theorem isMinNormInterp_iff_ker_inner_zero (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (y : Y) (f₀ : F) :
    IsMinNormInterp T Λ y f₀ ↔
      Λ f₀ = y ∧ ∀ h ∈ LinearMap.ker Λ.toLinearMap, ⟪T f₀, T h⟫_ℝ = 0 := by
  constructor
  · rintro ⟨hy, hmin⟩
    refine ⟨hy, fun h hh ↦ ?_⟩
    have hΛh : Λ h = 0 := LinearMap.mem_ker.mp hh
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ⟪T f₀, T h⟫_ℝ + t ^ 2 * ‖T h‖ ^ 2 := fun t ↦ by
      have hle := hmin (f₀ + t • h) (by simp [hy, hΛh])
      have hsq : ‖T f₀‖ ^ 2 ≤ ‖T (f₀ + t • h)‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (T f₀), norm_nonneg (T (f₀ + t • h))]) hle
      rw [map_add, map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right] at hsq
      linarith
    by_contra hne
    let d : ℝ := ‖T h‖ ^ 2 + 1
    have hd : 0 < d := by positivity
    let t : ℝ := -⟪T f₀, T h⟫_ℝ / d
    have hq := hquad t
    have hcalc : 2 * t * ⟪T f₀, T h⟫_ℝ + t ^ 2 * ‖T h‖ ^ 2 =
        -(⟪T f₀, T h⟫_ℝ ^ 2 * (‖T h‖ ^ 2 + 2) / d ^ 2) := by
      dsimp [t, d]
      field_simp [hd.ne']
      ring
    have hpos : 0 < ⟪T f₀, T h⟫_ℝ ^ 2 * (‖T h‖ ^ 2 + 2) / d ^ 2 := by positivity
    linarith
  · rintro ⟨hy, horth⟩
    refine ⟨hy, fun f hf ↦ ?_⟩
    have hker : f - f₀ ∈ LinearMap.ker Λ.toLinearMap := by
      rw [LinearMap.mem_ker]
      simp [hy, hf]
    have h0 := horth (f - f₀) hker
    have heq : T f = T f₀ + T (f - f₀) := by rw [← map_add, add_sub_cancel]
    have hsq : ‖T f₀‖ ^ 2 ≤ ‖T f‖ ^ 2 := by
      rw [heq, norm_add_sq_real, h0]
      nlinarith [sq_nonneg ‖T (f - f₀)‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Pythagorean norm identity for a minimal-norm interpolant. -/
theorem IsMinNormInterp.pythagorean {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y} {y : Y} {f₀ : F}
    (h₀ : IsMinNormInterp T Λ y f₀) {f : F} (hf : Λ f = y) :
    ‖T f‖ ^ 2 = ‖T f₀‖ ^ 2 + ‖T (f - f₀)‖ ^ 2 := by
  have horth := ((isMinNormInterp_iff_ker_inner_zero T Λ y f₀).mp h₀).2
  have hker : f - f₀ ∈ LinearMap.ker Λ.toLinearMap := by
    rw [LinearMap.mem_ker]
    simp [h₀.apply_eq, hf]
  have h0 := horth (f - f₀) hker
  have heq : T f = T f₀ + T (f - f₀) := by rw [← map_add, add_sub_cancel]
  rw [heq, norm_add_sq_real, h0]
  ring

/-- Uniqueness of the minimal-norm interpolant when `ker T ⊓ ker Λ = ⊥`. -/
theorem IsMinNormInterp.eq_of_ker_inter_eq_bot {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y}
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    {y : Y} {f₁ f₂ : F} (h₁ : IsMinNormInterp T Λ y f₁) (h₂ : IsMinNormInterp T Λ y f₂) :
    f₁ = f₂ := by
  have hpyth1 := h₁.pythagorean h₂.apply_eq
  have hpyth2 := h₂.pythagorean h₁.apply_eq
  have hTnorm : ‖T (f₂ - f₁)‖ = 0 := by
    have hsq : ‖T (f₂ - f₁)‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖T (f₁ - f₂)‖]
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hmem : f₂ - f₁ ∈ LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap :=
    ⟨show (T : F →ₗ[ℝ] H) (f₂ - f₁) = 0 from norm_eq_zero.mp hTnorm,
     show (Λ : F →ₗ[ℝ] Y) (f₂ - f₁) = 0 by simp [h₁.apply_eq, h₂.apply_eq]⟩
  rw [hker] at hmem
  exact (sub_eq_zero.mp hmem).symm

/-- Additivity of `IsMinNormInterp`. -/
theorem IsMinNormInterp.add {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y} {y₁ y₂ : Y} {f₁ f₂ : F}
    (h₁ : IsMinNormInterp T Λ y₁ f₁) (h₂ : IsMinNormInterp T Λ y₂ f₂) :
    IsMinNormInterp T Λ (y₁ + y₂) (f₁ + f₂) := by
  rw [isMinNormInterp_iff_ker_inner_zero] at h₁ h₂ ⊢
  exact ⟨by simp [h₁.1, h₂.1], fun h hh ↦ by
    rw [map_add, inner_add_left, h₁.2 h hh, h₂.2 h hh, add_zero]⟩

/-- Homogeneity of `IsMinNormInterp`. -/
theorem IsMinNormInterp.smul {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y} (c : ℝ) {y : Y} {f₀ : F}
    (h : IsMinNormInterp T Λ y f₀) :
    IsMinNormInterp T Λ (c • y) (c • f₀) := by
  rw [isMinNormInterp_iff_ker_inner_zero] at h ⊢
  exact ⟨by simp [h.1], fun h' hh ↦ by
    rw [map_smul, inner_smul_left, h.2 h' hh, mul_zero]⟩

/-- In finite dimensions, `ker T ⊓ ker Λ = ⊥` automatically implies coercivity of `T` on
`ker Λ`. -/
theorem exists_coercive_on_ker_of_finiteDimensional [FiniteDimensional ℝ F]
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ LinearMap.ker Λ.toLinearMap, δ * ‖w‖ ≤ ‖T w‖ := by
  let W : Submodule ℝ F := LinearMap.ker Λ.toLinearMap
  let TW : W →L[ℝ] H := T.comp W.subtypeL
  have hinj : LinearMap.ker TW.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hmem : (w : F) ∈ LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap :=
      ⟨(hw : T (w : F) = 0), w.2⟩
    rw [hker] at hmem
    exact Subtype.ext hmem
  by_cases hW : Subsingleton W
  · refine ⟨1, zero_lt_one, fun w hw ↦ ?_⟩
    have : w = 0 := congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : W) 0)
    subst this; simp
  · rw [not_subsingleton_iff_nontrivial] at hW
    have hne : (Metric.sphere (0 : W) 1).Nonempty := by
      obtain ⟨w, hw0⟩ := exists_ne (0 : W)
      refine ⟨(‖w‖⁻¹) • w, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      (isCompact_sphere (0 : W) 1).exists_isMinOn hne (TW.continuous.norm).continuousOn
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hw₀_mem
      norm_num at hw₀_mem
    have hTW_pos : 0 < ‖TW w₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hw0_ker : w₀ ∈ LinearMap.ker TW.toLinearMap := LinearMap.mem_ker.mpr h0
      rw [hinj] at hw0_ker
      exact hw₀_ne hw0_ker
    refine ⟨‖TW w₀‖, hTW_pos, fun w hw ↦ ?_⟩
    by_cases hw_zero : w = 0
    · subst hw_zero; simp
    · let u : W := ⟨w, hw⟩
      have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ hw_zero (congrArg Subtype.val h0)
      have hs : (‖u‖⁻¹) • u ∈ Metric.sphere (0 : W) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hu_norm.le), inv_mul_cancel₀ hu_norm.ne']
      have hmin := hw₀_min hs
      change ‖TW w₀‖ ≤ ‖TW ((‖u‖⁻¹) • u)‖ at hmin
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm.le)] at hmin
      calc ‖TW w₀‖ * ‖w‖ = ‖TW w₀‖ * ‖u‖ := rfl
        _ ≤ (‖u‖⁻¹ * ‖TW u‖) * ‖u‖ := mul_le_mul_of_nonneg_right hmin hu_norm.le
        _ = ‖T w‖ := by
          rw [mul_comm (‖u‖⁻¹), mul_assoc, inv_mul_cancel₀ hu_norm.ne', mul_one]
          rfl

private lemma exists_isMinNormInterp_of_hasOrthogonalProjection (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    [(Submodule.map T.toLinearMap (LinearMap.ker Λ.toLinearMap)).HasOrthogonalProjection]
    {y : Y} (hy : y ∈ Set.range Λ) :
    ∃ f₀ : F, IsMinNormInterp T Λ y f₀ := by
  obtain ⟨f₁, rfl⟩ := hy
  let W : Submodule ℝ F := LinearMap.ker Λ.toLinearMap
  let U : Submodule ℝ H := Submodule.map T.toLinearMap W
  let v₀ : H := U.starProjection (T f₁)
  obtain ⟨h₀, hh₀W, hh₀T⟩ := Submodule.mem_map.mp (U.starProjection_apply_mem (T f₁))
  refine ⟨f₁ - h₀, (isMinNormInterp_iff_ker_inner_zero T Λ (Λ f₁) (f₁ - h₀)).mpr ⟨?_, ?_⟩⟩
  · have hΛh₀ : Λ h₀ = 0 := LinearMap.mem_ker.mp hh₀W
    simp [hΛh₀]
  · intro h hhW
    have hTh : T h ∈ U := Submodule.mem_map.mpr ⟨h, hhW, rfl⟩
    have hdiff : T (f₁ - h₀) = T f₁ - U.starProjection (T f₁) := by
      rw [map_sub]
      exact congrArg (T f₁ - ·) hh₀T
    rw [hdiff]
    exact U.starProjection_inner_eq_zero (T f₁) (T h) hTh

/-- Existence of a minimal-norm interpolant when `F` is finite-dimensional. -/
theorem exists_isMinNormInterp_of_finiteDimensional [FiniteDimensional ℝ F]
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) {y : Y} (hy : y ∈ Set.range Λ) :
    ∃ f₀ : F, IsMinNormInterp T Λ y f₀ := by
  let _ : FiniteDimensional ℝ (Submodule.map T.toLinearMap (LinearMap.ker Λ.toLinearMap)) :=
    Module.Finite.map _ T.toLinearMap
  exact exists_isMinNormInterp_of_hasOrthogonalProjection T Λ hy

/-- Existence of a minimal-norm interpolant on complete Hilbert spaces under coercivity of `T`
on `ker Λ`. -/
theorem exists_isMinNormInterp_of_coercive [CompleteSpace F]
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hcoer : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ LinearMap.ker Λ.toLinearMap, δ * ‖w‖ ≤ ‖T w‖)
    {y : Y} (hy : y ∈ Set.range Λ) :
    ∃ f₀ : F, IsMinNormInterp T Λ y f₀ := by
  obtain ⟨δ, hδ, hbound⟩ := hcoer
  let W : Submodule ℝ F := LinearMap.ker Λ.toLinearMap
  let U : Submodule ℝ H := Submodule.map T.toLinearMap W
  let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
  let _ : CompleteSpace U := by
    refine Metric.complete_of_cauchySeq_tendsto fun seq hseq ↦ ?_
    have hpre : ∀ n : ℕ, ∃ w ∈ W, T w = (seq n : H) := fun n ↦ Submodule.mem_map.mp (seq n).2
    choose w hwW hwT using hpre
    have hwc : CauchySeq (fun n ↦ (⟨w n, hwW n⟩ : W)) := by
      rw [Metric.cauchySeq_iff] at hseq ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hseq (δ * ε) (mul_pos hδ hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdiff : δ * ‖w m - w n‖ ≤ ‖T (w m - w n)‖ :=
        hbound (w m - w n) (W.sub_mem (hwW m) (hwW n))
      rw [map_sub, hwT m, hwT n] at hdiff
      have hdist : dist (seq m : H) (seq n : H) < δ * ε := hN m hm n hn
      rw [dist_eq_norm] at hdist
      change dist (w m) (w n) < ε
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_left (hdiff.trans_lt hdist) hδ.le
    obtain ⟨⟨w₀, hw₀W⟩, hw₀_lim⟩ := cauchySeq_tendsto_of_complete hwc
    have hw₀_tend : Filter.Tendsto w Filter.atTop (nhds w₀) :=
      (continuous_subtype_val.tendsto ⟨w₀, hw₀W⟩).comp hw₀_lim
    refine ⟨⟨T w₀, Submodule.mem_map.mpr ⟨w₀, hw₀W, rfl⟩⟩, ?_⟩
    rw [tendsto_subtype_rng]
    simpa [Function.comp_def, hwT] using (T.continuous.tendsto w₀).comp hw₀_tend
  exact exists_isMinNormInterp_of_hasOrthogonalProjection T Λ hy

/-- Linear Chebyshev recovery map (`\eqref{CheCenterViaOpt}`) when every `y : Y` admits a
minimal-norm interpolant and `ker T ⊓ ker Λ = ⊥`. -/
def chebLinearMap (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hex : ∀ y : Y, ∃ f : F, IsMinNormInterp T Λ y f) : Y →ₗ[ℝ] F where
  toFun y := Classical.choose (hex y)
  map_add' y₁ y₂ :=
    (Classical.choose_spec (hex (y₁ + y₂))).eq_of_ker_inter_eq_bot hker
      ((Classical.choose_spec (hex y₁)).add (Classical.choose_spec (hex y₂)))
  map_smul' c y :=
    (Classical.choose_spec (hex (c • y))).eq_of_ker_inter_eq_bot hker
      ((Classical.choose_spec (hex y)).smul c)

/-- Definitional characterization: `chebLinearMap` returns the minimal-norm interpolant. -/
theorem chebLinearMap_isMinNormInterp (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hex : ∀ y : Y, ∃ f : F, IsMinNormInterp T Λ y f) (y : Y) :
    IsMinNormInterp T Λ y (chebLinearMap T Λ hker hex y) :=
  Classical.choose_spec (hex y)

/-- Uniqueness characterization for `chebLinearMap`. -/
theorem eq_chebLinearMap_of_isMinNormInterp {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y}
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hex : ∀ y : Y, ∃ f : F, IsMinNormInterp T Λ y f) {y : Y} {f₀ : F}
    (hf₀ : IsMinNormInterp T Λ y f₀) :
    f₀ = chebLinearMap T Λ hker hex y :=
  hf₀.eq_of_ker_inter_eq_bot hker (chebLinearMap_isMinNormInterp T Λ hker hex y)

/-- Continuous linear Chebyshev recovery map `chebMap T Λ : Y →L[ℝ] F` (`\eqref{CheCenterViaOpt}`)
on finite-dimensional `F` when `Λ` is surjective and `ker T ⊓ ker Λ = ⊥`. -/
def chebMap [FiniteDimensional ℝ F] (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) : Y →L[ℝ] F :=
  let _ : FiniteDimensional ℝ Y := Module.Finite.of_surjective Λ.toLinearMap hsurj
  (chebLinearMap T Λ hker fun y ↦
    exists_isMinNormInterp_of_finiteDimensional T Λ (hsurj y)).toContinuousLinearMap

/-- Definitional expansion of `chebMap` in terms of `chebLinearMap`. -/
theorem chebMap_apply_eq_chebLinearMap [FiniteDimensional ℝ F] (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    chebMap T Λ hsurj hker y =
      chebLinearMap T Λ hker (fun y' ↦
        exists_isMinNormInterp_of_finiteDimensional T Λ (hsurj y')) y := by
  rfl

/-- `chebMap` produces the minimal-norm interpolant at every `y : Y`. -/
theorem chebMap_isMinNormInterp [FiniteDimensional ℝ F] (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    IsMinNormInterp T Λ y (chebMap T Λ hsurj hker y) := by
  rw [chebMap_apply_eq_chebLinearMap]
  exact chebLinearMap_isMinNormInterp T Λ hker _ y

/-- Right-inverse interpolation property `Λ (chebMap T Λ y) = y`. -/
@[simp]
theorem apply_chebMap [FiniteDimensional ℝ F] (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    Λ (chebMap T Λ hsurj hker y) = y :=
  (chebMap_isMinNormInterp T Λ hsurj hker y).apply_eq

/-- Uniqueness characterization for `chebMap`. -/
theorem eq_chebMap_of_isMinNormInterp [FiniteDimensional ℝ F] {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y}
    (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    {y : Y} {f₀ : F} (hf₀ : IsMinNormInterp T Λ y f₀) :
    f₀ = chebMap T Λ hsurj hker y := by
  rw [chebMap_apply_eq_chebLinearMap]
  exact eq_chebLinearMap_of_isMinNormInterp hker _ hf₀

private lemma exists_bound_chebLinearMap [CompleteSpace F] [CompleteSpace Y]
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hcoer : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ LinearMap.ker Λ.toLinearMap, δ * ‖w‖ ≤ ‖T w‖) :
    ∃ C : ℝ, ∀ y : Y,
      ‖chebLinearMap T Λ hker
        (fun y' ↦ exists_isMinNormInterp_of_coercive T Λ hcoer (hsurj y')) y‖ ≤ C * ‖y‖ := by
  let hex : ∀ y' : Y, ∃ f : F, IsMinNormInterp T Λ y' f := fun y' ↦
    exists_isMinNormInterp_of_coercive T Λ hcoer (hsurj y')
  let L : Y →ₗ[ℝ] F := chebLinearMap T Λ hker hex
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (((Λ.isOpenMap hsurj) _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self zero_lt_one, map_zero Λ⟩)
  obtain ⟨δ, hδ_pos, hbound⟩ := hcoer
  refine ⟨2 / r + ‖T‖ * (2 / r) / δ, fun y ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let s : ℝ := (r / 2) / ‖y‖
    have hs_pos : 0 < s := div_pos (half_pos hr_pos) hy_pos
    have hsy_ball : s • y ∈ Metric.ball (0 : Y) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
      dsimp [s]; rw [div_mul_cancel₀ _ hy_pos.ne']; linarith
    obtain ⟨g₀, hg₀_ball, hg₀Λ⟩ := hr_sub hsy_ball
    let g : F := s⁻¹ • g₀
    have hgΛ : Λ g = y := by dsimp [g]; rw [map_smul, hg₀Λ, inv_smul_smul₀ hs_pos.ne']
    have hg_norm : ‖g‖ ≤ (2 / r) * ‖y‖ := by
      rw [Metric.mem_ball, dist_zero_right] at hg₀_ball
      dsimp [g]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      have hs_inv : s⁻¹ = (2 / r) * ‖y‖ := by dsimp [s]; field_simp [hr_pos.ne', hy_pos.ne']
      rw [hs_inv]
      exact mul_le_of_le_one_right (by positivity) hg₀_ball.le
    have hLy : IsMinNormInterp T Λ y (L y) := chebLinearMap_isMinNormInterp T Λ hker hex y
    have hpyth := hLy.pythagorean hgΛ
    have hTdiff : ‖T (g - L y)‖ ≤ ‖T g‖ :=
      le_of_sq_le_sq (by linarith [sq_nonneg ‖T (L y)‖]) (norm_nonneg _)
    have hdiff_ker : g - L y ∈ LinearMap.ker Λ.toLinearMap := by
      rw [LinearMap.mem_ker]; simp [hgΛ, hLy.apply_eq]
    have hLy_diff : ‖g - L y‖ ≤ (‖T‖ * (2 / r) / δ) * ‖y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      calc ‖g - L y‖ * δ = δ * ‖g - L y‖ := mul_comm _ _
        _ ≤ ‖T g‖ := (hbound (g - L y) hdiff_ker).trans hTdiff
        _ ≤ ‖T‖ * ‖g‖ := T.le_opNorm g
        _ ≤ ‖T‖ * ((2 / r) * ‖y‖) := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg T)
        _ = ‖T‖ * (2 / r) * ‖y‖ := by ring
    calc ‖L y‖ = ‖g - (g - L y)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖g‖ + ‖g - L y‖ := norm_sub_le g (g - L y)
      _ ≤ (2 / r) * ‖y‖ + (‖T‖ * (2 / r) / δ) * ‖y‖ := add_le_add hg_norm hLy_diff
      _ = (2 / r + ‖T‖ * (2 / r) / δ) * ‖y‖ := by ring

/-- Continuous linear Chebyshev recovery map `chebMapOfCoercive` on arbitrary complete real
Hilbert spaces when `Λ` is surjective and `T` is coercive on `ker Λ`. -/
def chebMapOfCoercive [CompleteSpace F] [CompleteSpace Y]
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hcoer : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ LinearMap.ker Λ.toLinearMap, δ * ‖w‖ ≤ ‖T w‖) :
    Y →L[ℝ] F :=
  let L : Y →ₗ[ℝ] F := chebLinearMap T Λ hker fun y' ↦
    exists_isMinNormInterp_of_coercive T Λ hcoer (hsurj y')
  L.mkContinuous
    (Classical.choose (exists_bound_chebLinearMap T Λ hsurj hker hcoer))
    (Classical.choose_spec (exists_bound_chebLinearMap T Λ hsurj hker hcoer))

/-- Definitional expansion of `chebMapOfCoercive`. -/
theorem chebMapOfCoercive_apply_eq [CompleteSpace F] [CompleteSpace Y]
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hcoer : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ LinearMap.ker Λ.toLinearMap, δ * ‖w‖ ≤ ‖T w‖) (y : Y) :
    chebMapOfCoercive T Λ hsurj hker hcoer y =
      chebLinearMap T Λ hker (fun y' ↦
        exists_isMinNormInterp_of_coercive T Λ hcoer (hsurj y')) y := by
  rfl

/-- `chebMapOfCoercive` produces the minimal-norm interpolant at every `y : Y`. -/
theorem chebMapOfCoercive_isMinNormInterp [CompleteSpace F] [CompleteSpace Y]
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hcoer : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ LinearMap.ker Λ.toLinearMap, δ * ‖w‖ ≤ ‖T w‖) (y : Y) :
    IsMinNormInterp T Λ y (chebMapOfCoercive T Λ hsurj hker hcoer y) := by
  rw [chebMapOfCoercive_apply_eq]
  exact chebLinearMap_isMinNormInterp T Λ hker _ y

/-- Variational optimality equation: `(T.adjoint ∘L T) (chebMap T Λ y) ∈ range (Λ.adjoint)`. -/
theorem adjoint_comp_chebMap_mem_range_adjoint [FiniteDimensional ℝ F] [CompleteSpace H]
    [CompleteSpace Y] (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    ∃ z : Y, (T.adjoint ∘L T) (chebMap T Λ hsurj hker y) = Λ.adjoint z := by
  have horth : (T.adjoint ∘L T) (chebMap T Λ hsurj hker y) ∈ Λ.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro h hh
    have hE := ((isMinNormInterp_iff_ker_inner_zero T Λ y (chebMap T Λ hsurj hker y)).mp
      (chebMap_isMinNormInterp T Λ hsurj hker y)).2 h hh
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    exact hE
  rw [ContinuousLinearMap.orthogonal_ker, Submodule.topologicalClosure_eq_self] at horth
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp horth
  exact ⟨z, hz.symm⟩

/-- Explicit invertible-`T` formula (L1139):
$\Delta^{\mathrm{cheb}}(y) = (T^* T)^{-1} \Lambda^* (\Lambda (T^* T)^{-1} \Lambda^*)^{-1} y$. -/
theorem chebMap_eq_of_continuousLinearEquiv [FiniteDimensional ℝ F] [CompleteSpace H]
    [CompleteSpace Y] (T : F ≃L[ℝ] H) (Λ : F →L[ℝ] Y) (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker (T : F →L[ℝ] H).toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) :
    ∃ (A : F ≃L[ℝ] F) (B : Y ≃L[ℝ] Y),
      (A : F →L[ℝ] F) = (T : F →L[ℝ] H).adjoint ∘L (T : F →L[ℝ] H) ∧
      (B : Y →L[ℝ] Y) = Λ ∘L (A.symm : F →L[ℝ] F) ∘L Λ.adjoint ∧
      ∀ y : Y, chebMap (T : F →L[ℝ] H) Λ hsurj hker y = A.symm (Λ.adjoint (B.symm y)) := by
  let _ : FiniteDimensional ℝ Y := Module.Finite.of_surjective Λ.toLinearMap hsurj
  let A_clm : F →L[ℝ] F := (T : F →L[ℝ] H).adjoint ∘L (T : F →L[ℝ] H)
  have hA_inj : Function.Injective A_clm := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hnorm : ‖T f‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have h0 : ⟪f, A_clm f⟫_ℝ = 0 := by rw [hf, inner_zero_right]
      rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at h0
    exact T.injective ((norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)).trans (map_zero T).symm)
  let A : F ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective A_clm (LinearMap.ker_eq_bot.mpr hA_inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hA_inj))
  let B_clm : Y →L[ℝ] Y := Λ ∘L (A.symm : F →L[ℝ] F) ∘L Λ.adjoint
  have hB_inj : Function.Injective B_clm := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    let z : F := A.symm (Λ.adjoint y)
    have hAz : A_clm z = Λ.adjoint y := A.apply_symm_apply (Λ.adjoint y)
    have hΛz : Λ z = 0 := hy
    have hTz_norm : ‖T z‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪T z, T z⟫_ℝ = ⟪A_clm z, z⟫_ℝ := by
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]; rfl
        _ = ⟪Λ.adjoint y, z⟫_ℝ := by rw [hAz]
        _ = ⟪y, Λ z⟫_ℝ := ContinuousLinearMap.adjoint_inner_left Λ z y
        _ = 0 := by rw [hΛz, inner_zero_right]
    have hz0 : z = 0 :=
      T.injective ((norm_eq_zero.mp (sq_eq_zero_iff.mp hTz_norm)).trans (map_zero T).symm)
    have hΛadj : Λ.adjoint y = 0 := by rw [← hAz, hz0, map_zero]
    obtain ⟨f, hf⟩ := hsurj y
    have hyy : ‖y‖ ^ 2 = 0 := by
      calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
        _ = ⟪y, Λ f⟫_ℝ := congrArg (⟪y, ·⟫_ℝ) hf.symm
        _ = ⟪Λ.adjoint y, f⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left Λ f y).symm
        _ = 0 := by rw [hΛadj, inner_zero_left]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hyy)
  let B : Y ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective B_clm (LinearMap.ker_eq_bot.mpr hB_inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hB_inj))
  refine ⟨A, B, rfl, rfl, fun y ↦ ?_⟩
  let f₀ : F := A.symm (Λ.adjoint (B.symm y))
  have hf₀_interp : IsMinNormInterp (T : F →L[ℝ] H) Λ y f₀ := by
    rw [isMinNormInterp_iff_ker_inner_zero]
    refine ⟨B.apply_symm_apply y, fun h hh ↦ ?_⟩
    have hΛh : Λ h = 0 := LinearMap.mem_ker.mp hh
    have hAf₀ : A_clm f₀ = Λ.adjoint (B.symm y) := A.apply_symm_apply (Λ.adjoint (B.symm y))
    calc ⟪T f₀, T h⟫_ℝ = ⟪A_clm f₀, h⟫_ℝ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]; rfl
      _ = ⟪Λ.adjoint (B.symm y), h⟫_ℝ := by rw [hAf₀]
      _ = ⟪B.symm y, Λ h⟫_ℝ := ContinuousLinearMap.adjoint_inner_left Λ h (B.symm y)
      _ = 0 := by rw [hΛh, inner_zero_right]
  exact (eq_chebMap_of_isMinNormInterp hsurj hker hf₀_interp).symm

/-- **Fiber reflection symmetry** (L1128–1143): if `f_y` is a minimal-norm interpolant at `y`
and `f` belongs to the admissible fiber `{f ∈ hyperellipsoid T | Λ f = y}`, then `2 • f_y - f`
also belongs to the fiber and satisfies `‖T (2 • f_y - f)‖ = ‖T f‖`. -/
theorem two_smul_sub_mem_infoFiber_of_isMinNormInterp {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y}
    {y : Y} {f_y : F} (hfy : IsMinNormInterp T Λ y f_y)
    {f : F} (hf : f ∈ infoFiber Λ (hyperellipsoid T) y) :
    (2 : ℝ) • f_y - f ∈ infoFiber Λ (hyperellipsoid T) y ∧
      ‖T ((2 : ℝ) • f_y - f)‖ = ‖T f‖ := by
  rcases hf with ⟨hfT, hfΛ⟩
  have horth := ((isMinNormInterp_iff_ker_inner_zero T Λ y f_y).mp hfy).2
  have hker : f - f_y ∈ LinearMap.ker Λ.toLinearMap := by
    rw [LinearMap.mem_ker]; simp [hfy.apply_eq, hfΛ]
  have h0 := horth (f - f_y) hker
  have hdecomp1 : T ((2 : ℝ) • f_y - f) = T f_y - T (f - f_y) := by
    rw [← map_sub]; congr 1; module
  have hdecomp2 : T f = T f_y + T (f - f_y) := by
    rw [← map_add]; congr 1; abel
  have hsq : ‖T ((2 : ℝ) • f_y - f)‖ ^ 2 = ‖T f‖ ^ 2 := by
    rw [hdecomp1, hdecomp2, norm_sub_sq_real, norm_add_sq_real, h0]; ring
  have hnorm : ‖T ((2 : ℝ) • f_y - f)‖ = ‖T f‖ :=
    le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  refine ⟨⟨?_, ?_⟩, hnorm⟩
  · rw [mem_hyperellipsoid_iff, hnorm]; exact (mem_hyperellipsoid_iff T f).mp hfT
  · rw [map_sub, map_smul, hfy.apply_eq, hfΛ, two_smul, add_sub_cancel_right]

/-- **Chebyshev center optimality of minimal-norm interpolants** (L1128–1143). -/
theorem isChebyshevCenter_targetValueSet_of_isMinNormInterp {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y}
    (Γ : F →L[ℝ] G) {y : Y} {f_y : F} (hfy : IsMinNormInterp T Λ y f_y) :
    IsChebyshevCenter (targetValueSet Γ Λ (hyperellipsoid T) y) (Γ f_y) := by
  rw [isChebyshevCenter_iff_forall_le]
  intro g
  have h2 : (2 : ℝ≥0∞) *
      chebyshevEccentricity (targetValueSet Γ Λ (hyperellipsoid T) y) (Γ f_y) ≤
      2 * chebyshevEccentricity (targetValueSet Γ Λ (hyperellipsoid T) y) g := by
    rw [chebyshevEccentricity_def, ENNReal.mul_iSup]
    refine iSup_le fun w ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hw ↦ ?_
    obtain ⟨f, hfT, hfΛ, rfl⟩ := mem_targetValueSet_iff.mp hw
    obtain ⟨hf'mem, -⟩ := two_smul_sub_mem_infoFiber_of_isMinNormInterp hfy ⟨hfT, hfΛ⟩
    let f' : F := (2 : ℝ) • f_y - f
    have hf'val : Γ f' ∈ targetValueSet Γ Λ (hyperellipsoid T) y :=
      mem_targetValueSet_iff.mpr ⟨f', hf'mem.1, hf'mem.2, rfl⟩
    have hdiff : Γ f - Γ f' = (2 : ℝ) • (Γ f - Γ f_y) := by
      dsimp [f']; rw [map_sub, map_smul]; module
    have hnorm : 2 * ‖Γ f_y - Γ f‖ ≤ ‖g - Γ f‖ + ‖g - Γ f'‖ := by
      have htri : ‖(Γ f - g) - (Γ f' - g)‖ ≤ ‖Γ f - g‖ + ‖Γ f' - g‖ := norm_sub_le _ _
      rw [sub_sub_sub_cancel_right, hdiff, norm_smul, Real.norm_of_nonneg zero_le_two] at htri
      simpa only [norm_sub_rev] using htri
    have hed : 2 * edist (Γ f_y) (Γ f) ≤ edist g (Γ f) + edist g (Γ f') := by
      calc 2 * edist (Γ f_y) (Γ f)
          = ENNReal.ofReal (2 * ‖Γ f_y - Γ f‖) := by
            rw [edist_dist, dist_eq_norm, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (‖g - Γ f‖ + ‖g - Γ f'‖) := ENNReal.ofReal_le_ofReal hnorm
        _ = edist g (Γ f) + edist g (Γ f') := by
            rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← dist_eq_norm, ← dist_eq_norm,
              edist_dist, edist_dist]
    have hle1 := edist_le_chebyshevEccentricity hw g
    have hle2 := edist_le_chebyshevEccentricity hf'val g
    calc 2 * edist (Γ f_y) (Γ f) ≤ edist g (Γ f) + edist g (Γ f') := hed
      _ ≤ chebyshevEccentricity (targetValueSet Γ Λ (hyperellipsoid T) y) g +
          chebyshevEccentricity (targetValueSet Γ Λ (hyperellipsoid T) y) g := add_le_add hle1 hle2
      _ = 2 * chebyshevEccentricity (targetValueSet Γ Λ (hyperellipsoid T) y) g := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).mp h2

/-- Boundedness of the target value fiber in finite dimensions when `ker T ⊓ ker Λ = ⊥`. -/
theorem targetValueSet_isBounded_of_finiteDimensional [FiniteDimensional ℝ F]
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    Bornology.IsBounded (targetValueSet Γ Λ (hyperellipsoid T) y) := by
  by_cases hne : (infoFiber Λ (hyperellipsoid T) y).Nonempty
  · obtain ⟨f₀, hf₀T, hf₀Λ⟩ := hne
    obtain ⟨δ, hδ, hbound⟩ := exists_coercive_on_ker_of_finiteDimensional T Λ hker
    refine Metric.isBounded_closedBall.subset
      (t := Metric.closedBall (0 : G) (‖Γ‖ * (‖f₀‖ + 2 / δ))) ?_
    rintro _ ⟨f, ⟨hfT, hfΛ⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdiff_ker : f - f₀ ∈ LinearMap.ker Λ.toLinearMap := by
      rw [LinearMap.mem_ker]; simp [hfΛ, hf₀Λ]
    have hTdiff : ‖T (f - f₀)‖ ≤ 2 := by
      rw [map_sub]
      calc ‖T f - T f₀‖ ≤ ‖T f‖ + ‖T f₀‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add ((mem_hyperellipsoid_iff T f).mp hfT)
            ((mem_hyperellipsoid_iff T f₀).mp hf₀T)
        _ = 2 := by norm_num
    have hnorm_diff : ‖f - f₀‖ ≤ 2 / δ := by
      rw [le_div_iff₀ hδ, mul_comm]; exact (hbound (f - f₀) hdiff_ker).trans hTdiff
    have hf_norm : ‖f‖ ≤ ‖f₀‖ + 2 / δ := by
      calc ‖f‖ = ‖f₀ + (f - f₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖f₀‖ + ‖f - f₀‖ := norm_add_le _ _
        _ ≤ ‖f₀‖ + 2 / δ := add_le_add_right hnorm_diff _
    exact (Γ.le_opNorm f).trans (mul_le_mul_of_nonneg_left hf_norm (norm_nonneg Γ))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [targetValueSet_def, hne, Set.image_empty]
    exact Bornology.isBounded_empty

/-- Uniqueness of the Chebyshev center `Γ f_y` when the target value set is bounded. -/
theorem eq_apply_of_isChebyshevCenter_of_isMinNormInterp {T : F →L[ℝ] H} {Λ : F →L[ℝ] Y}
    (Γ : F →L[ℝ] G) {y : Y} {f_y : F} (hfy : IsMinNormInterp T Λ y f_y)
    (hnorm : ‖T f_y‖ ≤ 1)
    (hbdd : Bornology.IsBounded (targetValueSet Γ Λ (hyperellipsoid T) y))
    {c : G} (hc : IsChebyshevCenter (targetValueSet Γ Λ (hyperellipsoid T) y) c) :
    c = Γ f_y := by
  have hne : (targetValueSet Γ Λ (hyperellipsoid T) y).Nonempty :=
    ⟨Γ f_y, mem_targetValueSet_iff.mpr
      ⟨f_y, (mem_hyperellipsoid_iff T f_y).mpr hnorm, hfy.apply_eq, rfl⟩⟩
  exact hc.eq_of_isBounded hne hbdd (isChebyshevCenter_targetValueSet_of_isMinNormInterp Γ hfy)

/-- **Local and global optimality of `Γ ∘ chebMap`** (L1140–1143). -/
theorem isOptimalRecovery_comp_chebMap [FiniteDimensional ℝ F] (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (hsurj : Function.Surjective Λ)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) :
    IsOptimalRecovery Γ Λ (hyperellipsoid T) (Γ.comp (chebMap T Λ hsurj hker)) ∧
      recoveryError Γ Λ (hyperellipsoid T) (Γ.comp (chebMap T Λ hsurj hker)) =
        infoERadius Γ Λ (hyperellipsoid T) ∧
      (∀ y ∈ Λ '' hyperellipsoid T,
        IsChebyshevCenter (targetValueSet Γ Λ (hyperellipsoid T) y)
          ((Γ.comp (chebMap T Λ hsurj hker)) y)) ∧
      (∀ (y : Y) (_ : y ∈ Λ '' hyperellipsoid T) (g : G),
        exactLWCE T Λ Γ y ((Γ.comp (chebMap T Λ hsurj hker)) y) ≤ exactLWCE T Λ Γ y g) ∧
      (∀ Δ' : Y → G, recoveryError Γ Λ (hyperellipsoid T) Δ' ≠ ⊤ →
        exactGWCE T Λ Γ (Γ.comp (chebMap T Λ hsurj hker)) ≤ exactGWCE T Λ Γ Δ') := by
  have hcheb : ∀ y ∈ Λ '' hyperellipsoid T,
      IsChebyshevCenter (targetValueSet Γ Λ (hyperellipsoid T) y)
        ((Γ.comp (chebMap T Λ hsurj hker)) y) := fun y _ ↦
    isChebyshevCenter_targetValueSet_of_isMinNormInterp Γ (chebMap_isMinNormInterp T Λ hsurj hker y)
  obtain ⟨hopt, herr, -, hloc, hglob⟩ :=
    isOptimalRecovery_and_locallyOptimal_of_forall_isChebyshevCenter hcheb
  exact ⟨hopt, herr, hcheb, fun y hy g ↦
    hloc y hy g (targetValueSet_isBounded_of_finiteDimensional T Λ Γ hker y), hglob⟩

end MinNormInterp

end Papers.arxiv_2609_38749
