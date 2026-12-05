module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Ávila, Manuel Castro, Victor
   Michel-Dansac, José M. Gallardo, "Well-Balanced Schemes for Hyperbolic Kinetic Relaxation",
   arXiv:2605.25887, https://arxiv.org/abs/2605.25887. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_25887.KineticSplitting
public import Papers.arxiv_2605_25887.WellBalancedReconstruction

/-!
# Explicit Finite Volume Well-Balanced Kinetic Relaxation and High-Order Splittings

Explicit finite volume hyperbolic kinetic relaxation schemes and high-order time-splitting
extensions from Section 3.1.1 of Ávila León, Castro Díaz, Gallardo, and Michel-Dansac
(`arXiv:2605.25887v2`).

## Main declarations

- `Papers.«arxiv-2605.25887».kineticReconstructPos`, `Papers.«arxiv-2605.25887».upwindFluxPos`,
  `Papers.«arxiv-2605.25887».explicitFVTransport`,
  `Papers.«arxiv-2605.25887».explicitFVTransport_macroscopic_sum`
- `Papers.«arxiv-2605.25887».explicitFVKineticStep`, `Papers.«arxiv-2605.25887».explicitFVScheme`,
  `Papers.«arxiv-2605.25887».explicitFV_relational_wellBalanced`,
  `Papers.«arxiv-2605.25887».explicitFVScheme_wellBalanced`,
  `Papers.«arxiv-2605.25887».explicitFVScheme_wellBalanced_of_lipschitzOn`,
  `Papers.«arxiv-2605.25887».explicitFVScheme_wellBalanced_on_Icc`,
  `Papers.«arxiv-2605.25887».explicitFVScheme_wellBalanced_Icc`
- `Papers.«arxiv-2605.25887».fiveStageSecondOrderSplit`, `Papers.«arxiv-2605.25887».suzukiGamma`,
  `Papers.«arxiv-2605.25887».suzukiGammaPaper_sum_ne_one`,
  `Papers.«arxiv-2605.25887».tvdRK2FVTransport`, `Papers.«arxiv-2605.25887».strangExplicitFVScheme`,
  `Papers.«arxiv-2605.25887».highOrderExplicitFVScheme_wellBalanced`

## Source correspondence

- `arXiv:2605.25887v2`, Section 3.1.1, eqs. (3.4)–(3.5): `kineticReconstructPos`,
  `kineticReconstructNeg`, `kineticStationaryPos`, `kineticStationaryNeg`, `upwindFluxNeg`,
  `upwindFluxPos`, `lam_smul_upwindFlux_sub_eq_laxFriedrichsFlux`, `explicitFVTransport`,
  `explicitFVTransport_macroscopic_sum`, `satisfiesCFLCondition_one_iff`.
- Section 3.1.1, Theorem 3.1: `explicitFVTransport_equilibrium_of_sum`,
  `explicitFVTransport_equilibrium_of_wellBalanced`, `explicitFV_relational_wellBalanced`,
  `explicitFVScheme_wellBalanced`, `explicitFVScheme_wellBalanced_of_lipschitzOn`,
  `explicitFVScheme_iterate_wellBalanced`, `explicitFVScheme_wbReconstruct_wellBalanced`,
  `explicitFVScheme_wellBalanced_on_Icc`.
- Section 3.1.1, eqs. (3.10)–(3.11): `fiveStageSecondOrderSplit`, `fiveStageComposition`,
  `suzukiGammaPaper`, `suzukiGammaPaper_sum_ne_one`, `suzukiGamma`, `sum_suzukiGamma`,
  `sum_suzukiGamma_cube`, `tvdRK2FVTransport`, `strangExplicitFVScheme_wellBalanced`,
  `highOrderExplicitFVScheme_wellBalanced` (see `README.md#formalization-notes` for the missing
  minus sign in `γ_2` in eq. (3.10)).
-/

public section

namespace Papers.arxiv_2605_25887

open NumericalAnalysis.FiniteVolume

/-! ### Kinetic Reconstruction, Upwind Fluctuation Transport, and Macroscopic Consistency -/

section KineticTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-moving kinetic reconstruction `P_{+,i}(x; uBar) = m_+(P_i(x; uBar))`. -/
noncomputable def kineticReconstructPos (flux : E → E) (lam : ℝ) (P : ℤ → (ℤ → E) → ℝ → E)
    (i : ℤ) (uBar : ℤ → E) (x : ℝ) : E := kineticEqPos flux lam (P i uBar x)

/-- Left-moving kinetic reconstruction `P_{-,i}(x; uBar) = m_-(P_i(x; uBar))`. -/
noncomputable def kineticReconstructNeg (flux : E → E) (lam : ℝ) (P : ℤ → (ℤ → E) → ℝ → E)
    (i : ℤ) (uBar : ℤ → E) (x : ℝ) : E := kineticEqNeg flux lam (P i uBar x)

/-- Right-moving local stationary kinetic projection `f_{+,i}^e(x) = m_+(u_i^e(x))`. -/
noncomputable def kineticStationaryPos (flux : E → E) (lam : ℝ) (uLoc : (ℤ → E) → ℤ → ℝ → E)
    (uBar : ℤ → E) (i : ℤ) (x : ℝ) : E := kineticEqPos flux lam (uLoc uBar i x)

/-- Left-moving local stationary kinetic projection `f_{-,i}^e(x) = m_-(u_i^e(x))`. -/
noncomputable def kineticStationaryNeg (flux : E → E) (lam : ℝ) (uLoc : (ℤ → E) → ℤ → ℝ → E)
    (uBar : ℤ → E) (i : ℤ) (x : ℝ) : E := kineticEqNeg flux lam (uLoc uBar i x)

/-- Left-moving upwind interface value `F_{-,i+1/2} = P_{-,i+1}(x_{i+1/2})`. -/
noncomputable def upwindFluxNeg (x₀ dx : ℝ) (flux : E → E) (lam : ℝ) (P : ℤ → (ℤ → E) → ℝ → E)
    (uBar : ℤ → E) (i : ℤ) : E := kineticReconstructNeg flux lam P (i + 1) uBar (cellRight x₀ dx i)

/-- Right-moving upwind interface value `F_{+,i+1/2} = P_{+,i}(x_{i+1/2})`. -/
noncomputable def upwindFluxPos (x₀ dx : ℝ) (flux : E → E) (lam : ℝ) (P : ℤ → (ℤ → E) → ℝ → E)
    (uBar : ℤ → E) (i : ℤ) : E := kineticReconstructPos flux lam P i uBar (cellRight x₀ dx i)

/-- Explicit forward-Euler upwind fluctuation transport update for `f_{-,i}`. -/
noncomputable def explicitFVTransportNeg (x₀ dx : ℝ) (flux : E → E) (lam : ℝ)
    (P : ℤ → (ℤ → E) → ℝ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E) (dt : ℝ) (fNeg uBar : ℤ → E) (i : ℤ) :
    E :=
  fNeg i + (lam * dt / dx) •
      (upwindFluxNeg x₀ dx flux lam P uBar i - upwindFluxNeg x₀ dx flux lam P uBar (i - 1)) -
    (lam * dt / dx) • (kineticStationaryNeg flux lam uLoc uBar i (cellRight x₀ dx i) -
      kineticStationaryNeg flux lam uLoc uBar i (cellLeft x₀ dx i))

/-- Explicit forward-Euler upwind fluctuation transport update for `f_{+,i}`. -/
noncomputable def explicitFVTransportPos (x₀ dx : ℝ) (flux : E → E) (lam : ℝ)
    (P : ℤ → (ℤ → E) → ℝ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E) (dt : ℝ) (fPos uBar : ℤ → E) (i : ℤ) :
    E :=
  fPos i - (lam * dt / dx) •
      (upwindFluxPos x₀ dx flux lam P uBar i - upwindFluxPos x₀ dx flux lam P uBar (i - 1)) +
    (lam * dt / dx) • (kineticStationaryPos flux lam uLoc uBar i (cellRight x₀ dx i) -
      kineticStationaryPos flux lam uLoc uBar i (cellLeft x₀ dx i))

/-- Combined explicit finite volume fluctuation transport operator `T_1^{exp,FV}(Δt)`. -/
noncomputable def explicitFVTransport (x₀ dx : ℝ) (flux : E → E) (lam : ℝ)
    (P : ℤ → (ℤ → E) → ℝ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E) (dt : ℝ) (f : (ℤ → E) × (ℤ → E)) :
    (ℤ → E) × (ℤ → E) :=
  let uBar : ℤ → E := fun j ↦ f.1 j + f.2 j
  (explicitFVTransportNeg x₀ dx flux lam P uLoc dt f.1 uBar,
   explicitFVTransportPos x₀ dx flux lam P uLoc dt f.2 uBar)

variable {x₀ dx lam dt : ℝ} {flux : E → E} {P : ℤ → (ℤ → E) → ℝ → E} {uLoc : (ℤ → E) → ℤ → ℝ → E}

lemma kineticReconstructPos_def (i : ℤ) (uBar : ℤ → E) (x : ℝ) :
    kineticReconstructPos flux lam P i uBar x = kineticEqPos flux lam (P i uBar x) := by rfl

lemma kineticReconstructNeg_def (i : ℤ) (uBar : ℤ → E) (x : ℝ) :
    kineticReconstructNeg flux lam P i uBar x = kineticEqNeg flux lam (P i uBar x) := by rfl

/-- Pointwise macroscopic recovery `P_{+,i}(x) + P_{-,i}(x) = P_i(x)`. -/
@[simp] theorem kineticReconstructPos_add_kineticReconstructNeg (i : ℤ) (uBar : ℤ → E) (x : ℝ) :
    kineticReconstructPos flux lam P i uBar x + kineticReconstructNeg flux lam P i uBar x =
      P i uBar x := kineticEqPos_add_kineticEqNeg flux lam (P i uBar x)

/-- Pointwise macroscopic recovery `f_{+,i}^e(x) + f_{-,i}^e(x) = u_i^e(x)`. -/
@[simp] theorem kineticStationaryPos_add_kineticStationaryNeg (uBar : ℤ → E) (i : ℤ) (x : ℝ) :
    kineticStationaryPos flux lam uLoc uBar i x + kineticStationaryNeg flux lam uLoc uBar i x =
      uLoc uBar i x := kineticEqPos_add_kineticEqNeg flux lam (uLoc uBar i x)

/-- Left-interface upwind identity `F_{-,i-1/2} = P_{-,i}(x_{i-1/2})`. -/
theorem upwindFluxNeg_sub_one (uBar : ℤ → E) (i : ℤ) : upwindFluxNeg x₀ dx flux lam P uBar (i - 1) =
    kineticReconstructNeg flux lam P i uBar (cellLeft x₀ dx i) := by
  rw [upwindFluxNeg, sub_add_cancel, cellRight_sub_one_eq_cellLeft]

/-- Left-interface upwind identity `F_{+,i-1/2} = P_{+,i-1}(x_{i-1/2})`. -/
theorem upwindFluxPos_sub_one (uBar : ℤ → E) (i : ℤ) : upwindFluxPos x₀ dx flux lam P uBar (i - 1) =
    kineticReconstructPos flux lam P (i - 1) uBar (cellLeft x₀ dx i) := by
  rw [upwindFluxPos, cellRight_sub_one_eq_cellLeft]

/-- For `λ ≠ 0`, `λ • (F_{+,i+1/2} - F_{-,i+1/2})` equals the Lax-Friedrichs numerical flux. -/
theorem lam_smul_upwindFlux_sub_eq_laxFriedrichsFlux (hlam : lam ≠ 0) (uBar : ℤ → E) (i : ℤ) :
    lam • (upwindFluxPos x₀ dx flux lam P uBar i - upwindFluxNeg x₀ dx flux lam P uBar i) =
      laxFriedrichsFlux flux lam (P i uBar (cellRight x₀ dx i))
        (P (i + 1) uBar (cellRight x₀ dx i)) := by
  rw [upwindFluxPos, upwindFluxNeg, kineticReconstructPos_def, kineticReconstructNeg_def,
    kineticEqPos_apply, kineticEqNeg_apply, laxFriedrichsFlux_def, smul_sub, smul_add, smul_sub,
    smul_smul, smul_smul, smul_smul, smul_smul, show lam * (2 * lam)⁻¹ = (1 / 2 : ℝ) by
      field_simp [hlam], show lam * (2⁻¹ : ℝ) = (1 / 2 : ℝ) * lam by ring, mul_smul]
  module

lemma explicitFVTransport_def (f : (ℤ → E) × (ℤ → E)) :
    explicitFVTransport x₀ dx flux lam P uLoc dt f =
      (explicitFVTransportNeg x₀ dx flux lam P uLoc dt f.1 (fun j ↦ f.1 j + f.2 j),
       explicitFVTransportPos x₀ dx flux lam P uLoc dt f.2 (fun j ↦ f.1 j + f.2 j)) := by rfl

/-- Macroscopic flux-source consistency of explicit kinetic fluctuation transport for `λ ≠ 0`. -/
theorem explicitFVTransport_macroscopic_sum (hlam : lam ≠ 0) (fNeg fPos uBar : ℤ → E) (i : ℤ) :
    explicitFVTransportNeg x₀ dx flux lam P uLoc dt fNeg uBar i +
      explicitFVTransportPos x₀ dx flux lam P uLoc dt fPos uBar i =
      (fNeg i + fPos i) - (dt / dx) •
          (lam • (upwindFluxPos x₀ dx flux lam P uBar i - upwindFluxNeg x₀ dx flux lam P uBar i) -
            lam • (upwindFluxPos x₀ dx flux lam P uBar (i - 1) -
              upwindFluxNeg x₀ dx flux lam P uBar (i - 1))) +
        (dt / dx) • (flux (uLoc uBar i (cellRight x₀ dx i)) -
          flux (uLoc uBar i (cellLeft x₀ dx i))) := by
  rw [explicitFVTransportNeg, explicitFVTransportPos, kineticStationaryNeg, kineticStationaryNeg,
    kineticStationaryPos, kineticStationaryPos, show lam * dt / dx = dt / dx * lam by ring,
    mul_smul, mul_smul, mul_smul, mul_smul,
    ← lam_smul_sub_kineticEq flux hlam (uLoc uBar i (cellRight x₀ dx i)),
    ← lam_smul_sub_kineticEq flux hlam (uLoc uBar i (cellLeft x₀ dx i))]
  simp only [smul_sub]; abel

end KineticTransport

/-- Equivalence between `Δt ≤ Δx / λ` and `SatisfiesCFLCondition dt dx lam 1` for positive steps. -/
theorem satisfiesCFLCondition_one_iff {dt dx lam : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (hlam : 0 < lam) : SatisfiesCFLCondition dt dx lam 1 ↔ dt ≤ dx / lam := by
  rw [satisfiesCFLCondition_iff, one_mul, le_div_iff₀ hlam]
  exact ⟨fun h ↦ h.2.2.2.2.2, fun h ↦ ⟨hdt, hdx, hlam.le, one_pos, le_rfl, h⟩⟩

/-! ### Equilibrium Invariance and First-Order Well-Balanced Explicit Scheme -/

section WellBalancedExplicitFV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order explicit finite volume kinetic step `R_2(Δt) ∘ T_1^{exp,FV}(Δt)`. -/
noncomputable def explicitFVKineticStep (x₀ dx : ℝ) (flux : E → E) (source : E → ℝ → E)
    (D : ℤ → Set E) (avg : (ℝ → E) → ℤ → E) (P : ℤ → (ℤ → E) → ℝ → E)
    (uLoc : (ℤ → E) → ℤ → ℝ → E) (lam omega dt : ℝ) (f : (ℤ → E) × (ℤ → E)) :
    (ℤ → E) × (ℤ → E) :=
  relaxationSourceStep flux source D (cellMid x₀ dx)
    (fun i ↦ avg (uLoc (fun j ↦ f.1 j + f.2 j) i) i) lam omega dt
    (explicitFVTransport x₀ dx flux lam P uLoc dt f)

/-- First-order explicit finite volume macroscopic scheme `S_1^{exp,FV}(Δt)`. -/
noncomputable def explicitFVScheme (x₀ dx : ℝ) (flux : E → E) (source : E → ℝ → E) (D : ℤ → Set E)
    (avg : (ℝ → E) → ℤ → E) (P : ℤ → (ℤ → E) → ℝ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E)
    (lam omega dt : ℝ) (uBar : ℤ → E) : ℤ → E :=
  let fNext := explicitFVKineticStep x₀ dx flux source D avg P uLoc lam omega dt
    (fun i ↦ kineticEqNeg flux lam (uBar i), fun i ↦ kineticEqPos flux lam (uBar i))
  fun i ↦ fNext.1 i + fNext.2 i

variable {x₀ dx lam omega dt : ℝ} {flux : E → E} {source : E → ℝ → E} {D : ℤ → Set E}
  {avg : (ℝ → E) → ℤ → E} {P : ℤ → (ℤ → E) → ℝ → E} {uLoc : (ℤ → E) → ℤ → ℝ → E} {uEq : ℝ → E}

private lemma avg_uLoc_kineticEq_sum (flux : E → E) (lam : ℝ)
    (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq) :
    (fun i : ℤ ↦ avg (uLoc (fun j ↦ kineticEqNeg flux lam (avg uEq j) +
      kineticEqPos flux lam (avg uEq j)) i) i) = avg uEq := by
  ext i; simp [kineticEqNeg_add_kineticEqPos, huLoc i]

/-- Exact interface jump equality for `f_-` under closed-cell well-balancedness. -/
theorem upwindFluxNeg_sub_eq_kineticStationaryNeg_sub (hdx : 0 ≤ dx)
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq) {i : ℤ} (huLoc : uLoc (avg uEq) i = uEq) :
    upwindFluxNeg x₀ dx flux lam P (avg uEq) i -
        upwindFluxNeg x₀ dx flux lam P (avg uEq) (i - 1) =
      kineticStationaryNeg flux lam uLoc (avg uEq) i (cellRight x₀ dx i) -
        kineticStationaryNeg flux lam uLoc (avg uEq) i (cellLeft x₀ dx i) := by
  have hcell := isClosedCellWellBalanced_iff.mp hwb
  rw [upwindFluxNeg, upwindFluxNeg_sub_one, kineticReconstructNeg_def, kineticReconstructNeg_def,
    cellRight_eq_cellLeft_add_one, hcell (i + 1) _ (cellLeft_mem_closedCell x₀ hdx (i + 1)),
    hcell i _ (cellLeft_mem_closedCell x₀ hdx i), kineticStationaryNeg, kineticStationaryNeg,
    ← cellRight_eq_cellLeft_add_one, huLoc]

/-- Exact interface jump equality for `f_+` under closed-cell well-balancedness. -/
theorem upwindFluxPos_sub_eq_kineticStationaryPos_sub (hdx : 0 ≤ dx)
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq) {i : ℤ} (huLoc : uLoc (avg uEq) i = uEq) :
    upwindFluxPos x₀ dx flux lam P (avg uEq) i -
        upwindFluxPos x₀ dx flux lam P (avg uEq) (i - 1) =
      kineticStationaryPos flux lam uLoc (avg uEq) i (cellRight x₀ dx i) -
        kineticStationaryPos flux lam uLoc (avg uEq) i (cellLeft x₀ dx i) := by
  have hcell := isClosedCellWellBalanced_iff.mp hwb
  rw [upwindFluxPos, upwindFluxPos_sub_one, kineticReconstructPos_def, kineticReconstructPos_def,
    hcell i _ (cellRight_mem_closedCell x₀ hdx i), ← cellRight_sub_one_eq_cellLeft,
    hcell (i - 1) _ (cellRight_mem_closedCell x₀ hdx (i - 1)), cellRight_sub_one_eq_cellLeft,
    kineticStationaryPos, kineticStationaryPos, huLoc]

/-- Equilibrium invariance of `explicitFVTransport` for any pair summing cellwise to `avg uEq`. -/
theorem explicitFVTransport_equilibrium_of_sum (hdx : 0 ≤ dx)
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq) (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    {f : (ℤ → E) × (ℤ → E)} (hsum : ∀ j : ℤ, f.1 j + f.2 j = avg uEq j) :
    explicitFVTransport x₀ dx flux lam P uLoc dt f = f := by
  rw [explicitFVTransport_def, funext hsum]; ext i
  · change explicitFVTransportNeg x₀ dx flux lam P uLoc dt f.1 (avg uEq) i = f.1 i
    rw [explicitFVTransportNeg, upwindFluxNeg_sub_eq_kineticStationaryNeg_sub hdx hwb (huLoc i),
      add_sub_cancel_right]
  · change explicitFVTransportPos x₀ dx flux lam P uLoc dt f.2 (avg uEq) i = f.2 i
    rw [explicitFVTransportPos, upwindFluxPos_sub_eq_kineticStationaryPos_sub hdx hwb (huLoc i),
      sub_add_cancel]

/-- Exact invariance of `(m_-(avg uEq), m_+(avg uEq))` under `explicitFVTransport`. -/
theorem explicitFVTransport_equilibrium (hdx : 0 ≤ dx)
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq) (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq) :
    explicitFVTransport x₀ dx flux lam P uLoc dt
        (fun i ↦ kineticEqNeg flux lam (avg uEq i), fun i ↦ kineticEqPos flux lam (avg uEq i)) =
      (fun i ↦ kineticEqNeg flux lam (avg uEq i), fun i ↦ kineticEqPos flux lam (avg uEq i)) :=
  explicitFVTransport_equilibrium_of_sum hdx hwb huLoc fun i ↦
    kineticEqNeg_add_kineticEqPos flux lam (avg uEq i)

/-- Exact invariance of `(m_-(avg uEq), m_+(avg uEq))` under `explicitFVTransport` from
`IsWellBalancedReconstruction` and closed-cell continuity on `0 < Δx`. -/
theorem explicitFVTransport_equilibrium_of_wellBalanced (hdx : 0 < dx)
    (hwb : IsWellBalancedReconstruction x₀ dx avg P uEq)
    (hPcont : ∀ i : ℤ, ContinuousOn (P i (avg uEq)) (closedCell x₀ dx i))
    (huCont : ∀ i : ℤ, ContinuousOn uEq (closedCell x₀ dx i))
    (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq) :
    explicitFVTransport x₀ dx flux lam P uLoc dt
        (fun i ↦ kineticEqNeg flux lam (avg uEq i), fun i ↦ kineticEqPos flux lam (avg uEq i)) =
      (fun i ↦ kineticEqNeg flux lam (avg uEq i), fun i ↦ kineticEqPos flux lam (avg uEq i)) :=
  explicitFVTransport_equilibrium hdx.le (hwb.isClosedCellWellBalanced hdx hPcont huCont) huLoc

/-- Global cell-average equilibrium preservation of `explicitFVScheme`. -/
theorem explicitFVScheme_equilibrium (hdx : 0 ≤ dx) (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq)
    (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    (huniq : ∀ i : ℤ, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    explicitFVScheme x₀ dx flux source D avg P uLoc lam omega dt (avg uEq) = avg uEq := by
  ext i; unfold explicitFVScheme explicitFVKineticStep
  rw [avg_uLoc_kineticEq_sum flux lam huLoc, explicitFVTransport_equilibrium hdx hwb huLoc,
    relaxationSourceStep_equilibrium flux source D (cellMid x₀ dx) (avg uEq) lam omega dt huniq]
  exact kineticEqNeg_add_kineticEqPos flux lam (avg uEq i)

/-- Finite-stencil well-balancedness on interior cells `{1, ..., N_x}` assuming `uBar` matches
`avg uEq` only on the ghost-extended domain `{0, ..., N_x + 1}`. -/
theorem explicitFVScheme_wellBalanced_on_Icc (hdx : 0 ≤ dx) {Nx : ℤ} {uBar : ℤ → E}
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq)
    (hPloc : ∀ k ∈ Finset.Icc (0 : ℤ) (Nx + 1), ∀ u v : ℤ → E,
      (∀ j ∈ Finset.Icc (0 : ℤ) (Nx + 1), u j = v j) → ∀ x : ℝ, P k u x = P k v x)
    (huBar : ∀ j ∈ Finset.Icc (0 : ℤ) (Nx + 1), uBar j = avg uEq j)
    (huLoc : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, uLoc uBar i = uEq)
    (huniq : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      explicitFVScheme x₀ dx flux source D avg P uLoc lam omega dt uBar i = avg uEq i := by
  intro i hi
  have hi_b := Finset.mem_Icc.mp hi; have hcell := isClosedCellWellBalanced_iff.mp hwb
  have hsum : (fun j : ℤ ↦ kineticEqNeg flux lam (uBar j) + kineticEqPos flux lam (uBar j)) =
      uBar := funext fun j ↦ kineticEqNeg_add_kineticEqPos flux lam (uBar j)
  have hi0 : i ∈ Finset.Icc (0 : ℤ) (Nx + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hip1 : i + 1 ∈ Finset.Icc (0 : ℤ) (Nx + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have him1 : i - 1 ∈ Finset.Icc (0 : ℤ) (Nx + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have htrNeg : explicitFVTransportNeg x₀ dx flux lam P uLoc dt
      (fun j ↦ kineticEqNeg flux lam (uBar j)) uBar i = kineticEqNeg flux lam (avg uEq i) := by
    rw [explicitFVTransportNeg, huBar i hi0, upwindFluxNeg, upwindFluxNeg_sub_one,
      kineticReconstructNeg_def, kineticReconstructNeg_def, hPloc (i + 1) hip1 uBar (avg uEq) huBar,
      hPloc i hi0 uBar (avg uEq) huBar, cellRight_eq_cellLeft_add_one,
      hcell (i + 1) _ (cellLeft_mem_closedCell x₀ hdx (i + 1)),
      hcell i _ (cellLeft_mem_closedCell x₀ hdx i), kineticStationaryNeg, kineticStationaryNeg,
      huLoc i hi, ← cellRight_eq_cellLeft_add_one, add_sub_cancel_right]
  have htrPos : explicitFVTransportPos x₀ dx flux lam P uLoc dt
      (fun j ↦ kineticEqPos flux lam (uBar j)) uBar i = kineticEqPos flux lam (avg uEq i) := by
    rw [explicitFVTransportPos, huBar i hi0, upwindFluxPos, upwindFluxPos_sub_one,
      kineticReconstructPos_def, kineticReconstructPos_def, hPloc i hi0 uBar (avg uEq) huBar,
      hPloc (i - 1) him1 uBar (avg uEq) huBar, hcell i _ (cellRight_mem_closedCell x₀ hdx i),
      ← cellRight_sub_one_eq_cellLeft, hcell (i - 1) _ (cellRight_mem_closedCell x₀ hdx (i - 1)),
      cellRight_sub_one_eq_cellLeft, kineticStationaryPos, kineticStationaryPos, huLoc i hi,
      sub_add_cancel]
  unfold explicitFVScheme explicitFVKineticStep; rw [hsum, explicitFVTransport_def]
  simp only [relaxationSourceStep_def, htrNeg, htrPos, huLoc i hi, kineticEqNeg_add_kineticEqPos,
    crankNicolsonSourceStep_equilibrium source (D i) dt (cellMid x₀ dx i) (avg uEq i) (huniq i hi),
    kineticProjectionNeg_equilibrium, kineticProjectionPos_equilibrium]

/-- Exact well-balancedness of `explicitFVScheme` on `{1, ..., N_x}` at equilibrium data `avg uEq`
requiring Crank-Nicolson source uniqueness only on `{1, ..., N_x}`. -/
theorem explicitFVScheme_wellBalanced_Icc (hdx : 0 ≤ dx) {Nx : ℤ}
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq) (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    (huniq : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      explicitFVScheme x₀ dx flux source D avg P uLoc lam omega dt (avg uEq) i = avg uEq i := by
  intro i hi
  have hcell := isClosedCellWellBalanced_iff.mp hwb
  have hsum : (fun j : ℤ ↦
      kineticEqNeg flux lam (avg uEq j) + kineticEqPos flux lam (avg uEq j)) = avg uEq :=
    funext fun j ↦ kineticEqNeg_add_kineticEqPos flux lam (avg uEq j)
  have htrNeg : explicitFVTransportNeg x₀ dx flux lam P uLoc dt
      (fun j ↦ kineticEqNeg flux lam (avg uEq j)) (avg uEq) i =
        kineticEqNeg flux lam (avg uEq i) := by
    rw [explicitFVTransportNeg, upwindFluxNeg, upwindFluxNeg_sub_one,
      kineticReconstructNeg_def, kineticReconstructNeg_def, cellRight_eq_cellLeft_add_one,
      hcell (i + 1) _ (cellLeft_mem_closedCell x₀ hdx (i + 1)),
      hcell i _ (cellLeft_mem_closedCell x₀ hdx i), kineticStationaryNeg, kineticStationaryNeg,
      huLoc i, ← cellRight_eq_cellLeft_add_one, add_sub_cancel_right]
  have htrPos : explicitFVTransportPos x₀ dx flux lam P uLoc dt
      (fun j ↦ kineticEqPos flux lam (avg uEq j)) (avg uEq) i =
        kineticEqPos flux lam (avg uEq i) := by
    rw [explicitFVTransportPos, upwindFluxPos, upwindFluxPos_sub_one,
      kineticReconstructPos_def, kineticReconstructPos_def,
      hcell i _ (cellRight_mem_closedCell x₀ hdx i), ← cellRight_sub_one_eq_cellLeft,
      hcell (i - 1) _ (cellRight_mem_closedCell x₀ hdx (i - 1)), cellRight_sub_one_eq_cellLeft,
      kineticStationaryPos, kineticStationaryPos, huLoc i, sub_add_cancel]
  unfold explicitFVScheme explicitFVKineticStep; rw [hsum, explicitFVTransport_def]
  simp only [relaxationSourceStep_def, htrNeg, htrPos, huLoc i, kineticEqNeg_add_kineticEqPos,
    crankNicolsonSourceStep_equilibrium source (D i) dt (cellMid x₀ dx i) (avg uEq i) (huniq i hi),
    kineticProjectionNeg_equilibrium, kineticProjectionPos_equilibrium]

end WellBalancedExplicitFV

section BalanceLawExplicitFV

variable {m : ℕ} {x₀ dx lam omega dt : ℝ} {uEq : ℝ → EuclideanSpace ℝ (Fin m)}
  {D : ℤ → Set (EuclideanSpace ℝ (Fin m))}
  {avg : (ℝ → EuclideanSpace ℝ (Fin m)) → ℤ → EuclideanSpace ℝ (Fin m)}
  {P : ℤ → (ℤ → EuclideanSpace ℝ (Fin m)) → ℝ → EuclideanSpace ℝ (Fin m)}
  {uLoc : (ℤ → EuclideanSpace ℝ (Fin m)) → ℤ → ℝ → EuclideanSpace ℝ (Fin m)}

/-- Unconditional relational well-balancedness of explicit finite volume kinetic splitting for any
stationary solution `B.IsStationarySolution uEq`, requiring no Crank-Nicolson uniqueness. -/
theorem explicitFV_relational_wellBalanced (B : BalanceLaw m) (hstat : B.IsStationarySolution uEq)
    (hdx : 0 < dx) (hwb : IsWellBalancedReconstruction x₀ dx avg P uEq)
    (hPcont : ∀ i : ℤ, ContinuousOn (P i (avg uEq)) (closedCell x₀ dx i))
    (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq) (lam omega dt : ℝ) (i : ℤ) :
    let fStar := explicitFVTransport x₀ dx B.flux lam P uLoc dt
      (fun j ↦ kineticEqNeg B.flux lam (avg uEq j), fun j ↦ kineticEqPos B.flux lam (avg uEq j))
    let uStar := fStar.1 i + fStar.2 i
    fStar.1 i = kineticEqNeg B.flux lam (avg uEq i) ∧
      fStar.2 i = kineticEqPos B.flux lam (avg uEq i) ∧ uStar = avg uEq i ∧
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) uStar (avg uEq i) (avg uEq i) ∧
      kineticProjectionNeg B.flux lam omega (fStar.1 i) uStar (avg uEq i) =
        kineticEqNeg B.flux lam (avg uEq i) ∧
      kineticProjectionPos B.flux lam omega (fStar.2 i) uStar (avg uEq i) =
        kineticEqPos B.flux lam (avg uEq i) ∧
      kineticProjectionNeg B.flux lam omega (fStar.1 i) uStar (avg uEq i) +
        kineticProjectionPos B.flux lam omega (fStar.2 i) uStar (avg uEq i) = avg uEq i := by
  dsimp only; rw [explicitFVTransport_equilibrium_of_wellBalanced hdx hwb hPcont
    (fun _ ↦ hstat.differentiable.continuous.continuousOn) huLoc]
  refine ⟨rfl, rfl, kineticEqNeg_add_kineticEqPos B.flux lam (avg uEq i), ?_, ?_, ?_, ?_⟩
  · rw [kineticEqNeg_add_kineticEqPos]
    exact isCrankNicolsonSourceSol_equilibrium B.source dt (cellMid x₀ dx i) (avg uEq i)
  · rw [kineticEqNeg_add_kineticEqPos, kineticProjectionNeg_equilibrium]
  · rw [kineticEqNeg_add_kineticEqPos, kineticProjectionPos_equilibrium]
  · rw [kineticEqNeg_add_kineticEqPos, kineticProjectionNeg_equilibrium,
      kineticProjectionPos_equilibrium, kineticEqNeg_add_kineticEqPos]

/-- Exact well-balancedness of `explicitFVScheme` on `{1, ..., N_x}` for any stationary solution
`uEq` of `B : BalanceLaw m`. -/
theorem explicitFVScheme_wellBalanced (B : BalanceLaw m) (hstat : B.IsStationarySolution uEq)
    (hdx : 0 < dx) (hwb : IsWellBalancedReconstruction x₀ dx avg P uEq)
    (hPcont : ∀ i : ℤ, ContinuousOn (P i (avg uEq)) (closedCell x₀ dx i))
    (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    (huniq : ∀ i : ℤ, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) (Nx : ℤ) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      explicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omega dt (avg uEq) i = avg uEq i :=
  fun i _ ↦ congrFun (explicitFVScheme_equilibrium hdx.le
    (hwb.isClosedCellWellBalanced hdx hPcont fun _ ↦ hstat.differentiable.continuous.continuousOn)
    huLoc huniq) i

/-- Functional well-balancedness of `explicitFVScheme` on `{1, ..., N_x}` for any stationary
solution `uEq` of `B : BalanceLaw m` under cellwise local Lipschitz continuity of `B.source` on
`D i` with step bound `|Δt| * L i < 2`. -/
theorem explicitFVScheme_wellBalanced_of_lipschitzOn (B : BalanceLaw m)
    (hstat : B.IsStationarySolution uEq) (hdx : 0 < dx)
    (hwb : IsWellBalancedReconstruction x₀ dx avg P uEq)
    (hPcont : ∀ i : ℤ, ContinuousOn (P i (avg uEq)) (closedCell x₀ dx i))
    (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq) {L : ℤ → ℝ}
    (huEqMem : ∀ i : ℤ, avg uEq i ∈ D i)
    (hlip : ∀ i : ℤ, ∀ a ∈ D i, ∀ b ∈ D i,
      ‖B.source a (cellMid x₀ dx i) - B.source b (cellMid x₀ dx i)‖ ≤ L i * ‖a - b‖)
    (hstep : ∀ i : ℤ, |dt| * L i < 2) (Nx : ℤ) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      explicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omega dt (avg uEq) i = avg uEq i :=
  explicitFVScheme_wellBalanced B hstat hdx hwb hPcont huLoc
    (fun i _ hw hsol ↦ eq_of_isCrankNicolsonSourceSol_on hw (huEqMem i) (hlip i) (hstep i) hsol
      (isCrankNicolsonSourceSol_equilibrium B.source dt (cellMid x₀ dx i) (avg uEq i))) Nx

/-- Multi-step equilibrium preservation of `explicitFVScheme` across `N : ℕ` time steps. -/
theorem explicitFVScheme_iterate_wellBalanced (B : BalanceLaw m)
    (hstat : B.IsStationarySolution uEq) (hdx : 0 < dx)
    (hwb : IsWellBalancedReconstruction x₀ dx avg P uEq)
    (hPcont : ∀ i : ℤ, ContinuousOn (P i (avg uEq)) (closedCell x₀ dx i))
    (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    (huniq : ∀ i : ℤ, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) (N : ℕ) :
    (explicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omega dt)^[N] (avg uEq) = avg uEq :=
  Function.IsFixedPt.iterate (explicitFVScheme_equilibrium hdx.le
    (hwb.isClosedCellWellBalanced hdx hPcont fun _ ↦ hstat.differentiable.continuous.continuousOn)
    huLoc huniq) N

/-- Specialization of `explicitFVScheme` to `wbReconstruct family avg Q` and `localStationary`. -/
theorem explicitFVScheme_wbReconstruct_wellBalanced (B : BalanceLaw m)
    {family : Set (ℝ → EuclideanSpace ℝ (Fin m))}
    {Q : ℤ → (ℤ → EuclideanSpace ℝ (Fin m)) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hQ : IsZeroExactReconstruction Q) (hrec : HasUniqueCellAvgRecovery family avg)
    (huEq : uEq ∈ family) (hdx : 0 ≤ dx)
    (huniq : ∀ i : ℤ, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    explicitFVScheme x₀ dx B.flux B.source D avg (wbReconstruct family avg Q)
        (localStationary family avg) lam omega dt (avg uEq) = avg uEq :=
  explicitFVScheme_equilibrium hdx
    ((isGlobalWellBalanced_wbReconstruct hQ hrec huEq).isClosedCellWellBalanced x₀ dx)
    (localStationary_eq_of_mem hrec huEq) huniq

end BalanceLawExplicitFV

/-! ### Five-Stage Second-Order Splitting, Suzuki Composition, and High-Order Explicit Schemes -/

section CompositionSplittings

variable {X : Type*}

/-- Symmetric five-stage second-order splitting
`T(Δt / 4) ∘ R(Δt / 2) ∘ T(Δt / 2) ∘ R(Δt / 2) ∘ T(Δt / 4)`. -/
noncomputable def fiveStageSecondOrderSplit (φT φR : ℝ → X → X) (dt : ℝ) (u : X) : X :=
  φT (dt / 4) (φR (dt / 2) (φT (dt / 2) (φR (dt / 2) (φT (dt / 4) u))))

lemma fiveStageSecondOrderSplit_def (φT φR : ℝ → X → X) (dt : ℝ) (u : X) :
    fiveStageSecondOrderSplit φT φR dt u =
      φT (dt / 4) (φR (dt / 2) (φT (dt / 2) (φR (dt / 2) (φT (dt / 4) u)))) := by rfl

/-- Transport stage weights `(1 / 4, 1 / 2, 1 / 4)` of `fiveStageSecondOrderSplit`. -/
noncomputable def fiveStageTransportWeights (k : Fin 3) : ℝ := if k = 1 then 1 / 2 else 1 / 4

/-- Relaxation stage weights `(1 / 2, 1 / 2)` of `fiveStageSecondOrderSplit`. -/
noncomputable def fiveStageRelaxationWeights (_ : Fin 2) : ℝ := 1 / 2

/-- Consistency `∑_k fiveStageTransportWeights k = 1` and `∑_k fiveStageRelaxationWeights k = 1`. -/
theorem sum_fiveStageWeights : (∑ k : Fin 3, fiveStageTransportWeights k = 1) ∧
    (∑ k : Fin 2, fiveStageRelaxationWeights k = 1) :=
  ⟨by rw [Fin.sum_univ_three]; dsimp [fiveStageTransportWeights]; norm_num,
   by rw [Fin.sum_univ_two]; dsimp [fiveStageRelaxationWeights]; norm_num⟩

/-- Stage-weight representation of `fiveStageSecondOrderSplit`. -/
theorem fiveStageSecondOrderSplit_eq_weights (φT φR : ℝ → X → X) (dt : ℝ) (u : X) :
    fiveStageSecondOrderSplit φT φR dt u =
      φT (fiveStageTransportWeights 0 * dt) (φR (fiveStageRelaxationWeights 0 * dt)
        (φT (fiveStageTransportWeights 1 * dt) (φR (fiveStageRelaxationWeights 1 * dt)
          (φT (fiveStageTransportWeights 2 * dt) u)))) := by
  dsimp [fiveStageSecondOrderSplit, fiveStageTransportWeights, fiveStageRelaxationWeights]
  rw [show (1 / 4 : ℝ) * dt = dt / 4 by ring, show (1 / 2 : ℝ) * dt = dt / 2 by ring]

/-- When `φT (dt / 4) ∘ φT (dt / 4) = φT (dt / 2)`, `fiveStageSecondOrderSplit` factors as two
consecutive half-step Strang splittings `strangSplitStep φT φR (dt / 2)`. -/
theorem fiveStageSecondOrderSplit_eq_strangSplitStep_comp {φT φR : ℝ → X → X} {dt : ℝ}
    (hadd : ∀ x : X, φT (dt / 4) (φT (dt / 4) x) = φT (dt / 2) x) :
    fiveStageSecondOrderSplit φT φR dt =
      strangSplitStep φT φR (dt / 2) ∘ strangSplitStep φT φR (dt / 2) := by
  ext u; simp only [Function.comp_apply, fiveStageSecondOrderSplit_def, strangSplitStep_apply,
    show dt / 2 / 2 = dt / 4 by ring, hadd]

/-- Any common fixed point `u` of `φT (dt / 4)`, `φT (dt / 2)`, and `φR (dt / 2)` is fixed by
`fiveStageSecondOrderSplit φT φR dt`. -/
theorem fiveStageSecondOrderSplit_eq_self_of_fixed {φT φR : ℝ → X → X} {dt : ℝ} {u : X}
    (hT4 : φT (dt / 4) u = u) (hT2 : φT (dt / 2) u = u) (hR2 : φR (dt / 2) u = u) :
    fiveStageSecondOrderSplit φT φR dt u = u := by
  rw [fiveStageSecondOrderSplit_def, hT4, hR2, hT2, hR2, hT4]

/-- Five-stage composition
`S_2(γ_0 Δt) ∘ S_2(γ_1 Δt) ∘ S_2(γ_2 Δt) ∘ S_2(γ_3 Δt) ∘ S_2(γ_4 Δt)`. -/
noncomputable def fiveStageComposition (S2 : ℝ → X → X) (γ : Fin 5 → ℝ) (dt : ℝ) (u : X) : X :=
  S2 (γ 0 * dt) (S2 (γ 1 * dt) (S2 (γ 2 * dt) (S2 (γ 3 * dt) (S2 (γ 4 * dt) u))))

lemma fiveStageComposition_def (S2 : ℝ → X → X) (γ : Fin 5 → ℝ) (dt : ℝ) (u : X) :
    fiveStageComposition S2 γ dt u =
      S2 (γ 0 * dt) (S2 (γ 1 * dt) (S2 (γ 2 * dt) (S2 (γ 3 * dt) (S2 (γ 4 * dt) u)))) := by rfl

/-- Stagewise fixed-point preservation of `fiveStageComposition` for any `γ : Fin 5 → ℝ`. -/
theorem fiveStageComposition_eq_self_of_stage_fixed {S2 : ℝ → X → X} (γ : Fin 5 → ℝ) (dt : ℝ)
    {u : X} (hfix : ∀ k : Fin 5, S2 (γ k * dt) u = u) : fiveStageComposition S2 γ dt u = u := by
  rw [fiveStageComposition_def, hfix 4, hfix 3, hfix 2, hfix 1, hfix 0]

/-- Universal fixed-point preservation of `fiveStageComposition` when `∀ τ, S2 τ u = u`. -/
theorem fiveStageComposition_eq_self_of_fixed {S2 : ℝ → X → X} (γ : Fin 5 → ℝ) (dt : ℝ) {u : X}
    (hfix : ∀ τ : ℝ, S2 τ u = u) : fiveStageComposition S2 γ dt u = u :=
  fiveStageComposition_eq_self_of_stage_fixed γ dt fun k ↦ hfix (γ k * dt)

end CompositionSplittings

/-- Denominator `4 - 4^{1/3}` of the five-stage Suzuki fourth-order composition weights. -/
noncomputable def suzukiDenom : ℝ := 4 - (4 : ℝ) ^ (1 / 3 : ℝ)

private lemma four_rpow_one_third_cube : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 4 := by
  rw [← Real.rpow_natCast ((4 : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- Strict positivity `0 < 4 - 4^{1/3}` of `suzukiDenom`. -/
theorem suzukiDenom_pos : 0 < suzukiDenom := by
  unfold suzukiDenom; set r : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  have hr_cube : r ^ 3 = 4 := four_rpow_one_third_cube
  have hr_lt : r < 4 := by
    by_contra hge; have := pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 3; linarith
  linarith

/-- Non-vanishing `4 - 4^{1/3} ≠ 0` of `suzukiDenom`. -/
theorem suzukiDenom_ne_zero : suzukiDenom ≠ 0 := suzukiDenom_pos.ne'

/-- Five-stage weight vector printed in the source text with `γ_2 = +4^{1/3} / (4 - 4^{1/3})`. -/
noncomputable def suzukiGammaPaper (k : Fin 5) : ℝ :=
  if k = 2 then (4 : ℝ) ^ (1 / 3 : ℝ) / suzukiDenom else 1 / suzukiDenom

lemma suzukiGammaPaper_def (k : Fin 5) : suzukiGammaPaper k =
    if k = 2 then (4 : ℝ) ^ (1 / 3 : ℝ) / (4 - (4 : ℝ) ^ (1 / 3 : ℝ))
    else 1 / (4 - (4 : ℝ) ^ (1 / 3 : ℝ)) := by rfl

/-- The positive-center weight vector `suzukiGammaPaper` sums to strictly more than `2` and fails
the first-order consistency condition `∑_{k = 0}^4 γ_k = 1`. -/
theorem suzukiGammaPaper_sum_ne_one :
    2 < (∑ k : Fin 5, suzukiGammaPaper k) ∧ (∑ k : Fin 5, suzukiGammaPaper k) ≠ 1 := by
  rw [Fin.sum_univ_five]
  simp only [suzukiGammaPaper_def, Fin.isValue, show (0 : Fin 5) ≠ 2 by decide,
    show (1 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 2 by decide,
    show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
  set r : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  have hr_cube : r ^ 3 = 4 := four_rpow_one_third_cube
  have hr_gt : (4 / 3 : ℝ) < r := by
    by_contra hle
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) (not_lt.mp hle) 3
    norm_num at hpow; linarith
  have hden : 0 < 4 - r := suzukiDenom_pos
  have hsum : 1 / (4 - r) + 1 / (4 - r) + r / (4 - r) + 1 / (4 - r) + 1 / (4 - r) =
      (4 + r) / (4 - r) := by ring
  rw [hsum]
  have hgt2 : 2 < (4 + r) / (4 - r) := (lt_div_iff₀ hden).mpr (by linarith)
  exact ⟨hgt2, by linarith⟩

/-- Suzuki fourth-order fractal composition weights with `γ_2 = -4^{1/3} / (4 - 4^{1/3})`. -/
noncomputable def suzukiGamma (k : Fin 5) : ℝ :=
  if k = 2 then -(4 : ℝ) ^ (1 / 3 : ℝ) / suzukiDenom else 1 / suzukiDenom

lemma suzukiGamma_def (k : Fin 5) : suzukiGamma k =
    if k = 2 then -(4 : ℝ) ^ (1 / 3 : ℝ) / (4 - (4 : ℝ) ^ (1 / 3 : ℝ))
    else 1 / (4 - (4 : ℝ) ^ (1 / 3 : ℝ)) := by rfl

/-- Palindromic symmetry `suzukiGamma (Fin.rev k) = suzukiGamma k`. -/
@[simp] theorem suzukiGamma_rev (k : Fin 5) : suzukiGamma (Fin.rev k) = suzukiGamma k := by
  fin_cases k <;> rfl

/-- First-order consistency `∑_{k = 0}^4 γ_k = 1` of `suzukiGamma`. -/
theorem sum_suzukiGamma : ∑ k : Fin 5, suzukiGamma k = 1 := by
  rw [Fin.sum_univ_five]
  simp only [suzukiGamma_def, Fin.isValue, show (0 : Fin 5) ≠ 2 by decide,
    show (1 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 2 by decide,
    show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
  have : 4 - (4 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := suzukiDenom_ne_zero
  field_simp; ring

/-- Third-order Sheng-Suzuki condition `∑_{k = 0}^4 γ_k^3 = 0` of `suzukiGamma`. -/
theorem sum_suzukiGamma_cube : ∑ k : Fin 5, (suzukiGamma k) ^ 3 = 0 := by
  rw [Fin.sum_univ_five]
  simp only [suzukiGamma_def, Fin.isValue, show (0 : Fin 5) ≠ 2 by decide,
    show (1 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 2 by decide,
    show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
  have : 4 - (4 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := suzukiDenom_ne_zero
  field_simp; linear_combination -four_rpow_one_third_cube

section HighOrderExplicitFV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Semi-discrete explicit finite volume kinetic fluctuation transport drift on `(f_-, f_+)`. -/
noncomputable def semiDiscreteFVTransportRHS (x₀ dx : ℝ) (flux : E → E) (lam : ℝ)
    (P : ℤ → (ℤ → E) → ℝ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E) (f : (ℤ → E) × (ℤ → E)) :
    (ℤ → E) × (ℤ → E) :=
  let uBar : ℤ → E := fun j ↦ f.1 j + f.2 j
  (fun i ↦ (lam / dx) •
      ((upwindFluxNeg x₀ dx flux lam P uBar i - upwindFluxNeg x₀ dx flux lam P uBar (i - 1)) -
        (kineticStationaryNeg flux lam uLoc uBar i (cellRight x₀ dx i) -
          kineticStationaryNeg flux lam uLoc uBar i (cellLeft x₀ dx i))),
   fun i ↦ (lam / dx) •
      (-(upwindFluxPos x₀ dx flux lam P uBar i - upwindFluxPos x₀ dx flux lam P uBar (i - 1)) +
        (kineticStationaryPos flux lam uLoc uBar i (cellRight x₀ dx i) -
          kineticStationaryPos flux lam uLoc uBar i (cellLeft x₀ dx i))))

/-- Second-order TVD Runge-Kutta (`heunStep`) explicit finite volume fluctuation transport. -/
noncomputable def tvdRK2FVTransport (x₀ dx : ℝ) (flux : E → E) (lam : ℝ)
    (P : ℤ → (ℤ → E) → ℝ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E) (dt : ℝ) (f : (ℤ → E) × (ℤ → E)) :
    (ℤ → E) × (ℤ → E) :=
  heunStep (semiDiscreteFVTransportRHS x₀ dx flux lam P uLoc) dt f

/-- Second-order Strang-split explicit finite volume kinetic step. -/
noncomputable def strangExplicitFVKineticStep (x₀ dx : ℝ) (flux : E → E) (source : E → ℝ → E)
    (D : ℤ → Set E) (avg : (ℝ → E) → ℤ → E) (P : ℤ → (ℤ → E) → ℝ → E)
    (uLoc : (ℤ → E) → ℤ → ℝ → E) (lam : ℝ) (omega : ℝ → ℝ) (dt : ℝ) (f : (ℤ → E) × (ℤ → E)) :
    (ℤ → E) × (ℤ → E) :=
  let uEqCell : ℤ → E := fun i ↦ avg (uLoc (fun j ↦ f.1 j + f.2 j) i) i
  strangSplitStep (tvdRK2FVTransport x₀ dx flux lam P uLoc)
    (fun τ ↦ relaxationSourceStep flux source D (cellMid x₀ dx) uEqCell lam (omega τ) τ) dt f

/-- Macroscopic cell-average operator of the second-order Strang-split explicit scheme. -/
noncomputable def strangExplicitFVScheme (x₀ dx : ℝ) (flux : E → E) (source : E → ℝ → E)
    (D : ℤ → Set E) (avg : (ℝ → E) → ℤ → E) (P : ℤ → (ℤ → E) → ℝ → E)
    (uLoc : (ℤ → E) → ℤ → ℝ → E) (lam : ℝ) (omega : ℝ → ℝ) (dt : ℝ) (uBar : ℤ → E) : ℤ → E :=
  let fNext := strangExplicitFVKineticStep x₀ dx flux source D avg P uLoc lam omega dt
    (fun i ↦ kineticEqNeg flux lam (uBar i), fun i ↦ kineticEqPos flux lam (uBar i))
  fun i ↦ fNext.1 i + fNext.2 i

/-- Five-stage symmetric second-order explicit finite volume kinetic step `S_2(τ)`. -/
noncomputable def fiveStageExplicitFVKineticStep (x₀ dx : ℝ) (flux : E → E) (source : E → ℝ → E)
    (D : ℤ → Set E) (avg : (ℝ → E) → ℤ → E) (P : ℤ → (ℤ → E) → ℝ → E)
    (uLoc : (ℤ → E) → ℤ → ℝ → E) (lam : ℝ) (omega : ℝ → ℝ) (dt : ℝ) (f : (ℤ → E) × (ℤ → E)) :
    (ℤ → E) × (ℤ → E) :=
  let uEqCell : ℤ → E := fun i ↦ avg (uLoc (fun j ↦ f.1 j + f.2 j) i) i
  fiveStageSecondOrderSplit (tvdRK2FVTransport x₀ dx flux lam P uLoc)
    (fun τ ↦ relaxationSourceStep flux source D (cellMid x₀ dx) uEqCell lam (omega τ) τ) dt f

/-- High-order five-stage composition explicit finite volume macroscopic scheme `S_4(Δt)`. -/
noncomputable def highOrderExplicitFVScheme (x₀ dx : ℝ) (flux : E → E) (source : E → ℝ → E)
    (D : ℤ → Set E) (avg : (ℝ → E) → ℤ → E) (P : ℤ → (ℤ → E) → ℝ → E)
    (uLoc : (ℤ → E) → ℤ → ℝ → E) (lam : ℝ) (omega : ℝ → ℝ) (γ : Fin 5 → ℝ) (dt : ℝ)
    (uBar : ℤ → E) : ℤ → E :=
  let fNext := fiveStageComposition
    (fiveStageExplicitFVKineticStep x₀ dx flux source D avg P uLoc lam omega) γ dt
    (fun i ↦ kineticEqNeg flux lam (uBar i), fun i ↦ kineticEqPos flux lam (uBar i))
  fun i ↦ fNext.1 i + fNext.2 i

variable {x₀ dx lam dt : ℝ} {flux : E → E} {source : E → ℝ → E} {D : ℤ → Set E}
  {avg : (ℝ → E) → ℤ → E} {P : ℤ → (ℤ → E) → ℝ → E} {uLoc : (ℤ → E) → ℤ → ℝ → E} {uEq : ℝ → E}
  {omega : ℝ → ℝ}

/-- Forward Euler discretization of `semiDiscreteFVTransportRHS` equals `explicitFVTransport`. -/
theorem forwardEulerStep_semiDiscreteFVTransportRHS (f : (ℤ → E) × (ℤ → E)) :
    forwardEulerStep (semiDiscreteFVTransportRHS x₀ dx flux lam P uLoc) dt f =
      explicitFVTransport x₀ dx flux lam P uLoc dt f := by
  have hmul : dt * (lam / dx) = lam * dt / dx := by ring
  ext i
  · change f.1 i + dt • ((lam / dx) • _) = explicitFVTransportNeg _ _ _ _ _ _ _ _ _ _
    rw [explicitFVTransportNeg, smul_smul, hmul, smul_sub, add_sub_assoc]
  · change f.2 i + dt • ((lam / dx) • _) = explicitFVTransportPos _ _ _ _ _ _ _ _ _ _
    rw [explicitFVTransportPos, smul_smul, hmul]; module

/-- Shu-Osher convex-combination identity for `tvdRK2FVTransport`. -/
theorem tvdRK2FVTransport_eq_avg_explicitFVTransport (f : (ℤ → E) × (ℤ → E)) :
    tvdRK2FVTransport x₀ dx flux lam P uLoc dt f = (2⁻¹ : ℝ) • f +
      (2⁻¹ : ℝ) • explicitFVTransport x₀ dx flux lam P uLoc dt
        (explicitFVTransport x₀ dx flux lam P uLoc dt f) := by
  rw [tvdRK2FVTransport, ← forwardEulerStep_semiDiscreteFVTransportRHS,
    ← forwardEulerStep_semiDiscreteFVTransportRHS, heunStep_apply, forwardEulerStep_apply,
    forwardEulerStep_apply]; module

/-- Vanishing of `semiDiscreteFVTransportRHS` at any kinetic pair summing cellwise to `avg uEq`. -/
theorem semiDiscreteFVTransportRHS_equilibrium_eq_zero (hdx : 0 ≤ dx)
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq) (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    {f : (ℤ → E) × (ℤ → E)} (hsum : ∀ j : ℤ, f.1 j + f.2 j = avg uEq j) :
    semiDiscreteFVTransportRHS x₀ dx flux lam P uLoc f = 0 := by
  unfold semiDiscreteFVTransportRHS; rw [funext hsum]; ext i
  · change (lam / dx) • _ = 0
    rw [upwindFluxNeg_sub_eq_kineticStationaryNeg_sub hdx hwb (huLoc i), sub_self, smul_zero]
  · change (lam / dx) • _ = 0
    rw [upwindFluxPos_sub_eq_kineticStationaryPos_sub hdx hwb (huLoc i), neg_add_cancel, smul_zero]

/-- Exact equilibrium invariance of `tvdRK2FVTransport` for any pair summing cellwise to
`avg uEq`. -/
theorem tvdRK2FVTransport_equilibrium (hdx : 0 ≤ dx)
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq) (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    (dt : ℝ) {f : (ℤ → E) × (ℤ → E)} (hsum : ∀ j : ℤ, f.1 j + f.2 j = avg uEq j) :
    tvdRK2FVTransport x₀ dx flux lam P uLoc dt f = f := by
  have h0 := semiDiscreteFVTransportRHS_equilibrium_eq_zero (flux := flux) (lam := lam)
    hdx hwb huLoc hsum
  rw [tvdRK2FVTransport, heunStep_apply, h0, smul_zero, add_zero, h0, add_zero, smul_zero,
    add_zero]

/-- Exact equilibrium preservation of `strangExplicitFVKineticStep` at
`(m_-(avg uEq), m_+(avg uEq))` via `strangSplitStep_eq_self_of_fixed`. -/
theorem strangExplicitFVKineticStep_equilibrium (hdx : 0 ≤ dx)
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq) (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    (huniq : ∀ i : ℤ, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    strangExplicitFVKineticStep x₀ dx flux source D avg P uLoc lam omega dt
        (fun i ↦ kineticEqNeg flux lam (avg uEq i), fun i ↦ kineticEqPos flux lam (avg uEq i)) =
      (fun i ↦ kineticEqNeg flux lam (avg uEq i), fun i ↦ kineticEqPos flux lam (avg uEq i)) := by
  unfold strangExplicitFVKineticStep; dsimp only; rw [avg_uLoc_kineticEq_sum flux lam huLoc]
  exact strangSplitStep_eq_self_of_fixed
    (tvdRK2FVTransport_equilibrium hdx hwb huLoc (dt / 2) fun i ↦
      kineticEqNeg_add_kineticEqPos flux lam (avg uEq i))
    (relaxationSourceStep_equilibrium flux source D (cellMid x₀ dx) (avg uEq) lam (omega dt) dt
      huniq)

/-- Exact well-balancedness of `strangExplicitFVScheme` at `avg uEq`. -/
theorem strangExplicitFVScheme_wellBalanced (hdx : 0 ≤ dx)
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq) (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    (huniq : ∀ i : ℤ, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    strangExplicitFVScheme x₀ dx flux source D avg P uLoc lam omega dt (avg uEq) = avg uEq := by
  ext i; unfold strangExplicitFVScheme
  rw [strangExplicitFVKineticStep_equilibrium hdx hwb huLoc huniq]
  exact kineticEqNeg_add_kineticEqPos flux lam (avg uEq i)

/-- Exact well-balancedness of `highOrderExplicitFVScheme` for any stage weight vector
`γ : Fin 5 → ℝ` (including both `suzukiGamma` and `suzukiGammaPaper`). -/
theorem highOrderExplicitFVScheme_wellBalanced (hdx : 0 ≤ dx)
    (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq) (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    (γ : Fin 5 → ℝ)
    (huniq : ∀ k : Fin 5, ∀ i : ℤ, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol source (γ k * dt / 2) (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    highOrderExplicitFVScheme x₀ dx flux source D avg P uLoc lam omega γ dt (avg uEq) =
      avg uEq := by
  have hS2 : ∀ k : Fin 5,
      fiveStageExplicitFVKineticStep x₀ dx flux source D avg P uLoc lam omega (γ k * dt)
        (fun i ↦ kineticEqNeg flux lam (avg uEq i), fun i ↦ kineticEqPos flux lam (avg uEq i)) =
      (fun i ↦ kineticEqNeg flux lam (avg uEq i), fun i ↦ kineticEqPos flux lam (avg uEq i)) := by
    intro k; unfold fiveStageExplicitFVKineticStep; dsimp only
    rw [avg_uLoc_kineticEq_sum flux lam huLoc]
    exact fiveStageSecondOrderSplit_eq_self_of_fixed
      (tvdRK2FVTransport_equilibrium hdx hwb huLoc (γ k * dt / 4) fun i ↦
        kineticEqNeg_add_kineticEqPos flux lam (avg uEq i))
      (tvdRK2FVTransport_equilibrium hdx hwb huLoc (γ k * dt / 2) fun i ↦
        kineticEqNeg_add_kineticEqPos flux lam (avg uEq i))
      (relaxationSourceStep_equilibrium flux source D (cellMid x₀ dx) (avg uEq) lam
        (omega (γ k * dt / 2)) (γ k * dt / 2) (huniq k))
  ext i; unfold highOrderExplicitFVScheme
  rw [fiveStageComposition_eq_self_of_stage_fixed γ dt hS2]
  exact kineticEqNeg_add_kineticEqPos flux lam (avg uEq i)

end HighOrderExplicitFV

end Papers.arxiv_2605_25887
