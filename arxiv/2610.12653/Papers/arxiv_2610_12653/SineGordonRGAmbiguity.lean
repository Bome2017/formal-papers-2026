module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2610_12653.SineGordonRenormalized

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scheme/RG Ambiguities and Exact Beta-Functions of Tropical Sine-Gordon QFT

Formalization of Sections 3.5 and 3.6 (additive scheme-shift counterterm
`(C(g^2) / g^2) α_ren^{2 / (2 - g^2)}`, classical `ħ → 0⁺` boundary shift, multiplicative RG
rescaling `α_ren ↦ A(g^2) α_ren`, exact `β`-functions `β_{α_ren} = -(2 - g^2) α_ren` and
`β_{g^2} = 0`, phase-transition sign change at `g^2 = 2`, and Coleman dictionary `g^2 = 8π`) of
Borinsky, Radkovski, and Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model"
(`arXiv:2610.12653v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2610_12653

open Filter Set Topology

/-! ### Section 2 (§3.5): Scheme and Renormalization-Group Ambiguities -/

/-- Additive scheme-shift counterterm `(C(g^2) / g^2) * α_ren^(2 / (2 - g^2))` from Section 3.5. -/
noncomputable def shiftAmbiguityTerm (C : ℝ → ℝ) (α_ren g : ℝ) : ℝ :=
  (C (g ^ 2) / g ^ 2) * α_ren ^ (2 / (2 - g ^ 2))

/-- Unfolding equality for `shiftAmbiguityTerm`. -/
theorem shiftAmbiguityTerm_def (C : ℝ → ℝ) :
    shiftAmbiguityTerm C = fun α_ren g ↦ (C (g ^ 2) / g ^ 2) * α_ren ^ (2 / (2 - g ^ 2)) := by
  unfold shiftAmbiguityTerm; rfl

/-- Pointwise evaluation formula for `shiftAmbiguityTerm`. -/
@[simp, grind =] theorem shiftAmbiguityTerm_apply (C : ℝ → ℝ) (α_ren g : ℝ) :
    shiftAmbiguityTerm C α_ren g = (C (g ^ 2) / g ^ 2) * α_ren ^ (2 / (2 - g ^ 2)) := by
  unfold shiftAmbiguityTerm; rfl

/-- `α_ren`-derivative of `shiftAmbiguityTerm C α_ren g` for `α_ren > 0`. -/
theorem hasDerivAt_shiftAmbiguityTerm_alpha (C : ℝ → ℝ) {α_ren g : ℝ} (hα : 0 < α_ren) :
    HasDerivAt (fun a ↦ shiftAmbiguityTerm C a g)
      ((C (g ^ 2) / g ^ 2) * (2 / (2 - g ^ 2)) * α_ren ^ (2 / (2 - g ^ 2) - 1)) α_ren :=
  ((Real.hasDerivAt_rpow_const (Or.inl hα.ne')).const_mul (C (g ^ 2) / g ^ 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun a ↦ by rw [shiftAmbiguityTerm_apply]) |>.congr_deriv (by ring)

/-- `shiftAmbiguityTerm` lies in the kernel of `\mathcal{P}^\ren` for `g^2 < 2` and `α_ren > 0`. -/
theorem prenOp_shiftAmbiguityTerm (C : ℝ → ℝ) {α_ren g : ℝ} (hα : 0 < α_ren)
    (hg : g ^ 2 < 2) :
    prenOp g α_ren (shiftAmbiguityTerm C α_ren g)
      ((C (g ^ 2) / g ^ 2) * (2 / (2 - g ^ 2)) * α_ren ^ (2 / (2 - g ^ 2) - 1)) = 0 := by
  have h2g : 2 - g ^ 2 ≠ 0 := sub_ne_zero.mpr hg.ne'
  have hrpow : α_ren * α_ren ^ (2 / (2 - g ^ 2) - 1) = α_ren ^ (2 / (2 - g ^ 2)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one α_ren]
    rw [← Real.rpow_add hα]; ring_nf
  simp only [prenOp_apply, shiftAmbiguityTerm_apply]
  calc -2 * ((C (g ^ 2) / g ^ 2) * α_ren ^ (2 / (2 - g ^ 2))) +
        (2 - g ^ 2) * α_ren *
          ((C (g ^ 2) / g ^ 2) * (2 / (2 - g ^ 2)) * α_ren ^ (2 / (2 - g ^ 2) - 1))
      = -2 * ((C (g ^ 2) / g ^ 2) * α_ren ^ (2 / (2 - g ^ 2))) +
          ((2 - g ^ 2) * (2 / (2 - g ^ 2))) *
            ((C (g ^ 2) / g ^ 2) * (α_ren * α_ren ^ (2 / (2 - g ^ 2) - 1))) := by ring
    _ = -2 * ((C (g ^ 2) / g ^ 2) * α_ren ^ (2 / (2 - g ^ 2))) +
          2 * ((C (g ^ 2) / g ^ 2) * α_ren ^ (2 / (2 - g ^ 2))) := by
          rw [hrpow]; field_simp [h2g]
    _ = 0 := by ring

/-- Scheme-shift invariance of `\eqref{eq:PDEren}`: subtracting `shiftAmbiguityTerm C` leaves
`SolvesRenSGLoopEq` invariant on `U ⊆ {p | p.2.2 ^ 2 < 2 ∧ 0 < p.2.1}`. -/
theorem solvesRenSGLoopEq_shift_iff (C : ℝ → ℝ)
    {Γ Γ_φ Γ_φφ Γ_α : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : ∀ p : ℝ × ℝ × ℝ, p ∈ U → p.2.2 ^ 2 < 2 ∧ 0 < p.2.1) :
    SolvesRenSGLoopEq
      (fun p ↦ Γ p - shiftAmbiguityTerm C p.2.1 p.2.2) Γ_φ Γ_φφ
      (fun p ↦ Γ_α p - (C (p.2.2 ^ 2) / p.2.2 ^ 2) * (2 / (2 - p.2.2 ^ 2)) *
        p.2.1 ^ (2 / (2 - p.2.2 ^ 2) - 1)) U ↔
    SolvesRenSGLoopEq Γ Γ_φ Γ_φφ Γ_α U := by
  rw [SolvesRenSGLoopEq_iff, SolvesRenSGLoopEq_iff]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨hg, hα⟩ := hU p hp
    obtain ⟨hdφ, hdφφ, hdα, hne, hpde⟩ := h p hp
    have hdφ' : HasDerivAt (fun t ↦ Γ (t, p.2.1, p.2.2)) (Γ_φ p) p.1 :=
      (hdφ.add (hasDerivAt_const p.1 (shiftAmbiguityTerm C p.2.1 p.2.2))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [Pi.add_apply]) |>.congr_deriv (add_zero _)
    have hdα' : HasDerivAt (fun a ↦ Γ (p.1, a, p.2.2)) (Γ_α p) p.2.1 :=
      (hdα.add (@hasDerivAt_shiftAmbiguityTerm_alpha C p.2.1 p.2.2 hα)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [Pi.add_apply]) |>.congr_deriv (by ring)
    refine ⟨hdφ', hdφφ, hdα', hne, ?_⟩
    have hpren : prenOp p.2.2 p.2.1 (Γ p) (Γ_α p) =
        prenOp p.2.2 p.2.1 (Γ p - shiftAmbiguityTerm C p.2.1 p.2.2)
          (Γ_α p - (C (p.2.2 ^ 2) / p.2.2 ^ 2) * (2 / (2 - p.2.2 ^ 2)) *
            p.2.1 ^ (2 / (2 - p.2.2 ^ 2) - 1)) +
        prenOp p.2.2 p.2.1 (shiftAmbiguityTerm C p.2.1 p.2.2)
          ((C (p.2.2 ^ 2) / p.2.2 ^ 2) * (2 / (2 - p.2.2 ^ 2)) *
            p.2.1 ^ (2 / (2 - p.2.2 ^ 2) - 1)) := by
      simp only [prenOp_apply]; ring
    rw [hpren, hpde, prenOp_shiftAmbiguityTerm C hα hg, add_zero]
  · obtain ⟨hg, hα⟩ := hU p hp
    obtain ⟨hdφ, hdφφ, hdα, hne, hpde⟩ := h p hp
    have hdφ' : HasDerivAt (fun t ↦ Γ (t, p.2.1, p.2.2) - shiftAmbiguityTerm C p.2.1 p.2.2)
        (Γ_φ p) p.1 :=
      (hdφ.sub (hasDerivAt_const p.1 (shiftAmbiguityTerm C p.2.1 p.2.2))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [Pi.sub_apply]) |>.congr_deriv (sub_zero _)
    have hdα' : HasDerivAt (fun a ↦ Γ (p.1, a, p.2.2) - shiftAmbiguityTerm C a p.2.2)
        (Γ_α p - (C (p.2.2 ^ 2) / p.2.2 ^ 2) * (2 / (2 - p.2.2 ^ 2)) *
          p.2.1 ^ (2 / (2 - p.2.2 ^ 2) - 1)) p.2.1 :=
      (hdα.sub (@hasDerivAt_shiftAmbiguityTerm_alpha C p.2.1 p.2.2 hα)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [Pi.sub_apply])
    refine ⟨hdφ', hdφφ, hdα', hne, ?_⟩
    have hpren : prenOp p.2.2 p.2.1 (Γ p - shiftAmbiguityTerm C p.2.1 p.2.2)
          (Γ_α p - (C (p.2.2 ^ 2) / p.2.2 ^ 2) * (2 / (2 - p.2.2 ^ 2)) *
            p.2.1 ^ (2 / (2 - p.2.2 ^ 2) - 1)) =
        prenOp p.2.2 p.2.1 (Γ p) (Γ_α p) -
        prenOp p.2.2 p.2.1 (shiftAmbiguityTerm C p.2.1 p.2.2)
          ((C (p.2.2 ^ 2) / p.2.2 ^ 2) * (2 / (2 - p.2.2 ^ 2)) *
            p.2.1 ^ (2 / (2 - p.2.2 ^ 2) - 1)) := by
      simp only [prenOp_apply]; ring
    rw [hpren, hpde, prenOp_shiftAmbiguityTerm C hα hg, sub_zero]

/-- Classical `ħ → 0⁺` limit of the scheme-shift term `ħ * shiftAmbiguityTerm C α_ren (ħ^{1/2} g)`
equals `c0 * α_ren / g^2` whenever `C(x) → c0` as `x → 0⁺`. -/
theorem tendsto_hbar_shiftAmbiguityTerm {C : ℝ → ℝ} {c0 α_ren g : ℝ}
    (hC : Tendsto C (𝓝[>] 0) (𝓝 c0)) (hα : 0 < α_ren) (hg : g ≠ 0) :
    Tendsto (fun ℏ : ℝ ↦ ℏ * shiftAmbiguityTerm C α_ren (ℏ ^ (1 / 2 : ℝ) * g))
      (𝓝[>] 0) (𝓝 (c0 * α_ren / g ^ 2)) := by
  have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
  have hmap : Tendsto (fun ℏ : ℝ ↦ ℏ * g ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        nhdsWithin_le_nhds).mul_const (g ^ 2),
       eventually_nhdsWithin_of_forall fun ℏ hℏ ↦ mul_pos hℏ hg2⟩
  have hC' : Tendsto (fun ℏ : ℝ ↦ C (ℏ * g ^ 2)) (𝓝[>] 0) (𝓝 c0) := hC.comp hmap
  have hexp : Tendsto (fun ℏ : ℝ ↦ (2 : ℝ) / (2 - ℏ * g ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Tendsto (fun ℏ : ℝ ↦ (2 : ℝ) / (2 - ℏ * g ^ 2))
        (𝓝 (0 : ℝ)) (𝓝 ((2 : ℝ) / (2 - 0 * g ^ 2))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_id.mul_const (g ^ 2))) (by norm_num)
    exact (h2.mono_left nhdsWithin_le_nhds).trans_eq (by norm_num)
  have hrpow : Tendsto (fun ℏ : ℝ ↦ α_ren ^ ((2 : ℝ) / (2 - ℏ * g ^ 2))) (𝓝[>] 0) (𝓝 α_ren) := by
    have hc : ContinuousAt (fun e : ℝ ↦ α_ren ^ e) 1 := Real.continuousAt_const_rpow hα.ne'
    exact (hc.tendsto.comp hexp).trans_eq (congrArg 𝓝 (Real.rpow_one α_ren))
  have hprod : Tendsto (fun ℏ : ℝ ↦ (C (ℏ * g ^ 2) / g ^ 2) * α_ren ^ ((2 : ℝ) / (2 - ℏ * g ^ 2)))
      (𝓝[>] 0) (𝓝 (c0 * α_ren / g ^ 2)) :=
    ((hC'.div_const (g ^ 2)).mul hrpow).trans_eq (congrArg 𝓝 (by ring))
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun ℏ (hℏ : 0 < ℏ) ↦ ?_)
  have hsq : (ℏ ^ (1 / 2 : ℝ) * g) ^ 2 = ℏ * g ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (ℏ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hℏ.le]
    norm_num
  simp only [shiftAmbiguityTerm_apply, hsq]
  field_simp [hℏ.ne', hg]

/-- Effect of the scheme-shift ambiguity on the `ħ → 0⁺` boundary condition
`\eqref{eq:Boundary_Cond_ren}`: `c0 = 0` preserves `(α_ren / g^2) cos(g φ)`, while `c0 = 1`
recovers `-(α_ren / g^2) (1 - cos(g φ))` (`\eqref{eq:Boundary_Cond}`). -/
theorem tendsto_boundary_cond_shift {Γ : ℝ × ℝ × ℝ → ℝ} {C : ℝ → ℝ} {c0 φ α_ren g : ℝ}
    (hΓ : Tendsto (fun ℏ : ℝ ↦
      ℏ * Γ (ℏ ^ (-(1 / 2 : ℝ)) * φ, α_ren, ℏ ^ (1 / 2 : ℝ) * g))
      (𝓝[>] 0) (𝓝 ((α_ren / g ^ 2) * Real.cos (g * φ))))
    (hC : Tendsto C (𝓝[>] 0) (𝓝 c0)) (hα : 0 < α_ren) (hg : g ≠ 0) :
    Tendsto (fun ℏ : ℝ ↦
      ℏ * (Γ (ℏ ^ (-(1 / 2 : ℝ)) * φ, α_ren, ℏ ^ (1 / 2 : ℝ) * g) -
        shiftAmbiguityTerm C α_ren (ℏ ^ (1 / 2 : ℝ) * g)))
      (𝓝[>] 0) (𝓝 ((α_ren / g ^ 2) * Real.cos (g * φ) - c0 * α_ren / g ^ 2)) :=
  (hΓ.sub (tendsto_hbar_shiftAmbiguityTerm hC hα hg)).congr (fun _ ↦ by ring)

/-- Multiplicatively `α_ren`-rescaled effective action `Γ'(φ, α_ren, g) = Γ(φ, A(g^2) α_ren, g)`
from Section 3.5. -/
def rescaledEffectiveAction (A : ℝ → ℝ) (Γ : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Γ (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2)

/-- Unfolding equality for `rescaledEffectiveAction`. -/
theorem rescaledEffectiveAction_def (A : ℝ → ℝ) (Γ : ℝ × ℝ × ℝ → ℝ) :
    rescaledEffectiveAction A Γ = fun p : ℝ × ℝ × ℝ ↦ Γ (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2) := by
  unfold rescaledEffectiveAction; rfl

/-- Pointwise evaluation formula for `rescaledEffectiveAction`. -/
@[simp, grind =] theorem rescaledEffectiveAction_apply (A : ℝ → ℝ) (Γ : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    rescaledEffectiveAction A Γ p = Γ (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2) := by
  unfold rescaledEffectiveAction; rfl

/-- Invariance of `\eqref{eq:PDEren}` under multiplicative coupling rescaling
`α_ren ↦ A(g^2) * α_ren`. -/
theorem solvesRenSGLoopEq_rescaled (A : ℝ → ℝ)
    {Γ Γ_φ Γ_φφ Γ_α : ℝ × ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ × ℝ)}
    (hUV : ∀ p : ℝ × ℝ × ℝ, p ∈ U → (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2) ∈ V)
    (hΓ : SolvesRenSGLoopEq Γ Γ_φ Γ_φφ Γ_α V) :
    SolvesRenSGLoopEq
      (rescaledEffectiveAction A Γ)
      (fun p ↦ Γ_φ (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2))
      (fun p ↦ Γ_φφ (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2))
      (fun p ↦ A (p.2.2 ^ 2) * Γ_α (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2)) U := by
  rw [SolvesRenSGLoopEq_iff] at hΓ ⊢
  intro p hp
  obtain ⟨hdφ, hdφφ, hdα, hne, hpde⟩ := hΓ (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2) (hUV p hp)
  refine ⟨hdφ, hdφφ, ?_, hne, ?_⟩
  · have hlin : HasDerivAt (fun a : ℝ ↦ A (p.2.2 ^ 2) * a) (A (p.2.2 ^ 2)) p.2.1 :=
      ((hasDerivAt_id p.2.1).const_mul (A (p.2.2 ^ 2))).congr_deriv (mul_one _)
    exact (hdα.comp p.2.1 hlin).congr_deriv (by ring)
  · simp only [prenOp_apply, rescaledEffectiveAction_apply]
    have hpde' : -2 * Γ (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2) +
        (2 - p.2.2 ^ 2) * (A (p.2.2 ^ 2) * p.2.1) * Γ_α (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2) =
        (1 - Γ_φφ (p.1, A (p.2.2 ^ 2) * p.2.1, p.2.2))⁻¹ - 1 := by
      simpa [prenOp_apply] using hpde
    linear_combination hpde'

/-- Preservation of `\eqref{eq:Boundary_Cond_ren}` under `α_ren ↦ A(g^2) * α_ren` whenever
`A(x) → 1` as `x → 0⁺` (in particular whenever `A(g^2) = 1 + O(g^2)`). -/
theorem tendsto_boundary_cond_rescaled {Γ : ℝ × ℝ × ℝ → ℝ} {A : ℝ → ℝ} {φ α_ren g : ℝ}
    (hΓ : Tendsto (fun x : ℝ × ℝ ↦
      x.1 * Γ (x.1 ^ (-(1 / 2 : ℝ)) * φ, x.2, x.1 ^ (1 / 2 : ℝ) * g))
      (𝓝[>] 0 ×ˢ 𝓝 α_ren) (𝓝 ((α_ren / g ^ 2) * Real.cos (g * φ))))
    (hA : Tendsto A (𝓝[>] 0) (𝓝 1)) (hg : g ≠ 0) :
    Tendsto (fun ℏ : ℝ ↦
      ℏ * rescaledEffectiveAction A Γ (ℏ ^ (-(1 / 2 : ℝ)) * φ, α_ren, ℏ ^ (1 / 2 : ℝ) * g))
      (𝓝[>] 0) (𝓝 ((α_ren / g ^ 2) * Real.cos (g * φ))) := by
  have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
  have hmap : Tendsto (fun ℏ : ℝ ↦ ℏ * g ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        nhdsWithin_le_nhds).mul_const (g ^ 2),
       eventually_nhdsWithin_of_forall fun ℏ hℏ ↦ mul_pos hℏ hg2⟩
  have hA' : Tendsto (fun ℏ : ℝ ↦ A (ℏ * g ^ 2) * α_ren) (𝓝[>] 0) (𝓝 α_ren) := by
    simpa using (hA.comp hmap).mul_const α_ren
  have hpair : Tendsto (fun ℏ : ℝ ↦ (ℏ, A (ℏ * g ^ 2) * α_ren))
      (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 α_ren) :=
    tendsto_id.prodMk hA'
  refine (hΓ.comp hpair).congr' (eventually_nhdsWithin_of_forall fun ℏ (hℏ : 0 < ℏ) ↦ ?_)
  have hsq : (ℏ ^ (1 / 2 : ℝ) * g) ^ 2 = ℏ * g ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (ℏ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hℏ.le]
    norm_num
  dsimp only [Function.comp_def]
  rw [rescaledEffectiveAction_apply, hsq]

/-! ### Section 3 (§3.6): Exact Renormalization-Group `β`-Functions -/

/-- Exact minimal-subtraction `β`-function `β_{α_ren} = -(2 - g^2) α_ren`
(`\eqref{eq:betaalpha}`). -/
def betaAlphaRen (g α_ren : ℝ) : ℝ := -(2 - g ^ 2) * α_ren

/-- Unfolding equality for `betaAlphaRen`. -/
theorem betaAlphaRen_def :
    betaAlphaRen = fun g α_ren ↦ -(2 - g ^ 2) * α_ren := by
  unfold betaAlphaRen; rfl

/-- Pointwise evaluation formula for `betaAlphaRen`. -/
@[simp, grind =] theorem betaAlphaRen_apply (g α_ren : ℝ) :
    betaAlphaRen g α_ren = -(2 - g ^ 2) * α_ren := by
  unfold betaAlphaRen; rfl

/-- Exact minimal-subtraction `β`-function `β_{g^2} = 0` for the coupling `g^2`. -/
def betaGSq (_g _α_ren : ℝ) : ℝ := 0

/-- Unfolding equality for `betaGSq`. -/
theorem betaGSq_def : betaGSq = fun _ _ ↦ (0 : ℝ) := by
  unfold betaGSq; rfl

/-- Pointwise evaluation formula for `betaGSq`. -/
@[simp, grind =] theorem betaGSq_apply (g α_ren : ℝ) : betaGSq g α_ren = 0 := by
  unfold betaGSq; rfl

/-- Relation `\mathcal{P}^\ren Γ = -2 Γ - β_{α_ren} ∂_{α_ren} Γ` between `\eqref{eq:Pren}` and
`\eqref{eq:betaalpha}`. -/
theorem prenOp_eq_betaAlphaRen (g α_ren Γ Γ_α : ℝ) :
    prenOp g α_ren Γ Γ_α = -2 * Γ - betaAlphaRen g α_ren * Γ_α := by
  simp only [prenOp_apply, betaAlphaRen_apply]; ring

/-- For `g^2 < 2` and `α_ren > 0`, `β_{α_ren} < 0` (relevant cosine perturbation). -/
theorem betaAlphaRen_neg_of_sq_lt_two {g α_ren : ℝ} (hg : g ^ 2 < 2) (hα : 0 < α_ren) :
    betaAlphaRen g α_ren < 0 := by
  rw [betaAlphaRen_apply]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hg)) hα

/-- At the tropical Coleman point `g^2 = 2`, `β_{α_ren} = 0`. -/
theorem betaAlphaRen_eq_zero_of_sq_eq_two {g : ℝ} (hg : g ^ 2 = 2) (α_ren : ℝ) :
    betaAlphaRen g α_ren = 0 := by
  simp [betaAlphaRen_apply, hg]

/-- For `g^2 > 2` and `α_ren > 0`, `β_{α_ren} > 0` (irrelevant cosine perturbation). -/
theorem betaAlphaRen_pos_of_two_lt_sq {g α_ren : ℝ} (hg : 2 < g ^ 2) (hα : 0 < α_ren) :
    0 < betaAlphaRen g α_ren := by
  rw [betaAlphaRen_apply]
  exact mul_pos (by linarith) hα

/-- Sign-change characterization of `β_{α_ren}` for `α_ren > 0` across `g^2 = 2`. -/
theorem betaAlphaRen_sign_iff {g α_ren : ℝ} (hα : 0 < α_ren) :
    (betaAlphaRen g α_ren < 0 ↔ g ^ 2 < 2) ∧
    (betaAlphaRen g α_ren = 0 ↔ g ^ 2 = 2) ∧
    (0 < betaAlphaRen g α_ren ↔ 2 < g ^ 2) := by
  rw [betaAlphaRen_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_neg_iff]
    exact ⟨by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith, fun h ↦ Or.inr ⟨by linarith, hα⟩⟩
  · rw [mul_eq_zero]; simp only [hα.ne', or_false]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [mul_pos_iff]
    exact ⟨by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith, fun h ↦ Or.inl ⟨by linarith, hα⟩⟩

/-- Leading-order sine-Gordon `β`-function dictionary under `g ↦ g / √(4 π)`, mapping
`g^2 = 2` to Coleman's `g^2 = 8 π`. -/
theorem betaAlphaRen_sg_dictionary (g α_ren : ℝ) :
    betaAlphaRen (g / Real.sqrt (4 * Real.pi)) α_ren = -(2 - g ^ 2 / (4 * Real.pi)) * α_ren ∧
    ((g / Real.sqrt (4 * Real.pi)) ^ 2 = 2 ↔ g ^ 2 = 8 * Real.pi) := by
  have hpi : 0 < 4 * Real.pi := by positivity
  have hsq : (g / Real.sqrt (4 * Real.pi)) ^ 2 = g ^ 2 / (4 * Real.pi) := by
    rw [div_pow, Real.sq_sqrt hpi.le]
  refine ⟨by simp only [betaAlphaRen_apply, hsq], ?_⟩
  rw [hsq, div_eq_iff hpi.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Papers.arxiv_2610_12653
