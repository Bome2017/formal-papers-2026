module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, "Spectral
   Numbers in Tate Rabinowitz Floer Homology", arXiv:2609.39951,
   https://arxiv.org/abs/2609.39951, DOI: https://doi.org/10.3842/SIGMA.2026.098. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SymplecticFloer.ConleyZehnder.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2609_39951.TateRabinowitzAction

import Mathlib.Data.Nat.Factorial.Basic

/-!
# The Harmonic Oscillator: Tate Rabinowitz Floer Homology, Spectral Numbers, and Quantized Energies

This module formalizes the single harmonic oscillator on `(ℂ, ω_ℂ)`, its Tate Rabinowitz action
functional `𝔄^E_κ = 𝔄^{μ_E}_κ` on `TateSpace 𝓘(ℝ, ℂ) ℂ`, its product and quotient critical circle
manifolds, the linearized unitary symplectic flow and its Conley–Zehnder index `2ν`, the doubly
infinite chain complex `(C_k, ∂)` and its `ℤ[ℤ]`-module homology `H_*(𝔄^E_κ)`, exactness on
finite-positive-support odd chains, non-exactness of positively bounded infinite-positive-support
odd chains (`H_{2ν+1} ≠ {0}`), vanishing of even-degree kernels and homology (`H_{2ν} = {0}`), the
contrast with rational coefficients, Maslov-shifted spectral numbers and their complete trichotomy,
the `κ`-shift law, and the quantized energy spectrum `(n - 1/2) ħ` (`n ∈ ℕ+`) in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2609_39951.oscillatorTateAction`, `oscillatorProdCriticalEquiv`,
  `IsOscillatorTateCriticalPoint`, `oscillatorTateCriticalEquiv`,
  `oscillatorTateAction_criticalCircle`: Tate Rabinowitz action and critical-circle bijections.
* `Papers.arxiv_2609_39951.oscillatorUnitaryFlowLoop`, `oscillatorLinearizedFlowLoop`,
  `conleyZehnderIndex_oscillatorLinearizedFlowLoop`: linearized flow loop and CZ index `2 ν`.
* `Papers.arxiv_2609_39951.OscillatorChain`, `genMinus`, `genPlus`, `oscillatorBoundary`,
  `OscillatorHomology`, `oscillatorShiftChain`, `oscillatorShiftHomology`,
  `oscillatorHomologyZPow`: chain complex `(C_k, ∂)` and `ℤ[ℤ]`-module homology.
* `Papers.arxiv_2609_39951.mem_range_oscillatorBoundary_of_hasFinitePosSupport`,
  `notMem_range_oscillatorBoundary_of_hasInfinitePosSupport`, `ker_oscillatorBoundary_even_eq_bot`,
  `oscillatorRatBoundary`: homological structure over `ℤ` versus `ℚ`.
* `Papers.arxiv_2609_39951.oscillatorShiftedGenAction`, `oscillatorChainSpectral`,
  `oscillatorSpectralNumber`, `oscillatorSpectralNumber_eq`, `oscillatorSpectralNumber_shift`,
  `HasCircleSpectralNumber`, `IsOscillatorQuantizedEnergy`, `oscillator_quantized_energy_iff`:
  spectral-number trichotomy, `κ`-shift law, and quantized energy spectrum.

## Source correspondence

* `rabquant16.tex`, Introduction (lines 85–110, Theorem A) and
  Section 4 ("The harmonic oscillator", lines 273–698: Lemmas 4.1–4.3, Proposition 4.4, Proof of
  Theorem A, and Remark 4.5).

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Complex Matrix
open scoped Manifold ContDiff Topology DirectSum

namespace Papers.arxiv_2609_39951

/-! ### Critical circles of `𝔄^E_κ` and Conley–Zehnder index -/

/-- Harmonic-oscillator Tate Rabinowitz action `𝔄^E_κ := 𝔄^{μ_E}_κ : TateSpace 𝓘(ℝ, ℂ) ℂ → ℝ`. -/
def oscillatorTateAction (E κ : ℝ) : TateSpace 𝓘(ℝ, ℂ) ℂ → ℝ :=
  tateRabinowitzAction complexLiouvilleForm (planeMomentHamiltonian E) κ

theorem oscillatorTateAction_def (E κ : ℝ) :
    oscillatorTateAction E κ =
      tateRabinowitzAction complexLiouvilleForm (planeMomentHamiltonian E) κ := (rfl)

@[simp, grind =]
theorem oscillatorTateAction_mk (E κ : ℝ) (p q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    oscillatorTateAction E κ (mkTateSpace p q) =
      rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian E) p +
        rabinowitzAction complexLiouvilleForm (planeMomentHamiltonian κ) q := by
  rw [oscillatorTateAction_def, tateRabinowitzAction_mk]

/-- **Natural bijection `ℤ × S¹ × ℤ × S¹ ≃ crit 𝒜^{μ_E} × crit 𝒜^{μ_κ}`** (`E > 0`, `κ > 0`). -/
def oscillatorProdCriticalEquiv {E κ : ℝ} (hE : 0 < E) (hκ : 0 < κ) :
    ℤ × AddCircle (1 : ℝ) × ℤ × AddCircle (1 : ℝ) ≃
      { p : (SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) × (SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) //
        IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian E) p.1 ∧
          IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian κ) p.2 } where
  toFun x := ⟨((targetRotateLoop x.2.1 (planeWindingLoop E x.1), (x.1 : ℝ)),
      (targetRotateLoop x.2.2.2 (planeWindingLoop κ x.2.2.1), (x.2.2.1 : ℝ))),
    ⟨isRabinowitzCriticalPoint_planeWindingLoop hE.le x.1 x.2.1,
      isRabinowitzCriticalPoint_planeWindingLoop hκ.le x.2.2.1 x.2.2.2⟩⟩
  invFun p :=
    let cE := (planeCriticalEquiv hE).symm ⟨p.1.1, p.2.1⟩
    let cκ := (planeCriticalEquiv hκ).symm ⟨p.1.2, p.2.2⟩
    (cE.1, cE.2, cκ.1, cκ.2)
  left_inv := by
    rintro ⟨ν, s, ℓ, r⟩
    have hcE : (⟨(targetRotateLoop s (planeWindingLoop E ν), (ν : ℝ)),
        isRabinowitzCriticalPoint_planeWindingLoop hE.le ν s⟩ :
        { q // IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian E) q }) =
        planeCriticalEquiv hE (ν, s) := Subtype.ext (Prod.ext
      (planeCriticalEquiv_apply_fst hE ν s).symm (planeCriticalEquiv_apply_snd hE ν s).symm)
    have hcκ : (⟨(targetRotateLoop r (planeWindingLoop κ ℓ), (ℓ : ℝ)),
        isRabinowitzCriticalPoint_planeWindingLoop hκ.le ℓ r⟩ :
        { q // IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian κ) q }) =
        planeCriticalEquiv hκ (ℓ, r) := Subtype.ext (Prod.ext
      (planeCriticalEquiv_apply_fst hκ ℓ r).symm (planeCriticalEquiv_apply_snd hκ ℓ r).symm)
    dsimp only; rw [hcE, hcκ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨p₁, p₂⟩, hp₁, hp₂⟩; ext : 1; refine Prod.ext ?_ ?_
    · let cE := (planeCriticalEquiv hE).symm ⟨p₁, hp₁⟩
      exact (Prod.ext (planeCriticalEquiv_apply_fst hE cE.1 cE.2).symm
        (planeCriticalEquiv_apply_snd hE cE.1 cE.2).symm).trans
        (congrArg Subtype.val ((planeCriticalEquiv hE).apply_symm_apply ⟨p₁, hp₁⟩))
    · let cκ := (planeCriticalEquiv hκ).symm ⟨p₂, hp₂⟩
      exact (Prod.ext (planeCriticalEquiv_apply_fst hκ cκ.1 cκ.2).symm
        (planeCriticalEquiv_apply_snd hκ cκ.1 cκ.2).symm).trans
        (congrArg Subtype.val ((planeCriticalEquiv hκ).apply_symm_apply ⟨p₂, hp₂⟩))

@[simp, grind =]
theorem oscillatorProdCriticalEquiv_apply_fst {E κ : ℝ} (hE : 0 < E) (hκ : 0 < κ)
    (ν : ℤ) (s : AddCircle (1 : ℝ)) (ℓ : ℤ) (r : AddCircle (1 : ℝ)) :
    ((oscillatorProdCriticalEquiv hE hκ (ν, s, ℓ, r)).1).1 =
      (targetRotateLoop s (planeWindingLoop E ν), (ν : ℝ)) := (rfl)

@[simp, grind =]
theorem oscillatorProdCriticalEquiv_apply_snd {E κ : ℝ} (hE : 0 < E) (hκ : 0 < κ)
    (ν : ℤ) (s : AddCircle (1 : ℝ)) (ℓ : ℤ) (r : AddCircle (1 : ℝ)) :
    ((oscillatorProdCriticalEquiv hE hκ (ν, s, ℓ, r)).1).2 =
      (targetRotateLoop r (planeWindingLoop κ ℓ), (ℓ : ℝ)) := (rfl)

/-- Coordinate form `(ρ, ν, s, ℓ, r) ↦ (ν, s + ν • ρ, ℓ, r + ρ)` of the diagonal `S¹`-action. -/
def oscillatorDiagCoordAction (ρ : AddCircle (1 : ℝ))
    (x : ℤ × AddCircle (1 : ℝ) × ℤ × AddCircle (1 : ℝ)) :
    ℤ × AddCircle (1 : ℝ) × ℤ × AddCircle (1 : ℝ) :=
  (x.1, x.2.1 + x.1 • ρ, x.2.2.1, x.2.2.2 + ρ)

@[simp, grind =]
theorem oscillatorDiagCoordAction_apply (ρ : AddCircle (1 : ℝ))
    (ν : ℤ) (s : AddCircle (1 : ℝ)) (ℓ : ℤ) (r : AddCircle (1 : ℝ)) :
    oscillatorDiagCoordAction ρ (ν, s, ℓ, r) = (ν, s + ν • ρ, ℓ, r + ρ) := (rfl)

/-- **Diagonal `S¹`-equivariance of `oscillatorProdCriticalEquiv`**. -/
theorem oscillatorProdCriticalEquiv_diagAction {E κ : ℝ} (hE : 0 < E) (hκ : 0 < κ)
    (ρ : AddCircle (1 : ℝ)) (ν : ℤ) (s : AddCircle (1 : ℝ)) (ℓ : ℤ) (r : AddCircle (1 : ℝ)) :
    (oscillatorProdCriticalEquiv hE hκ (oscillatorDiagCoordAction ρ (ν, s, ℓ, r))).1 =
      (reparamPair ρ ((oscillatorProdCriticalEquiv hE hκ (ν, s, ℓ, r)).1.1),
        (targetRotateLoop ρ ((oscillatorProdCriticalEquiv hE hκ (ν, s, ℓ, r)).1.2.1),
          (oscillatorProdCriticalEquiv hE hκ (ν, s, ℓ, r)).1.2.2)) := by
  rw [oscillatorDiagCoordAction_apply]
  exact Prod.ext (by rw [oscillatorProdCriticalEquiv_apply_fst,
      oscillatorProdCriticalEquiv_apply_fst, reparamPair_mk,
      reparamLoop_targetRotateLoop_planeWindingLoop])
    (by rw [oscillatorProdCriticalEquiv_apply_snd, oscillatorProdCriticalEquiv_apply_snd,
      ← targetRotateLoop_add, add_comm r ρ])

/-- Critical-point predicate `x ∈ crit 𝔄^E_κ` on `TateSpace 𝓘(ℝ, ℂ) ℂ`. -/
def IsOscillatorTateCriticalPoint (E κ : ℝ) (x : TateSpace 𝓘(ℝ, ℂ) ℂ) : Prop :=
  ∃ p q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ,
    IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian E) p ∧
      IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian κ) q ∧
      mkTateSpace p q = x

theorem isOscillatorTateCriticalPoint_def (E κ : ℝ) (x : TateSpace 𝓘(ℝ, ℂ) ℂ) :
    IsOscillatorTateCriticalPoint E κ x ↔ ∃ p q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ,
      IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian E) p ∧
        IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian κ) q ∧
        mkTateSpace p q = x := Iff.rfl

@[simp, grind =]
theorem isOscillatorTateCriticalPoint_iff (E κ : ℝ) (x : TateSpace 𝓘(ℝ, ℂ) ℂ) :
    IsOscillatorTateCriticalPoint E κ x ↔ ∃ p q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ,
      IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian E) p ∧
        IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian κ) q ∧
        mkTateSpace p q = x := Iff.rfl

/-- Representative-independent characterization of `IsOscillatorTateCriticalPoint` (`κ > 0`). -/
theorem isOscillatorTateCriticalPoint_mk_iff {E κ : ℝ} (hκ : 0 < κ)
    (p q : SmoothLoopSpace 𝓘(ℝ, ℂ) ℂ × ℝ) :
    IsOscillatorTateCriticalPoint E κ (mkTateSpace p q) ↔
      IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian E) p ∧
        IsRabinowitzCriticalPoint complexSymplecticForm (planeMomentHamiltonian κ) q := by
  refine ⟨?_, fun ⟨hp, hq⟩ ↦ ⟨p, q, hp, hq, rfl⟩⟩
  rintro ⟨p', ⟨w, η⟩, hp', hq', heq⟩
  obtain ⟨r, rfl, rfl⟩ := mkTateSpace_eq_iff.mp heq
  obtain ⟨ℓ, s, rfl, rfl⟩ := (isRabinowitzCriticalPoint_plane_iff hκ w η).mp hq'
  rw [targetRotatePair_mk, ← targetRotateLoop_add]
  exact ⟨hp'.reparamPair r, isRabinowitzCriticalPoint_planeWindingLoop hκ.le ℓ (r + s)⟩

/-- **Quotient critical-manifold bijection `ℤ × ℤ × S¹ ≃ crit 𝔄^E_κ`** (`E > 0`, `κ > 0`). -/
def oscillatorTateCriticalEquiv {E κ : ℝ} (hE : 0 < E) (hκ : 0 < κ) :
    ℤ × ℤ × AddCircle (1 : ℝ) ≃
      { x : TateSpace 𝓘(ℝ, ℂ) ℂ // IsOscillatorTateCriticalPoint E κ x } :=
  Equiv.ofBijective
    (fun c : ℤ × ℤ × AddCircle (1 : ℝ) ↦
      ⟨mkTateSpace (targetRotateLoop c.2.2 (planeWindingLoop E c.1), (c.1 : ℝ))
          (planeWindingLoop κ c.2.1, (c.2.1 : ℝ)),
        ⟨_, _, isRabinowitzCriticalPoint_planeWindingLoop hE.le c.1 c.2.2,
          by simpa only [targetRotateLoop_zero] using
            isRabinowitzCriticalPoint_planeWindingLoop hκ.le c.2.1 0, rfl⟩⟩)
    ⟨by
      rintro ⟨ν₁, ℓ₁, θ₁⟩ ⟨ν₂, ℓ₂, θ₂⟩ heq
      obtain ⟨r, hp, hq⟩ := mkTateSpace_eq_iff.mp (congrArg Subtype.val heq)
      rw [targetRotatePair_mk, ← targetRotateLoop_zero (planeWindingLoop κ ℓ₂)] at hq
      have hℓr := (planeCriticalEquiv hκ).injective (Subtype.ext
        ((Prod.ext (planeCriticalEquiv_apply_fst hκ ℓ₂ 0)
          (planeCriticalEquiv_apply_snd hκ ℓ₂ 0)).trans
          (hq.trans (Prod.ext (planeCriticalEquiv_apply_fst hκ ℓ₁ r).symm
            (planeCriticalEquiv_apply_snd hκ ℓ₁ r).symm))))
      injection hℓr with hℓ hr; subst hℓ; subst hr; rw [reparamPair_zero] at hp
      have hνθ := (planeCriticalEquiv hE).injective (Subtype.ext
        ((Prod.ext (planeCriticalEquiv_apply_fst hE ν₂ θ₂)
          (planeCriticalEquiv_apply_snd hE ν₂ θ₂)).trans
          (hp.trans (Prod.ext (planeCriticalEquiv_apply_fst hE ν₁ θ₁).symm
            (planeCriticalEquiv_apply_snd hE ν₁ θ₁).symm))))
      injection hνθ with hν hθ; subst hν; subst hθ; rfl,
    by
      rintro ⟨x, ⟨⟨v, τ⟩, ⟨w, η⟩, hp, hq, rfl⟩⟩
      obtain ⟨ν, s, rfl, rfl⟩ := (isRabinowitzCriticalPoint_plane_iff hE v τ).mp hp
      obtain ⟨ℓ, r, rfl, rfl⟩ := (isRabinowitzCriticalPoint_plane_iff hκ w η).mp hq
      refine ⟨(ν, ℓ, s - ν • r), Subtype.ext ?_⟩
      have horb := mkTateSpace_reparam_targetRotate (I := 𝓘(ℝ, ℂ)) (M := ℂ) r
        (targetRotateLoop (s - ν • r) (planeWindingLoop E ν), (ν : ℝ))
        (planeWindingLoop κ ℓ, (ℓ : ℝ))
      rw [reparamPair_mk, reparamLoop_targetRotateLoop_planeWindingLoop, sub_add_cancel,
        targetRotatePair_mk] at horb
      exact horb.symm⟩

@[simp, grind =]
theorem oscillatorTateCriticalEquiv_apply_coe {E κ : ℝ} (hE : 0 < E) (hκ : 0 < κ)
    (ν ℓ : ℤ) (θ : AddCircle (1 : ℝ)) :
    (oscillatorTateCriticalEquiv hE hκ (ν, ℓ, θ)).1 =
      mkTateSpace (targetRotateLoop θ (planeWindingLoop E ν), (ν : ℝ))
        (planeWindingLoop κ ℓ, (ℓ : ℝ)) := (rfl)

/-- **Action value on critical circles of `𝔄^E_κ`**: `E * ν + κ * ℓ`. -/
theorem oscillatorTateAction_criticalCircle {E κ : ℝ} (hE : 0 < E) (hκ : 0 < κ)
    (ν ℓ : ℤ) (θ : AddCircle (1 : ℝ)) :
    oscillatorTateAction E κ (oscillatorTateCriticalEquiv hE hκ (ν, ℓ, θ)).1 =
      E * (ν : ℝ) + κ * (ℓ : ℝ) := by
  rw [oscillatorTateCriticalEquiv_apply_coe, oscillatorTateAction_mk,
    rabinowitzAction_targetRotateLoop_planeWindingLoop hE.le,
    rabinowitzAction_planeWindingLoop hκ.le]

/-! ### Linearized Hamiltonian flow loop and Conley–Zehnder index `2ν` -/

/-- Unitary rotation loop `t ↦ e^{2π i ν t} I_1` in `unitaryGroup (Fin 1) ℂ`. -/
def oscillatorUnitaryFlowLoop (ν : ℤ) : Path (1 : Matrix.unitaryGroup (Fin 1) ℂ) 1 where
  toFun t := ⟨(Circle.exp (2 * Real.pi * (ν : ℝ) * (t : ℝ)) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ),
    Unitary.smul_mem_of_mem (Circle.exp _).coe_mem_unitary (one_mem _)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by
    have hexp : (Circle.exp (2 * Real.pi * (ν : ℝ) * ((1 : unitInterval) : ℝ)) : ℂ) = 1 := by
      rw [Set.Icc.coe_one, mul_one, Circle.coe_exp,
        show ((2 * Real.pi * (ν : ℝ) : ℝ) : ℂ) * Complex.I =
          (ν : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    change (Circle.exp (2 * Real.pi * (ν : ℝ) * ((1 : unitInterval) : ℝ)) : ℂ) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
    rw [hexp, one_smul])

@[simp]
theorem coe_oscillatorUnitaryFlowLoop_apply (ν : ℤ) (t : unitInterval) :
    (oscillatorUnitaryFlowLoop ν t : Matrix (Fin 1) (Fin 1) ℂ) =
      (Circle.exp (2 * Real.pi * (ν : ℝ) * (t : ℝ)) : ℂ) • 1 := (rfl)

/-- The `ν`-iterated linearized symplectic flow loop in `TauCeti.GLSymplectic (Fin 1) ℝ`. -/
def oscillatorLinearizedFlowLoop (ν : ℤ) : Path (1 : TauCeti.GLSymplectic (Fin 1) ℝ) 1 :=
  ((oscillatorUnitaryFlowLoop ν).map TauCeti.GLSymplectic.continuous_ofUnitary).cast
    (map_one TauCeti.GLSymplectic.ofUnitary).symm (map_one TauCeti.GLSymplectic.ofUnitary).symm

theorem oscillatorLinearizedFlowLoop_def (ν : ℤ) :
    oscillatorLinearizedFlowLoop ν =
      ((oscillatorUnitaryFlowLoop ν).map TauCeti.GLSymplectic.continuous_ofUnitary).cast
        (map_one TauCeti.GLSymplectic.ofUnitary).symm
        (map_one TauCeti.GLSymplectic.ofUnitary).symm := (rfl)

private theorem oscillatorLinearizedFlowLoop_zero : oscillatorLinearizedFlowLoop 0 = Path.refl 1 :=
  Path.ext (funext fun t ↦ by
    simp only [oscillatorLinearizedFlowLoop_def, Path.cast_coe, Path.map_coe,
      Function.comp_apply, Path.refl_apply]
    rw [show oscillatorUnitaryFlowLoop 0 t = 1 from Subtype.ext (by simp), map_one])

private theorem oscillatorLinearizedFlowLoop_one :
    oscillatorLinearizedFlowLoop 1 = ((TauCeti.GLSymplectic.scalarRotationLoop (Fin 1)).map
      TauCeti.GLSymplectic.continuous_ofUnitary).cast
        (map_one TauCeti.GLSymplectic.ofUnitary).symm
        (map_one TauCeti.GLSymplectic.ofUnitary).symm :=
  Path.ext (funext fun t ↦ by
    simp only [oscillatorLinearizedFlowLoop_def, Path.cast_coe, Path.map_coe, Function.comp_apply]
    exact congrArg TauCeti.GLSymplectic.ofUnitary (Subtype.ext (by simp [mul_one])))

private theorem oscillatorLinearizedFlowLoop_add (a b : ℤ) :
    oscillatorLinearizedFlowLoop (a + b) =
      ((oscillatorLinearizedFlowLoop a).mul (oscillatorLinearizedFlowLoop b)).cast
        (mul_one 1).symm (mul_one 1).symm :=
  Path.ext (funext fun t ↦ by
    simp only [oscillatorLinearizedFlowLoop_def, Path.cast_coe, Path.mul_apply, Path.map_coe,
      Function.comp_apply, ← map_mul]
    refine congrArg TauCeti.GLSymplectic.ofUnitary (Subtype.ext ?_)
    rw [Submonoid.coe_mul, coe_oscillatorUnitaryFlowLoop_apply,
      coe_oscillatorUnitaryFlowLoop_apply, coe_oscillatorUnitaryFlowLoop_apply, smul_mul_smul,
      Matrix.one_mul, ← Circle.coe_mul, ← Circle.exp_add,
      show 2 * Real.pi * ((a + b : ℤ) : ℝ) * (t : ℝ) =
        2 * Real.pi * (a : ℝ) * (t : ℝ) + 2 * Real.pi * (b : ℝ) * (t : ℝ) by push_cast; ring])

/-- **Maslov index of the `ν`-iterated harmonic-oscillator linearized flow**:
`maslovIndex (oscillatorLinearizedFlowLoop ν) = ν`. -/
@[simp]
theorem maslovIndex_oscillatorLinearizedFlowLoop (ν : ℤ) :
    TauCeti.GLSymplectic.maslovIndex (oscillatorLinearizedFlowLoop ν) = ν := by
  have hadd (a b : ℤ) :
      TauCeti.GLSymplectic.maslovIndex (oscillatorLinearizedFlowLoop (a + b)) =
        TauCeti.GLSymplectic.maslovIndex (oscillatorLinearizedFlowLoop a) +
          TauCeti.GLSymplectic.maslovIndex (oscillatorLinearizedFlowLoop b) := by
    have hcz := TauCeti.GLSymplectic.conleyZehnderIndex_loop_mul
      (oscillatorLinearizedFlowLoop a) (oscillatorLinearizedFlowLoop b)
    rw [← TauCeti.GLSymplectic.conleyZehnderIndex_cast _ (mul_one 1).symm (mul_one 1).symm,
      ← oscillatorLinearizedFlowLoop_add,
      TauCeti.GLSymplectic.conleyZehnderIndex_loop_eq_two_mul_maslovIndex,
      TauCeti.GLSymplectic.conleyZehnderIndex_loop_eq_two_mul_maslovIndex] at hcz
    exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
  have h1 : TauCeti.GLSymplectic.maslovIndex (oscillatorLinearizedFlowLoop 1) = 1 := by
    have hcz : TauCeti.GLSymplectic.conleyZehnderIndex (oscillatorLinearizedFlowLoop 1) = 2 := by
      rw [oscillatorLinearizedFlowLoop_one, TauCeti.GLSymplectic.conleyZehnderIndex_cast,
        TauCeti.GLSymplectic.conleyZehnderIndex_scalarRotationLoop]; simp
    rw [TauCeti.GLSymplectic.conleyZehnderIndex_loop_eq_two_mul_maslovIndex] at hcz
    exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
  have h0 : TauCeti.GLSymplectic.maslovIndex (oscillatorLinearizedFlowLoop 0) = 0 := by
    rw [oscillatorLinearizedFlowLoop_zero, TauCeti.GLSymplectic.maslovIndex_refl]
  refine Int.induction_on ν h0 (fun n hn ↦ by rw [hadd, hn, h1]) (fun n hn ↦ ?_)
  have hstep := hadd (-↑n - 1) 1; rw [sub_add_cancel, hn, h1] at hstep; omega

/-- **Conley–Zehnder index of the `ν`-iterated harmonic-oscillator linearized flow**:
`conleyZehnderIndex (oscillatorLinearizedFlowLoop ν) = 2 * ν`. -/
@[simp]
theorem conleyZehnderIndex_oscillatorLinearizedFlowLoop (ν : ℤ) :
    TauCeti.GLSymplectic.conleyZehnderIndex (oscillatorLinearizedFlowLoop ν) = 2 * (ν : ℝ) := by
  rw [TauCeti.GLSymplectic.conleyZehnderIndex_loop_eq_two_mul_maslovIndex,
    maslovIndex_oscillatorLinearizedFlowLoop]

/-- Quarter Conley–Zehnder shift `(ħ / 4) * conleyZehnderIndex` along `(v^ν, ν)` equals
`ν * ħ / 2`. -/
theorem quarter_conleyZehnderIndex_oscillatorLinearizedFlowLoop (ħ : ℝ) (ν : ℤ) :
    ħ / 4 * TauCeti.GLSymplectic.conleyZehnderIndex (oscillatorLinearizedFlowLoop ν) =
      (ν : ℝ) * ħ / 2 := by rw [conleyZehnderIndex_oscillatorLinearizedFlowLoop]; ring

/-! ### Tate Rabinowitz Floer chain complex `(C_k, ∂)` and `ℤ[ℤ]`-module homology -/

/-- The Tate Rabinowitz Floer chain group `C_k(𝔄^E_κ)` of doubly infinite formal integer sums in
degree `k : ℤ`: coordinate `ℓ : ℤ` is the coefficient of `u⁻_{ν - ℓ, ℓ}` when `k = 2 * ν` and of
`u⁺_{ν - ℓ, ℓ}` when `k = 2 * ν + 1`. -/
abbrev OscillatorChain : ℤ → Type := fun _ ↦ ℤ → ℤ

/-- Extensionality of doubly infinite chains in `OscillatorChain k`. -/
@[ext]
theorem OscillatorChain.ext {k : ℤ} {ξ₁ ξ₂ : OscillatorChain k}
    (h : ∀ ℓ : ℤ, ξ₁ ℓ = ξ₂ ℓ) : ξ₁ = ξ₂ := funext h

/-- Single-generator basis vector `u⁻_{ν, ℓ}` in even degree `2 * ν + 2 * ℓ`, supported at `ℓ`. -/
def genMinus (ν ℓ : ℤ) : OscillatorChain (2 * ν + 2 * ℓ) := Pi.single ℓ 1

theorem genMinus_def (ν ℓ : ℤ) : genMinus ν ℓ = (Pi.single ℓ 1 : ℤ → ℤ) := (rfl)

@[simp, grind =]
theorem genMinus_apply (ν ℓ m : ℤ) : genMinus ν ℓ m = (Pi.single ℓ (1 : ℤ) : ℤ → ℤ) m := (rfl)

/-- Single-generator basis vector `u⁺_{ν, ℓ}` in odd degree `2 * ν + 2 * ℓ + 1`, supported at
`ℓ`. -/
def genPlus (ν ℓ : ℤ) : OscillatorChain (2 * ν + 2 * ℓ + 1) := Pi.single ℓ 1

theorem genPlus_def (ν ℓ : ℤ) : genPlus ν ℓ = (Pi.single ℓ 1 : ℤ → ℤ) := (rfl)

@[simp, grind =]
theorem genPlus_apply (ν ℓ m : ℤ) : genPlus ν ℓ m = (Pi.single ℓ (1 : ℤ) : ℤ → ℤ) m := (rfl)

/-- Morse–Bott Tate Rabinowitz Floer boundary `∂ : OscillatorChain k →+ OscillatorChain (k - 1)`:
`(∂ ξ) ℓ = ξ ℓ + (k / 2 - ℓ - 1) * ξ (ℓ + 1)` for even `k`, and `0` for odd `k`. -/
def oscillatorBoundary (k : ℤ) : OscillatorChain k →+ OscillatorChain (k - 1) where
  toFun ξ := if k % 2 = 0 then fun ℓ ↦ ξ ℓ + (k / 2 - ℓ - 1) * ξ (ℓ + 1) else 0
  map_zero' := by ext ℓ; split_ifs <;> simp
  map_add' ξ₁ ξ₂ := by ext ℓ; split_ifs <;> simp; ring

theorem oscillatorBoundary_def (k : ℤ) (ξ : OscillatorChain k) :
    oscillatorBoundary k ξ =
      if k % 2 = 0 then fun ℓ ↦ ξ ℓ + (k / 2 - ℓ - 1) * ξ (ℓ + 1) else 0 := (rfl)

@[simp, grind =]
theorem oscillatorBoundary_even_apply (ν : ℤ) (ξ : OscillatorChain (2 * ν)) (ℓ : ℤ) :
    oscillatorBoundary (2 * ν) ξ ℓ = ξ ℓ + (ν - ℓ - 1) * ξ (ℓ + 1) := by
  rw [oscillatorBoundary_def, ite_eq_left (by omega : (2 * ν) % 2 = 0),
    show (2 * ν) / 2 = ν by omega]

theorem oscillatorBoundary_of_emod_ne_zero {k : ℤ} (hk : k % 2 ≠ 0) :
    oscillatorBoundary k = 0 := by ext ξ ℓ; rw [oscillatorBoundary_def, ite_eq_right hk]; rfl

@[simp]
theorem oscillatorBoundary_odd (ν : ℤ) : oscillatorBoundary (2 * ν + 1) = 0 :=
  oscillatorBoundary_of_emod_ne_zero (by omega)

@[simp]
theorem oscillatorBoundary_two_mul_sub_one (ν : ℤ) : oscillatorBoundary (2 * ν - 1) = 0 :=
  oscillatorBoundary_of_emod_ne_zero (by omega)

/-- **Generator boundary formula**: `∂ u⁻_{ν, ℓ} = u⁺_{ν - 1, ℓ} + ν • u⁺_{ν, ℓ - 1}`. -/
theorem oscillatorBoundary_genMinus (ν ℓ : ℤ) :
    oscillatorBoundary (2 * ν + 2 * ℓ) (genMinus ν ℓ) =
      genPlus (ν - 1) ℓ + ν • genPlus ν (ℓ - 1) := by
  ext m
  rw [show 2 * ν + 2 * ℓ = 2 * (ν + ℓ) by ring, oscillatorBoundary_even_apply, Pi.add_apply,
    Pi.smul_apply, zsmul_eq_mul, genMinus_apply, genMinus_apply, genPlus_apply, genPlus_apply]
  simp only [Pi.single_apply, Int.cast_id]; split_ifs <;> omega

/-- **Generator boundary formula**: `∂ u⁺_{ν, ℓ} = 0`. -/
@[simp]
theorem oscillatorBoundary_genPlus (ν ℓ : ℤ) :
    oscillatorBoundary (2 * ν + 2 * ℓ + 1) (genPlus ν ℓ) = 0 := by
  rw [show 2 * ν + 2 * ℓ + 1 = 2 * (ν + ℓ) + 1 by ring, oscillatorBoundary_odd]; rfl

/-- **Boundary square-zero identity `∂² = 0`**. -/
@[simp]
theorem oscillatorBoundary_comp_oscillatorBoundary (k : ℤ) :
    (oscillatorBoundary (k - 1)).comp (oscillatorBoundary k) = 0 := by
  by_cases hk : k % 2 = 0
  · rw [oscillatorBoundary_of_emod_ne_zero (k := k - 1) (by omega), AddMonoidHom.zero_comp]
  · rw [oscillatorBoundary_of_emod_ne_zero hk, AddMonoidHom.comp_zero]

@[simp]
theorem oscillatorBoundary_oscillatorBoundary (k : ℤ) (ξ : OscillatorChain k) :
    oscillatorBoundary (k - 1) (oscillatorBoundary k ξ) = 0 :=
  DFunLike.congr_fun (oscillatorBoundary_comp_oscillatorBoundary k) ξ

/-- **Double-filtration monotonicity along `∂`** (`E ≥ 0`, `κ ≥ 0`). -/
theorem oscillatorBoundary_genMinus_filtration_le {E κ : ℝ} (hE : 0 ≤ E) (hκ : 0 ≤ κ)
    (ν ℓ m : ℤ) (hm : oscillatorBoundary (2 * ν + 2 * ℓ) (genMinus ν ℓ) m ≠ 0) :
    E * ((ν + ℓ - 1 - m : ℤ) : ℝ) ≤ E * (ν : ℝ) ∧ κ * (m : ℝ) ≤ κ * (ℓ : ℝ) := by
  rw [oscillatorBoundary_genMinus, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
    genPlus_apply, genPlus_apply] at hm
  simp only [Pi.single_apply] at hm
  by_cases hm1 : m = ℓ
  · subst hm1; exact ⟨by push_cast; linarith, le_rfl⟩
  · by_cases hm2 : m = ℓ - 1
    · subst hm2; exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    · exfalso; apply hm; rw [ite_eq_right hm1, ite_eq_right hm2]; ring

/-- Subgroup of Floer cycles `ker ∂_k ≤ OscillatorChain k`. -/
abbrev OscillatorCycles (k : ℤ) : AddSubgroup (OscillatorChain k) := (oscillatorBoundary k).ker

/-- Subgroup of Floer boundaries `(im ∂_{k+1}) ≤ OscillatorCycles k`. -/
abbrev OscillatorBoundaries (k : ℤ) : AddSubgroup (OscillatorCycles k) :=
  ((oscillatorBoundary (k + 1)).range).comap (OscillatorCycles k).subtype

/-- **Tate Rabinowitz Floer homology** `H_k(𝔄^E_κ) = ker ∂_k / im ∂_{k+1}` in degree `k : ℤ`. -/
abbrev OscillatorHomology (k : ℤ) : Type := OscillatorCycles k ⧸ OscillatorBoundaries k

/-- Quotient projection `[ξ] ∈ OscillatorHomology k` from `ξ : OscillatorCycles k`. -/
def oscillatorHomologyMk (k : ℤ) : OscillatorCycles k →+ OscillatorHomology k :=
  QuotientAddGroup.mk' (OscillatorBoundaries k)

theorem oscillatorHomologyMk_surjective (k : ℤ) : Function.Surjective (oscillatorHomologyMk k) :=
  QuotientAddGroup.mk'_surjective (OscillatorBoundaries k)

@[simp]
theorem oscillatorHomologyMk_eq_zero_iff (k : ℤ) (ξ : OscillatorCycles k) :
    oscillatorHomologyMk k ξ = 0 ↔ ξ.1 ∈ (oscillatorBoundary (k + 1)).range :=
  QuotientAddGroup.eq_zero_iff ξ

theorem oscillatorHomologyMk_eq_iff (k : ℤ) (ξ₁ ξ₂ : OscillatorCycles k) :
    oscillatorHomologyMk k ξ₁ = oscillatorHomologyMk k ξ₂ ↔
      ξ₁.1 - ξ₂.1 ∈ (oscillatorBoundary (k + 1)).range := by
  rw [← sub_eq_zero, ← map_sub, oscillatorHomologyMk_eq_zero_iff, AddSubgroup.coe_sub]

/-- Every odd-degree chain in `OscillatorChain (2 * ν + 1)` is a cycle since `∂_{2ν+1} = 0`. -/
def oddCycleOfChain (ν : ℤ) : OscillatorChain (2 * ν + 1) ≃+ OscillatorCycles (2 * ν + 1) where
  toFun ξ := ⟨ξ, by change oscillatorBoundary (2 * ν + 1) ξ = 0; rw [oscillatorBoundary_odd]; rfl⟩
  invFun ξ := ξ.1
  left_inv _ := rfl
  right_inv ξ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

@[simp]
theorem coe_oddCycleOfChain (ν : ℤ) (ξ : OscillatorChain (2 * ν + 1)) :
    (oddCycleOfChain ν ξ).1 = ξ := (rfl)

/-- Degree-equality transport isomorphism on `OscillatorHomology`. -/
def oscillatorHomologyCast {k₁ k₂ : ℤ} (hk : k₁ = k₂) :
    OscillatorHomology k₁ ≃+ OscillatorHomology k₂ := hk ▸ AddEquiv.refl (OscillatorHomology k₁)

@[simp]
theorem oscillatorHomologyCast_refl (k : ℤ) :
    oscillatorHomologyCast (rfl : k = k) = AddEquiv.refl (OscillatorHomology k) := (rfl)

@[simp]
theorem oscillatorHomologyCast_trans {k₁ k₂ k₃ : ℤ} (h₁₂ : k₁ = k₂) (h₂₃ : k₂ = k₃)
    (α : OscillatorHomology k₁) :
    oscillatorHomologyCast h₂₃ (oscillatorHomologyCast h₁₂ α) =
      oscillatorHomologyCast (h₁₂.trans h₂₃) α := by subst h₁₂; subst h₂₃; rfl

private theorem oscillatorHomologyCast_mk {k₁ k₂ : ℤ} (h : k₁ = k₂) (ξ : OscillatorCycles k₁) :
    oscillatorHomologyCast h (oscillatorHomologyMk k₁ ξ) =
      oscillatorHomologyMk k₂ ⟨ξ.1, by subst h; exact ξ.2⟩ := by subst h; rfl

/-- Iterated chain periodicity `𝔘^r : OscillatorChain k ≃+ OscillatorChain (k + 2 * r)`. -/
def oscillatorChainZPow (r k : ℤ) : OscillatorChain k ≃+ OscillatorChain (k + 2 * r) where
  toFun ξ ℓ := ξ (ℓ - r)
  invFun ξ ℓ := ξ (ℓ + r)
  left_inv ξ := funext fun ℓ ↦ by simp
  right_inv ξ := funext fun ℓ ↦ by simp
  map_add' _ _ := rfl

@[simp, grind =]
theorem oscillatorChainZPow_apply (r k : ℤ) (ξ : OscillatorChain k) (ℓ : ℤ) :
    oscillatorChainZPow r k ξ ℓ = ξ (ℓ - r) := (rfl)

/-- Periodicity chain isomorphism `𝔘 : OscillatorChain k ≃+ OscillatorChain (k + 2)`. -/
def oscillatorShiftChain (k : ℤ) : OscillatorChain k ≃+ OscillatorChain (k + 2) :=
  oscillatorChainZPow 1 k

theorem oscillatorShiftChain_def (k : ℤ) : oscillatorShiftChain k = oscillatorChainZPow 1 k := (rfl)

@[simp, grind =]
theorem oscillatorShiftChain_apply (k : ℤ) (ξ : OscillatorChain k) (ℓ : ℤ) :
    oscillatorShiftChain k ξ ℓ = ξ (ℓ - 1) := (rfl)

@[simp]
theorem oscillatorShiftChain_genMinus (ν ℓ : ℤ) :
    oscillatorShiftChain (2 * ν + 2 * ℓ) (genMinus ν ℓ) = genMinus ν (ℓ + 1) := by
  ext m; rw [oscillatorShiftChain_apply, genMinus_apply, genMinus_apply]
  simp only [Pi.single_apply]; split_ifs <;> omega

@[simp]
theorem oscillatorShiftChain_genPlus (ν ℓ : ℤ) :
    oscillatorShiftChain (2 * ν + 2 * ℓ + 1) (genPlus ν ℓ) = genPlus ν (ℓ + 1) := by
  ext m; rw [oscillatorShiftChain_apply, genPlus_apply, genPlus_apply]
  simp only [Pi.single_apply]; split_ifs <;> omega

/-- **Commutation `∂ ∘ 𝔘^r = 𝔘^r ∘ ∂`** for every `r, k : ℤ`. -/
theorem oscillatorBoundary_oscillatorChainZPow (r k : ℤ) (ξ : OscillatorChain k) :
    oscillatorBoundary (k + 2 * r) (oscillatorChainZPow r k ξ) =
      oscillatorChainZPow r (k - 1) (oscillatorBoundary k ξ) := by
  ext ℓ; by_cases hk : k % 2 = 0
  · rw [oscillatorBoundary_def, oscillatorBoundary_def, ite_eq_left (by omega), ite_eq_left hk]
    simp only [oscillatorChainZPow_apply, show (k + 2 * r) / 2 = k / 2 + r by omega,
      show ℓ + 1 - r = ℓ - r + 1 by omega]; ring
  · rw [oscillatorBoundary_of_emod_ne_zero (by omega : (k + 2 * r) % 2 ≠ 0),
      oscillatorBoundary_of_emod_ne_zero hk]; rfl

/-- **Commutation `∂ ∘ 𝔘 = 𝔘 ∘ ∂`** on `OscillatorChain k`. -/
theorem oscillatorBoundary_oscillatorShiftChain (k : ℤ) (ξ : OscillatorChain k) :
    oscillatorBoundary (k + 2) (oscillatorShiftChain k ξ) =
      oscillatorShiftChain (k - 1) (oscillatorBoundary k ξ) := by
  ext ℓ; rw [oscillatorShiftChain_def, oscillatorShiftChain_def, show k + 2 = k + 2 * 1 by omega]
  exact congrFun (oscillatorBoundary_oscillatorChainZPow 1 k ξ) ℓ

private def oscillatorCyclesZPowHom (r k : ℤ) :
    OscillatorCycles k →+ OscillatorCycles (k + 2 * r) where
  toFun ξ := ⟨oscillatorChainZPow r k ξ.1, by
    change oscillatorBoundary (k + 2 * r) (oscillatorChainZPow r k ξ.1) = 0
    have hξ : oscillatorBoundary k ξ.1 = 0 := ξ.2
    rw [oscillatorBoundary_oscillatorChainZPow, hξ, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private theorem oscillatorCyclesZPowHom_mem_boundaries (r k : ℤ)
    {ξ : OscillatorCycles k} (hξ : ξ ∈ OscillatorBoundaries k) :
    oscillatorCyclesZPowHom r k ξ ∈ OscillatorBoundaries (k + 2 * r) := by
  obtain ⟨ζ, hζ⟩ := hξ; refine ⟨oscillatorChainZPow r (k + 1) ζ, ?_⟩
  change oscillatorBoundary (k + 2 * r + 1) (oscillatorChainZPow r (k + 1) ζ) =
    oscillatorChainZPow r k ξ.1
  rw [show k + 2 * r + 1 = (k + 1) + 2 * r by omega, oscillatorBoundary_oscillatorChainZPow]
  exact congrArg (oscillatorChainZPow r _) hζ

private def oscillatorHomologyZPowHom (r k : ℤ) :
    OscillatorHomology k →+ OscillatorHomology (k + 2 * r) :=
  QuotientAddGroup.map (OscillatorBoundaries k) (OscillatorBoundaries (k + 2 * r))
    (oscillatorCyclesZPowHom r k) (fun _ h ↦ oscillatorCyclesZPowHom_mem_boundaries r k h)

/-- **Iterated homology shift `𝔲^r : OscillatorHomology k ≃+ OscillatorHomology (k + 2 * r)`**. -/
def oscillatorHomologyZPow (r k : ℤ) :
    OscillatorHomology k ≃+ OscillatorHomology (k + 2 * r) where
  toFun := oscillatorHomologyZPowHom r k
  invFun α := oscillatorHomologyCast (by omega : (k + 2 * r) + 2 * (-r) = k)
    (oscillatorHomologyZPowHom (-r) (k + 2 * r) α)
  left_inv α := by
    obtain ⟨ξ, rfl⟩ := oscillatorHomologyMk_surjective k α; dsimp only
    change oscillatorHomologyCast _ (oscillatorHomologyMk ((k + 2 * r) + 2 * (-r))
      (oscillatorCyclesZPowHom (-r) (k + 2 * r) (oscillatorCyclesZPowHom r k ξ))) =
      oscillatorHomologyMk k ξ
    rw [oscillatorHomologyCast_mk]
    refine congrArg (oscillatorHomologyMk k) (Subtype.ext (funext fun ℓ ↦ ?_))
    simp only [oscillatorCyclesZPowHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      oscillatorChainZPow_apply]
    exact congrArg ξ.1 (by omega)
  right_inv α := by
    obtain ⟨ξ, rfl⟩ := oscillatorHomologyMk_surjective (k + 2 * r) α; dsimp only
    have hcast_zpow : ∀ {k₁ k₂ : ℤ} (h : k₁ = k₂) (ζ : OscillatorCycles k₁),
        oscillatorHomologyZPowHom r k₂ (oscillatorHomologyCast h (oscillatorHomologyMk k₁ ζ)) =
          oscillatorHomologyMk (k₂ + 2 * r)
            (oscillatorCyclesZPowHom r k₂ ⟨ζ.1, by subst h; exact ζ.2⟩) := by
      rintro k₁ _ rfl _; rfl
    change oscillatorHomologyZPowHom r k (oscillatorHomologyCast _
      (oscillatorHomologyMk ((k + 2 * r) + 2 * (-r))
        (oscillatorCyclesZPowHom (-r) (k + 2 * r) ξ))) = _
    rw [hcast_zpow]
    refine congrArg (oscillatorHomologyMk (k + 2 * r)) (Subtype.ext (funext fun ℓ ↦ ?_))
    simp only [oscillatorCyclesZPowHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      oscillatorChainZPow_apply]
    exact congrArg ξ.1 (by omega)
  map_add' := map_add _

@[simp]
theorem oscillatorHomologyZPow_mk (r k : ℤ) (ξ : OscillatorCycles k) :
    oscillatorHomologyZPow r k (oscillatorHomologyMk k ξ) =
      oscillatorHomologyMk (k + 2 * r) ⟨oscillatorChainZPow r k ξ.1, by
        change oscillatorBoundary (k + 2 * r) (oscillatorChainZPow r k ξ.1) = 0
        have hξ : oscillatorBoundary k ξ.1 = 0 := ξ.2
        rw [oscillatorBoundary_oscillatorChainZPow, hξ, map_zero]⟩ := (rfl)

@[simp]
theorem oscillatorHomologyZPow_zero (k : ℤ) (α : OscillatorHomology k) :
    oscillatorHomologyZPow 0 k α = oscillatorHomologyCast (by omega) α := by
  obtain ⟨ξ, rfl⟩ := oscillatorHomologyMk_surjective k α
  rw [oscillatorHomologyZPow_mk, oscillatorHomologyCast_mk]
  exact congrArg (oscillatorHomologyMk (k + 2 * 0)) (Subtype.ext (funext fun ℓ ↦ by simp))

theorem oscillatorHomologyZPow_add (r₁ r₂ k : ℤ) (α : OscillatorHomology k) :
    oscillatorHomologyZPow (r₁ + r₂) k α =
      oscillatorHomologyCast (by omega)
        (oscillatorHomologyZPow r₁ (k + 2 * r₂) (oscillatorHomologyZPow r₂ k α)) := by
  obtain ⟨ξ, rfl⟩ := oscillatorHomologyMk_surjective k α
  rw [oscillatorHomologyZPow_mk, oscillatorHomologyZPow_mk, oscillatorHomologyZPow_mk,
    oscillatorHomologyCast_mk]
  refine congrArg (oscillatorHomologyMk (k + 2 * (r₁ + r₂))) (Subtype.ext (funext fun ℓ ↦ ?_))
  simp only [oscillatorChainZPow_apply]; exact congrArg ξ.1 (by omega)

/-- **Homology periodicity `𝔲 : OscillatorHomology k ≃+ OscillatorHomology (k + 2)`**. -/
def oscillatorShiftHomology (k : ℤ) : OscillatorHomology k ≃+ OscillatorHomology (k + 2) :=
  (oscillatorHomologyZPow 1 k).trans (oscillatorHomologyCast (by omega))

@[simp]
theorem oscillatorShiftHomology_mk (k : ℤ) (ξ : OscillatorCycles k) :
    oscillatorShiftHomology k (oscillatorHomologyMk k ξ) =
      oscillatorHomologyMk (k + 2) ⟨oscillatorShiftChain k ξ.1, by
        change oscillatorBoundary (k + 2) (oscillatorShiftChain k ξ.1) = 0
        have hξ : oscillatorBoundary k ξ.1 = 0 := ξ.2
        rw [oscillatorBoundary_oscillatorShiftChain, hξ, map_zero]⟩ := by
  dsimp only [oscillatorShiftHomology, AddEquiv.trans_apply]
  rw [oscillatorHomologyZPow_mk, oscillatorHomologyCast_mk]; rfl

/-- Odd-degree periodicity `OscillatorHomology (2 * ν + 1) ≃+ OscillatorHomology (2 * (ν + 1) + 1)`.
-/
def oscillatorShiftHomologyOdd (ν : ℤ) :
    OscillatorHomology (2 * ν + 1) ≃+ OscillatorHomology (2 * (ν + 1) + 1) :=
  (oscillatorShiftHomology (2 * ν + 1)).trans (oscillatorHomologyCast (by omega))

/-- Iterated odd-degree periodicity `OscillatorHomology (2 * ν + 1) ≃+
OscillatorHomology (2 * (ν + r) + 1)`. -/
def oscillatorHomologyZPowOdd (r ν : ℤ) :
    OscillatorHomology (2 * ν + 1) ≃+ OscillatorHomology (2 * (ν + r) + 1) :=
  (oscillatorHomologyZPow r (2 * ν + 1)).trans (oscillatorHomologyCast (by omega))

/-- Degree-`2r` shift endomorphism on `⨁ k : ℤ, OscillatorHomology k`. -/
def oscillatorTotalShift (r : ℤ) :
    (⨁ k : ℤ, OscillatorHomology k) →ₗ[ℤ] (⨁ k : ℤ, OscillatorHomology k) :=
  (DirectSum.toAddMonoid fun k ↦ (DirectSum.of OscillatorHomology (k + 2 * r)).comp
    (oscillatorHomologyZPow r k).toAddMonoidHom).toIntLinearMap

@[simp]
theorem oscillatorTotalShift_of (r k : ℤ) (α : OscillatorHomology k) :
    oscillatorTotalShift r (DirectSum.of OscillatorHomology k α) =
      DirectSum.of OscillatorHomology (k + 2 * r) (oscillatorHomologyZPow r k α) := by
  dsimp only [oscillatorTotalShift, AddMonoidHom.coe_toIntLinearMap]
  rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

private theorem directSum_of_oscillatorHomologyCast {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (α : OscillatorHomology k₁) :
    DirectSum.of OscillatorHomology k₂ (oscillatorHomologyCast h α) =
      DirectSum.of OscillatorHomology k₁ α := by subst h; rfl

@[simp]
theorem oscillatorTotalShift_zero : oscillatorTotalShift 0 = LinearMap.id := by
  apply LinearMap.toAddMonoidHom_injective; refine DirectSum.addHom_ext fun k α ↦ ?_
  change oscillatorTotalShift 0 (DirectSum.of OscillatorHomology k α) =
    DirectSum.of OscillatorHomology k α
  rw [oscillatorTotalShift_of, oscillatorHomologyZPow_zero, directSum_of_oscillatorHomologyCast]

theorem oscillatorTotalShift_add (r₁ r₂ : ℤ) :
    oscillatorTotalShift (r₁ + r₂) = (oscillatorTotalShift r₁).comp (oscillatorTotalShift r₂) := by
  apply LinearMap.toAddMonoidHom_injective; refine DirectSum.addHom_ext fun k α ↦ ?_
  change oscillatorTotalShift (r₁ + r₂) (DirectSum.of OscillatorHomology k α) =
    oscillatorTotalShift r₁ (oscillatorTotalShift r₂ (DirectSum.of OscillatorHomology k α))
  rw [oscillatorTotalShift_of, oscillatorTotalShift_of, oscillatorTotalShift_of,
    oscillatorHomologyZPow_add, directSum_of_oscillatorHomologyCast]

/-- Multiplicative group homomorphism `Multiplicative ℤ →* Module.End ℤ (⨁ k, H_k)`. -/
def oscillatorShiftMonoidHom :
    Multiplicative ℤ →* Module.End ℤ (⨁ k : ℤ, OscillatorHomology k) where
  toFun g := oscillatorTotalShift (Multiplicative.toAdd g)
  map_one' := oscillatorTotalShift_zero
  map_mul' g₁ g₂ := oscillatorTotalShift_add (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂)

private theorem commute_intCastRingHom_end (c : ℤ)
    (f : Module.End ℤ (⨁ k : ℤ, OscillatorHomology k)) :
    Commute (Int.castRingHom (Module.End ℤ (⨁ k : ℤ, OscillatorHomology k)) c) f := by ext x; simp

/-- Group-ring homomorphism `ℤ[ℤ] →+* End_ℤ(⨁ k, H_k)` (`AddMonoidAlgebra ℤ ℤ`). -/
def oscillatorAddGroupRingHom :
    AddMonoidAlgebra ℤ ℤ →+* Module.End ℤ (⨁ k : ℤ, OscillatorHomology k) :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) oscillatorShiftMonoidHom
    (fun c _ ↦ commute_intCastRingHom_end c _)

/-- Group-ring homomorphism `MonoidAlgebra ℤ (Multiplicative ℤ) →+* End_ℤ(⨁ k, H_k)`. -/
def oscillatorGroupRingHom :
    MonoidAlgebra ℤ (Multiplicative ℤ) →+* Module.End ℤ (⨁ k : ℤ, OscillatorHomology k) :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom _) oscillatorShiftMonoidHom
    (fun c _ ↦ commute_intCastRingHom_end c _)

/-- **`ℤ[ℤ]`-module structure (`AddMonoidAlgebra ℤ ℤ`)** on `⨁ k : ℤ, OscillatorHomology k`. -/
instance instModuleAddMonoidAlgebraOscillatorHomology :
    Module (AddMonoidAlgebra ℤ ℤ) (⨁ k : ℤ, OscillatorHomology k) :=
  Module.compHom (⨁ k : ℤ, OscillatorHomology k) oscillatorAddGroupRingHom

/-- **`ℤ[ℤ]`-module structure (`MonoidAlgebra ℤ (Multiplicative ℤ)`)** on
`⨁ k : ℤ, OscillatorHomology k`. -/
instance instModuleMonoidAlgebraOscillatorHomology :
    Module (MonoidAlgebra ℤ (Multiplicative ℤ)) (⨁ k : ℤ, OscillatorHomology k) :=
  Module.compHom (⨁ k : ℤ, OscillatorHomology k) oscillatorGroupRingHom

theorem addMonoidAlgebra_single_smul_of (r c k : ℤ) (α : OscillatorHomology k) :
    (AddMonoidAlgebra.single r c : AddMonoidAlgebra ℤ ℤ) • DirectSum.of OscillatorHomology k α =
      c • DirectSum.of OscillatorHomology (k + 2 * r) (oscillatorHomologyZPow r k α) := by
  change oscillatorAddGroupRingHom (AddMonoidAlgebra.single r c)
    (DirectSum.of OscillatorHomology k α) = _
  rw [oscillatorAddGroupRingHom, AddMonoidAlgebra.liftNCRingHom_single, mul_apply_eq_comp]
  change (Int.castRingHom (Module.End ℤ (⨁ j : ℤ, OscillatorHomology j)) c)
    (oscillatorTotalShift r (DirectSum.of OscillatorHomology k α)) = _
  rw [oscillatorTotalShift_of]; simp

@[simp]
theorem monoidAlgebra_single_smul_of (r c k : ℤ) (α : OscillatorHomology k) :
    (MonoidAlgebra.single (Multiplicative.ofAdd r) c : MonoidAlgebra ℤ (Multiplicative ℤ)) •
        DirectSum.of OscillatorHomology k α =
      c • DirectSum.of OscillatorHomology (k + 2 * r) (oscillatorHomologyZPow r k α) := by
  change oscillatorGroupRingHom (MonoidAlgebra.single (Multiplicative.ofAdd r) c)
    (DirectSum.of OscillatorHomology k α) = _
  rw [oscillatorGroupRingHom, MonoidAlgebra.liftNCRingHom_single, mul_apply_eq_comp]
  change (Int.castRingHom (Module.End ℤ (⨁ j : ℤ, OscillatorHomology j)) c)
    (oscillatorTotalShift r (DirectSum.of OscillatorHomology k α)) = _
  rw [oscillatorTotalShift_of]; simp

/-! ### Support predicates, homological structure over `ℤ`, and comparison with `ℚ` -/

/-- A chain `ξ : ℤ → ℤ` has **finite positive support** if `ξ ℓ = 0` for all large `ℓ`. -/
def HasFinitePosSupport (ξ : ℤ → ℤ) : Prop := ∃ L : ℤ, ∀ ℓ : ℤ, L < ℓ → ξ ℓ = 0

theorem hasFinitePosSupport_def (ξ : ℤ → ℤ) :
    HasFinitePosSupport ξ ↔ ∃ L : ℤ, ∀ ℓ : ℤ, L < ℓ → ξ ℓ = 0 := Iff.rfl

@[simp, grind =]
theorem hasFinitePosSupport_iff (ξ : ℤ → ℤ) :
    HasFinitePosSupport ξ ↔ ∃ L : ℤ, ∀ ℓ : ℤ, L < ℓ → ξ ℓ = 0 := Iff.rfl

/-- A chain `ξ : ℤ → ℤ` has **infinite positive support** if `¬ HasFinitePosSupport ξ`. -/
def HasInfinitePosSupport (ξ : ℤ → ℤ) : Prop := ¬ HasFinitePosSupport ξ

theorem hasInfinitePosSupport_def (ξ : ℤ → ℤ) :
    HasInfinitePosSupport ξ ↔ ¬ HasFinitePosSupport ξ := Iff.rfl

theorem hasInfinitePosSupport_iff (ξ : ℤ → ℤ) :
    HasInfinitePosSupport ξ ↔ ∀ L : ℤ, ∃ ℓ : ℤ, L < ℓ ∧ ξ ℓ ≠ 0 := by
  rw [hasInfinitePosSupport_def, hasFinitePosSupport_def]; push Not; rfl

/-- A chain `ξ : ℤ → ℤ` is **positively bounded** if `|ξ ℓ|` is uniformly bounded for `ℓ ≥ 1`. -/
def IsPositivelyBounded (ξ : ℤ → ℤ) : Prop := ∃ N : ℕ, ∀ ℓ : ℕ, 1 ≤ ℓ → |ξ (ℓ : ℤ)| ≤ (N : ℤ)

theorem isPositivelyBounded_def (ξ : ℤ → ℤ) :
    IsPositivelyBounded ξ ↔ ∃ N : ℕ, ∀ ℓ : ℕ, 1 ≤ ℓ → |ξ (ℓ : ℤ)| ≤ (N : ℤ) := Iff.rfl

theorem isPositivelyBounded_iff_forall_nat (ξ : ℤ → ℤ) :
    IsPositivelyBounded ξ ↔ ∃ N : ℕ, ∀ ℓ : ℕ, |ξ (ℓ : ℤ)| ≤ (N : ℤ) := by
  rw [isPositivelyBounded_def]; refine ⟨?_, fun ⟨N, hN⟩ ↦ ⟨N, fun ℓ _ ↦ hN ℓ⟩⟩
  rintro ⟨N, hN⟩; refine ⟨max N (ξ 0).natAbs, fun ℓ ↦ ?_⟩
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [Int.ofNat_zero, ← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (le_max_right N _)
  · exact (hN ℓ (Nat.pos_of_ne_zero hℓ)).trans (Int.ofNat_le.mpr (le_max_left N _))

private def downwardPrimitiveAux (ν L : ℤ) (η : ℤ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => η (L - (k : ℤ)) - (ν - (L - (k : ℤ)) - 1) * downwardPrimitiveAux ν L η k

/-- **Exactness on finite-positive-support odd chains**: `HasFinitePosSupport η → η ∈ im ∂_{2ν}`. -/
theorem mem_range_oscillatorBoundary_of_hasFinitePosSupport {ν : ℤ}
    {η : OscillatorChain (2 * ν - 1)} (hη : HasFinitePosSupport η) :
    η ∈ (oscillatorBoundary (2 * ν)).range := by
  obtain ⟨L, hL⟩ := hη
  let ξ : OscillatorChain (2 * ν) := fun ℓ ↦
    if ℓ ≤ L then downwardPrimitiveAux ν L η (L + 1 - ℓ).toNat else 0
  refine ⟨ξ, ?_⟩; ext ℓ; rw [oscillatorBoundary_even_apply]
  by_cases hℓ : ℓ ≤ L
  · let k : ℕ := (L - ℓ).toNat
    have hξ1 : ξ ℓ = downwardPrimitiveAux ν L η (k + 1) := by
      dsimp only [ξ]; rw [ite_eq_left hℓ, show (L + 1 - ℓ).toNat = k + 1 by omega]
    have hξ2 : ξ (ℓ + 1) = downwardPrimitiveAux ν L η k := by
      dsimp only [ξ]; split_ifs with hlt
      · rw [show (L + 1 - (ℓ + 1)).toNat = k by omega]
      · rw [show k = 0 by omega]; rfl
    rw [hξ1, hξ2]; dsimp only [downwardPrimitiveAux]; rw [← show ℓ = L - (k : ℤ) by omega]; ring
  · have hξ1 : ξ ℓ = 0 := by dsimp only [ξ]; exact ite_eq_right hℓ
    have hξ2 : ξ (ℓ + 1) = 0 := by dsimp only [ξ]; exact ite_eq_right (by omega)
    rw [hξ1, hξ2, hL ℓ (by omega)]; ring

theorem mem_range_oscillatorBoundary_odd_of_hasFinitePosSupport {ν : ℤ}
    {η : OscillatorChain (2 * ν + 1)} (hη : HasFinitePosSupport η) :
    η ∈ (oscillatorBoundary (2 * ν + 2)).range := by
  rw [show 2 * ν + 2 = 2 * (ν + 1) by ring]
  exact mem_range_oscillatorBoundary_of_hasFinitePosSupport (ν := ν + 1) hη

/-- **Non-exactness of positively bounded infinite-positive-support odd chains**. -/
theorem notMem_range_oscillatorBoundary_of_hasInfinitePosSupport {ν : ℤ}
    {η : OscillatorChain (2 * ν - 1)} (hinf : HasInfinitePosSupport η)
    (hbdd : IsPositivelyBounded η) :
    η ∉ (oscillatorBoundary (2 * ν)).range := by
  rintro ⟨ξ, hξ⟩; obtain ⟨N, hN⟩ := hbdd
  let m₀ : ℤ := max ν 1
  let a : ℕ → ℕ := fun k ↦ (ξ (m₀ + (k : ℤ))).natAbs
  have hrec_nat (k : ℕ) : (k + 1) * a (k + 1) ≤ a k + N := by
    have hpt := congrFun hξ (m₀ + (k : ℤ))
    rw [oscillatorBoundary_even_apply, show m₀ + (k : ℤ) + 1 = m₀ + ((k + 1 : ℕ) : ℤ) by
      push_cast; ring] at hpt
    have hmul_eq : ((m₀ - ν + (k : ℤ) + 1) * ξ (m₀ + ((k + 1 : ℕ) : ℤ))).natAbs =
        (ξ (m₀ + (k : ℤ)) - η (m₀ + (k : ℤ))).natAbs := congrArg Int.natAbs (by linarith)
    have hη_le : (η (m₀ + (k : ℤ))).natAbs ≤ N := by
      have hb := hN (m₀ + (k : ℤ)).toNat (by omega)
      rw [show ((m₀ + (k : ℤ)).toNat : ℤ) = m₀ + (k : ℤ) by omega, ← Int.natCast_natAbs] at hb
      exact Int.ofNat_le.mp hb
    calc (k + 1) * a (k + 1)
        ≤ (m₀ - ν + (k : ℤ) + 1).natAbs * a (k + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = ((m₀ - ν + (k : ℤ) + 1) * ξ (m₀ + ((k + 1 : ℕ) : ℤ))).natAbs := (Int.natAbs_mul _ _).symm
      _ = (ξ (m₀ + (k : ℤ)) - η (m₀ + (k : ℤ))).natAbs := hmul_eq
      _ ≤ a k + (η (m₀ + (k : ℤ))).natAbs := Int.natAbs_sub_le _ _
      _ ≤ a k + N := Nat.add_le_add_left hη_le _
  let k₀ : ℕ := 2 * N + 1
  have hstep_dec (k : ℕ) (hk : k₀ ≤ k) : a (k + 1) ≤ a k - 1 := by
    have hr := hrec_nat k
    have h2 : 2 * a (k + 1) ≤ (k + 1) * a (k + 1) := Nat.mul_le_mul_right _ (by omega : 2 ≤ k + 1)
    by_cases hak : a k ≤ N
    · have hk1 : (k + 1) * a (k + 1) < (k + 1) * 1 := by omega
      have ha0 : a (k + 1) < 1 := Nat.lt_of_mul_lt_mul_left hk1
      omega
    · omega
  have hdecay (d : ℕ) : a (k₀ + d) ≤ a k₀ - d := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hstep_dec (k₀ + d) (by omega)
      rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega]; omega
  have hvanish_a (j : ℕ) : a (k₀ + a k₀ + j) = 0 := by
    have hd := hdecay (a k₀ + j); rw [show k₀ + (a k₀ + j) = k₀ + a k₀ + j by omega] at hd; omega
  let L : ℤ := m₀ + ((k₀ + a k₀ : ℕ) : ℤ)
  have hξ_zero (ℓ : ℤ) (hℓ : L ≤ ℓ) : ξ ℓ = 0 := by
    have ha0 := hvanish_a (ℓ - L).toNat; dsimp only [a] at ha0
    rw [show ℓ = m₀ + ((k₀ + a k₀ + (ℓ - L).toNat : ℕ) : ℤ) by omega]
    exact Int.natAbs_eq_zero.mp ha0
  refine hinf ⟨L, fun ℓ hℓ ↦ ?_⟩
  have hpt := congrFun hξ ℓ
  rw [oscillatorBoundary_even_apply, hξ_zero ℓ (by omega), hξ_zero (ℓ + 1) (by omega)] at hpt
  linarith

theorem notMem_range_oscillatorBoundary_odd_of_hasInfinitePosSupport {ν : ℤ}
    {η : OscillatorChain (2 * ν + 1)} (hinf : HasInfinitePosSupport η)
    (hbdd : IsPositivelyBounded η) :
    η ∉ (oscillatorBoundary (2 * ν + 2)).range := by
  rw [show 2 * ν + 2 = 2 * (ν + 1) by ring]
  exact notMem_range_oscillatorBoundary_of_hasInfinitePosSupport (ν := ν + 1) hinf hbdd

/-- **Nontriviality of odd-degree Tate Rabinowitz Floer homology `H_{2ν+1} ≠ {0}`**. -/
instance instNontrivialOscillatorHomologyOdd (ν : ℤ) :
    Nontrivial (OscillatorHomology (2 * ν + 1)) := by
  let η : OscillatorChain (2 * ν + 1) := fun _ ↦ 1
  have hinf : HasInfinitePosSupport η :=
    (hasInfinitePosSupport_iff η).mpr fun L ↦ ⟨L + 1, by omega, one_ne_zero⟩
  have hbdd : IsPositivelyBounded η := ⟨1, fun _ _ ↦ by simp [η]⟩
  refine ⟨⟨oscillatorHomologyMk (2 * ν + 1) (oddCycleOfChain ν η), 0, ?_⟩⟩
  rw [Ne, oscillatorHomologyMk_eq_zero_iff, show (2 * ν + 1) + 1 = 2 * ν + 2 by ring]
  exact notMem_range_oscillatorBoundary_odd_of_hasInfinitePosSupport hinf hbdd

/-- **Vanishing of even-degree boundary kernels**: `ker(∂ : C_{2ν} → C_{2ν - 1}) = {0}`. -/
theorem ker_oscillatorBoundary_even_eq_bot (ν : ℤ) :
    (oscillatorBoundary (2 * ν)).ker = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]; intro ξ hξ
  have hrec (ℓ : ℤ) : ξ ℓ = (ℓ + 1 - ν) * ξ (ℓ + 1) := by
    have h0 : oscillatorBoundary (2 * ν) ξ ℓ = 0 := congrFun hξ ℓ
    rw [oscillatorBoundary_even_apply] at h0; linarith
  have hneg (d : ℕ) : ξ (ν - 1 - (d : ℤ)) = 0 := by
    induction d with
    | zero => simpa using hrec (ν - 1)
    | succ d ih =>
      have h := hrec (ν - 1 - ((d + 1 : ℕ) : ℤ))
      rw [show ν - 1 - ((d + 1 : ℕ) : ℤ) + 1 = ν - 1 - (d : ℤ) by omega, ih, mul_zero] at h
      exact h
  have hfac (m : ℕ) : ξ ν = (m.factorial : ℤ) * ξ (ν + (m : ℤ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hrec (ν + (m : ℤ))
      rw [show ν + (m : ℤ) + 1 - ν = ((m + 1 : ℕ) : ℤ) by omega,
        show ν + (m : ℤ) + 1 = ν + ((m + 1 : ℕ) : ℤ) by omega] at hstep
      rw [ih, hstep, Nat.factorial_succ]; push_cast; ring
  have hν_zero : ξ ν = 0 := by
    by_contra hne
    let m : ℕ := (ξ ν).natAbs + 1
    have hm_eq := hfac m
    have hξm_ne : ξ (ν + (m : ℤ)) ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero] at hm_eq; exact hm_eq)
    have h1 : 1 ≤ (ξ (ν + (m : ℤ))).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hξm_ne)
    have habs : (ξ ν).natAbs = m.factorial * (ξ (ν + (m : ℤ))).natAbs := by
      have h := congrArg Int.natAbs hm_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    have hge : m ≤ (ξ ν).natAbs := by
      rw [habs]; exact (Nat.self_le_factorial m).trans (Nat.le_mul_of_pos_right _ h1)
    omega
  have hpos (m : ℕ) : ξ (ν + (m : ℤ)) = 0 := by
    have hm_eq := hfac m; rw [hν_zero] at hm_eq
    exact (mul_eq_zero.mp hm_eq.symm).resolve_left
      (Int.ofNat_ne_zero.mpr (Nat.factorial_ne_zero m))
  ext ℓ; by_cases hℓ : ν ≤ ℓ
  · rw [show ℓ = ν + ((ℓ - ν).toNat : ℤ) by omega, hpos]; rfl
  · rw [show ℓ = ν - 1 - ((ν - 1 - ℓ).toNat : ℤ) by omega, hneg]; rfl

/-- **Vanishing of even-degree Tate Rabinowitz Floer homology `H_{2ν} = {0}`**. -/
instance instSubsingletonOscillatorHomologyEven (ν : ℤ) :
    Subsingleton (OscillatorHomology (2 * ν)) := by
  have hsub_cyc : Subsingleton (OscillatorCycles (2 * ν)) := ⟨fun x y ↦ Subtype.ext (by
    have hx : x.1 ∈ (oscillatorBoundary (2 * ν)).ker := x.2
    have hy : y.1 ∈ (oscillatorBoundary (2 * ν)).ker := y.2
    rw [ker_oscillatorBoundary_even_eq_bot, AddSubgroup.mem_bot] at hx hy; rw [hx, hy])⟩
  refine ⟨fun α β ↦ ?_⟩
  obtain ⟨x, rfl⟩ := oscillatorHomologyMk_surjective (2 * ν) α
  obtain ⟨y, rfl⟩ := oscillatorHomologyMk_surjective (2 * ν) β
  exact congrArg (oscillatorHomologyMk (2 * ν)) (Subsingleton.elim x y)

theorem subsingleton_oscillatorHomology_of_even {k : ℤ} (hk : k % 2 = 0) :
    Subsingleton (OscillatorHomology k) :=
  (oscillatorHomologyCast (by omega : 2 * (k / 2) = k)).symm.injective.subsingleton

/-- Rational-coefficient harmonic-oscillator boundary `∂_ℚ : (ℤ → ℚ) →+ (ℤ → ℚ)`. -/
def oscillatorRatBoundary (k : ℤ) : (ℤ → ℚ) →+ (ℤ → ℚ) where
  toFun ξ := if k % 2 = 0 then fun ℓ ↦ ξ ℓ + ((k / 2 - ℓ - 1 : ℤ) : ℚ) * ξ (ℓ + 1) else 0
  map_zero' := by ext ℓ; split_ifs <;> simp
  map_add' ξ₁ ξ₂ := by ext ℓ; split_ifs <;> simp; ring

@[simp]
theorem oscillatorRatBoundary_even_apply (ν : ℤ) (ξ : ℤ → ℚ) (ℓ : ℤ) :
    oscillatorRatBoundary (2 * ν) ξ ℓ = ξ ℓ + ((ν - ℓ - 1 : ℤ) : ℚ) * ξ (ℓ + 1) := by
  dsimp only [oscillatorRatBoundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [ite_eq_left (by omega : (2 * ν) % 2 = 0), show (2 * ν) / 2 = ν by omega]

private theorem rat_neg_succ_mul_inv_factorial (m : ℕ) :
    -((m + 1 : ℕ) : ℚ) * (((m + 1).factorial : ℕ) : ℚ)⁻¹ = -(m.factorial : ℚ)⁻¹ := by
  rw [Nat.factorial_succ]
  have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hf_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast; field_simp [hm_ne, hf_ne]

/-- **Contrast over `ℚ` (even kernel)**: unlike over `ℤ`, `(oscillatorRatBoundary (2 * ν)).ker` is
nontrivial (spanned by `ℓ ↦ 1 / (ℓ - ν)!` for `ℓ ≥ ν`). -/
theorem ker_oscillatorRatBoundary_even_ne_bot (ν : ℤ) :
    (oscillatorRatBoundary (2 * ν)).ker ≠ ⊥ := by
  let ξ : ℤ → ℚ := fun ℓ ↦ if ν ≤ ℓ then ((Nat.factorial (ℓ - ν).toNat : ℚ))⁻¹ else 0
  intro hbot
  have hmem : ξ ∈ (oscillatorRatBoundary (2 * ν)).ker := by
    ext ℓ; rw [oscillatorRatBoundary_even_apply, Pi.zero_apply]; dsimp only [ξ]
    by_cases hℓ : ν ≤ ℓ
    · let m : ℕ := (ℓ - ν).toNat
      rw [ite_eq_left hℓ, ite_eq_left (by omega : ν ≤ ℓ + 1),
        show (ℓ - ν).toNat = m from rfl, show (ℓ + 1 - ν).toNat = m + 1 by omega,
        show ((ν - ℓ - 1 : ℤ) : ℚ) = -((m + 1 : ℕ) : ℚ) by
          exact_mod_cast (by omega : ν - ℓ - 1 = -((m + 1 : ℕ) : ℤ)),
        rat_neg_succ_mul_inv_factorial, add_neg_cancel]
    · rw [ite_eq_right hℓ]
      by_cases hℓ1 : ℓ = ν - 1
      · subst hℓ1; norm_num
      · rw [ite_eq_right (by omega : ¬ ν ≤ ℓ + 1), mul_zero, add_zero]
  rw [hbot, AddSubgroup.mem_bot] at hmem
  have hν := congrFun hmem ν; simp [ξ] at hν

/-- **Contrast over `ℚ` (odd image)**: unlike over `ℤ`, `(oscillatorRatBoundary (2 * ν)).range`
contains a chain `η : ℤ → ℚ` that has infinite positive support (`∀ L, ∃ ℓ > L, η ℓ ≠ 0`) and is
uniformly bounded (`∀ ℓ, |η ℓ| ≤ 1`). -/
theorem exists_ratBoundary_range_infinitePosSupport_bounded (ν : ℤ) :
    ∃ η : ℤ → ℚ, η ∈ (oscillatorRatBoundary (2 * ν)).range ∧
      (∀ L : ℤ, ∃ ℓ : ℤ, L < ℓ ∧ η ℓ ≠ 0) ∧ (∀ ℓ : ℤ, |η ℓ| ≤ 1) := by
  let ξ : ℤ → ℚ := fun ℓ ↦
    if ν ≤ ℓ ∧ (ℓ - ν) % 2 = 0 then ((Nat.factorial (ℓ - ν).toNat : ℚ))⁻¹ else 0
  refine ⟨oscillatorRatBoundary (2 * ν) ξ, ⟨ξ, rfl⟩, ?_, ?_⟩
  · intro L
    refine ⟨ν + ((2 * (max (L + 1 - ν) 0).toNat : ℕ) : ℤ), by omega, ?_⟩
    rw [oscillatorRatBoundary_even_apply]; dsimp only [ξ]
    rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), mul_zero, add_zero]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · intro ℓ
    rw [oscillatorRatBoundary_even_apply]; dsimp only [ξ]
    by_cases hℓ : ν ≤ ℓ
    · let m : ℕ := (ℓ - ν).toNat
      by_cases hpar : (ℓ - ν) % 2 = 0
      · rw [ite_eq_left ⟨hℓ, hpar⟩, ite_eq_right (by omega), mul_zero, add_zero,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos _))
      · rw [ite_eq_right (fun h ↦ hpar h.2), ite_eq_left ⟨by omega, by omega⟩, zero_add,
          show (ℓ + 1 - ν).toNat = m + 1 by omega,
          show ((ν - ℓ - 1 : ℤ) : ℚ) = -((m + 1 : ℕ) : ℚ) by
            exact_mod_cast (by omega : ν - ℓ - 1 = -((m + 1 : ℕ) : ℤ)),
          rat_neg_succ_mul_inv_factorial, abs_neg,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos m))
    · rw [ite_eq_right (by omega)]
      by_cases hℓ1 : ℓ = ν - 1
      · subst hℓ1; norm_num
      · rw [ite_eq_right (by omega), mul_zero, add_zero, abs_zero]; exact zero_le_one

/-! ### Maslov-shifted action, spectral numbers, trichotomy, shift law, and quantized energies -/

/-- Maslov-shifted generator action `𝔄̃^E_κ(u⁺_{ν, ℓ}) = E * ν + κ * ℓ + ν * ħ / 2`. -/
def oscillatorShiftedGenAction (E κ ħ : ℝ) (ν ℓ : ℤ) : ℝ :=
  E * (ν : ℝ) + κ * (ℓ : ℝ) + (ν : ℝ) * ħ / 2

theorem oscillatorShiftedGenAction_def (E κ ħ : ℝ) (ν ℓ : ℤ) :
    oscillatorShiftedGenAction E κ ħ ν ℓ = E * (ν : ℝ) + κ * (ℓ : ℝ) + (ν : ℝ) * ħ / 2 := (rfl)

@[simp, grind =]
theorem oscillatorShiftedGenAction_apply (E κ ħ : ℝ) (ν ℓ : ℤ) :
    oscillatorShiftedGenAction E κ ħ ν ℓ = E * (ν : ℝ) + κ * (ℓ : ℝ) + (ν : ℝ) * ħ / 2 := (rfl)

/-- **Geometric identification of the shifted generator action** for `E > 0` and `κ > 0`:
`𝔄̃^E_κ(u⁺_{ν, ℓ}) = 𝔄^E_κ(u_{ν, ℓ}) + (ħ / 4) * conleyZehnderIndex(Φ_ν)`. -/
theorem oscillatorShiftedGenAction_eq_tateAction_add_quarter_conleyZehnder {E κ : ℝ}
    (hE : 0 < E) (hκ : 0 < κ) (ħ : ℝ) (ν ℓ : ℤ) (θ : AddCircle (1 : ℝ)) :
    oscillatorShiftedGenAction E κ ħ ν ℓ =
      oscillatorTateAction E κ (oscillatorTateCriticalEquiv hE hκ (ν, ℓ, θ)).1 +
        ħ / 4 * TauCeti.GLSymplectic.conleyZehnderIndex (oscillatorLinearizedFlowLoop ν) := by
  rw [oscillatorShiftedGenAction_def, oscillatorTateAction_criticalCircle,
    quarter_conleyZehnderIndex_oscillatorLinearizedFlowLoop]

/-- Degree-`2ν+1` generator action expansion:
`𝔄̃^E_κ(u⁺_{ν - ℓ, ℓ}) = (E + ħ / 2) * ν + (κ - E - ħ / 2) * ℓ`. -/
theorem oscillatorShiftedGenAction_sub (E κ ħ : ℝ) (ν ℓ : ℤ) :
    oscillatorShiftedGenAction E κ ħ (ν - ℓ) ℓ =
      (E + ħ / 2) * (ν : ℝ) + (κ - E - ħ / 2) * (ℓ : ℝ) := by
  rw [oscillatorShiftedGenAction_def]; push_cast; ring

/-- Uniform `κ`-shift of `oscillatorShiftedGenAction` under `ℓ ↦ ℓ + 1`:
`𝔄̃^E_κ(u⁺_{ν, ℓ + 1}) = 𝔄̃^E_κ(u⁺_{ν, ℓ}) + κ`. -/
theorem oscillatorShiftedGenAction_add_one (E κ ħ : ℝ) (ν ℓ : ℤ) :
    oscillatorShiftedGenAction E κ ħ ν (ℓ + 1) = oscillatorShiftedGenAction E κ ħ ν ℓ + κ := by
  rw [oscillatorShiftedGenAction_def, oscillatorShiftedGenAction_def]; push_cast; ring

/-- Chain-level spectral quantity `σ(ξ) = sup { 𝔄̃^E_κ(u⁺_{ν - ℓ, ℓ}) | ξ ℓ ≠ 0 }` for
`ξ ∈ C_{2ν+1}`. -/
def oscillatorChainSpectral (E κ ħ : ℝ) (ν : ℤ) (ξ : OscillatorChain (2 * ν + 1)) : EReal :=
  sSup { (oscillatorShiftedGenAction E κ ħ (ν - ℓ) ℓ : EReal) | (ℓ : ℤ) (_ : ξ ℓ ≠ 0) }

theorem oscillatorChainSpectral_def (E κ ħ : ℝ) (ν : ℤ) (ξ : OscillatorChain (2 * ν + 1)) :
    oscillatorChainSpectral E κ ħ ν ξ =
      sSup { (oscillatorShiftedGenAction E κ ħ (ν - ℓ) ℓ : EReal) | (ℓ : ℤ) (_ : ξ ℓ ≠ 0) } := (rfl)

/-- For a nonvanishing chain `ξ ≠ 0`, `oscillatorChainSpectral E κ ħ ν ξ` lies strictly above `-∞`
(`∈ (-∞, ∞]`). -/
theorem bot_lt_oscillatorChainSpectral (E κ ħ : ℝ) (ν : ℤ)
    {ξ : OscillatorChain (2 * ν + 1)} (hξ : ξ ≠ 0) :
    ⊥ < oscillatorChainSpectral E κ ħ ν ξ := by
  have hex : ∃ ℓ : ℤ, ξ ℓ ≠ 0 := by by_contra hall; push Not at hall; exact hξ (funext hall)
  obtain ⟨ℓ₀, hℓ₀⟩ := hex; rw [oscillatorChainSpectral_def]
  exact (EReal.bot_lt_coe _).trans_le (le_sSup ⟨ℓ₀, hℓ₀, rfl⟩)

/-- **Homology spectral number** `σ(α) = inf { σ(ξ) | [ξ] = α } ∈ [-∞, ∞]` for
`α ∈ OscillatorHomology (2 * ν + 1)`. -/
def oscillatorSpectralNumber (E κ ħ : ℝ) (ν : ℤ) (α : OscillatorHomology (2 * ν + 1)) : EReal :=
  sInf { oscillatorChainSpectral E κ ħ ν ξ.1 |
    (ξ : OscillatorCycles (2 * ν + 1)) (_ : oscillatorHomologyMk (2 * ν + 1) ξ = α) }

theorem oscillatorSpectralNumber_def (E κ ħ : ℝ) (ν : ℤ) (α : OscillatorHomology (2 * ν + 1)) :
    oscillatorSpectralNumber E κ ħ ν α =
      sInf { oscillatorChainSpectral E κ ħ ν ξ.1 |
        (ξ : OscillatorCycles (2 * ν + 1)) (_ : oscillatorHomologyMk (2 * ν + 1) ξ = α) } := (rfl)

/-- Degree-indexed homology spectral number `σ(α) ∈ [-∞, ∞]` for any degree `k : ℤ`. -/
def oscillatorSpectralNumberDeg (E κ ħ : ℝ) {k : ℤ} (α : OscillatorHomology k) : EReal :=
  sInf { sSup { (oscillatorShiftedGenAction E κ ħ (k / 2 - ℓ) ℓ : EReal) |
    (ℓ : ℤ) (_ : ξ.1 ℓ ≠ 0) } | (ξ : OscillatorCycles k) (_ : oscillatorHomologyMk k ξ = α) }

theorem oscillatorSpectralNumberDeg_cast (E κ ħ : ℝ) {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (α : OscillatorHomology k₁) :
    oscillatorSpectralNumberDeg E κ ħ (oscillatorHomologyCast h α) =
      oscillatorSpectralNumberDeg E κ ħ α := by subst h; rfl

@[simp]
theorem oscillatorSpectralNumberDeg_odd (E κ ħ : ℝ) (ν : ℤ)
    (α : OscillatorHomology (2 * ν + 1)) :
    oscillatorSpectralNumberDeg E κ ħ α = oscillatorSpectralNumber E κ ħ ν α := by
  simp only [oscillatorSpectralNumberDeg, oscillatorSpectralNumber, oscillatorChainSpectral,
    show (2 * ν + 1) / 2 = ν by omega]

private theorem ereal_eq_top_of_forall_real_le {x : EReal}
    (h : ∀ M : ℝ, (M : EReal) ≤ x) : x = ⊤ := by
  induction x with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe r => linarith [EReal.coe_le_coe_iff.mp (h (r + 1))]
  | top => rfl

private theorem ereal_eq_bot_of_forall_le_real {x : EReal}
    (h : ∀ M : ℝ, x ≤ (M : EReal)) : x = ⊥ := by
  induction x with
  | bot => rfl
  | coe r => linarith [EReal.coe_le_coe_iff.mp (h (r - 1))]
  | top => exact absurd (h 0) (not_le_of_gt (EReal.coe_lt_top 0))

private theorem hasInfinitePosSupport_of_homologyMk_ne_zero {ν : ℤ}
    {ξ : OscillatorCycles (2 * ν + 1)} {α : OscillatorHomology (2 * ν + 1)}
    (hξ : oscillatorHomologyMk (2 * ν + 1) ξ = α) (hα : α ≠ 0) :
    HasInfinitePosSupport ξ.1 := fun hfin ↦ hα (by
  rw [← hξ, oscillatorHomologyMk_eq_zero_iff, show (2 * ν + 1) + 1 = 2 * ν + 2 by ring]
  exact mem_range_oscillatorBoundary_odd_of_hasFinitePosSupport hfin)

/-- **Spectral-number trichotomy (case `E < κ - ħ / 2`)**: for `0 ≠ α ∈ H_{2ν+1}`, `σ(α) = +∞`. -/
theorem oscillatorSpectralNumber_of_lt {E κ ħ : ℝ} (hlt : E < κ - ħ / 2) (ν : ℤ)
    {α : OscillatorHomology (2 * ν + 1)} (hα : α ≠ 0) :
    oscillatorSpectralNumber E κ ħ ν α = ⊤ := by
  rw [eq_top_iff, oscillatorSpectralNumber_def]; refine le_sInf ?_
  rintro _ ⟨ξ, hξ, rfl⟩; rw [top_le_iff, oscillatorChainSpectral_def]
  refine ereal_eq_top_of_forall_real_le fun M ↦ ?_
  have hc_pos : 0 < κ - E - ħ / 2 := by linarith
  let L : ℤ := ⌈(M - (E + ħ / 2) * (ν : ℝ)) / (κ - E - ħ / 2)⌉
  obtain ⟨ℓ, hLℓ, hξℓ⟩ := (hasInfinitePosSupport_iff ξ.1).mp
    (hasInfinitePosSupport_of_homologyMk_ne_zero hξ hα) L
  have hL_ge : (M - (E + ħ / 2) * (ν : ℝ)) / (κ - E - ħ / 2) ≤ (ℓ : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast hLℓ.le)
  have hval_ge : M ≤ oscillatorShiftedGenAction E κ ħ (ν - ℓ) ℓ := by
    rw [oscillatorShiftedGenAction_sub]; linarith [(div_le_iff₀ hc_pos).mp hL_ge]
  exact (EReal.coe_le_coe_iff.mpr hval_ge).trans (le_sSup ⟨ℓ, hξℓ, rfl⟩)

/-- **Spectral-number trichotomy (balanced case `E = κ - ħ / 2`)**: for `0 ≠ α ∈ H_{2ν+1}`,
`σ(α) = (E + ħ / 2) * ν`. -/
theorem oscillatorSpectralNumber_of_eq {E κ ħ : ℝ} (heq : E = κ - ħ / 2) (ν : ℤ)
    {α : OscillatorHomology (2 * ν + 1)} (hα : α ≠ 0) :
    oscillatorSpectralNumber E κ ħ ν α = (((E + ħ / 2) * (ν : ℝ) : ℝ) : EReal) := by
  have hc0 : κ - E - ħ / 2 = 0 := by linarith
  have hchain_eq {ξ : OscillatorCycles (2 * ν + 1)}
      (hξ : oscillatorHomologyMk (2 * ν + 1) ξ = α) :
      oscillatorChainSpectral E κ ħ ν ξ.1 = (((E + ħ / 2) * (ν : ℝ) : ℝ) : EReal) := by
    obtain ⟨ℓ₀, _, hℓ₀⟩ := (hasInfinitePosSupport_iff ξ.1).mp
      (hasInfinitePosSupport_of_homologyMk_ne_zero hξ hα) 0
    apply le_antisymm
    · rw [oscillatorChainSpectral_def]; refine sSup_le ?_
      rintro _ ⟨ℓ, _, rfl⟩; rw [oscillatorShiftedGenAction_sub, hc0, zero_mul, add_zero]
    · rw [oscillatorChainSpectral_def,
        ← show oscillatorShiftedGenAction E κ ħ (ν - ℓ₀) ℓ₀ = (E + ħ / 2) * (ν : ℝ) by
          rw [oscillatorShiftedGenAction_sub, hc0, zero_mul, add_zero]]
      exact le_sSup ⟨ℓ₀, hℓ₀, rfl⟩
  obtain ⟨ξ₀, hξ₀⟩ := oscillatorHomologyMk_surjective (2 * ν + 1) α
  apply le_antisymm
  · rw [← hchain_eq hξ₀, oscillatorSpectralNumber_def]; exact sInf_le ⟨ξ₀, hξ₀, rfl⟩
  · rw [oscillatorSpectralNumber_def]; refine le_sInf ?_
    rintro _ ⟨ξ, hξ, rfl⟩; rw [hchain_eq hξ]

/-- **Spectral-number trichotomy (case `E > κ - ħ / 2`)**: for every `α ∈ H_{2ν+1}`, `σ(α) = -∞`. -/
theorem oscillatorSpectralNumber_of_gt {E κ ħ : ℝ} (hgt : κ - ħ / 2 < E) (ν : ℤ)
    (α : OscillatorHomology (2 * ν + 1)) :
    oscillatorSpectralNumber E κ ħ ν α = ⊥ := by
  obtain ⟨ξ, hξ⟩ := oscillatorHomologyMk_surjective (2 * ν + 1) α
  have hc_neg : κ - E - ħ / 2 < 0 := by linarith
  have htrunc_le (L : ℤ) :
      oscillatorSpectralNumber E κ ħ ν α ≤
        (((E + ħ / 2) * (ν : ℝ) + (κ - E - ħ / 2) * (L : ℝ) : ℝ) : EReal) := by
    let ξL : OscillatorChain (2 * ν + 1) := fun ℓ ↦ if L ≤ ℓ then ξ.1 ℓ else 0
    have hdiff_fin : HasFinitePosSupport (ξ.1 - ξL) := ⟨L, fun ℓ hℓ ↦ by
      dsimp only [Pi.sub_apply, ξL]; rw [ite_eq_left hℓ.le, sub_self]⟩
    have hrep : oscillatorHomologyMk (2 * ν + 1) (oddCycleOfChain ν ξL) = α := by
      rw [← hξ]; symm
      rw [oscillatorHomologyMk_eq_iff, coe_oddCycleOfChain,
        show (2 * ν + 1) + 1 = 2 * ν + 2 by ring]
      exact mem_range_oscillatorBoundary_odd_of_hasFinitePosSupport hdiff_fin
    have hsup_le : oscillatorChainSpectral E κ ħ ν ξL ≤
        (((E + ħ / 2) * (ν : ℝ) + (κ - E - ħ / 2) * (L : ℝ) : ℝ) : EReal) := by
      rw [oscillatorChainSpectral_def]; refine sSup_le ?_
      rintro _ ⟨ℓ, hℓ_ne, rfl⟩
      have hLℓ : L ≤ ℓ := by by_contra hnot; apply hℓ_ne; dsimp only [ξL]; exact ite_eq_right hnot
      have hreal_le : oscillatorShiftedGenAction E κ ħ (ν - ℓ) ℓ ≤
          (E + ħ / 2) * (ν : ℝ) + (κ - E - ħ / 2) * (L : ℝ) := by
        rw [oscillatorShiftedGenAction_sub]
        have hLℓ_real : (L : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hLℓ
        nlinarith
      exact EReal.coe_le_coe_iff.mpr hreal_le
    have hmem : oscillatorChainSpectral E κ ħ ν ξL ∈
        { oscillatorChainSpectral E κ ħ ν ζ.1 |
          (ζ : OscillatorCycles (2 * ν + 1)) (_ : oscillatorHomologyMk (2 * ν + 1) ζ = α) } :=
      ⟨oddCycleOfChain ν ξL, hrep, rfl⟩
    rw [oscillatorSpectralNumber_def]; exact (sInf_le hmem).trans hsup_le
  refine ereal_eq_bot_of_forall_le_real fun M ↦ ?_
  have hpos_c : 0 < E + ħ / 2 - κ := by linarith
  let L : ℤ := ⌈((E + ħ / 2) * (ν : ℝ) - M) / (E + ħ / 2 - κ)⌉
  have hceil : ((E + ħ / 2) * (ν : ℝ) - M) / (E + ħ / 2 - κ) ≤ (L : ℝ) := Int.le_ceil _
  have hM : (E + ħ / 2) * (ν : ℝ) + (κ - E - ħ / 2) * (L : ℝ) ≤ M := by
    linarith [(div_le_iff₀ hpos_c).mp hceil]
  exact (htrunc_le L).trans (EReal.coe_le_coe_iff.mpr hM)

/-- **Complete spectral-number formula** for every `0 ≠ α ∈ H_{2ν+1}`:
`+∞` when `E < κ - ħ / 2`, `(E + ħ / 2) * ν` when `E = κ - ħ / 2`, and `-∞` when `E > κ - ħ / 2`. -/
theorem oscillatorSpectralNumber_eq (E κ ħ : ℝ) (ν : ℤ)
    {α : OscillatorHomology (2 * ν + 1)} (hα : α ≠ 0) :
    oscillatorSpectralNumber E κ ħ ν α =
      if E < κ - ħ / 2 then ⊤
      else if E = κ - ħ / 2 then (((E + ħ / 2) * (ν : ℝ) : ℝ) : EReal)
      else ⊥ := by
  split_ifs with hlt heq
  · exact oscillatorSpectralNumber_of_lt hlt ν hα
  · exact oscillatorSpectralNumber_of_eq heq ν hα
  · exact oscillatorSpectralNumber_of_gt (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)) ν α

/-- **Finiteness criterion for `oscillatorSpectralNumber`**: for `0 ≠ α ∈ H_{2ν+1}`, `σ(α)` is a
finite real number (`≠ ⊤` and `≠ ⊥`) if and only if `E = κ - ħ / 2`. -/
theorem oscillatorSpectralNumber_isFinite_iff (E κ ħ : ℝ) (ν : ℤ)
    {α : OscillatorHomology (2 * ν + 1)} (hα : α ≠ 0) :
    (oscillatorSpectralNumber E κ ħ ν α ≠ ⊤ ∧ oscillatorSpectralNumber E κ ħ ν α ≠ ⊥) ↔
      E = κ - ħ / 2 := by
  refine ⟨fun ⟨hntop, hnbot⟩ ↦ ?_, fun heq ↦ ?_⟩
  · rcases lt_trichotomy E (κ - ħ / 2) with hlt | heq | hgt
    · exact absurd (oscillatorSpectralNumber_of_lt hlt ν hα) hntop
    · exact heq
    · exact absurd (oscillatorSpectralNumber_of_gt hgt ν α) hnbot
  · rw [oscillatorSpectralNumber_of_eq heq ν hα]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- **Spectral-number shift law `σ(𝔲 α) = σ(α) + κ`** in odd degree `2 * ν + 1` (`α ≠ 0`). -/
theorem oscillatorSpectralNumber_shift (E κ ħ : ℝ) (ν : ℤ)
    {α : OscillatorHomology (2 * ν + 1)} (hα : α ≠ 0) :
    oscillatorSpectralNumber E κ ħ (ν + 1) (oscillatorShiftHomologyOdd ν α) =
      oscillatorSpectralNumber E κ ħ ν α + (κ : EReal) := by
  have hα' : oscillatorShiftHomologyOdd ν α ≠ 0 :=
    (map_ne_zero_iff (oscillatorShiftHomologyOdd ν) (AddEquiv.injective _)).mpr hα
  rcases lt_trichotomy E (κ - ħ / 2) with hlt | heq | hgt
  · rw [oscillatorSpectralNumber_of_lt hlt (ν + 1) hα',
      oscillatorSpectralNumber_of_lt hlt ν hα, EReal.top_add_coe]
  · rw [oscillatorSpectralNumber_of_eq heq (ν + 1) hα',
      oscillatorSpectralNumber_of_eq heq ν hα, ← EReal.coe_add]; congr 1; push_cast; linarith
  · rw [oscillatorSpectralNumber_of_gt hgt (ν + 1) _,
      oscillatorSpectralNumber_of_gt hgt ν α, EReal.bot_add]

private theorem exists_odd_of_ne_zero {k : ℤ} {α : OscillatorHomology k} (hα : α ≠ 0) :
    ∃ ν : ℤ, k = 2 * ν + 1 := by
  by_cases hk : k % 2 = 0
  · exact absurd (@Subsingleton.elim _ (subsingleton_oscillatorHomology_of_even hk) α 0) hα
  · exact ⟨k / 2, by omega⟩

/-- **Iterated `ℤ`-action shift law `σ(𝔲^r α) = σ(α) + r * κ`** for every `r, k : ℤ` and
`0 ≠ α ∈ H_k`. -/
theorem oscillatorSpectralNumberDeg_zpow (E κ ħ : ℝ) (r : ℤ) {k : ℤ}
    {α : OscillatorHomology k} (hα : α ≠ 0) :
    oscillatorSpectralNumberDeg E κ ħ (oscillatorHomologyZPow r k α) =
      oscillatorSpectralNumberDeg E κ ħ α + (((r : ℝ) * κ : ℝ) : EReal) := by
  obtain ⟨ν, rfl⟩ := exists_odd_of_ne_zero hα
  let αr : OscillatorHomology (2 * (ν + r) + 1) :=
    oscillatorHomologyCast (by omega : (2 * ν + 1) + 2 * r = 2 * (ν + r) + 1)
      (oscillatorHomologyZPow r (2 * ν + 1) α)
  have hαr_ne : αr ≠ 0 := (map_ne_zero_iff _ (AddEquiv.injective _)).mpr
    ((map_ne_zero_iff _ (AddEquiv.injective _)).mpr hα)
  have hlhs : oscillatorSpectralNumberDeg E κ ħ (oscillatorHomologyZPow r (2 * ν + 1) α) =
      oscillatorSpectralNumber E κ ħ (ν + r) αr := by
    dsimp only [αr]; rw [← oscillatorSpectralNumberDeg_odd, oscillatorSpectralNumberDeg_cast]
  rw [hlhs, oscillatorSpectralNumberDeg_odd]
  rcases lt_trichotomy E (κ - ħ / 2) with hlt | heq | hgt
  · rw [oscillatorSpectralNumber_of_lt hlt (ν + r) hαr_ne,
      oscillatorSpectralNumber_of_lt hlt ν hα, EReal.top_add_coe]
  · rw [oscillatorSpectralNumber_of_eq heq (ν + r) hαr_ne,
      oscillatorSpectralNumber_of_eq heq ν hα, ← EReal.coe_add]
    congr 1; rw [show E + ħ / 2 = κ by linarith]; push_cast; ring
  · rw [oscillatorSpectralNumber_of_gt hgt (ν + r) αr,
      oscillatorSpectralNumber_of_gt hgt ν α, EReal.bot_add]

/-- **Degree-uniform shift law `σ(𝔲 α) = σ(α) + κ`** for every `k : ℤ` and `0 ≠ α ∈ H_k`. -/
theorem oscillatorSpectralNumberDeg_shift (E κ ħ : ℝ) {k : ℤ}
    {α : OscillatorHomology k} (hα : α ≠ 0) :
    oscillatorSpectralNumberDeg E κ ħ (oscillatorShiftHomology k α) =
      oscillatorSpectralNumberDeg E κ ħ α + (κ : EReal) := by
  dsimp only [oscillatorShiftHomology, AddEquiv.trans_apply]
  rw [oscillatorSpectralNumberDeg_cast, oscillatorSpectralNumberDeg_zpow E κ ħ 1 hα,
    Int.cast_one, one_mul]

/-- Predicate that the `ℤ[ℤ]`-equivalence class (`𝔲`-orbit) of a nonvanishing homology class
`α ∈ OscillatorHomology k` admits a well-defined circle-valued spectral number in
`AddCircle ħ = ℝ / ħℤ`. -/
def HasCircleSpectralNumber (E κ ħ : ℝ) {k : ℤ} (α : OscillatorHomology k) : Prop :=
  α ≠ 0 ∧ ∃ s : AddCircle ħ, ∀ r : ℤ, ∃ v : ℝ,
    oscillatorSpectralNumberDeg E κ ħ (oscillatorHomologyZPow r k α) = (v : EReal) ∧
      (v : AddCircle ħ) = s

theorem hasCircleSpectralNumber_def (E κ ħ : ℝ) {k : ℤ} (α : OscillatorHomology k) :
    HasCircleSpectralNumber E κ ħ α ↔
      α ≠ 0 ∧ ∃ s : AddCircle ħ, ∀ r : ℤ, ∃ v : ℝ,
        oscillatorSpectralNumberDeg E κ ħ (oscillatorHomologyZPow r k α) = (v : EReal) ∧
          (v : AddCircle ħ) = s := Iff.rfl

/-- Even-degree homology `H_{2ν} = {0}` carries no circle-valued spectral numbers. -/
theorem not_hasCircleSpectralNumber_even (E κ ħ : ℝ) (ν : ℤ) (α : OscillatorHomology (2 * ν)) :
    ¬ HasCircleSpectralNumber E κ ħ α := fun h ↦ h.1 (Subsingleton.elim α 0)

/-- Exact algebraic characterization of `HasCircleSpectralNumber`: `α ∈ H_k` admits a circle-valued
spectral number in `ℝ / ħℤ` along its `𝔲`-orbit iff `α ≠ 0`, `E = κ - ħ / 2`, and `κ ∈ ħℤ`. -/
theorem hasCircleSpectralNumber_iff (E κ ħ : ℝ) {k : ℤ} (α : OscillatorHomology k) :
    HasCircleSpectralNumber E κ ħ α ↔
      α ≠ 0 ∧ E = κ - ħ / 2 ∧ ∃ m : ℤ, κ = (m : ℝ) * ħ := by
  constructor
  · rintro ⟨hα, s, hs⟩
    obtain ⟨ν, rfl⟩ := exists_odd_of_ne_zero hα
    obtain ⟨v₀, hv₀, hv₀s⟩ := hs 0; obtain ⟨v₁, hv₁, hv₁s⟩ := hs 1
    have h0_eq : oscillatorSpectralNumberDeg E κ ħ α = (v₀ : EReal) := by
      rwa [oscillatorHomologyZPow_zero, oscillatorSpectralNumberDeg_cast] at hv₀
    have hE_eq : E = κ - ħ / 2 := by
      refine (oscillatorSpectralNumber_isFinite_iff E κ ħ ν hα).mp ?_
      rw [← oscillatorSpectralNumberDeg_odd, h0_eq]
      exact ⟨EReal.coe_ne_top v₀, EReal.coe_ne_bot v₀⟩
    have hv₁_eq : v₁ = v₀ + κ := by
      have hsh := oscillatorSpectralNumberDeg_zpow E κ ħ 1 hα
      rw [hv₁, h0_eq, Int.cast_one, one_mul, ← EReal.coe_add] at hsh
      exact EReal.coe_eq_coe_iff.mp hsh
    have hκ_circle : (κ : AddCircle ħ) = 0 := by
      have heq_s : ((v₀ + κ : ℝ) : AddCircle ħ) = (v₀ : AddCircle ħ) := by rw [← hv₁_eq, hv₁s, hv₀s]
      rw [QuotientAddGroup.mk_add] at heq_s
      exact add_left_cancel (heq_s.trans (add_zero _).symm)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_zero_iff κ).mp hκ_circle)
    rw [zsmul_eq_mul] at hm; exact ⟨hα, hE_eq, m, hm.symm⟩
  · rintro ⟨hα, hE_eq, m, hm⟩
    obtain ⟨ν, rfl⟩ := exists_odd_of_ne_zero hα
    refine ⟨hα, (((E + ħ / 2) * (ν : ℝ) : ℝ) : AddCircle ħ), fun r ↦
      ⟨(E + ħ / 2) * (ν : ℝ) + (r : ℝ) * κ, ?_, ?_⟩⟩
    · rw [oscillatorSpectralNumberDeg_zpow E κ ħ r hα, oscillatorSpectralNumberDeg_odd,
        oscillatorSpectralNumber_of_eq hE_eq ν hα, ← EReal.coe_add]
    · rw [QuotientAddGroup.mk_add]
      have hrκ : (((r : ℝ) * κ : ℝ) : AddCircle ħ) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
        exact ⟨r * m, by rw [zsmul_eq_mul, hm]; push_cast; ring⟩
      rw [hrκ, add_zero]

/-- **Tate Rabinowitz quantized energy value** for the single harmonic oscillator at Planck
constant `ħ`: a positive energy `E > 0` for which there exist `κ > 0` and a nonvanishing homology
class `α ∈ H_k(𝔄^E_κ)` whose `ℤ[ℤ]`-orbit carries a well-defined spectral number in `ℝ / ħℤ`. -/
def IsOscillatorQuantizedEnergy (ħ E : ℝ) : Prop :=
  0 < E ∧ ∃ κ > 0, ∃ (k : ℤ) (α : OscillatorHomology k), HasCircleSpectralNumber E κ ħ α

theorem isOscillatorQuantizedEnergy_def (ħ E : ℝ) :
    IsOscillatorQuantizedEnergy ħ E ↔
      0 < E ∧ ∃ κ > 0, ∃ (k : ℤ) (α : OscillatorHomology k), HasCircleSpectralNumber E κ ħ α :=
  Iff.rfl

@[simp, grind =]
theorem isOscillatorQuantizedEnergy_iff (ħ E : ℝ) :
    IsOscillatorQuantizedEnergy ħ E ↔
      0 < E ∧ ∃ κ > 0, ∃ (k : ℤ) (α : OscillatorHomology k), HasCircleSpectralNumber E κ ħ α :=
  Iff.rfl

/-- For `ħ > 0`, positivity `0 < E` is automatic from `κ > 0` and `HasCircleSpectralNumber`, and
existence for one nonzero class is equivalent to holding for every nonzero homology class. -/
theorem isOscillatorQuantizedEnergy_iff_forall {ħ : ℝ} (hħ : 0 < ħ) (E : ℝ) :
    IsOscillatorQuantizedEnergy ħ E ↔
      ∃ κ > 0, (∃ k : ℤ, Nontrivial (OscillatorHomology k)) ∧
        ∀ (k : ℤ) (α : OscillatorHomology k), α ≠ 0 → HasCircleSpectralNumber E κ ħ α := by
  constructor
  · rintro ⟨_, κ, hκ, k₀, α₀, hα₀⟩
    obtain ⟨_, hE_eq, m, hm⟩ := (hasCircleSpectralNumber_iff E κ ħ α₀).mp hα₀
    refine ⟨κ, hκ, ⟨1, by simpa using instNontrivialOscillatorHomologyOdd 0⟩,
      fun k α hα ↦ (hasCircleSpectralNumber_iff E κ ħ α).mpr ⟨hα, hE_eq, m, hm⟩⟩
  · rintro ⟨κ, hκ, _, hall⟩
    obtain ⟨α₁, hα₁⟩ := exists_ne (0 : OscillatorHomology (2 * (0 : ℤ) + 1))
    have hc := hall (2 * 0 + 1) α₁ hα₁
    obtain ⟨_, hE_eq, m, hm⟩ := (hasCircleSpectralNumber_iff E κ ħ α₁).mp hc
    have h0 : (0 : ℤ) < m := by exact_mod_cast (pos_of_mul_pos_left (hm ▸ hκ) hħ.le : (0 : ℝ) < m)
    have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    exact ⟨by nlinarith, κ, hκ, 2 * 0 + 1, α₁, hc⟩

/-- **Tate Rabinowitz quantized energy spectrum of the harmonic oscillator**: for every `ħ > 0`,
the Tate Rabinowitz quantized energy values of the single harmonic oscillator are precisely
`(n - 1 / 2) * ħ` for positive integers `n : ℕ+`, recovering the quantum-mechanical eigenvalues of
the harmonic-oscillator Schrödinger operator. -/
theorem oscillator_quantized_energy_iff {ħ : ℝ} (hħ : 0 < ħ) (E : ℝ) :
    IsOscillatorQuantizedEnergy ħ E ↔ ∃ n : ℕ+, E = ((n : ℝ) - 1 / 2) * ħ := by
  constructor
  · rintro ⟨_, κ, hκ, k, α, hα⟩
    obtain ⟨_, hE_eq, m, hm⟩ := (hasCircleSpectralNumber_iff E κ ħ α).mp hα
    have hm_pos_int : 0 < m := by
      exact_mod_cast (pos_of_mul_pos_left (hm ▸ hκ) hħ.le : (0 : ℝ) < (m : ℝ))
    let n : ℕ+ := ⟨m.toNat, by omega⟩
    have hn_coe : ((n : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hm_pos_int.le : ((n : ℕ) : ℤ) = m)
    exact ⟨n, by rw [hn_coe, hE_eq, hm]; ring⟩
  · rintro ⟨n, rfl⟩
    have hn_ge : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.one_le_cast.mpr n.pos
    let κ : ℝ := ((n : ℕ) : ℝ) * ħ
    obtain ⟨α, hα⟩ := exists_ne (0 : OscillatorHomology (2 * (0 : ℤ) + 1))
    refine ⟨by nlinarith, κ, mul_pos (by linarith) hħ, 2 * 0 + 1, α,
      (hasCircleSpectralNumber_iff _ κ ħ α).mpr ⟨hα, by dsimp only [κ]; ring,
        (n : ℕ), by dsimp only [κ]; push_cast; rfl⟩⟩

/-- Set formulation of the harmonic-oscillator quantized energy spectrum:
`{ E : ℝ | IsOscillatorQuantizedEnergy ħ E } = { (n - 1 / 2) * ħ | n : ℕ+ }`. -/
theorem setOf_isOscillatorQuantizedEnergy {ħ : ℝ} (hħ : 0 < ħ) :
    { E : ℝ | IsOscillatorQuantizedEnergy ħ E } =
      Set.range fun n : ℕ+ ↦ ((n : ℝ) - 1 / 2) * ħ := by
  ext E; rw [Set.mem_ofPred_eq, oscillator_quantized_energy_iff hħ, Set.mem_range]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩

end Papers.arxiv_2609_39951
