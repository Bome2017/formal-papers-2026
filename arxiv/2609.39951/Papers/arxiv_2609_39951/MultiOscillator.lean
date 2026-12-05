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

public import Papers.arxiv_2609_39951.HarmonicOscillator
public import Papers.arxiv_2609_39951.IteratedTateAction
public import Papers.arxiv_2609_39951.MultiOscillatorSpectral

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Oscillator Smooth-to-Floer Synthesis, Single-Oscillator Reduction, and `ℂ²` Benchmarks

This module synthesizes the smooth iterated Tate Rabinowitz action functional on `𝒯^m_{ℂ^m}` with
the multi-oscillator Floer spectral numbers, establishes the complete specialization from `m`
uncoupled harmonic oscillators at `m = 1, ϖ = (1)` to the single harmonic oscillator on `ℂ`, and
provides concrete two-oscillator (`m = 2`) irrational-ratio and isotropic quantized-energy
benchmarks on `ℂ²` under standard Lean axioms.

Specifically:
1. **Smooth-to-Floer action and Maslov bridge**: for any positive energy `E > 0`, positive
   frequencies `ϖ > 0`, and positive auxiliary parameters `κ > 0`, the shifted generator action
   `S.shiftedGenAction E κ ħ ν k` equals the smooth iterated Tate Rabinowitz action
   `multiOscillatorIteratedTateAction E ϖ κ (S.criticalTatePoint E κ ν k r θ)` plus `ν ħ / 2`
   (equivalently, plus the quarter-index Maslov correction `(ħ / 4) (2ν)`), yielding direct
   loop-space expressions for `S.multiChainSpectral` and `S.multiSpectralNumber`.
2. **Single-oscillator specialization (`m = 1, ϖ = (1)`)**: every ordered period spectrum for
   `m = 1` and `ϖ > 0` has `coordIdx ν = 0`, `mult ν = ν.offset`, and `omegaSeq ν = ν.offset / ϖ 0`
   (so `MultiOscillatorSpectrum ϖ` is a subsingleton). At unit frequency `unitFreqVec = ![1]`, the
   multi-oscillator chain complex, boundary operator, shift operators, homology groups, spectral
   numbers, circle-valued spectral predicates, and quantized energy predicate are canonically
   isomorphic to those of the single harmonic oscillator, recovering the `(n - 1/2) ħ` spectrum as
   an immediate corollary of the multi-oscillator quantized energy theorem.
3. **Intended-domain `ℂ²` (`m = 2`) witnesses**: for the irrational-ratio pair `ϖ = (1, √2)`, we
   verify exactness of the symplectic structure on `ℂ²`, compactness and convexity of the ground
   state ellipsoid `{μ_{E₀, ϖ} ≤ 0}` at `E₀ = (1/2 + √2 / 2) ħ`, nonconstant critical-orbit
   classification, quantization of `E₀`, and non-quantization of `ħ / 4 > 0`. For the isotropic
   pair `ϖ = (1, 1)`, we show that quantized energies are precisely `k ħ` (`k ∈ ℕ+`), separating
   the `m = 1` quantized value `ħ / 2` from the `m = 2` isotropic spectrum.

## Main declarations

* `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.shiftedGenAction_eq_iteratedTateAction`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.shiftedGenAction_eq_iteratedTateAction_twoMul`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiChainSpectral_eq_iteratedTateAction`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiSpectralNumber_eq_iteratedTateAction`:
  bridge between smooth `IteratedTateSpace` action values and homological spectral numbers.
* `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.subsingleton_of_one`,
  `Papers.arxiv_2609_39951.unitFreqVec`, `Papers.arxiv_2609_39951.singleOscillatorChainEquiv`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.singleOscillatorHomologyEquiv`,
  `Papers.arxiv_2609_39951.isMultiOscillatorQuantizedEnergy_unitFreqVec_iff`,
  `Papers.arxiv_2609_39951.oscillator_quantized_energy_iff_of_multiOscillator`:
  uniqueness of `m = 1` period spectra, chain and homology isomorphisms at `ϖ = (1)`, spectral
  preservation, and deduction of the single-oscillator quantized energy theorem.
* `Papers.arxiv_2609_39951.twoOscIrrationalFreq`,
  `Papers.arxiv_2609_39951.twoOscillator_irrational_quantized_benchmark`,
  `Papers.arxiv_2609_39951.twoOscIsotropicFreq`,
  `Papers.arxiv_2609_39951.isMultiOscillatorQuantizedEnergy_twoOscIsotropic_iff`,
  `Papers.arxiv_2609_39951.half_hbar_quantized_single_not_twoOscIsotropic`:
  concrete `ℂ²` irrational-ratio and isotropic benchmarks and dimensional zero-point shift witness.

## Source correspondence

* `rabquant16.tex`, Section 1 (Theorems A and B, lines 100–135,
  including the `m = 1, ϖ_1 = 1` reduction on lines 131–132), Section 4 (single harmonic
  oscillator), Section 5 (iterated Tate Rabinowitz action functional), and Section 6 (several
  uncoupled harmonic oscillators, equations `\eqref{wirk}` and `\eqref{varsigma}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Manifold

namespace Papers.arxiv_2609_39951

/-! ### Part 1: Smooth-to-Floer Action and Maslov Bridge for `m` Uncoupled Oscillators -/

namespace MultiOscillatorSpectrum

section SmoothFloerBridge

variable {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)

/-- For `E > 0`, positive frequencies `ϖ > 0`, and positive auxiliary parameters `κ > 0`, the
Maslov-shifted generator action `S.shiftedGenAction E κ ħ ν k` equals the smooth iterated Tate
Rabinowitz action functional evaluated at any smooth critical representative
`S.criticalTatePoint E κ ν k r θ` plus `ν.toReal * ħ / 2`. -/
theorem shiftedGenAction_eq_iteratedTateAction {E : ℝ} (hE : 0 < E) (hϖ : ∀ i, 0 < ϖ i)
    {κ : Fin m → ℝ} (hκ : ∀ i, 0 < κ i) (ħ : ℝ) (ν : ShiftedIndex m) (k : Fin m → ℤ)
    (r : AddCircle (1 : ℝ)) (θ : Fin m → AddCircle (1 : ℝ)) :
    S.shiftedGenAction E κ ħ ν k =
      multiOscillatorIteratedTateAction E ϖ κ (S.criticalTatePoint E κ ν k r θ) +
        ν.toReal * ħ / 2 := by
  rw [S.shiftedGenAction_def,
    ← S.iteratedTateAction_criticalTatePoint_eq_genAction hE hϖ hκ ν k r θ]

/-- Quarter-index Maslov form of the smooth-to-Floer generator action identity: for `E > 0`,
`ϖ > 0`, and `κ > 0`, `S.shiftedGenAction E κ ħ ν k` equals the smooth iterated Tate Rabinowitz
action at `S.criticalTatePoint E κ ν k r θ` plus `(ħ / 4) * (2ν)`. -/
theorem shiftedGenAction_eq_iteratedTateAction_twoMul {E : ℝ} (hE : 0 < E) (hϖ : ∀ i, 0 < ϖ i)
    {κ : Fin m → ℝ} (hκ : ∀ i, 0 < κ i) (ħ : ℝ) (ν : ShiftedIndex m) (k : Fin m → ℤ)
    (r : AddCircle (1 : ℝ)) (θ : Fin m → AddCircle (1 : ℝ)) :
    S.shiftedGenAction E κ ħ ν k =
      multiOscillatorIteratedTateAction E ϖ κ (S.criticalTatePoint E κ ν k r θ) +
        ħ / 4 * (ν.twoMul : ℝ) := by
  rw [S.shiftedGenAction_eq_iteratedTateAction hE hϖ hκ ħ ν k r θ, ShiftedIndex.cast_twoMul_real]
  ring

/-- Smooth loop-space representation of the chain-level spectral function `S.multiChainSpectral` in
terms of `multiOscillatorIteratedTateAction` on the critical points `S.criticalTatePoint`. -/
theorem multiChainSpectral_eq_iteratedTateAction {E : ℝ} (hE : 0 < E) (hϖ : ∀ i, 0 < ϖ i)
    {κ : Fin m → ℝ} (hκ : ∀ i, 0 < κ i) (ħ : ℝ) (ν : ShiftedIndex m)
    (ξ : MultiOscillatorChain m (ν.twoMul + 1)) :
    S.multiChainSpectral E κ ħ ν ξ =
      sSup { ((multiOscillatorIteratedTateAction E ϖ κ
        (S.criticalTatePoint E κ (ν.shift (-zetaVec k)) k 0 0) +
          (ν.shift (-zetaVec k)).toReal * ħ / 2 : ℝ) : EReal) |
        (k : Fin m → ℤ) (_ : ξ k ≠ 0) } := by
  rw [S.multiChainSpectral_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk, hx⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, hx⟩ ↦ ⟨k, hk, ?_⟩⟩
  · rw [← hx, S.shiftedGenAction_eq_iteratedTateAction hE hϖ hκ ħ (ν.shift (-zetaVec k)) k 0 0]
  · rw [← hx, S.shiftedGenAction_eq_iteratedTateAction hE hϖ hκ ħ (ν.shift (-zetaVec k)) k 0 0]

/-- Smooth loop-space representation of the homological spectral number `S.multiSpectralNumber` as
the infimum over cycle representatives of the supremum of Maslov-shifted smooth iterated Tate
Rabinowitz critical action values. -/
theorem multiSpectralNumber_eq_iteratedTateAction {E : ℝ} (hE : 0 < E) (hϖ : ∀ i, 0 < ϖ i)
    {κ : Fin m → ℝ} (hκ : ∀ i, 0 < κ i) (ħ : ℝ) (ν : ShiftedIndex m)
    (α : S.MultiHomology (ν.twoMul + 1)) :
    S.multiSpectralNumber E κ ħ ν α =
      sInf { sSup { ((multiOscillatorIteratedTateAction E ϖ κ
        (S.criticalTatePoint E κ (ν.shift (-zetaVec k)) k 0 0) +
          (ν.shift (-zetaVec k)).toReal * ħ / 2 : ℝ) : EReal) |
        (k : Fin m → ℤ) (_ : ξ.1 k ≠ 0) } |
        (ξ : S.MultiCycles (ν.twoMul + 1)) (_ : S.multiHomologyMk (ν.twoMul + 1) ξ = α) } := by
  rw [S.multiSpectralNumber_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨ξ, hξ, hx⟩ ↦ ⟨ξ, hξ, ?_⟩, fun ⟨ξ, hξ, hx⟩ ↦ ⟨ξ, hξ, ?_⟩⟩
  · rw [← hx, S.multiChainSpectral_eq_iteratedTateAction hE hϖ hκ ħ ν ξ.1]
  · rw [← hx, S.multiChainSpectral_eq_iteratedTateAction hE hϖ hκ ħ ν ξ.1]

end SmoothFloerBridge

/-! ### Part 2: Explicit Single-Oscillator Specialization (`m = 1, ϖ = ![(1 : ℝ)]`) -/

section SingleOscillatorSpectrum

variable {ϖ : Fin 1 → ℝ} (S : MultiOscillatorSpectrum ϖ)

/-- For `m = 1` and `ϖ > 0`, the multiplicity `S.mult ν` equals `ν.offset` for every
`ν : ShiftedIndex 1`. -/
@[simp]
theorem mult_one_offset (hϖ : ∀ i, 0 < ϖ i) (ν : ShiftedIndex 1) : S.mult ν = ν.offset :=
  S.mult_one hϖ ν.offset

/-- For `m = 1` and `ϖ > 0`, the period sequence `S.omegaSeq ν` equals `ν.offset / ϖ 0` for every
`ν : ShiftedIndex 1`. -/
@[simp]
theorem omegaSeq_one_offset (hϖ : ∀ i, 0 < ϖ i) (ν : ShiftedIndex 1) :
    S.omegaSeq ν = (ν.offset : ℝ) / ϖ 0 :=
  S.omegaSeq_one hϖ ν.offset

/-- For `m = 1` and `ϖ > 0`, the positive-ray enumeration `S.posEnumEquiv` sends every `ℓ : ℕ+` to
`(0, ℓ)`. -/
@[simp]
theorem posEnumEquiv_one (hϖ : ∀ i, 0 < ϖ i) (ℓ : ℕ+) : S.posEnumEquiv ℓ = (0, ℓ) := by
  have hm := S.mult_pos_shift ℓ
  rw [S.mult_one_offset hϖ, ShiftedIndex.offset_shift, ShiftedIndex.offset_posHalfDim,
    zero_add] at hm
  exact Prod.ext (Fin.eq_zero (S.posEnumEquiv ℓ).1) (PNat.eq (by exact_mod_cast hm.symm))

/-- Uniqueness of the ordered period spectrum for a single positive-frequency oscillator (`m = 1`):
`MultiOscillatorSpectrum ϖ` is a subsingleton whenever `∀ i, 0 < ϖ i`. -/
theorem subsingleton_of_one {ϖ : Fin 1 → ℝ} (hϖ : ∀ i, 0 < ϖ i) :
    Subsingleton (MultiOscillatorSpectrum ϖ) := by
  refine ⟨fun S₁ S₂ ↦ ?_⟩
  have hω : S₁.omegaSeq = S₂.omegaSeq :=
    funext fun ν ↦ (S₁.omegaSeq_one_offset hϖ ν).trans (S₂.omegaSeq_one_offset hϖ ν).symm
  have hc : S₁.coordIdx = S₂.coordIdx :=
    funext fun ν ↦ (S₁.coordIdx_one ν).trans (S₂.coordIdx_one ν).symm
  have hm : S₁.mult = S₂.mult :=
    funext fun ν ↦ (S₁.mult_one_offset hϖ ν).trans (S₂.mult_one_offset hϖ ν).symm
  have hp : S₁.posEnumEquiv = S₂.posEnumEquiv :=
    Equiv.ext fun ℓ ↦ (S₁.posEnumEquiv_one hϖ ℓ).trans (S₂.posEnumEquiv_one hϖ ℓ).symm
  cases S₁
  cases S₂
  congr

end SingleOscillatorSpectrum

end MultiOscillatorSpectrum

/-- Unit frequency vector `![(1 : ℝ)]` for a single normalized harmonic oscillator (`m = 1`). -/
def unitFreqVec : Fin 1 → ℝ := ![(1 : ℝ)]

/-- Unfolding formula for `unitFreqVec`. -/
theorem unitFreqVec_def : unitFreqVec = ![(1 : ℝ)] := by rfl

/-- Coordinate evaluation of `unitFreqVec`: `unitFreqVec i = 1` for every `i : Fin 1`. -/
@[simp, grind =]
theorem unitFreqVec_apply (i : Fin 1) : unitFreqVec i = 1 := by
  rw [unitFreqVec_def, Fin.eq_zero i]
  rfl

/-- Positivity of `unitFreqVec`: every component of `unitFreqVec` is strictly positive. -/
theorem unitFreqVec_pos : ∀ i : Fin 1, 0 < unitFreqVec i := fun i ↦ by
  rw [unitFreqVec_apply]
  exact zero_lt_one

/-- Uniqueness instance for `MultiOscillatorSpectrum unitFreqVec`. -/
instance instSubsingletonMultiOscillatorSpectrumUnitFreqVec :
    Subsingleton (MultiOscillatorSpectrum unitFreqVec) :=
  MultiOscillatorSpectrum.subsingleton_of_one unitFreqVec_pos

private theorem fin_one_vec_eq (v : Fin 1 → ℤ) : v = ![v 0] := by
  ext i
  rw [Fin.eq_zero i]
  rfl

private theorem fin_one_real_vec_eq (κ : Fin 1 → ℝ) : κ = ![κ 0] := by
  ext i
  rw [Fin.eq_zero i]
  rfl

private theorem zetaVec_singleton (ℓ : ℤ) : zetaVec ![ℓ] = ℓ := by
  rw [zetaVec_def, Fin.sum_univ_one]
  rfl

private theorem dotIntReal_singleton (κ : ℝ) (ℓ : ℤ) : dotIntReal ![κ] ![ℓ] = κ * (ℓ : ℝ) := by
  rw [dotIntReal_def, Fin.sum_univ_one]
  rfl

namespace MultiOscillatorSpectrum

/-- At `ϖ = unitFreqVec`, the period sequence `S.omegaSeq ν` equals `(ν.offset : ℝ)`. -/
theorem omegaSeq_unitFreqVec (S : MultiOscillatorSpectrum unitFreqVec) (ν : ShiftedIndex 1) :
    S.omegaSeq ν = (ν.offset : ℝ) := by
  rw [S.omegaSeq_one_offset unitFreqVec_pos ν, unitFreqVec_apply, div_one]

/-- Exact identification of the multi-oscillator shifted generator action at `m = 1, ϖ = ![1]`
with the single-oscillator Maslov-shifted generator action `oscillatorShiftedGenAction`. -/
theorem shiftedGenAction_unitFreqVec (S : MultiOscillatorSpectrum unitFreqVec)
    (E κ ħ : ℝ) (ν ℓ : ℤ) :
    S.shiftedGenAction E ![κ] ħ ⟨ν⟩ ![ℓ] = oscillatorShiftedGenAction E κ ħ ν ℓ := by
  rw [S.shiftedGenAction_apply, oscillatorShiftedGenAction_apply, dotIntReal_singleton,
    S.omegaSeq_unitFreqVec ⟨ν⟩, ShiftedIndex.toReal_def]
  dsimp only
  ring

end MultiOscillatorSpectrum

/-- Canonical additive isomorphism between the `m = 1` multi-oscillator chain group
`MultiOscillatorChain 1 k` and the single-oscillator chain group `OscillatorChain k`, evaluating a
`ℤ¹`-indexed chain at `![ℓ]`. -/
def singleOscillatorChainEquiv (k : ℤ) : MultiOscillatorChain 1 k ≃+ OscillatorChain k where
  toFun ξ ℓ := ξ ![ℓ]
  invFun η v := η (v 0)
  left_inv ξ := by
    ext v
    exact congrArg ξ (fin_one_vec_eq v).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Unfolding formula for `singleOscillatorChainEquiv` at `ℓ : ℤ`. -/
theorem singleOscillatorChainEquiv_def (k : ℤ) (ξ : MultiOscillatorChain 1 k) (ℓ : ℤ) :
    singleOscillatorChainEquiv k ξ ℓ = ξ ![ℓ] := by rfl

/-- Evaluation of `singleOscillatorChainEquiv` at `ℓ : ℤ`. -/
@[simp, grind =]
theorem singleOscillatorChainEquiv_apply (k : ℤ) (ξ : MultiOscillatorChain 1 k) (ℓ : ℤ) :
    singleOscillatorChainEquiv k ξ ℓ = ξ ![ℓ] := by rfl

/-- Evaluation of `(singleOscillatorChainEquiv k).symm` at `v : Fin 1 → ℤ`. -/
@[simp, grind =]
theorem singleOscillatorChainEquiv_symm_apply (k : ℤ) (η : OscillatorChain k) (v : Fin 1 → ℤ) :
    (singleOscillatorChainEquiv k).symm η v = η (v 0) := by rfl

/-- Commutation of `singleOscillatorChainEquiv` with the Floer boundary operators
`oscillatorBoundary` and `MultiOscillatorSpectrum.multiBoundary` at `ϖ = unitFreqVec`. -/
theorem oscillatorBoundary_singleOscillatorChainEquiv (S : MultiOscillatorSpectrum unitFreqVec)
    (k : ℤ) (ξ : MultiOscillatorChain 1 k) :
    oscillatorBoundary k (singleOscillatorChainEquiv k ξ) =
      singleOscillatorChainEquiv (k - 1) (S.multiBoundary k ξ) := by
  by_cases hk : k % 2 = 0
  · apply OscillatorChain.ext
    intro ℓ
    have hk' : (k - (((1 : ℕ) : ℤ) - 1)) % 2 = 0 := by omega
    have htwo : (⟨k / 2⟩ : ShiftedIndex 1).twoMul = k := by
      rw [ShiftedIndex.twoMul_def]
      dsimp only
      omega
    have hev : MultiOscillatorSpectrum.evenIndexOfDeg 1 k = ⟨k / 2⟩ := by
      conv_lhs => rw [← htwo]
      exact MultiOscillatorSpectrum.evenIndexOfDeg_twoMul ⟨k / 2⟩
    rw [singleOscillatorChainEquiv_apply]
    have hlhs : oscillatorBoundary k (singleOscillatorChainEquiv k ξ) ℓ =
        singleOscillatorChainEquiv k ξ ℓ + (k / 2 - ℓ - 1) *
          singleOscillatorChainEquiv k ξ (ℓ + 1) := by
      rw [oscillatorBoundary_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    have hrhs : S.multiBoundary k ξ ![ℓ] =
        ξ ![ℓ] + S.mult ((MultiOscillatorSpectrum.evenIndexOfDeg 1 k).shift (-zetaVec ![ℓ] - 1)) *
          ξ (![ℓ] + S.basisMap
            ((MultiOscillatorSpectrum.evenIndexOfDeg 1 k).shift (-zetaVec ![ℓ] - 1))) := by
      rw [S.multiBoundary_def, ite_eq_left_iff.mpr fun h ↦ absurd hk' h]
    rw [hlhs, hrhs, singleOscillatorChainEquiv_apply, singleOscillatorChainEquiv_apply, hev,
      zetaVec_singleton, S.mult_one_offset unitFreqVec_pos, ShiftedIndex.offset_shift]
    dsimp only
    have hvec : ![ℓ] + S.basisMap ((⟨k / 2⟩ : ShiftedIndex 1).shift (-ℓ - 1)) = ![ℓ + 1] := by
      ext i
      rw [Fin.eq_zero i, Pi.add_apply, S.basisMap_apply, S.coordIdx_one]
      rfl
    rw [hvec, show k / 2 + (-ℓ - 1) = k / 2 - ℓ - 1 by omega]
  · have hk' : (k - (((1 : ℕ) : ℤ) - 1)) % 2 ≠ 0 := by omega
    rw [oscillatorBoundary_of_emod_ne_zero hk, S.multiBoundary_of_mod_ne_zero hk']
    simp

/-- Commutation of `singleOscillatorChainEquiv` with the degree-`+2` shift operators
`multiShiftChainSingle 0` and `oscillatorShiftChain`. -/
theorem singleOscillatorChainEquiv_multiShiftChainSingle (k : ℤ) (ξ : MultiOscillatorChain 1 k) :
    singleOscillatorChainEquiv (k + 2) (multiShiftChainSingle 0 k ξ) =
      oscillatorShiftChain k (singleOscillatorChainEquiv k ξ) := by
  apply OscillatorChain.ext
  intro ℓ
  rw [singleOscillatorChainEquiv_apply, multiShiftChainSingle_apply, oscillatorShiftChain_apply,
    singleOscillatorChainEquiv_apply]
  congr 1
  ext i
  rw [Fin.eq_zero i, Pi.sub_apply, stdBasisInt_apply]
  rfl

/-- Commutation of `singleOscillatorChainEquiv` with iterated shift operators `multiShiftChain ![r]`
and `oscillatorChainZPow r`. -/
theorem singleOscillatorChainEquiv_multiShiftChain (r k : ℤ) (ξ : MultiOscillatorChain 1 k) :
    singleOscillatorChainEquiv (k + 2 * zetaVec ![r]) (multiShiftChain ![r] k ξ) =
      oscillatorChainZPow r k (singleOscillatorChainEquiv k ξ) := by
  apply OscillatorChain.ext
  intro ℓ
  rw [singleOscillatorChainEquiv_apply, multiShiftChain_apply, oscillatorChainZPow_apply,
    singleOscillatorChainEquiv_apply]
  congr 1
  ext i
  rw [Fin.eq_zero i]
  rfl

namespace MultiOscillatorSpectrum

section SingleOscillatorHomology

variable (S : MultiOscillatorSpectrum unitFreqVec)

private def singleOscillatorCyclesEquiv (k : ℤ) : S.MultiCycles k ≃+ OscillatorCycles k where
  toFun ξ := ⟨singleOscillatorChainEquiv k ξ.1, by
    change oscillatorBoundary k (singleOscillatorChainEquiv k ξ.1) = 0
    have hξ : S.multiBoundary k ξ.1 = 0 := ξ.2
    rw [oscillatorBoundary_singleOscillatorChainEquiv S k ξ.1, hξ, map_zero]⟩
  invFun η := ⟨(singleOscillatorChainEquiv k).symm η.1, by
    change S.multiBoundary k ((singleOscillatorChainEquiv k).symm η.1) = 0
    apply (singleOscillatorChainEquiv (k - 1)).injective
    have hη : oscillatorBoundary k η.1 = 0 := η.2
    rw [map_zero, ← oscillatorBoundary_singleOscillatorChainEquiv S k,
      AddEquiv.apply_symm_apply, hη]⟩
  left_inv ξ := Subtype.ext ((singleOscillatorChainEquiv k).symm_apply_apply ξ.1)
  right_inv η := Subtype.ext ((singleOscillatorChainEquiv k).apply_symm_apply η.1)
  map_add' ξ₁ ξ₂ := Subtype.ext (map_add (singleOscillatorChainEquiv k) ξ₁.1 ξ₂.1)

private theorem singleOscillatorCyclesEquiv_mem_range_iff (k : ℤ) (ξ : S.MultiCycles k) :
    (S.singleOscillatorCyclesEquiv k ξ).1 ∈ (oscillatorBoundary (k + 1)).range ↔
      ξ.1 ∈ (S.multiBoundary (k + 1)).range := by
  constructor
  · rintro ⟨ζ, hζ⟩
    refine ⟨(singleOscillatorChainEquiv (k + 1)).symm ζ, ?_⟩
    apply (singleOscillatorChainEquiv k).injective
    have hbd := oscillatorBoundary_singleOscillatorChainEquiv S (k + 1)
      ((singleOscillatorChainEquiv (k + 1)).symm ζ)
    rw [AddEquiv.apply_symm_apply, show k + 1 - 1 = k by omega] at hbd
    exact hbd.symm.trans hζ
  · rintro ⟨ζ, hζ⟩
    refine ⟨singleOscillatorChainEquiv (k + 1) ζ, ?_⟩
    rw [oscillatorBoundary_singleOscillatorChainEquiv S (k + 1) ζ]
    have hbd : ∀ (a b : ℤ) (hab : a = b) (x : MultiOscillatorChain 1 a),
        singleOscillatorChainEquiv a x = singleOscillatorChainEquiv b (hab ▸ x) := by
      rintro a _ rfl _; rfl
    rw [hbd (k + 1 - 1) k (by omega) (S.multiBoundary (k + 1) ζ)]
    refine congrArg (singleOscillatorChainEquiv k) ?_
    rw [← hζ]
    have hc : ∀ (a b : ℤ) (hab : a = b) (x : MultiOscillatorChain 1 a),
        (hab ▸ x : MultiOscillatorChain 1 b) = x := by rintro a _ rfl _; rfl
    exact hc (k + 1 - 1) k (by omega) _

private def singleOscillatorHomologyHom (k : ℤ) : S.MultiHomology k →+ OscillatorHomology k :=
  QuotientAddGroup.lift (S.MultiBoundaries k)
    ((oscillatorHomologyMk k).comp (S.singleOscillatorCyclesEquiv k).toAddMonoidHom)
    (fun ξ hξ ↦ by
      change oscillatorHomologyMk k (S.singleOscillatorCyclesEquiv k ξ) = 0
      rw [oscillatorHomologyMk_eq_zero_iff]
      exact (S.singleOscillatorCyclesEquiv_mem_range_iff k ξ).mpr hξ)

/-- Induced additive isomorphism between the `m = 1, ϖ = ![1]` multi-oscillator Tate Rabinowitz
Floer homology `S.MultiHomology k` and the single-oscillator Tate Rabinowitz Floer homology
`OscillatorHomology k` in every degree `k : ℤ`. -/
def singleOscillatorHomologyEquiv (k : ℤ) : S.MultiHomology k ≃+ OscillatorHomology k :=
  AddEquiv.ofBijective (S.singleOscillatorHomologyHom k)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro α hα
      obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective k α
      change oscillatorHomologyMk k (S.singleOscillatorCyclesEquiv k ξ) = 0 at hα
      rw [oscillatorHomologyMk_eq_zero_iff,
        S.singleOscillatorCyclesEquiv_mem_range_iff] at hα
      exact (S.multiHomologyMk_eq_zero_iff k ξ).mpr hα,
    by
      intro β
      obtain ⟨η, rfl⟩ := oscillatorHomologyMk_surjective k β
      refine ⟨S.multiHomologyMk k ((S.singleOscillatorCyclesEquiv k).symm η), ?_⟩
      change oscillatorHomologyMk k
        (S.singleOscillatorCyclesEquiv k ((S.singleOscillatorCyclesEquiv k).symm η)) =
        oscillatorHomologyMk k η
      rw [AddEquiv.apply_symm_apply]⟩

/-- Evaluation of `singleOscillatorHomologyEquiv` on a cycle class `S.multiHomologyMk k ξ`. -/
@[simp]
theorem singleOscillatorHomologyEquiv_mk (k : ℤ) (ξ : S.MultiCycles k) :
    S.singleOscillatorHomologyEquiv k (S.multiHomologyMk k ξ) =
      oscillatorHomologyMk k ⟨singleOscillatorChainEquiv k ξ.1, by
        change oscillatorBoundary k (singleOscillatorChainEquiv k ξ.1) = 0
        have hξ : S.multiBoundary k ξ.1 = 0 := ξ.2
        rw [oscillatorBoundary_singleOscillatorChainEquiv S k ξ.1, hξ, map_zero]⟩ := by rfl

private theorem singleOscillatorHomologyEquiv_cast {k₁ k₂ : ℤ} (hk : k₁ = k₂)
    (α : S.MultiHomology k₁) :
    S.singleOscillatorHomologyEquiv k₂ (S.multiHomologyCast hk α) =
      oscillatorHomologyCast hk (S.singleOscillatorHomologyEquiv k₁ α) := by
  subst hk
  rw [S.multiHomologyCast_refl, oscillatorHomologyCast_refl]
  rfl

private theorem singleOscillatorHomologyEquiv_mk_cast {k₁ k₂ : ℤ} (hk : k₁ = k₂)
    (ξ : S.MultiCycles k₁) :
    oscillatorHomologyCast hk (S.singleOscillatorHomologyEquiv k₁ (S.multiHomologyMk k₁ ξ)) =
      oscillatorHomologyMk k₂ ⟨singleOscillatorChainEquiv k₁ ξ.1, by
        subst hk
        change oscillatorBoundary k₁ (singleOscillatorChainEquiv k₁ ξ.1) = 0
        have hξ : S.multiBoundary k₁ ξ.1 = 0 := ξ.2
        rw [oscillatorBoundary_singleOscillatorChainEquiv S k₁ ξ.1, hξ, map_zero]⟩ := by
  subst hk
  rw [oscillatorHomologyCast_refl]
  exact S.singleOscillatorHomologyEquiv_mk k₁ ξ

/-- Commutation of `singleOscillatorHomologyEquiv` with the iterated homology shift operators
`S.multiShiftHomology ![r] k` and `oscillatorHomologyZPow r k`. -/
theorem singleOscillatorHomologyEquiv_multiShiftHomology (r k : ℤ) (α : S.MultiHomology k) :
    oscillatorHomologyCast (by rw [zetaVec_singleton])
        (S.singleOscillatorHomologyEquiv (k + 2 * zetaVec ![r])
          (S.multiShiftHomology ![r] k α)) =
      oscillatorHomologyZPow r k (S.singleOscillatorHomologyEquiv k α) := by
  obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective k α
  rw [S.multiShiftHomology_mk, S.singleOscillatorHomologyEquiv_mk_cast,
    S.singleOscillatorHomologyEquiv_mk, oscillatorHomologyZPow_mk]
  refine congrArg (oscillatorHomologyMk (k + 2 * r)) (Subtype.ext ?_)
  exact singleOscillatorChainEquiv_multiShiftChain r k ξ.1

/-- Commutation of `singleOscillatorHomologyEquiv` with the single-step homology shifts
`S.multiShiftHomologySingle 0 k` and `oscillatorShiftHomology k`. -/
theorem singleOscillatorHomologyEquiv_multiShiftHomologySingle (k : ℤ) (α : S.MultiHomology k) :
    S.singleOscillatorHomologyEquiv (k + 2) (S.multiShiftHomologySingle 0 k α) =
      oscillatorShiftHomology k (S.singleOscillatorHomologyEquiv k α) := by
  obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective k α
  rw [S.multiShiftHomologySingle_mk, S.singleOscillatorHomologyEquiv_mk,
    S.singleOscillatorHomologyEquiv_mk, oscillatorShiftHomology_mk]
  refine congrArg (oscillatorHomologyMk (k + 2)) (Subtype.ext ?_)
  exact singleOscillatorChainEquiv_multiShiftChainSingle k ξ.1

/-- Chain-level spectral preservation under `singleOscillatorChainEquiv` at `m = 1, ϖ = ![1]`. -/
theorem multiChainSpectral_unitFreqVec (E κ ħ : ℝ) (ν : ℤ)
    (ξ : MultiOscillatorChain 1 ((⟨ν⟩ : ShiftedIndex 1).twoMul + 1)) :
    S.multiChainSpectral E ![κ] ħ ⟨ν⟩ ξ =
      oscillatorChainSpectral E κ ħ ν
        (singleOscillatorChainEquiv ((⟨ν⟩ : ShiftedIndex 1).twoMul + 1) ξ) := by
  rw [S.multiChainSpectral_def, oscillatorChainSpectral_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, singleOscillatorChainEquiv_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v 0, by rwa [← fin_one_vec_eq v], ?_⟩
    have hv_eq := fin_one_vec_eq v
    conv_rhs => rw [hv_eq]
    rw [zetaVec_singleton]
    have hsh : (⟨ν⟩ : ShiftedIndex 1).shift (-v 0) = ⟨ν - v 0⟩ := by
      ext; rw [ShiftedIndex.offset_shift]; dsimp only; omega
    rw [hsh, S.shiftedGenAction_unitFreqVec]
  · rintro ⟨ℓ, hℓ, rfl⟩
    refine ⟨![ℓ], hℓ, ?_⟩
    rw [zetaVec_singleton]
    have hsh : (⟨ν⟩ : ShiftedIndex 1).shift (-ℓ) = ⟨ν - ℓ⟩ := by
      ext; rw [ShiftedIndex.offset_shift]; dsimp only; omega
    rw [hsh, S.shiftedGenAction_unitFreqVec]

/-- Homological spectral preservation under `singleOscillatorHomologyEquiv` in odd degree
`2 * ν + 1` at `m = 1, ϖ = ![1]`. -/
theorem multiSpectralNumber_unitFreqVec_cast (E κ ħ : ℝ) (ν : ℤ)
    (α : S.MultiHomology (2 * ν + 1)) :
    S.multiSpectralNumber E ![κ] ħ ⟨ν⟩
        (S.multiHomologyCast (by rw [ShiftedIndex.twoMul_def]; dsimp only; omega) α) =
      oscillatorSpectralNumber E κ ħ ν (S.singleOscillatorHomologyEquiv (2 * ν + 1) α) := by
  let hdeg : 2 * ν + 1 = (⟨ν⟩ : ShiftedIndex 1).twoMul + 1 := by
    rw [ShiftedIndex.twoMul_def]; dsimp only; omega
  let α' := S.multiHomologyCast hdeg α
  change S.multiSpectralNumber E ![κ] ħ ⟨ν⟩ α' = _
  rw [S.multiSpectralNumber_def, oscillatorSpectralNumber_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    let η : OscillatorCycles (2 * ν + 1) :=
      oddCycleOfChain ν (singleOscillatorChainEquiv ((⟨ν⟩ : ShiftedIndex 1).twoMul + 1) ξ.1)
    refine ⟨η, ?_, ?_⟩
    · have h1 := S.singleOscillatorHomologyEquiv_mk_cast hdeg.symm ξ
      rw [hξ] at h1
      dsimp only [α'] at h1
      rw [← S.singleOscillatorHomologyEquiv_cast hdeg.symm, S.multiHomologyCast_trans,
        S.multiHomologyCast_refl, AddEquiv.refl_apply] at h1
      rw [h1]
      exact congrArg (oscillatorHomologyMk (2 * ν + 1)) (Subtype.ext (coe_oddCycleOfChain ν _))
    · rw [S.multiChainSpectral_unitFreqVec, coe_oddCycleOfChain]
  · rintro ⟨η, hη, rfl⟩
    let ξ : S.MultiCycles ((⟨ν⟩ : ShiftedIndex 1).twoMul + 1) :=
      S.multiOddCycleOfChain ⟨ν⟩
        ((singleOscillatorChainEquiv ((⟨ν⟩ : ShiftedIndex 1).twoMul + 1)).symm η.1)
    refine ⟨ξ, ?_, ?_⟩
    · apply (S.singleOscillatorHomologyEquiv ((⟨ν⟩ : ShiftedIndex 1).twoMul + 1)).injective
      apply (oscillatorHomologyCast hdeg.symm).injective
      have h1 := S.singleOscillatorHomologyEquiv_mk_cast hdeg.symm ξ
      have h2 : oscillatorHomologyCast hdeg.symm
          (S.singleOscillatorHomologyEquiv ((⟨ν⟩ : ShiftedIndex 1).twoMul + 1) α') =
          S.singleOscillatorHomologyEquiv (2 * ν + 1) α := by
        dsimp only [α']
        rw [← S.singleOscillatorHomologyEquiv_cast hdeg.symm, S.multiHomologyCast_trans,
          S.multiHomologyCast_refl]
        rfl
      rw [h1, h2, ← hη]
      refine congrArg (oscillatorHomologyMk (2 * ν + 1)) (Subtype.ext ?_)
      change singleOscillatorChainEquiv _ ((singleOscillatorChainEquiv _).symm η.1) = η.1
      exact (singleOscillatorChainEquiv _).apply_symm_apply η.1
    · rw [S.multiChainSpectral_unitFreqVec, coe_multiOddCycleOfChain, AddEquiv.apply_symm_apply]

/-- Homological spectral preservation under `singleOscillatorHomologyEquiv` for
`α : S.MultiHomology ((⟨ν⟩ : ShiftedIndex 1).twoMul + 1)` at `m = 1, ϖ = ![1]`. -/
theorem multiSpectralNumber_unitFreqVec (E κ ħ : ℝ) (ν : ℤ)
    (α : S.MultiHomology ((⟨ν⟩ : ShiftedIndex 1).twoMul + 1)) :
    S.multiSpectralNumber E ![κ] ħ ⟨ν⟩ α =
      oscillatorSpectralNumber E κ ħ ν
        (oscillatorHomologyCast (by rw [ShiftedIndex.twoMul_def]; dsimp only; omega)
          (S.singleOscillatorHomologyEquiv ((⟨ν⟩ : ShiftedIndex 1).twoMul + 1) α)) := by
  have hdeg : (⟨ν⟩ : ShiftedIndex 1).twoMul + 1 = 2 * ν + 1 := by
    rw [ShiftedIndex.twoMul_def]; dsimp only; omega
  have hcast := S.multiSpectralNumber_unitFreqVec_cast E κ ħ ν (S.multiHomologyCast hdeg α)
  rw [S.multiHomologyCast_trans, S.multiHomologyCast_refl,
    S.singleOscillatorHomologyEquiv_cast hdeg] at hcast
  exact hcast

/-- Degree-uniform spectral preservation under `singleOscillatorHomologyEquiv` for every odd degree
`k : ℤ` (`k % 2 ≠ 0`). -/
theorem multiSpectralNumberDeg_unitFreqVec_of_odd (E κ ħ : ℝ) {k : ℤ} (hk : k % 2 ≠ 0)
    (α : S.MultiHomology k) :
    S.multiSpectralNumberDeg E ![κ] ħ α =
      oscillatorSpectralNumberDeg E κ ħ (S.singleOscillatorHomologyEquiv k α) := by
  let ν : ℤ := k / 2
  have hk_odd : k = 2 * ν + 1 := by omega
  have hdeg : k = (⟨ν⟩ : ShiftedIndex 1).twoMul + 1 := by
    rw [ShiftedIndex.twoMul_def]; dsimp only; omega
  calc S.multiSpectralNumberDeg E ![κ] ħ α
      = S.multiSpectralNumberDeg E ![κ] ħ (S.multiHomologyCast hdeg α) :=
        (S.multiSpectralNumberDeg_cast E ![κ] ħ hdeg α).symm
    _ = S.multiSpectralNumber E ![κ] ħ ⟨ν⟩ (S.multiHomologyCast hdeg α) :=
        S.multiSpectralNumberDeg_twoMul_add_one E ![κ] ħ ⟨ν⟩ _
    _ = oscillatorSpectralNumber E κ ħ ν
          (oscillatorHomologyCast (by rw [ShiftedIndex.twoMul_def]; dsimp only; omega)
            (S.singleOscillatorHomologyEquiv _ (S.multiHomologyCast hdeg α))) :=
        S.multiSpectralNumber_unitFreqVec E κ ħ ν _
    _ = oscillatorSpectralNumberDeg E κ ħ
          (oscillatorHomologyCast (by rw [ShiftedIndex.twoMul_def]; dsimp only; omega)
            (S.singleOscillatorHomologyEquiv _ (S.multiHomologyCast hdeg α))) :=
        (oscillatorSpectralNumberDeg_odd E κ ħ ν _).symm
    _ = oscillatorSpectralNumberDeg E κ ħ (S.singleOscillatorHomologyEquiv k α) := by
        rw [S.singleOscillatorHomologyEquiv_cast hdeg, oscillatorHomologyCast_trans,
          oscillatorSpectralNumberDeg_cast E κ ħ hk_odd]

/-- Degree-uniform spectral preservation under `singleOscillatorHomologyEquiv` for any nonvanishing
homology class `α ≠ 0` in arbitrary degree `k : ℤ`. -/
theorem multiSpectralNumberDeg_unitFreqVec (E κ ħ : ℝ) {k : ℤ} {α : S.MultiHomology k}
    (hα : α ≠ 0) :
    S.multiSpectralNumberDeg E ![κ] ħ α =
      oscillatorSpectralNumberDeg E κ ħ (S.singleOscillatorHomologyEquiv k α) := by
  by_cases hk : k % 2 = 0
  · exfalso
    apply hα
    apply (S.singleOscillatorHomologyEquiv k).injective
    rw [map_zero]
    exact @Subsingleton.elim _ (subsingleton_oscillatorHomology_of_even hk) _ 0
  · exact S.multiSpectralNumberDeg_unitFreqVec_of_odd E κ ħ hk α

/-- Equivalence of circle-valued spectral-number predicates at `m = 1, ϖ = ![1]` across all degrees
`k : ℤ` and all classes `α : S.MultiHomology k`. -/
theorem hasMultiCircleSpectralNumberDeg_unitFreqVec_iff (E κ ħ : ℝ) {k : ℤ}
    (α : S.MultiHomology k) :
    HasMultiCircleSpectralNumberDeg S E ![κ] ħ α ↔
      HasCircleSpectralNumber E κ ħ (S.singleOscillatorHomologyEquiv k α) := by
  rw [hasMultiCircleSpectralNumberDeg_def, hasCircleSpectralNumber_def]
  have hne_iff : S.singleOscillatorHomologyEquiv k α ≠ 0 ↔ α ≠ 0 :=
    map_ne_zero_iff (S.singleOscillatorHomologyEquiv k)
      (S.singleOscillatorHomologyEquiv k).injective
  by_cases hα : α = 0
  · subst hα
    simp
  · refine ⟨fun ⟨_, s, hs⟩ ↦ ⟨hne_iff.mpr hα, s, fun r ↦ ?_⟩,
      fun ⟨_, s, hs⟩ ↦ ⟨hα, s, fun rv ↦ ?_⟩⟩
    · obtain ⟨v, hv, hvs⟩ := hs ![r]
      have hsh_ne : S.multiShiftHomology ![r] k α ≠ 0 :=
        (map_ne_zero_iff _ (S.multiShiftHomology ![r] k).injective).mpr hα
      have hdeg_r : k + 2 * zetaVec ![r] = k + 2 * r := by rw [zetaVec_singleton]
      rw [S.multiSpectralNumberDeg_unitFreqVec E κ ħ hsh_ne,
        ← oscillatorSpectralNumberDeg_cast E κ ħ hdeg_r,
        S.singleOscillatorHomologyEquiv_multiShiftHomology r k α] at hv
      exact ⟨v, hv, hvs⟩
    · obtain ⟨v, hv, hvs⟩ := hs (rv 0)
      have hrv : rv = ![rv 0] := fin_one_vec_eq rv
      rw [hrv]
      have hsh_ne : S.multiShiftHomology ![rv 0] k α ≠ 0 :=
        (map_ne_zero_iff _ (S.multiShiftHomology ![rv 0] k).injective).mpr hα
      have hdeg_rv : k + 2 * zetaVec ![rv 0] = k + 2 * rv 0 := by rw [zetaVec_singleton]
      refine ⟨v, ?_, hvs⟩
      rw [S.multiSpectralNumberDeg_unitFreqVec E κ ħ hsh_ne,
        ← oscillatorSpectralNumberDeg_cast E κ ħ hdeg_rv,
        S.singleOscillatorHomologyEquiv_multiShiftHomology (rv 0) k α]
      exact hv

end SingleOscillatorHomology

end MultiOscillatorSpectrum

/-- Exact equivalence of the multi-oscillator quantized energy predicate at `m = 1, ϖ = ![1]` and
the single-oscillator quantized energy predicate `IsOscillatorQuantizedEnergy`, proved directly
from the chain and homology isomorphism for arbitrary real `ħ` and `E`. -/
theorem isMultiOscillatorQuantizedEnergy_unitFreqVec_iff (ħ E : ℝ) :
    IsMultiOscillatorQuantizedEnergy unitFreqVec_pos ħ E ↔ IsOscillatorQuantizedEnergy ħ E := by
  let S := MultiOscillatorSpectrum.canonicalSpectrum unitFreqVec_pos
  rw [isMultiOscillatorQuantizedEnergy_def, isOscillatorQuantizedEnergy_def]
  change (0 < E ∧ ∃ κ : Fin 1 → ℝ, (∀ i, 0 < κ i) ∧
      ∃ (n : ℤ) (α : S.MultiHomology n), HasMultiCircleSpectralNumberDeg S E κ ħ α) ↔
    (0 < E ∧ ∃ κ₀ > 0, ∃ (k : ℤ) (β : OscillatorHomology k), HasCircleSpectralNumber E κ₀ ħ β)
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨κ, hκ, n, α, hcirc⟩
    rw [fin_one_real_vec_eq κ] at hcirc
    exact ⟨κ 0, hκ 0, n, S.singleOscillatorHomologyEquiv n α,
      (S.hasMultiCircleSpectralNumberDeg_unitFreqVec_iff E (κ 0) ħ α).mp hcirc⟩
  · rintro ⟨κ₀, hκ₀, k, β, hcirc⟩
    refine ⟨![κ₀], fun i ↦ by rw [Fin.eq_zero i]; exact hκ₀, k,
      (S.singleOscillatorHomologyEquiv k).symm β, ?_⟩
    rw [S.hasMultiCircleSpectralNumberDeg_unitFreqVec_iff E κ₀ ħ, AddEquiv.apply_symm_apply]
    exact hcirc

/-- Deduction of the single-oscillator quantized energy spectrum `(n - 1/2) ħ` (`n ∈ ℕ+`) directly
from the multi-oscillator quantized energy characterization specialized to `m = 1, ϖ = ![1]`. -/
theorem oscillator_quantized_energy_iff_of_multiOscillator {ħ : ℝ} (hħ : 0 < ħ) (E : ℝ) :
    IsOscillatorQuantizedEnergy ħ E ↔ ∃ n : ℕ+, E = ((n : ℝ) - 1 / 2) * ħ := by
  rw [← isMultiOscillatorQuantizedEnergy_unitFreqVec_iff ħ E,
    multiOscillator_quantized_energy_iff unitFreqVec_pos hħ E]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n 0, ?_⟩
    rw [Fin.sum_univ_one, unitFreqVec_apply, mul_one]
  · rintro ⟨n₀, rfl⟩
    refine ⟨fun _ ↦ n₀, ?_⟩
    rw [Fin.sum_univ_one, unitFreqVec_apply, mul_one]

/-! ### Part 3: Joint Intended-Domain Witnesses on `ℂ²` (`m = 2`) -/

/-- Frequency vector `![1, √2]` for two uncoupled harmonic oscillators on `ℂ²` with irrational
frequency ratio. -/
def twoOscIrrationalFreq : Fin 2 → ℝ := ![1, Real.sqrt 2]

/-- Unfolding formula for `twoOscIrrationalFreq`. -/
theorem twoOscIrrationalFreq_def : twoOscIrrationalFreq = ![1, Real.sqrt 2] := by rfl

/-- First coordinate of `twoOscIrrationalFreq`: `twoOscIrrationalFreq 0 = 1`. -/
@[simp, grind =]
theorem twoOscIrrationalFreq_zero : twoOscIrrationalFreq 0 = 1 := by rfl

/-- Second coordinate of `twoOscIrrationalFreq`: `twoOscIrrationalFreq 1 = √2`. -/
@[simp, grind =]
theorem twoOscIrrationalFreq_one : twoOscIrrationalFreq 1 = Real.sqrt 2 := by rfl

/-- Both frequencies in `twoOscIrrationalFreq = ![1, √2]` are strictly positive. -/
theorem twoOscIrrationalFreq_pos : ∀ i : Fin 2, 0 < twoOscIrrationalFreq i := fun i ↦ by
  fin_cases i
  · change 0 < twoOscIrrationalFreq 0
    rw [twoOscIrrationalFreq_zero]
    exact zero_lt_one
  · change 0 < twoOscIrrationalFreq 1
    rw [twoOscIrrationalFreq_one]
    exact Real.sqrt_pos.mpr zero_lt_two

/-- Every off-diagonal frequency ratio of `twoOscIrrationalFreq = ![1, √2]` is irrational. -/
theorem twoOscIrrationalFreq_irrational :
    ∀ i j : Fin 2, i ≠ j → Irrational (twoOscIrrationalFreq i / twoOscIrrationalFreq j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · change Irrational (twoOscIrrationalFreq 0 / twoOscIrrationalFreq 1)
    rw [twoOscIrrationalFreq_zero, twoOscIrrationalFreq_one, one_div]
    exact irrational_sqrt_two.inv
  · change Irrational (twoOscIrrationalFreq 1 / twoOscIrrationalFreq 0)
    rw [twoOscIrrationalFreq_one, twoOscIrrationalFreq_zero, div_one]
    exact irrational_sqrt_two
  · exact False.elim (hij rfl)

/-- Joint symplectic, geometric, and spectral benchmark for two uncoupled harmonic oscillators on
`ℂ²` with irrational frequencies `ϖ = (1, √2)` at Planck constant `ħ > 0` and ground-state energy
`E₀ = (1/2 + √2 / 2) * ħ`:
1. `(ℂ², ω_{ℂ²}, λ_{ℂ²})` is an exact symplectic manifold;
2. the ellipsoid sublevel set `{z ∈ ℂ² | μ_{E₀, ϖ}(z) ≤ 0}` is compact and convex;
3. the ground-state energy `E₀ = (1/2 + √2 / 2) * ħ` is a Tate Rabinowitz quantized energy value;
4. the positive energy `ħ / 4 > 0` is not a Tate Rabinowitz quantized energy value. -/
theorem twoOscillator_irrational_quantized_benchmark {ħ : ℝ} (hħ : 0 < ħ) :
    let E₀ : ℝ := (1 / 2 + Real.sqrt 2 / 2) * ħ
    IsExactSymplecticForm (complexTupleSymplecticForm 2) (complexTupleLiouvilleForm 2) ∧
      (IsCompact { z : Fin 2 → ℂ | multiOscillatorHamiltonian E₀ twoOscIrrationalFreq z ≤ 0 } ∧
        Convex ℝ { z : Fin 2 → ℂ | multiOscillatorHamiltonian E₀ twoOscIrrationalFreq z ≤ 0 }) ∧
      IsMultiOscillatorQuantizedEnergy twoOscIrrationalFreq_pos ħ E₀ ∧
      0 < ħ / 4 ∧ ¬ IsMultiOscillatorQuantizedEnergy twoOscIrrationalFreq_pos ħ (ħ / 4) := by
  dsimp only
  refine ⟨isExactSymplecticForm_complexTuple 2,
    ⟨isCompact_sublevel_multiOscillatorHamiltonian _ twoOscIrrationalFreq_pos,
      convex_sublevel_multiOscillatorHamiltonian _ fun i ↦ (twoOscIrrationalFreq_pos i).le⟩,
    ?_, by linarith, ?_⟩
  · rw [multiOscillator_quantized_energy_iff twoOscIrrationalFreq_pos hħ]
    refine ⟨fun _ ↦ 1, ?_⟩
    rw [Fin.sum_univ_two, twoOscIrrationalFreq_zero, twoOscIrrationalFreq_one]
    push_cast
    ring
  · rw [multiOscillator_quantized_energy_iff twoOscIrrationalFreq_pos hħ]
    rintro ⟨n, hn⟩
    rw [Fin.sum_univ_two, twoOscIrrationalFreq_zero, twoOscIrrationalFreq_one] at hn
    have hn0 : (1 : ℝ) ≤ (n 0 : ℝ) := by exact_mod_cast (n 0).pos
    have hn1 : (1 : ℝ) ≤ (n 1 : ℝ) := by exact_mod_cast (n 1).pos
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hterm1 : 0 < ((n 1 : ℝ) - 1 / 2) * Real.sqrt 2 * ħ :=
      mul_pos (mul_pos (by linarith) hsqrt) hħ
    have hterm0 : ħ / 2 ≤ ((n 0 : ℝ) - 1 / 2) * 1 * ħ := by nlinarith
    linarith

/-- At the ground-state quantized energy `E₀ = (1/2 + √2 / 2) * ħ` (`ħ > 0`), every nonconstant
critical point `(v, τ)` (`τ ≠ 0`) of the irrational two-oscillator Hamiltonian on `ℂ²` is a
coordinate winding orbit `(coordOscillatorLoop E₀ twoOscIrrationalFreq i₀ d r, d / ϖ_{i₀})` with
`d ≠ 0`. -/
theorem twoOscillator_irrational_critical_iff {ħ : ℝ} (hħ : 0 < ħ)
    (v : SmoothLoopSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ, ℂ)) (Fin 2 → ℂ))
    {τ : ℝ} (hτ : τ ≠ 0) :
    let E₀ : ℝ := (1 / 2 + Real.sqrt 2 / 2) * ħ
    IsRabinowitzCriticalPoint (complexTupleSymplecticForm 2)
        (multiOscillatorHamiltonian E₀ twoOscIrrationalFreq) (v, τ) ↔
      ∃ (i₀ : Fin 2) (d : ℤ) (r : AddCircle (1 : ℝ)),
        d ≠ 0 ∧ τ = (d : ℝ) / twoOscIrrationalFreq i₀ ∧
          v = coordOscillatorLoop E₀ twoOscIrrationalFreq i₀ d r := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hE₀ : 0 < (1 / 2 + Real.sqrt 2 / 2) * ħ := mul_pos (by linarith) hħ
  exact isRabinowitzCriticalPoint_multiOscillator_ne_zero_iff hE₀ twoOscIrrationalFreq_pos
    twoOscIrrationalFreq_irrational v hτ

/-- Frequency vector `![1, 1]` for two isotropic uncoupled harmonic oscillators on `ℂ²`. -/
def twoOscIsotropicFreq : Fin 2 → ℝ := ![1, 1]

/-- Unfolding formula for `twoOscIsotropicFreq`. -/
theorem twoOscIsotropicFreq_def : twoOscIsotropicFreq = ![1, 1] := by rfl

/-- Coordinate evaluation of `twoOscIsotropicFreq`: `twoOscIsotropicFreq i = 1` for `i : Fin 2`. -/
@[simp, grind =]
theorem twoOscIsotropicFreq_apply (i : Fin 2) : twoOscIsotropicFreq i = 1 := by
  rw [twoOscIsotropicFreq_def]
  fin_cases i <;> rfl

/-- Every component of `twoOscIsotropicFreq = ![1, 1]` is strictly positive. -/
theorem twoOscIsotropicFreq_pos : ∀ i : Fin 2, 0 < twoOscIsotropicFreq i := fun i ↦ by
  rw [twoOscIsotropicFreq_apply]
  exact zero_lt_one

/-- Exact characterization of the Tate Rabinowitz quantized energy values of the two-dimensional
isotropic harmonic oscillator (`m = 2, ϖ = (1, 1)`): for `ħ > 0`, an energy `E` is quantized if and
only if `E = k * ħ` for some positive integer `k : ℕ+`. -/
theorem isMultiOscillatorQuantizedEnergy_twoOscIsotropic_iff {ħ : ℝ} (hħ : 0 < ħ) (E : ℝ) :
    IsMultiOscillatorQuantizedEnergy twoOscIsotropicFreq_pos ħ E ↔
      ∃ k : ℕ+, E = (k : ℝ) * ħ := by
  rw [multiOscillator_quantized_energy_iff twoOscIsotropicFreq_pos hħ E]
  constructor
  · rintro ⟨n, rfl⟩
    let k : ℕ+ := ⟨(n 0 : ℕ) + (n 1 : ℕ) - 1, by
      have h0 := (n 0).pos
      have h1 := (n 1).pos
      omega⟩
    refine ⟨k, ?_⟩
    rw [Fin.sum_univ_two, twoOscIsotropicFreq_apply, twoOscIsotropicFreq_apply]
    have hk_cast : ((k : ℕ) : ℝ) = (n 0 : ℝ) + (n 1 : ℝ) - 1 := by
      have hge : 1 ≤ (n 0 : ℕ) + (n 1 : ℕ) := by
        have h0 := (n 0).pos
        omega
      change (((n 0 : ℕ) + (n 1 : ℕ) - 1 : ℕ) : ℝ) = (n 0 : ℝ) + (n 1 : ℝ) - 1
      rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_one]
    rw [hk_cast]
    ring
  · rintro ⟨k, rfl⟩
    refine ⟨![k, 1], ?_⟩
    rw [Fin.sum_univ_two, twoOscIsotropicFreq_apply, twoOscIsotropicFreq_apply]
    change (k : ℝ) * ħ = ((k : ℝ) - 1 / 2) * 1 * ħ + (((1 : ℕ+) : ℝ) - 1 / 2) * 1 * ħ
    push_cast
    ring

/-- Dimensional zero-point energy separation: for every `ħ > 0`, the half-quantum energy `ħ / 2` is
a Tate Rabinowitz quantized energy value for the single harmonic oscillator (`m = 1`), whereas it
is not a Tate Rabinowitz quantized energy value for the two-dimensional isotropic harmonic
oscillator (`m = 2, ϖ = (1, 1)`). -/
theorem half_hbar_quantized_single_not_twoOscIsotropic {ħ : ℝ} (hħ : 0 < ħ) :
    IsOscillatorQuantizedEnergy ħ (ħ / 2) ∧
      ¬ IsMultiOscillatorQuantizedEnergy twoOscIsotropicFreq_pos ħ (ħ / 2) := by
  refine ⟨?_, ?_⟩
  · rw [oscillator_quantized_energy_iff hħ (ħ / 2)]
    exact ⟨1, by push_cast; ring⟩
  · rw [isMultiOscillatorQuantizedEnergy_twoOscIsotropic_iff hħ (ħ / 2)]
    rintro ⟨k, hk⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
    nlinarith

end Papers.arxiv_2609_39951
