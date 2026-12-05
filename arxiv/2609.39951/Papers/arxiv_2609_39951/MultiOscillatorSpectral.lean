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

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2609_39951.MultiOscillatorStaircase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Oscillator Spectral Numbers and Theorem B

This module formalizes the shifted action `𝔄̃^E_κ`, chain-level spectral function `σ(ξ)`,
homological spectral numbers `σ(α)` on `MultiHomology`, the shift law `σ(𝔲^r α) = σ(α) + ⟨κ, r⟩`,
the staircase spectral reduction, **Proposition 6.3 (`torprop2`)** characterizing finite
staircase spectral numbers, the `ℤ[ℤ^m]`-quantized energy value predicate and **Theorem B**
showing that quantized energy values for `m` uncoupled harmonic oscillators are
`∑ i, (n_i - 1 / 2) ϖ_i ħ` (`n : Fin m → ℕ+`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.shiftedGenAction`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiChainSpectral`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiSpectralNumber`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiSpectralNumberDeg`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiSpectralNumber_shift`:
  shifted action `𝔄̃^E_κ`, chain and homology spectral numbers `σ`, and the shift law
  `σ(𝔲^r α) = σ(α) + ⟨κ, r⟩`.
* `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiSpectralNumber_staircaseEmbed`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiSpectralNumber_staircaseHomologyShift`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.staircaseSpectral_isFinite_iff`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.staircaseSpectral_trichotomy`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiSpectralNumber_trichotomy`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.multiSpectralNumber_shift_isFinite_iff`:
  staircase reduction, Proposition 6.3 (`torprop2`), and ambient `H_*` spectral trichotomy.
* `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.HasMultiCircleSpectralNumberDeg`,
  `Papers.arxiv_2609_39951.IsMultiOscillatorQuantizedEnergy`,
  `Papers.arxiv_2609_39951.IsMultiTateQuantizedEnergy`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.isMultiTateQuantizedEnergy_iff`,
  `Papers.arxiv_2609_39951.multiOscillator_quantized_energy_iff`,
  `Papers.arxiv_2609_39951.setOf_isMultiOscillatorQuantizedEnergy`:
  `ℤ[ℤ^m]`-quantized energy condition and **Theorem B** (`E = ∑ i, (n_i - 1 / 2) ϖ_i ħ`).

## Source correspondence

* `rabquant16.tex`, Section 1 (Theorem B) and Section 6
  ("Several uncoupled harmonic oscillators", Proposition `\ref{torprop2}` and proof of Theorem B).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_39951

namespace MultiOscillatorSpectrum

section SpectralNumbers

variable {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)

/-- Shifted action functional `\widetilde{\mathfrak{A}}^E_\kappa(u^\pm_{\nu, k}) =
\mathfrak{A}^E_\kappa(u^\pm_{\nu, k}) + \frac{\nu \hbar}{2}`. -/
def shiftedGenAction (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (k : Fin m → ℤ) : ℝ :=
  S.genAction E κ ν k + ν.toReal * ħ / 2

lemma shiftedGenAction_def (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (k : Fin m → ℤ) :
    S.shiftedGenAction E κ ħ ν k = S.genAction E κ ν k + ν.toReal * ħ / 2 :=
  rfl

@[simp, grind =]
lemma shiftedGenAction_apply (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (k : Fin m → ℤ) :
    S.shiftedGenAction E κ ħ ν k = dotIntReal κ k + E * S.omegaSeq ν + ν.toReal * ħ / 2 := by
  rw [shiftedGenAction_def, S.genAction_apply]

/-- Uniform shift identity under `k ↦ k + r` (`ν ↦ ν + ζ_r`):
`\widetilde{\mathfrak{A}}^E_\kappa(u^+_{\nu, k + r}) =
\widetilde{\mathfrak{A}}^E_\kappa(u^+_{\nu, k}) + \langle \kappa, r \rangle`. -/
theorem shiftedGenAction_add_vec (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (k r : Fin m → ℤ) :
    S.shiftedGenAction E κ ħ ν (k + r) =
      S.shiftedGenAction E κ ħ ν k + dotIntReal κ r := by
  rw [shiftedGenAction_apply, shiftedGenAction_apply, dotIntReal_add_right]
  ring

/-- Relation to `sigmaAux` along the staircase `k = β^+_\nu(\ell)`:
`\widetilde{\mathfrak{A}}^E_\kappa(u^+_{\nu - \ell, \beta^+_\nu(\ell)}) =
\Sigma_\nu(\ell) + \frac{\nu \hbar}{2}`. -/
theorem shiftedGenAction_betaPlus (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (ℓ : ℤ) :
    S.shiftedGenAction E κ ħ (ν.shift (-ℓ)) (S.betaPlus ν ℓ) =
      S.sigmaAux E κ ħ ν ℓ + ν.toReal * ħ / 2 := by
  rw [shiftedGenAction_def, S.sigmaAux_apply, S.genAction_apply, ShiftedIndex.toReal_shift]
  push_cast
  ring

/-- Chain-level spectral quantity `σ(ξ) = sup { \widetilde{\mathfrak{A}}^E_\kappa(u^+_{\nu -
\zeta_k, k}) | ξ k ≠ 0 } ∈ [-∞, ∞]` for `ξ : MultiOscillatorChain m (ν.twoMul + 1)`. -/
def multiChainSpectral (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (ξ : MultiOscillatorChain m (ν.twoMul + 1)) : EReal :=
  sSup { (S.shiftedGenAction E κ ħ (ν.shift (-zetaVec k)) k : EReal) |
    (k : Fin m → ℤ) (_ : ξ k ≠ 0) }

theorem multiChainSpectral_def (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (ξ : MultiOscillatorChain m (ν.twoMul + 1)) :
    S.multiChainSpectral E κ ħ ν ξ =
      sSup { (S.shiftedGenAction E κ ħ (ν.shift (-zetaVec k)) k : EReal) |
        (k : Fin m → ℤ) (_ : ξ k ≠ 0) } :=
  rfl

/-- Homology spectral number `σ(α) = inf { σ(ξ) | [ξ] = α }` on `S.MultiHomology (ν.twoMul + 1)`. -/
def multiSpectralNumber (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (α : S.MultiHomology (ν.twoMul + 1)) : EReal :=
  sInf { S.multiChainSpectral E κ ħ ν ξ.1 |
    (ξ : S.MultiCycles (ν.twoMul + 1)) (_ : S.multiHomologyMk (ν.twoMul + 1) ξ = α) }

theorem multiSpectralNumber_def (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (α : S.MultiHomology (ν.twoMul + 1)) :
    S.multiSpectralNumber E κ ħ ν α =
      sInf { S.multiChainSpectral E κ ħ ν ξ.1 |
        (ξ : S.MultiCycles (ν.twoMul + 1)) (_ : S.multiHomologyMk (ν.twoMul + 1) ξ = α) } :=
  rfl

/-- Degree-uniform homology spectral number `σ(α)` defined for any degree `n : ℤ` and
`α : S.MultiHomology n`. -/
def multiSpectralNumberDeg (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) {n : ℤ}
    (α : S.MultiHomology n) : EReal :=
  sInf { sSup { (S.shiftedGenAction E κ ħ
      ((⟨(n - (m : ℤ)) / 2⟩ : ShiftedIndex m).shift (-zetaVec k)) k : EReal) |
        (k : Fin m → ℤ) (_ : ξ.1 k ≠ 0) } |
    (ξ : S.MultiCycles n) (_ : S.multiHomologyMk n ξ = α) }

theorem multiSpectralNumberDeg_cast (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) {n₁ n₂ : ℤ} (h : n₁ = n₂)
    (α : S.MultiHomology n₁) :
    S.multiSpectralNumberDeg E κ ħ (S.multiHomologyCast h α) =
      S.multiSpectralNumberDeg E κ ħ α := by
  subst h
  rfl

@[simp]
theorem multiSpectralNumberDeg_twoMul_add_one (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (α : S.MultiHomology (ν.twoMul + 1)) :
    S.multiSpectralNumberDeg E κ ħ α = S.multiSpectralNumber E κ ħ ν α := by
  have hidx : (⟨(ν.twoMul + 1 - (m : ℤ)) / 2⟩ : ShiftedIndex m) = ν := by
    ext
    rw [ShiftedIndex.twoMul_def]
    have h : 2 * ν.offset + (m : ℤ) - 1 + 1 - (m : ℤ) = ν.offset * 2 := by ring
    rw [h, Int.mul_ediv_cancel _ (by omega)]
  simp only [multiSpectralNumberDeg, multiSpectralNumber, multiChainSpectral, hidx]

/-- Chain-level shift identity `σ(𝔘^r ξ) = σ(ξ) + ⟨κ, r⟩` for `ξ ≠ 0`. -/
theorem multiChainSpectral_shift (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (r : Fin m → ℤ) {ξ : MultiOscillatorChain m (ν.twoMul + 1)} (_hξ : ξ ≠ 0) :
    S.multiChainSpectral E κ ħ (ν.shift (zetaVec r))
        (multiChainCast (by rw [ShiftedIndex.twoMul_shift]; omega)
          (multiShiftChain r (ν.twoMul + 1) ξ)) =
      S.multiChainSpectral E κ ħ ν ξ + (dotIntReal κ r : EReal) := by
  let ξ' := multiChainCast (by rw [ShiftedIndex.twoMul_shift]; omega :
    (ν.twoMul + 1) + 2 * zetaVec r = (ν.shift (zetaVec r)).twoMul + 1)
    (multiShiftChain r (ν.twoMul + 1) ξ)
  change S.multiChainSpectral E κ ħ (ν.shift (zetaVec r)) ξ' = _
  have hshift_val (k : Fin m → ℤ) :
      S.shiftedGenAction E κ ħ ((ν.shift (zetaVec r)).shift (-zetaVec k)) k =
        S.shiftedGenAction E κ ħ (ν.shift (-zetaVec (k - r))) (k - r) + dotIntReal κ r := by
    have hidx : (ν.shift (zetaVec r)).shift (-zetaVec k) = ν.shift (-zetaVec (k - r)) := by
      rw [ShiftedIndex.shift_shift, map_sub]; congr 1; omega
    rw [hidx, ← S.shiftedGenAction_add_vec, sub_add_cancel]
  apply le_antisymm
  · rw [multiChainSpectral_def]
    refine sSup_le ?_
    rintro _ ⟨k, hk, rfl⟩
    have hk' : ξ (k - r) ≠ 0 := by
      simpa [ξ', multiChainCast_apply, multiShiftChain_apply] using hk
    rw [hshift_val k, EReal.coe_add]
    exact add_le_add_left (le_sSup (Set.mem_ofPred_eq.mpr ⟨k - r, hk', rfl⟩)) _
  · have hle_sub : S.multiChainSpectral E κ ħ ν ξ ≤
        S.multiChainSpectral E κ ħ (ν.shift (zetaVec r)) ξ' + (-dotIntReal κ r : EReal) := by
      rw [multiChainSpectral_def]
      refine sSup_le ?_
      rintro _ ⟨k, hk, rfl⟩
      have hk' : ξ' (k + r) ≠ 0 := by
        simpa [ξ', multiChainCast_apply, multiShiftChain_apply, add_sub_cancel_right] using hk
      have hv := hshift_val (k + r)
      rw [add_sub_cancel_right] at hv
      have hreal : S.shiftedGenAction E κ ħ (ν.shift (-zetaVec k)) k =
          S.shiftedGenAction E κ ħ ((ν.shift (zetaVec r)).shift (-zetaVec (k + r))) (k + r) +
            (-dotIntReal κ r) := by
        linarith
      rw [hreal, EReal.coe_add]
      exact add_le_add_left (le_sSup (Set.mem_ofPred_eq.mpr ⟨k + r, hk', rfl⟩)) _
    cases hA : S.multiChainSpectral E κ ħ ν ξ with
    | bot => simp
    | top =>
      rw [hA] at hle_sub
      cases hB : S.multiChainSpectral E κ ħ (ν.shift (zetaVec r)) ξ' with
      | bot => simp [hB, ← EReal.coe_neg] at hle_sub
      | top => simp
      | coe b =>
        rw [hB, ← EReal.coe_neg, ← EReal.coe_add] at hle_sub
        exact absurd hle_sub (not_le_of_gt (EReal.coe_lt_top _))
    | coe a =>
      rw [hA] at hle_sub
      cases hB : S.multiChainSpectral E κ ħ (ν.shift (zetaVec r)) ξ' with
      | bot =>
        rw [hB, ← EReal.coe_neg] at hle_sub
        simp only [EReal.bot_add] at hle_sub
        exact absurd hle_sub (not_le_of_gt (EReal.bot_lt_coe _))
      | top => simp
      | coe b =>
        rw [hB, ← EReal.coe_neg, ← EReal.coe_add] at hle_sub
        rw [← EReal.coe_add]
        exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp hle_sub])

/-- **Homology spectral-number shift law**: for any `r : Fin m → ℤ` and
`0 ≠ α ∈ H_{2ν + 1}`, `σ(𝔲^r α) = σ(α) + ⟨κ, r⟩`. -/
theorem multiSpectralNumber_shift (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (r : Fin m → ℤ) {α : S.MultiHomology (ν.twoMul + 1)} (hα : α ≠ 0) :
    S.multiSpectralNumber E κ ħ (ν.shift (zetaVec r))
        (S.multiHomologyCast (by rw [ShiftedIndex.twoMul_shift]; omega)
          (S.multiShiftHomology r (ν.twoMul + 1) α)) =
      S.multiSpectralNumber E κ ħ ν α + (dotIntReal κ r : EReal) := by
  have hdeg : (ν.twoMul + 1) + 2 * zetaVec r = (ν.shift (zetaVec r)).twoMul + 1 := by
    rw [ShiftedIndex.twoMul_shift]; omega
  let α' := S.multiHomologyCast hdeg (S.multiShiftHomology r (ν.twoMul + 1) α)
  change S.multiSpectralNumber E κ ħ (ν.shift (zetaVec r)) α' = _
  have hcyc_ne {n : ℤ} {β : S.MultiHomology n} (hβ : β ≠ 0)
      {ξ : S.MultiCycles n} (hξ : S.multiHomologyMk n ξ = β) : ξ.1 ≠ 0 := by
    intro h0
    apply hβ
    rw [← hξ]
    have : ξ = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hcm : ∀ (a b : ℤ) (h : a = b) (η : S.MultiCycles a),
      S.multiHomologyCast h (S.multiHomologyMk a η) =
        S.multiHomologyMk b (h ▸ η) := by rintro a _ rfl _; rfl
  have hval : ∀ (a b : ℤ) (h : a = b) (η : S.MultiCycles a),
      (h ▸ η : S.MultiCycles b).1 = multiChainCast h η.1 := by rintro a _ rfl _; ext _; rfl
  have hmap_rep (ξ : S.MultiCycles (ν.twoMul + 1))
      (hξ : S.multiHomologyMk (ν.twoMul + 1) ξ = α) :
      let ξ' : S.MultiCycles ((ν.shift (zetaVec r)).twoMul + 1) :=
        S.multiOddCycleOfChain (ν.shift (zetaVec r))
          (multiChainCast hdeg (multiShiftChain r (ν.twoMul + 1) ξ.1))
      S.multiHomologyMk ((ν.shift (zetaVec r)).twoMul + 1) ξ' = α' := by
    dsimp only [α']
    rw [← hξ, S.multiShiftHomology_mk, hcm _ _ hdeg]
    refine congrArg (S.multiHomologyMk ((ν.shift (zetaVec r)).twoMul + 1)) (Subtype.ext ?_)
    rw [hval _ _ hdeg]
    rfl
  have hinv_rep (ζ : S.MultiCycles ((ν.shift (zetaVec r)).twoMul + 1))
      (hζ : S.multiHomologyMk ((ν.shift (zetaVec r)).twoMul + 1) ζ = α') :
      let ξ : S.MultiCycles (ν.twoMul + 1) := S.multiOddCycleOfChain ν
        ((multiShiftChain r (ν.twoMul + 1)).symm (multiChainCast hdeg.symm ζ.1))
      S.multiHomologyMk (ν.twoMul + 1) ξ = α ∧
        multiChainCast hdeg (multiShiftChain r (ν.twoMul + 1) ξ.1) = ζ.1 := by
    have hinv_eq : multiChainCast hdeg (multiShiftChain r (ν.twoMul + 1)
        ((multiShiftChain r (ν.twoMul + 1)).symm (multiChainCast hdeg.symm ζ.1))) = ζ.1 := by
      rw [AddEquiv.apply_symm_apply]
      ext k
      rw [multiChainCast_apply, multiChainCast_apply]
    refine ⟨?_, hinv_eq⟩
    let ξ : S.MultiCycles (ν.twoMul + 1) := S.multiOddCycleOfChain ν
      ((multiShiftChain r (ν.twoMul + 1)).symm (multiChainCast hdeg.symm ζ.1))
    have h1 : S.multiHomologyMk ((ν.shift (zetaVec r)).twoMul + 1)
        (S.multiOddCycleOfChain (ν.shift (zetaVec r))
          (multiChainCast hdeg (multiShiftChain r (ν.twoMul + 1) ξ.1))) =
        S.multiHomologyCast hdeg
          (S.multiShiftHomology r (ν.twoMul + 1) (S.multiHomologyMk (ν.twoMul + 1) ξ)) := by
      rw [S.multiShiftHomology_mk, hcm _ _ hdeg]
      refine congrArg (S.multiHomologyMk _) (Subtype.ext ?_)
      rw [hval _ _ hdeg]
      rfl
    have heq_emb : S.multiHomologyCast hdeg
        (S.multiShiftHomology r (ν.twoMul + 1) (S.multiHomologyMk (ν.twoMul + 1) ξ)) = α' := by
      rw [← h1, ← hζ]
      refine congrArg (S.multiHomologyMk _) (Subtype.ext ?_)
      exact hinv_eq
    exact (S.multiShiftHomology r (ν.twoMul + 1)).injective
      ((S.multiHomologyCast hdeg).injective heq_emb)
  apply le_antisymm
  · rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    rw [multiSpectralNumber_def]
    refine le_sInf ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have hξne := hcyc_ne hα hξ
    have hrep := hmap_rep ξ hξ
    have hle : S.multiSpectralNumber E κ ħ (ν.shift (zetaVec r)) α' ≤
        S.multiChainSpectral E κ ħ (ν.shift (zetaVec r))
          (multiChainCast hdeg (multiShiftChain r (ν.twoMul + 1) ξ.1)) :=
      sInf_le (Set.mem_ofPred_eq.mpr ⟨_, hrep, rfl⟩)
    rw [S.multiChainSpectral_shift E κ ħ ν r hξne] at hle
    exact EReal.sub_le_of_le_add hle
  · rw [multiSpectralNumber_def]
    refine le_sInf ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨hrep, hinveq⟩ := hinv_rep ζ hζ
    have hξne := hcyc_ne hα hrep
    have hle : S.multiSpectralNumber E κ ħ ν α ≤ S.multiChainSpectral E κ ħ ν
        ((multiShiftChain r (ν.twoMul + 1)).symm (multiChainCast hdeg.symm ζ.1)) :=
      sInf_le (Set.mem_ofPred_eq.mpr ⟨S.multiOddCycleOfChain ν _, hrep, rfl⟩)
    have hsh := S.multiChainSpectral_shift E κ ħ ν r hξne
    rw [hinveq] at hsh
    calc S.multiSpectralNumber E κ ħ ν α + (dotIntReal κ r : EReal)
        ≤ S.multiChainSpectral E κ ħ ν
            ((multiShiftChain r (ν.twoMul + 1)).symm (multiChainCast hdeg.symm ζ.1)) +
            (dotIntReal κ r : EReal) :=
          add_le_add_left hle (dotIntReal κ r : EReal)
      _ = S.multiChainSpectral E κ ħ (ν.shift (zetaVec r)) ζ.1 := hsh.symm

private lemma degreeCosetEquiv_staircaseVec_symm_eq {n : ℤ} {k : Fin m → ℤ}
    (h0 : ((S.degreeCosetEquiv n).symm k).1 = 0) :
    k = S.staircaseVec n (zetaVec k) := by
  have h2 := S.degreeCosetEquiv_symm_snd n k
  calc k = S.degreeCosetEquiv n ((S.degreeCosetEquiv n).symm k) :=
      ((S.degreeCosetEquiv n).apply_symm_apply k).symm
    _ = S.degreeCosetEquiv n (0, zetaVec k) := by
      congr 1; exact Prod.ext h0 h2
    _ = S.staircaseVec n (zetaVec k) := rfl

/-- Dropping nonzero `U`-cosets does not increase `multiChainSpectral`: for any
`ξ : MultiOscillatorChain m (ν.twoMul + 1)`,
`σ(staircaseEmbed (staircaseProj ξ)) ≤ σ(ξ)`. -/
theorem multiChainSpectral_staircaseEmbed_staircaseProj_le (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (ξ : MultiOscillatorChain m (ν.twoMul + 1)) :
    S.multiChainSpectral E κ ħ ν
        (S.staircaseEmbed (ν.twoMul + 1) (S.staircaseProj (ν.twoMul + 1) ξ)) ≤
      S.multiChainSpectral E κ ħ ν ξ := by
  rw [multiChainSpectral_def, multiChainSpectral_def]
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  rw [staircaseEmbed_apply] at hk
  split_ifs at hk with h0
  · have hcos := S.degreeCosetEquiv_staircaseVec_symm_eq h0
    change S.staircaseProj (ν.twoMul + 1) ξ (zetaVec k) ≠ 0 at hk
    rw [staircaseProj_apply, ← hcos] at hk
    exact le_sSup (Set.mem_ofPred_eq.mpr ⟨k, hk, rfl⟩)
  · exact absurd rfl hk

/-- Staircase spectral number: for `αB : S.StaircaseHomology (ν.twoMul + 1)`,
`S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed _ αB)` equals the infimum of
`S.multiChainSpectral E κ ħ ν (S.staircaseEmbed _ ξB)` over staircase representatives `ξB`
of `αB`. -/
theorem multiSpectralNumber_staircaseEmbed (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (αB : S.StaircaseHomology (ν.twoMul + 1)) :
    S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) =
      sInf { S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) ξB.1) |
        (ξB : S.StaircaseCycles (ν.twoMul + 1))
        (_ : S.staircaseHomologyMk (ν.twoMul + 1) ξB = αB) } := by
  apply le_antisymm
  · rw [multiSpectralNumber_def]
    refine le_sInf ?_
    rintro _ ⟨ξB, hξB, rfl⟩
    refine sInf_le (Set.mem_ofPred_eq.mpr ⟨⟨S.staircaseEmbed _ ξB.1, by
      change S.multiBoundary _ _ = 0
      rw [S.multiBoundary_twoMul_add_one]; rfl⟩, ?_, rfl⟩)
    rw [← hξB, S.staircaseHomologyEmbed_mk]
  · refine le_sInf ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    let ξB : S.StaircaseCycles (ν.twoMul + 1) :=
      S.staircaseOddCycleOfChain ν (S.staircaseProj (ν.twoMul + 1) ξ.1)
    have hrep : S.staircaseHomologyMk (ν.twoMul + 1) ξB = αB := by
      have hp := congrArg (S.staircaseHomologyProj (ν.twoMul + 1)) hξ
      rw [S.staircaseHomologyProj_staircaseHomologyEmbed] at hp
      rw [← hp]
      rfl
    have hle1 : sInf { S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) η.1) |
          (η : S.StaircaseCycles (ν.twoMul + 1))
          (_ : S.staircaseHomologyMk (ν.twoMul + 1) η = αB) } ≤
        S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) ξB.1) :=
      sInf_le (Set.mem_ofPred_eq.mpr ⟨ξB, hrep, rfl⟩)
    have hle2 : S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) ξB.1) ≤
        S.multiChainSpectral E κ ħ ν ξ.1 := by
      rw [coe_staircaseOddCycleOfChain]
      exact S.multiChainSpectral_staircaseEmbed_staircaseProj_le E κ ħ ν ξ.1
    exact hle1.trans hle2

/-- Chain-level staircase spectral formula:
`σ(staircaseEmbed ξB) = sup { Sigma_ν(ℓ) + ν ħ / 2 | ξB ℓ ≠ 0 }`. -/
theorem multiChainSpectral_staircaseEmbed (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (ξB : StaircaseChain (ν.twoMul + 1)) :
    S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) ξB) =
      sSup { ((S.sigmaAux E κ ħ ν ℓ + ν.toReal * ħ / 2 : ℝ) : EReal) |
        (ℓ : ℤ) (_ : ξB ℓ ≠ 0) } := by
  apply le_antisymm
  · rw [multiChainSpectral_def]
    refine sSup_le ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [staircaseEmbed_apply] at hk
    split_ifs at hk with h0
    · have hcos := S.degreeCosetEquiv_staircaseVec_symm_eq h0
      rw [hcos, staircaseVec_twoMul_add_one, S.zetaVec_betaPlus, S.shiftedGenAction_betaPlus]
      exact le_sSup (Set.mem_ofPred_eq.mpr ⟨zetaVec k, hk, rfl⟩)
    · exact absurd rfl hk
  · refine sSup_le ?_
    rintro _ ⟨ℓ, hℓ, rfl⟩
    have hval : S.shiftedGenAction E κ ħ (ν.shift (-zetaVec (S.betaPlus ν ℓ))) (S.betaPlus ν ℓ) =
        S.sigmaAux E κ ħ ν ℓ + ν.toReal * ħ / 2 := by
      rw [S.zetaVec_betaPlus, S.shiftedGenAction_betaPlus]
    have hk : S.staircaseEmbed (ν.twoMul + 1) ξB (S.betaPlus ν ℓ) ≠ 0 := by
      rw [← S.staircaseVec_twoMul_add_one ν ℓ, staircaseEmbed_apply_staircaseVec]
      exact hℓ
    rw [← hval]
    exact le_sSup (Set.mem_ofPred_eq.mpr ⟨S.betaPlus ν ℓ, hk, rfl⟩)

private theorem ereal_eq_top_of_forall_real_le {x : EReal}
    (h : ∀ M : ℝ, (M : EReal) ≤ x) : x = ⊤ := by
  induction x with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe r => exact absurd (EReal.coe_le_coe_iff.mp (h (r + 1))) (by linarith)
  | top => rfl

private theorem ereal_eq_bot_of_forall_le_real {x : EReal}
    (h : ∀ M : ℝ, x ≤ (M : EReal)) : x = ⊥ := by
  induction x with
  | bot => rfl
  | coe r => exact absurd (EReal.coe_le_coe_iff.mp (h (r - 1))) (by linarith)
  | top => exact absurd (h 0) (not_le_of_gt (EReal.coe_lt_top 0))

private theorem hasInfinitePosSupport_of_staircaseMk_ne_zero (ν : ShiftedIndex m)
    {ξB : S.StaircaseCycles (ν.twoMul + 1)} {αB : S.StaircaseHomology (ν.twoMul + 1)}
    (hξ : S.staircaseHomologyMk (ν.twoMul + 1) ξB = αB) (hα : αB ≠ 0) :
    StaircaseHasInfinitePosSupport ξB.1 := by
  intro hfin
  apply hα
  rw [← hξ, S.staircaseHomologyMk_eq_zero_iff]
  have hdeg : (ν.twoMul + 1) + 1 = (ν.shift 1).twoMul := by
    rw [ShiftedIndex.twoMul_shift]; omega
  obtain ⟨ζ, hζ⟩ := S.mem_range_staircaseBoundary_of_hasFinitePos ν hfin
  refine ⟨staircaseChainCast hdeg.symm ζ, ?_⟩
  ext ℓ
  have hpt := congrFun hζ ℓ
  rw [staircaseChainCast_apply] at hpt
  rw [← hpt]
  clear hpt hζ
  have hbd : ∀ (a b : ℤ) (h : a = b) (η : StaircaseChain a),
      S.staircaseBoundary b (staircaseChainCast h η) ℓ = S.staircaseBoundary a η ℓ := by
    rintro a _ rfl _; rfl
  exact hbd (ν.shift 1).twoMul ((ν.twoMul + 1) + 1) hdeg.symm ζ

/-- Staircase shift invariance of spectral numbers:
`σ(staircaseEmbed (staircaseHomologyShift ν αB)) =
σ(staircaseEmbed αB) + κ (S.coordIdx (ν.shift 1))`. -/
theorem multiSpectralNumber_staircaseHomologyShift (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) {αB : S.StaircaseHomology (ν.twoMul + 1)} (hα : αB ≠ 0) :
    S.multiSpectralNumber E κ ħ (ν.shift 1)
        (S.staircaseHomologyEmbed ((ν.shift 1).twoMul + 1) (S.staircaseHomologyShift ν αB)) =
      S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) +
        (κ (S.coordIdx (ν.shift 1)) : EReal) := by
  have hsh := S.multiShiftHomologySingle_staircaseHomologyEmbed ν αB
  have hα_emb : S.staircaseHomologyEmbed (ν.twoMul + 1) αB ≠ 0 := by
    rwa [Ne, S.staircaseHomologyEmbed_eq_zero_iff]
  have hsp := S.multiSpectralNumber_shift E κ ħ ν (stdBasisInt m (S.coordIdx (ν.shift 1))) hα_emb
  have hz : zetaVec (stdBasisInt m (S.coordIdx (ν.shift 1))) = 1 := zetaVec_stdBasisInt _
  have hdot : dotIntReal κ (stdBasisInt m (S.coordIdx (ν.shift 1))) =
      κ (S.coordIdx (ν.shift 1)) := dotIntReal_stdBasisInt κ _
  rw [hdot] at hsp
  have hdeg1 : (ν.twoMul + 1) + 2 = (ν.shift 1).twoMul + 1 := by
    rw [ShiftedIndex.twoMul_shift]; omega
  have hdeg_cast : ∀ (n₁ n₂ : ℤ) (hn : n₁ = n₂) (β : S.MultiHomology n₁),
      S.multiSpectralNumberDeg E κ ħ (S.multiHomologyCast hn β) =
        S.multiSpectralNumberDeg E κ ħ β := fun _ _ ↦ S.multiSpectralNumberDeg_cast E κ ħ
  have hsp_deg : S.multiSpectralNumberDeg E κ ħ
      (S.multiShiftHomology (stdBasisInt m (S.coordIdx (ν.shift 1))) (ν.twoMul + 1)
        (S.staircaseHomologyEmbed (ν.twoMul + 1) αB)) =
      S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) +
        (κ (S.coordIdx (ν.shift 1)) : EReal) := by
    rw [← hsp, ← S.multiSpectralNumberDeg_twoMul_add_one, hdeg_cast]
  have heq_single : S.multiShiftHomologySingle (S.coordIdx (ν.shift 1)) (ν.twoMul + 1)
      (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) =
      S.multiHomologyCast (by rw [hz, mul_one])
        (S.multiShiftHomology (stdBasisInt m (S.coordIdx (ν.shift 1))) (ν.twoMul + 1)
          (S.staircaseHomologyEmbed (ν.twoMul + 1) αB)) := rfl
  rw [← S.multiSpectralNumberDeg_twoMul_add_one E κ ħ (ν.shift 1),
    ← hdeg_cast _ _ hdeg1.symm _, ← hsh, heq_single, hdeg_cast, hsp_deg]

private lemma staircaseSpectral_negHalfDim_lt (hϖ : ∀ i, 0 < ϖ i)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    {αB : S.StaircaseHomology ((ShiftedIndex.negHalfDim m).twoMul + 1)}
    (hα : αB ≠ 0) (hlt : E < ∑ i : Fin m, (κ i - ħ / 2) * ϖ i) :
    S.multiSpectralNumber E κ ħ (ShiftedIndex.negHalfDim m)
      (S.staircaseHomologyEmbed ((ShiftedIndex.negHalfDim m).twoMul + 1) αB) = ⊤ := by
  let c : ℝ := ∑ i : Fin m, (κ i - ħ / 2) * ϖ i
  let ν₀ : ShiftedIndex m := ShiftedIndex.negHalfDim m
  obtain ⟨C, hC⟩ := S.exists_abs_gammaAux_le hϖ E κ ħ
  have hω_atTop := S.tendsto_omegaSeq_pos_shift_atTop hϖ
  rw [Filter.tendsto_atTop_atTop] at hω_atTop
  rw [S.multiSpectralNumber_staircaseEmbed, eq_top_iff]
  refine le_sInf ?_
  rintro _ ⟨ξB, hξB, rfl⟩
  rw [top_le_iff]
  refine ereal_eq_top_of_forall_real_le fun M ↦ ?_
  have hpos : 0 < c - E := by linarith
  obtain ⟨L₀, hL₀⟩ := hω_atTop ((M - ν₀.toReal * ħ / 2 + C) / (c - E))
  have hinf := S.hasInfinitePosSupport_of_staircaseMk_ne_zero ν₀ hξB hα
  obtain ⟨ℓ, _, hℓne⟩ := (staircaseHasInfinitePosSupport_iff ξB.1).mp hinf (max (L₀ : ℤ) 1)
  let ℓn : ℕ := ℓ.toNat
  have hℓn_coe : (ℓn : ℤ) = ℓ := Int.toNat_of_nonneg (by omega)
  have hσ_val : S.sigmaAux E κ ħ ν₀ ℓ + ν₀.toReal * ħ / 2 ≥ M := by
    rw [← hℓn_coe, S.sigmaAux_negHalfDim_eq_gammaAux]
    have hmul : M - ν₀.toReal * ħ / 2 + C ≤
        S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓn : ℤ)) * (c - E) :=
      (div_le_iff₀ hpos).mp (hL₀ ℓn (by omega))
    have hga : -C ≤ S.gammaAux E κ ħ ℓn := (abs_le.mp (hC ℓn (by omega))).1
    dsimp only [c] at hmul
    linarith
  rw [S.multiChainSpectral_staircaseEmbed]
  exact (EReal.coe_le_coe_iff.mpr hσ_val).trans
    (le_sSup (Set.mem_ofPred_eq.mpr ⟨ℓ, hℓne, rfl⟩))

private lemma staircaseSpectral_negHalfDim_gt (hϖ : ∀ i, 0 < ϖ i)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    {αB : S.StaircaseHomology ((ShiftedIndex.negHalfDim m).twoMul + 1)}
    (hgt : ∑ i : Fin m, (κ i - ħ / 2) * ϖ i < E) :
    S.multiSpectralNumber E κ ħ (ShiftedIndex.negHalfDim m)
      (S.staircaseHomologyEmbed ((ShiftedIndex.negHalfDim m).twoMul + 1) αB) = ⊥ := by
  let c : ℝ := ∑ i : Fin m, (κ i - ħ / 2) * ϖ i
  let ν₀ : ShiftedIndex m := ShiftedIndex.negHalfDim m
  obtain ⟨C, hC⟩ := S.exists_abs_gammaAux_le hϖ E κ ħ
  have hω_atTop := S.tendsto_omegaSeq_pos_shift_atTop hϖ
  rw [Filter.tendsto_atTop_atTop] at hω_atTop
  have hbd : ∀ (a b : ℤ) (h : a = b) (η : StaircaseChain a) (ℓ : ℤ),
      S.staircaseBoundary b (staircaseChainCast h η) ℓ = S.staircaseBoundary a η ℓ := by
    rintro a _ rfl _ _; rfl
  obtain ⟨ξB, hξB⟩ := S.staircaseHomologyMk_surjective (ν₀.twoMul + 1) αB
  refine ereal_eq_bot_of_forall_le_real fun M ↦ ?_
  have hpos : 0 < E - c := by linarith
  obtain ⟨L₀, hL₀⟩ := hω_atTop ((ν₀.toReal * ħ / 2 + C - M) / (E - c))
  let L : ℤ := max (L₀ : ℤ) 1
  let ξL : StaircaseChain (ν₀.twoMul + 1) := fun ℓ ↦ if L ≤ ℓ then ξB.1 ℓ else 0
  have hdiff_fin : StaircaseHasFinitePosSupport (ξB.1 - ξL) := by
    refine ⟨L, fun ℓ hℓ ↦ ?_⟩
    have h1 : L ≤ ℓ := by omega
    dsimp only [Pi.sub_apply, ξL]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, sub_self]
  have hrep : S.staircaseHomologyMk (ν₀.twoMul + 1)
      (S.staircaseOddCycleOfChain ν₀ ξL) = αB := by
    rw [← hξB]; symm; rw [S.staircaseHomologyMk_eq_iff, coe_staircaseOddCycleOfChain]
    have hdeg : (ν₀.twoMul + 1) + 1 = (ν₀.shift 1).twoMul := by
      rw [ShiftedIndex.twoMul_shift]; omega
    obtain ⟨ζ, hζ⟩ := S.mem_range_staircaseBoundary_of_hasFinitePos ν₀ hdiff_fin
    refine ⟨staircaseChainCast hdeg.symm ζ, ?_⟩
    ext ℓ
    have hpt := congrFun hζ ℓ
    rw [staircaseChainCast_apply] at hpt
    rw [← hpt]
    exact hbd (ν₀.shift 1).twoMul ((ν₀.twoMul + 1) + 1) hdeg.symm ζ ℓ
  have hsup_le : S.multiChainSpectral E κ ħ ν₀ (S.staircaseEmbed (ν₀.twoMul + 1) ξL) ≤
      (M : EReal) := by
    rw [S.multiChainSpectral_staircaseEmbed]; refine sSup_le ?_
    rintro _ ⟨ℓ, hℓ_ne, rfl⟩
    have hLℓ : L ≤ ℓ := by
      by_contra hnot; apply hℓ_ne; dsimp only [ξL]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    let ℓn : ℕ := ℓ.toNat
    have hℓn_coe : (ℓn : ℤ) = ℓ := Int.toNat_of_nonneg (by omega)
    have hσ_le : S.sigmaAux E κ ħ ν₀ ℓ + ν₀.toReal * ħ / 2 ≤ M := by
      rw [← hℓn_coe, S.sigmaAux_negHalfDim_eq_gammaAux]
      have hmul : ν₀.toReal * ħ / 2 + C - M ≤
          S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓn : ℤ)) * (E - c) :=
        (div_le_iff₀ hpos).mp (hL₀ ℓn (by omega))
      have hga : S.gammaAux E κ ħ ℓn ≤ C := (abs_le.mp (hC ℓn (by omega))).2
      dsimp only [c] at hmul; linarith
    exact EReal.coe_le_coe_iff.mpr hσ_le
  rw [S.multiSpectralNumber_staircaseEmbed]
  exact (sInf_le (Set.mem_ofPred_eq.mpr
    ⟨S.staircaseOddCycleOfChain ν₀ ξL, hrep, rfl⟩)).trans hsup_le

private lemma staircaseSpectral_negHalfDim_isFinite_iff (hϖ : ∀ i, 0 < ϖ i)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    {αB : S.StaircaseHomology ((ShiftedIndex.negHalfDim m).twoMul + 1)}
    (hα : αB ≠ 0) :
    (S.multiSpectralNumber E κ ħ (ShiftedIndex.negHalfDim m)
        (S.staircaseHomologyEmbed ((ShiftedIndex.negHalfDim m).twoMul + 1) αB) ≠ ⊤ ∧
      S.multiSpectralNumber E κ ħ (ShiftedIndex.negHalfDim m)
        (S.staircaseHomologyEmbed ((ShiftedIndex.negHalfDim m).twoMul + 1) αB) ≠ ⊥) ↔
      E = ∑ i : Fin m, (κ i - ħ / 2) * ϖ i := by
  let c : ℝ := ∑ i : Fin m, (κ i - ħ / 2) * ϖ i
  let ν₀ : ShiftedIndex m := ShiftedIndex.negHalfDim m
  rcases lt_trichotomy E c with hlt | heq | hgt
  · have htop := S.staircaseSpectral_negHalfDim_lt hϖ E κ ħ hα hlt
    exact ⟨fun ⟨hntop, _⟩ ↦ absurd htop hntop, fun h ↦ absurd h (by linarith)⟩
  · obtain ⟨C, hC⟩ := S.exists_abs_gammaAux_le hϖ E κ ħ
    have hbd : ∀ (a b : ℤ) (h : a = b) (η : StaircaseChain a) (ℓ : ℤ),
        S.staircaseBoundary b (staircaseChainCast h η) ℓ = S.staircaseBoundary a η ℓ := by
      rintro a _ rfl _ _; rfl
    obtain ⟨ξB, hξB⟩ := S.staircaseHomologyMk_surjective (ν₀.twoMul + 1) αB
    let ξ₁ : StaircaseChain (ν₀.twoMul + 1) := fun ℓ ↦ if 1 ≤ ℓ then ξB.1 ℓ else 0
    have hdiff_fin : StaircaseHasFinitePosSupport (ξB.1 - ξ₁) := by
      refine ⟨1, fun ℓ hℓ ↦ ?_⟩
      have h1 : 1 ≤ ℓ := by omega
      dsimp only [Pi.sub_apply, ξ₁]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, sub_self]
    have hrep : S.staircaseHomologyMk (ν₀.twoMul + 1)
        (S.staircaseOddCycleOfChain ν₀ ξ₁) = αB := by
      rw [← hξB]; symm; rw [S.staircaseHomologyMk_eq_iff, coe_staircaseOddCycleOfChain]
      have hdeg : (ν₀.twoMul + 1) + 1 = (ν₀.shift 1).twoMul := by
        rw [ShiftedIndex.twoMul_shift]; omega
      obtain ⟨ζ, hζ⟩ := S.mem_range_staircaseBoundary_of_hasFinitePos ν₀ hdiff_fin
      refine ⟨staircaseChainCast hdeg.symm ζ, ?_⟩
      ext ℓ
      have hpt := congrFun hζ ℓ
      rw [staircaseChainCast_apply] at hpt
      rw [← hpt]
      exact hbd (ν₀.shift 1).twoMul ((ν₀.twoMul + 1) + 1) hdeg.symm ζ ℓ
    have hup : S.multiSpectralNumber E κ ħ ν₀ (S.staircaseHomologyEmbed _ αB) ≤
        ((C + ν₀.toReal * ħ / 2 : ℝ) : EReal) := by
      rw [S.multiSpectralNumber_staircaseEmbed]
      refine (sInf_le (Set.mem_ofPred_eq.mpr
        ⟨S.staircaseOddCycleOfChain ν₀ ξ₁, hrep, rfl⟩)).trans ?_
      rw [S.multiChainSpectral_staircaseEmbed]
      refine sSup_le ?_
      rintro _ ⟨ℓ, hℓ_ne, rfl⟩
      have h1 : 1 ≤ ℓ := by
        by_contra hnot; apply hℓ_ne; dsimp only [ξ₁]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      let ℓn : ℕ := ℓ.toNat
      have hℓn_coe : (ℓn : ℤ) = ℓ := Int.toNat_of_nonneg (by omega)
      have hγ_le := hC ℓn (by omega)
      have hσ_le : S.sigmaAux E κ ħ ν₀ ℓ + ν₀.toReal * ħ / 2 ≤ C + ν₀.toReal * ħ / 2 := by
        rw [← hℓn_coe, S.sigmaAux_negHalfDim_eq_gammaAux]
        have hsub0 : c - E = 0 := by linarith
        dsimp only [c] at hsub0
        rw [hsub0, zero_mul, add_zero]
        linarith [(abs_le.mp hγ_le).2]
      exact EReal.coe_le_coe_iff.mpr hσ_le
    have hlo : ((-C + ν₀.toReal * ħ / 2 : ℝ) : EReal) ≤
        S.multiSpectralNumber E κ ħ ν₀ (S.staircaseHomologyEmbed _ αB) := by
      rw [S.multiSpectralNumber_staircaseEmbed]
      refine le_sInf ?_
      rintro _ ⟨η, hη, rfl⟩
      have hinf := S.hasInfinitePosSupport_of_staircaseMk_ne_zero ν₀ hη hα
      obtain ⟨ℓ, _, hℓne⟩ := (staircaseHasInfinitePosSupport_iff η.1).mp hinf 1
      let ℓn : ℕ := ℓ.toNat
      have hℓn_coe : (ℓn : ℤ) = ℓ := Int.toNat_of_nonneg (by omega)
      have hγ_le := hC ℓn (by omega)
      have hσ_ge : -C + ν₀.toReal * ħ / 2 ≤
          S.sigmaAux E κ ħ ν₀ ℓ + ν₀.toReal * ħ / 2 := by
        rw [← hℓn_coe, S.sigmaAux_negHalfDim_eq_gammaAux]
        have hsub0 : c - E = 0 := by linarith
        dsimp only [c] at hsub0
        rw [hsub0, zero_mul, add_zero]
        linarith [(abs_le.mp hγ_le).1]
      rw [S.multiChainSpectral_staircaseEmbed]
      exact (EReal.coe_le_coe_iff.mpr hσ_ge).trans
        (le_sSup (Set.mem_ofPred_eq.mpr ⟨ℓ, hℓne, rfl⟩))
    have hfin : S.multiSpectralNumber E κ ħ ν₀ (S.staircaseHomologyEmbed _ αB) ≠ ⊤ ∧
        S.multiSpectralNumber E κ ħ ν₀ (S.staircaseHomologyEmbed _ αB) ≠ ⊥ :=
      ⟨fun htop ↦ by rw [htop] at hup; exact EReal.top_ne_coe _ (le_antisymm hup le_top),
       fun hbot ↦ by rw [hbot] at hlo; exact EReal.bot_ne_coe _ (le_antisymm bot_le hlo)⟩
    exact ⟨fun _ ↦ heq, fun _ ↦ hfin⟩
  · have hbot := S.staircaseSpectral_negHalfDim_gt hϖ E κ ħ (αB := αB) hgt
    exact ⟨fun ⟨_, hnbot⟩ ↦ absurd hbot hnbot, fun h ↦ absurd h (by linarith)⟩

private theorem isFinite_ereal_add_coe {x : EReal} {c : ℝ} :
    (x + (c : EReal) ≠ ⊤ ∧ x + (c : EReal) ≠ ⊥) ↔ (x ≠ ⊤ ∧ x ≠ ⊥) := by
  cases x <;> simp [← EReal.coe_add]

private theorem ereal_add_coe_eq_bot_iff {x : EReal} {c : ℝ} :
    x + (c : EReal) = ⊥ ↔ x = ⊥ := by
  cases x <;> simp [← EReal.coe_add]

private lemma staircaseSpectral_step_equiv (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) {αB : S.StaircaseHomology (ν.twoMul + 1)} (hα : αB ≠ 0) :
    (S.multiSpectralNumber E κ ħ (ν.shift 1)
        (S.staircaseHomologyEmbed ((ν.shift 1).twoMul + 1) (S.staircaseHomologyShift ν αB)) ≠ ⊤ ∧
      S.multiSpectralNumber E κ ħ (ν.shift 1)
        (S.staircaseHomologyEmbed ((ν.shift 1).twoMul + 1)
          (S.staircaseHomologyShift ν αB)) ≠ ⊥) ↔
      (S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ≠ ⊤ ∧
        S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ≠ ⊥) := by
  rw [S.multiSpectralNumber_staircaseHomologyShift E κ ħ ν hα, isFinite_ereal_add_coe]

private lemma staircaseSpectral_shift_cast {a b : ShiftedIndex m} (hab : a = b) (E : ℝ)
    (κ : Fin m → ℝ) (ħ : ℝ) {P : Prop} (γ : S.StaircaseHomology (a.twoMul + 1)) (hγ : γ ≠ 0)
    (hiff : (S.multiSpectralNumber E κ ħ a (S.staircaseHomologyEmbed (a.twoMul + 1) γ) ≠ ⊤ ∧
      S.multiSpectralNumber E κ ħ a (S.staircaseHomologyEmbed (a.twoMul + 1) γ) ≠ ⊥) ↔ P) :
    ∃ δ : S.StaircaseHomology (b.twoMul + 1), δ ≠ 0 ∧
      ((S.multiSpectralNumber E κ ħ b (S.staircaseHomologyEmbed (b.twoMul + 1) δ) ≠ ⊤ ∧
        S.multiSpectralNumber E κ ħ b (S.staircaseHomologyEmbed (b.twoMul + 1) δ) ≠ ⊥) ↔ P) := by
  subst hab
  exact ⟨γ, hγ, hiff⟩

private lemma staircaseSpectral_nat_shift_iff (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (n : ℕ) :
    ∀ (ν : ShiftedIndex m) (αB : S.StaircaseHomology (ν.twoMul + 1)), αB ≠ 0 →
      ∃ βB : S.StaircaseHomology ((ν.shift (n : ℤ)).twoMul + 1), βB ≠ 0 ∧
        ((S.multiSpectralNumber E κ ħ (ν.shift (n : ℤ))
          (S.staircaseHomologyEmbed ((ν.shift (n : ℤ)).twoMul + 1) βB) ≠ ⊤ ∧
          S.multiSpectralNumber E κ ħ (ν.shift (n : ℤ))
            (S.staircaseHomologyEmbed ((ν.shift (n : ℤ)).twoMul + 1) βB) ≠ ⊥) ↔
          (S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ≠ ⊤ ∧
            S.multiSpectralNumber E κ ħ ν
              (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ≠ ⊥)) := by
  induction n with
  | zero =>
    intro ν αB hα
    have h0 : ν.shift ((0 : ℕ) : ℤ) = ν := by simp
    exact S.staircaseSpectral_shift_cast h0.symm E κ ħ αB hα Iff.rfl
  | succ n ih =>
    intro ν αB hα
    have hα1 : S.staircaseHomologyShift ν αB ≠ 0 := by rwa [Ne, AddEquiv.map_eq_zero_iff]
    obtain ⟨βB, hβB, hiff⟩ := ih (ν.shift 1) (S.staircaseHomologyShift ν αB) hα1
    have hsh : (ν.shift 1).shift (n : ℤ) = ν.shift ((n + 1 : ℕ) : ℤ) := by
      ext; simp [ShiftedIndex.offset_shift]; omega
    exact S.staircaseSpectral_shift_cast hsh E κ ħ βB hβB
      (hiff.trans (S.staircaseSpectral_step_equiv E κ ħ ν hα))

private lemma staircaseSpectral_nat_neg_shift_iff (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (n : ℕ) :
    ∀ (ν : ShiftedIndex m) (αB : S.StaircaseHomology (ν.twoMul + 1)), αB ≠ 0 →
      ∃ βB : S.StaircaseHomology ((ν.shift (-(n : ℤ))).twoMul + 1), βB ≠ 0 ∧
        ((S.multiSpectralNumber E κ ħ (ν.shift (-(n : ℤ)))
          (S.staircaseHomologyEmbed ((ν.shift (-(n : ℤ))).twoMul + 1) βB) ≠ ⊤ ∧
          S.multiSpectralNumber E κ ħ (ν.shift (-(n : ℤ)))
            (S.staircaseHomologyEmbed ((ν.shift (-(n : ℤ))).twoMul + 1) βB) ≠ ⊥) ↔
          (S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ≠ ⊤ ∧
            S.multiSpectralNumber E κ ħ ν
              (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ≠ ⊥)) := by
  induction n with
  | zero =>
    intro ν αB hα
    have h0 : ν.shift (-(0 : ℕ) : ℤ) = ν := by simp
    exact S.staircaseSpectral_shift_cast h0.symm E κ ħ αB hα Iff.rfl
  | succ n ih =>
    intro ν αB hα
    let ν' := ν.shift (-1)
    have hν' : ν'.shift 1 = ν := by ext; simp [ν']
    let α' : S.StaircaseHomology (ν'.twoMul + 1) :=
      (S.staircaseHomologyShift ν').symm (hν'.symm ▸ αB)
    have hα' : α' ≠ 0 := by
      intro h0
      apply hα
      have h1 : S.staircaseHomologyShift ν' α' = 0 := by rw [h0, map_zero]
      dsimp only [α'] at h1
      rw [AddEquiv.apply_symm_apply] at h1
      have h2 : ∀ (a b : ShiftedIndex m) (h : a = b)
          (x : S.StaircaseHomology (b.twoMul + 1)),
          (h.symm ▸ x : S.StaircaseHomology (a.twoMul + 1)) = 0 → x = 0 := by
        rintro a _ rfl x hx; exact hx
      exact h2 _ _ hν' αB h1
    have hstep := S.staircaseSpectral_step_equiv E κ ħ ν' hα'
    have hwrap : (S.multiSpectralNumber E κ ħ (ν'.shift 1)
        (S.staircaseHomologyEmbed ((ν'.shift 1).twoMul + 1)
          (S.staircaseHomologyShift ν' α')) ≠ ⊤ ∧
      S.multiSpectralNumber E κ ħ (ν'.shift 1)
        (S.staircaseHomologyEmbed ((ν'.shift 1).twoMul + 1)
          (S.staircaseHomologyShift ν' α')) ≠ ⊥) ↔
      (S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ≠ ⊤ ∧
        S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ≠ ⊥) := by
      dsimp only [α']
      rw [AddEquiv.apply_symm_apply]
      have h2 : ∀ (a b : ShiftedIndex m) (h : a = b) (x : S.StaircaseHomology (b.twoMul + 1)),
          (S.multiSpectralNumber E κ ħ a (S.staircaseHomologyEmbed (a.twoMul + 1)
            (h.symm ▸ x)) ≠ ⊤ ∧
          S.multiSpectralNumber E κ ħ a (S.staircaseHomologyEmbed (a.twoMul + 1)
            (h.symm ▸ x)) ≠ ⊥) ↔
          (S.multiSpectralNumber E κ ħ b (S.staircaseHomologyEmbed (b.twoMul + 1) x) ≠ ⊤ ∧
          S.multiSpectralNumber E κ ħ b (S.staircaseHomologyEmbed (b.twoMul + 1) x) ≠ ⊥) := by
        rintro a _ rfl x; exact Iff.rfl
      exact h2 _ _ hν' αB
    obtain ⟨βB, hβB, hiff⟩ := ih ν' α' hα'
    have hsh : ν'.shift (-(n : ℤ)) = ν.shift (-((n + 1 : ℕ) : ℤ)) := by
      ext; simp [ν']
    exact S.staircaseSpectral_shift_cast hsh E κ ħ βB hβB (hiff.trans (hstep.symm.trans hwrap))

/-- Finiteness characterization of staircase spectral numbers: for any nonzero staircase homology
class `αB : S.StaircaseHomology (ν.twoMul + 1)` with `hϖ : ∀ i, 0 < ϖ i`,
the spectral number `S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed _ αB)` is finite
(`≠ ⊤ ∧ ≠ ⊥`) if and only if `E = ∑ i : Fin m, (κ i - ħ / 2) * ϖ i`. -/
theorem staircaseSpectral_isFinite_iff (hϖ : ∀ i, 0 < ϖ i)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    {αB : S.StaircaseHomology (ν.twoMul + 1)} (hα : αB ≠ 0) :
    (S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ≠ ⊤ ∧
      S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ≠ ⊥) ↔
      E = ∑ i : Fin m, (κ i - ħ / 2) * ϖ i := by
  let ν₀ : ShiftedIndex m := ShiftedIndex.negHalfDim m
  let d : ℤ := ν₀.offset - ν.offset
  by_cases hd : 0 ≤ d
  · obtain ⟨βB, hβB, hiff⟩ := S.staircaseSpectral_nat_shift_iff E κ ħ d.toNat ν αB hα
    have hν₀ : ν.shift (d.toNat : ℤ) = ν₀ := by
      ext; rw [ShiftedIndex.offset_shift, Int.toNat_of_nonneg hd]; dsimp only [d]; omega
    obtain ⟨δ, hδ, hiff'⟩ := S.staircaseSpectral_shift_cast hν₀ E κ ħ βB hβB hiff
    exact hiff'.symm.trans (S.staircaseSpectral_negHalfDim_isFinite_iff hϖ E κ ħ hδ)
  · have hd_neg : 0 ≤ -d := by omega
    obtain ⟨βB, hβB, hiff⟩ := S.staircaseSpectral_nat_neg_shift_iff E κ ħ (-d).toNat ν αB hα
    have hν₀ : ν.shift (-((-d).toNat : ℤ)) = ν₀ := by
      ext; rw [ShiftedIndex.offset_shift, Int.toNat_of_nonneg hd_neg]; dsimp only [d]; omega
    obtain ⟨δ, hδ, hiff'⟩ := S.staircaseSpectral_shift_cast hν₀ E κ ħ βB hβB hiff
    exact hiff'.symm.trans (S.staircaseSpectral_negHalfDim_isFinite_iff hϖ E κ ħ hδ)

private lemma staircaseSpectral_step_lt_gt (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) {αB : S.StaircaseHomology (ν.twoMul + 1)} (hα : αB ≠ 0) :
    (S.multiSpectralNumber E κ ħ (ν.shift 1)
        (S.staircaseHomologyEmbed ((ν.shift 1).twoMul + 1)
          (S.staircaseHomologyShift ν αB)) = ⊤ ↔
      S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊤) ∧
    (S.multiSpectralNumber E κ ħ (ν.shift 1)
        (S.staircaseHomologyEmbed ((ν.shift 1).twoMul + 1)
          (S.staircaseHomologyShift ν αB)) = ⊥ ↔
      S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊥) := by
  rw [S.multiSpectralNumber_staircaseHomologyShift E κ ħ ν hα]
  exact ⟨EReal.add_coe_eq_top_iff, ereal_add_coe_eq_bot_iff⟩

private lemma staircaseSpectral_shift_cast_tri {a b : ShiftedIndex m} (hab : a = b) (E : ℝ)
    (κ : Fin m → ℝ) (ħ : ℝ) {P Q : Prop} (γ : S.StaircaseHomology (a.twoMul + 1)) (hγ : γ ≠ 0)
    (ht : S.multiSpectralNumber E κ ħ a (S.staircaseHomologyEmbed (a.twoMul + 1) γ) = ⊤ ↔ P)
    (hb : S.multiSpectralNumber E κ ħ a (S.staircaseHomologyEmbed (a.twoMul + 1) γ) = ⊥ ↔ Q) :
    ∃ δ : S.StaircaseHomology (b.twoMul + 1), δ ≠ 0 ∧
      (S.multiSpectralNumber E κ ħ b (S.staircaseHomologyEmbed (b.twoMul + 1) δ) = ⊤ ↔ P) ∧
      (S.multiSpectralNumber E κ ħ b (S.staircaseHomologyEmbed (b.twoMul + 1) δ) = ⊥ ↔ Q) := by
  subst hab
  exact ⟨γ, hγ, ht, hb⟩

private lemma staircaseSpectral_nat_shift_tri (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (n : ℕ) :
    ∀ (ν : ShiftedIndex m) (αB : S.StaircaseHomology (ν.twoMul + 1)), αB ≠ 0 →
      ∃ βB : S.StaircaseHomology ((ν.shift (n : ℤ)).twoMul + 1), βB ≠ 0 ∧
        (S.multiSpectralNumber E κ ħ (ν.shift (n : ℤ))
          (S.staircaseHomologyEmbed ((ν.shift (n : ℤ)).twoMul + 1) βB) = ⊤ ↔
          S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊤) ∧
        (S.multiSpectralNumber E κ ħ (ν.shift (n : ℤ))
          (S.staircaseHomologyEmbed ((ν.shift (n : ℤ)).twoMul + 1) βB) = ⊥ ↔
          S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊥) := by
  induction n with
  | zero =>
    intro ν αB hα
    exact S.staircaseSpectral_shift_cast_tri (by simp) E κ ħ αB hα Iff.rfl Iff.rfl
  | succ n ih =>
    intro ν αB hα
    have hα1 : S.staircaseHomologyShift ν αB ≠ 0 := by rwa [Ne, AddEquiv.map_eq_zero_iff]
    obtain ⟨βB, hβB, ht_ih, hb_ih⟩ := ih (ν.shift 1) (S.staircaseHomologyShift ν αB) hα1
    have hsh : (ν.shift 1).shift (n : ℤ) = ν.shift ((n + 1 : ℕ) : ℤ) := by
      ext; simp [ShiftedIndex.offset_shift]; omega
    obtain ⟨ht_step, hb_step⟩ := S.staircaseSpectral_step_lt_gt E κ ħ ν hα
    exact S.staircaseSpectral_shift_cast_tri hsh E κ ħ βB hβB
      (ht_ih.trans ht_step) (hb_ih.trans hb_step)

private lemma staircaseSpectral_nat_neg_shift_tri (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (n : ℕ) :
    ∀ (ν : ShiftedIndex m) (αB : S.StaircaseHomology (ν.twoMul + 1)), αB ≠ 0 →
      ∃ βB : S.StaircaseHomology ((ν.shift (-(n : ℤ))).twoMul + 1), βB ≠ 0 ∧
        (S.multiSpectralNumber E κ ħ (ν.shift (-(n : ℤ)))
          (S.staircaseHomologyEmbed ((ν.shift (-(n : ℤ))).twoMul + 1) βB) = ⊤ ↔
          S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊤) ∧
        (S.multiSpectralNumber E κ ħ (ν.shift (-(n : ℤ)))
          (S.staircaseHomologyEmbed ((ν.shift (-(n : ℤ))).twoMul + 1) βB) = ⊥ ↔
          S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊥) := by
  induction n with
  | zero =>
    intro ν αB hα
    exact S.staircaseSpectral_shift_cast_tri (by simp) E κ ħ αB hα Iff.rfl Iff.rfl
  | succ n ih =>
    intro ν αB hα
    let ν' := ν.shift (-1)
    have hν' : ν'.shift 1 = ν := by ext; simp [ν']
    let α' : S.StaircaseHomology (ν'.twoMul + 1) :=
      (S.staircaseHomologyShift ν').symm (hν'.symm ▸ αB)
    have hα' : α' ≠ 0 := by
      intro h0; apply hα
      have h1 : S.staircaseHomologyShift ν' α' = 0 := by rw [h0, map_zero]
      dsimp only [α'] at h1; rw [AddEquiv.apply_symm_apply] at h1
      have h2 : ∀ (a b : ShiftedIndex m) (h : a = b)
          (x : S.StaircaseHomology (b.twoMul + 1)),
          (h.symm ▸ x : S.StaircaseHomology (a.twoMul + 1)) = 0 → x = 0 := by
        rintro a _ rfl x hx; exact hx
      exact h2 _ _ hν' αB h1
    obtain ⟨ht_step, hb_step⟩ := S.staircaseSpectral_step_lt_gt E κ ħ ν' hα'
    have hwrap_t : S.multiSpectralNumber E κ ħ (ν'.shift 1)
        (S.staircaseHomologyEmbed ((ν'.shift 1).twoMul + 1)
          (S.staircaseHomologyShift ν' α')) = ⊤ ↔
        S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊤ := by
      dsimp only [α']; rw [AddEquiv.apply_symm_apply]
      have h2 : ∀ (a b : ShiftedIndex m) (h : a = b) (x : S.StaircaseHomology (b.twoMul + 1)),
          (S.multiSpectralNumber E κ ħ a
            (S.staircaseHomologyEmbed (a.twoMul + 1) (h.symm ▸ x)) = ⊤) ↔
          (S.multiSpectralNumber E κ ħ b (S.staircaseHomologyEmbed (b.twoMul + 1) x) = ⊤) := by
        rintro a _ rfl x; exact Iff.rfl
      exact h2 _ _ hν' αB
    have hwrap_b : S.multiSpectralNumber E κ ħ (ν'.shift 1)
        (S.staircaseHomologyEmbed ((ν'.shift 1).twoMul + 1)
          (S.staircaseHomologyShift ν' α')) = ⊥ ↔
        S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊥ := by
      dsimp only [α']; rw [AddEquiv.apply_symm_apply]
      have h2 : ∀ (a b : ShiftedIndex m) (h : a = b) (x : S.StaircaseHomology (b.twoMul + 1)),
          (S.multiSpectralNumber E κ ħ a
            (S.staircaseHomologyEmbed (a.twoMul + 1) (h.symm ▸ x)) = ⊥) ↔
          (S.multiSpectralNumber E κ ħ b (S.staircaseHomologyEmbed (b.twoMul + 1) x) = ⊥) := by
        rintro a _ rfl x; exact Iff.rfl
      exact h2 _ _ hν' αB
    obtain ⟨βB, hβB, ht_ih, hb_ih⟩ := ih ν' α' hα'
    have hsh : ν'.shift (-(n : ℤ)) = ν.shift (-((n + 1 : ℕ) : ℤ)) := by
      ext; simp [ν']
    exact S.staircaseSpectral_shift_cast_tri hsh E κ ħ βB hβB
      (ht_ih.trans (ht_step.symm.trans hwrap_t)) (hb_ih.trans (hb_step.symm.trans hwrap_b))

/-- Complete `EReal` trichotomy for staircase spectral numbers: for any nonzero staircase homology
class `αB ∈ H^B_{2ν+1}` and `hϖ : ∀ i, 0 < ϖ i`, `σ(αB) = ⊤` when
`E < ∑ i, (κ i - ħ / 2) * ϖ i`, `σ(αB) ∈ ℝ` when `E = ∑ i, (κ i - ħ / 2) * ϖ i`,
and `σ(αB) = ⊥` when `E > ∑ i, (κ i - ħ / 2) * ϖ i`. -/
theorem staircaseSpectral_trichotomy (hϖ : ∀ i, 0 < ϖ i)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    {αB : S.StaircaseHomology (ν.twoMul + 1)} (hα : αB ≠ 0) :
    (E < ∑ i : Fin m, (κ i - ħ / 2) * ϖ i →
        S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊤) ∧
      (E = ∑ i : Fin m, (κ i - ħ / 2) * ϖ i →
        ∃ v : ℝ, S.multiSpectralNumber E κ ħ ν
          (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = (v : EReal)) ∧
      (∑ i : Fin m, (κ i - ħ / 2) * ϖ i < E →
        S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊥) := by
  let ν₀ : ShiftedIndex m := ShiftedIndex.negHalfDim m
  let d : ℤ := ν₀.offset - ν.offset
  have hlt_gt : (E < ∑ i : Fin m, (κ i - ħ / 2) * ϖ i →
        S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊤) ∧
      (∑ i : Fin m, (κ i - ħ / 2) * ϖ i < E →
        S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) = ⊥) := by
    by_cases hd : 0 ≤ d
    · obtain ⟨βB, hβB, ht, hb⟩ := S.staircaseSpectral_nat_shift_tri E κ ħ d.toNat ν αB hα
      have hν₀ : ν.shift (d.toNat : ℤ) = ν₀ := by
        ext; rw [ShiftedIndex.offset_shift, Int.toNat_of_nonneg hd]; dsimp only [d]; omega
      obtain ⟨δ, hδ, ht', hb'⟩ := S.staircaseSpectral_shift_cast_tri hν₀ E κ ħ βB hβB ht hb
      exact ⟨fun h ↦ ht'.mp (S.staircaseSpectral_negHalfDim_lt hϖ E κ ħ hδ h),
        fun h ↦ hb'.mp (S.staircaseSpectral_negHalfDim_gt hϖ E κ ħ h)⟩
    · have hd_neg : 0 ≤ -d := by omega
      obtain ⟨βB, hβB, ht, hb⟩ := S.staircaseSpectral_nat_neg_shift_tri E κ ħ (-d).toNat ν αB hα
      have hν₀ : ν.shift (-((-d).toNat : ℤ)) = ν₀ := by
        ext; rw [ShiftedIndex.offset_shift, Int.toNat_of_nonneg hd_neg]; dsimp only [d]; omega
      obtain ⟨δ, hδ, ht', hb'⟩ := S.staircaseSpectral_shift_cast_tri hν₀ E κ ħ βB hβB ht hb
      exact ⟨fun h ↦ ht'.mp (S.staircaseSpectral_negHalfDim_lt hϖ E κ ħ hδ h),
        fun h ↦ hb'.mp (S.staircaseSpectral_negHalfDim_gt hϖ E κ ħ h)⟩
  refine ⟨hlt_gt.1, fun heq ↦ ?_, hlt_gt.2⟩
  have hfin := (S.staircaseSpectral_isFinite_iff hϖ E κ ħ ν hα).mpr heq
  cases hval : S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) with
  | bot => exact absurd hval hfin.2
  | top => exact absurd hval hfin.1
  | coe v => exact ⟨v, rfl⟩

private lemma multiChainSpectral_cosetProj_le (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (u : ZeroSumSubgroup m)
    (ξ : MultiOscillatorChain m (ν.twoMul + 1)) :
    S.multiChainSpectral E κ ħ ν
        (S.staircaseEmbed (ν.twoMul + 1) (S.chainDecompEquiv (ν.twoMul + 1) ξ u)) +
        (dotIntReal κ u.1 : EReal) ≤
      S.multiChainSpectral E κ ħ ν ξ := by
  rw [← EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
  rw [multiChainSpectral_def]
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  rw [staircaseEmbed_apply] at hk
  split_ifs at hk with h0
  · have hcos : k = S.staircaseVec (ν.twoMul + 1) (zetaVec k) :=
      S.degreeCosetEquiv_staircaseVec_symm_eq h0
    have hidx : k + u.1 = S.degreeCosetEquiv (ν.twoMul + 1) (u, zetaVec k) := by
      rw [S.degreeCosetEquiv_add, ← hcos]
    have hξu : ξ (k + u.1) ≠ 0 := by
      rw [hidx]; exact hk
    have hζu : zetaVec (k + u.1) = zetaVec k := by
      rw [map_add, mem_zeroSumSubgroup_iff.mp u.2, add_zero]
    have hval : S.shiftedGenAction E κ ħ (ν.shift (-zetaVec k)) k =
        S.shiftedGenAction E κ ħ (ν.shift (-zetaVec (k + u.1))) (k + u.1) -
          dotIntReal κ u.1 := by
      rw [hζu, S.shiftedGenAction_add_vec, add_sub_cancel_right]
    rw [hval, EReal.coe_sub]
    refine EReal.sub_le_sub (le_sSup (Set.mem_ofPred_eq.mpr ⟨k + u.1, hξu, rfl⟩)) le_rfl
  · exact absurd rfl hk

private lemma cyclesDecompEquiv_symm_bound (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (η : ZeroSumSubgroup m → S.StaircaseCycles (ν.twoMul + 1))
    {M : ZeroSumSubgroup m → ℝ}
    (hη_le : ∀ u, S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) (η u).1) ≤
      (M u : EReal))
    {B : ℝ} (hMB : ∀ u, (η u).1 ≠ 0 → M u + dotIntReal κ u.1 ≤ B) :
    S.multiChainSpectral E κ ħ ν ((S.cyclesDecompEquiv (ν.twoMul + 1)).symm η).1 ≤
      (B : EReal) := by
  let ξ : S.MultiCycles (ν.twoMul + 1) := (S.cyclesDecompEquiv (ν.twoMul + 1)).symm η
  rw [multiChainSpectral_def]
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  let u := ((S.degreeCosetEquiv (ν.twoMul + 1)).symm k).1
  let ℓ := ((S.degreeCosetEquiv (ν.twoMul + 1)).symm k).2
  have hk_val : ξ.1 k = (η u).1 ℓ := rfl
  have hη_ne : (η u).1 ≠ 0 := fun h0 ↦ hk (by rw [hk_val, h0]; rfl)
  let k₀ := S.staircaseVec (ν.twoMul + 1) ℓ
  have hsub_u : k = k₀ + u.1 := by
    have hk_eq := ((S.degreeCosetEquiv (ν.twoMul + 1)).apply_symm_apply k).symm
    change k = S.degreeCosetEquiv (ν.twoMul + 1) (u, ℓ) at hk_eq
    rwa [S.degreeCosetEquiv_add] at hk_eq
  have hζ₀ : zetaVec k₀ = ℓ := S.zetaVec_staircaseVec (ν.twoMul + 1) ℓ
  have hζk : zetaVec k = ℓ := by
    rw [hsub_u, map_add, hζ₀, mem_zeroSumSubgroup_iff.mp u.2, add_zero]
  have hk₀_ne : S.staircaseEmbed (ν.twoMul + 1) (η u).1 k₀ ≠ 0 := by
    have hηu_ne : (η u).1 ℓ ≠ 0 := by rwa [← hk_val]
    rwa [staircaseEmbed_apply_staircaseVec]
  have hmem_k₀ : ((S.shiftedGenAction E κ ħ (ν.shift (-zetaVec k₀)) k₀ : ℝ) : EReal) ≤
      S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) (η u).1) := by
    rw [multiChainSpectral_def]
    exact le_sSup (Set.mem_ofPred_eq.mpr ⟨k₀, hk₀_ne, rfl⟩)
  have hle_u := hmem_k₀.trans (hη_le u)
  have hact : S.shiftedGenAction E κ ħ (ν.shift (-zetaVec k)) k =
      S.shiftedGenAction E κ ħ (ν.shift (-zetaVec k₀)) k₀ + dotIntReal κ u.1 := by
    rw [hζk, hζ₀, hsub_u, S.shiftedGenAction_add_vec]
  rw [hact, EReal.coe_add]
  have h1 : (S.shiftedGenAction E κ ħ (ν.shift (-zetaVec k₀)) k₀ : EReal) +
      (dotIntReal κ u.1 : EReal) ≤ ((M u + dotIntReal κ u.1 : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add hle_u le_rfl
  exact h1.trans (EReal.coe_le_coe_iff.mpr (hMB u hη_ne))

/-- Ambient `H_{2ν+1}` spectral-number trichotomy: for every nonzero homology class
`α : S.MultiHomology (ν.twoMul + 1)` (`α ≠ 0`, without restricting to `B_*`) and
`hϖ : ∀ i, 0 < ϖ i`,
* `σ(α) = ⊤` when `E < ∑ i, (κ i - ħ / 2) * ϖ i`;
* `σ(α) = ⊥` when `E > ∑ i, (κ i - ħ / 2) * ϖ i`;
* `σ(α) ∈ ℝ` when `E = ∑ i, (κ i - ħ / 2) * ϖ i` and `α` has finite `U`-support. -/
theorem multiSpectralNumber_trichotomy (hϖ : ∀ i, 0 < ϖ i)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    {α : S.MultiHomology (ν.twoMul + 1)} (hα : α ≠ 0) :
    (E < ∑ i : Fin m, (κ i - ħ / 2) * ϖ i → S.multiSpectralNumber E κ ħ ν α = ⊤) ∧
      (E = ∑ i : Fin m, (κ i - ħ / 2) * ϖ i →
        ({ u : ZeroSumSubgroup m |
          S.homologyDecompEquiv (ν.twoMul + 1) α u ≠ 0 }).Finite →
        ∃ v : ℝ, S.multiSpectralNumber E κ ħ ν α = (v : EReal)) ∧
      (∑ i : Fin m, (κ i - ħ / 2) * ϖ i < E → S.multiSpectralNumber E κ ħ ν α = ⊥) := by
  let c : ℝ := ∑ i : Fin m, (κ i - ħ / 2) * ϖ i
  have hdec_ne : ∃ u : ZeroSumSubgroup m, S.homologyDecompEquiv (ν.twoMul + 1) α u ≠ 0 := by
    by_contra hall; push Not at hall; apply hα
    exact (S.homologyDecompEquiv (ν.twoMul + 1)).injective (funext hall |>.trans (map_zero _).symm)
  obtain ⟨u₀, hu₀⟩ := hdec_ne
  let αu : S.StaircaseHomology (ν.twoMul + 1) := S.homologyDecompEquiv (ν.twoMul + 1) α u₀
  have htop_fn : E < c → S.multiSpectralNumber E κ ħ ν α = ⊤ := fun hlt ↦ by
    rw [multiSpectralNumber_def, eq_top_iff]
    refine le_sInf ?_; rintro _ ⟨ξ, hξ, rfl⟩; rw [top_le_iff]
    let ξu : S.StaircaseCycles (ν.twoMul + 1) :=
      S.staircaseOddCycleOfChain ν (S.chainDecompEquiv (ν.twoMul + 1) ξ.1 u₀)
    have hrep_u : S.staircaseHomologyMk (ν.twoMul + 1) ξu = αu := by
      dsimp only [αu, ξu]; rw [← hξ, S.homologyDecompEquiv_mk]; rfl
    have htri := (S.staircaseSpectral_trichotomy hϖ E κ ħ ν hu₀).1 hlt
    have hle_u : S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αu) ≤
        S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) ξu.1) := by
      rw [S.multiSpectralNumber_staircaseEmbed]
      exact sInf_le (Set.mem_ofPred_eq.mpr ⟨ξu, hrep_u, rfl⟩)
    rw [htri, top_le_iff] at hle_u
    have hle_ξ := S.multiChainSpectral_cosetProj_le E κ ħ ν u₀ ξ.1
    change S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) ξu.1) +
        (dotIntReal κ u₀.1 : EReal) ≤ S.multiChainSpectral E κ ħ ν ξ.1 at hle_ξ
    rw [hle_u, EReal.top_add_coe, top_le_iff] at hle_ξ; exact hle_ξ
  have hbot_fn : c < E → S.multiSpectralNumber E κ ħ ν α = ⊥ := fun hgt ↦ by
    classical
    refine ereal_eq_bot_of_forall_le_real fun M ↦ ?_
    have hper_u (u : ZeroSumSubgroup m) :
        ∃ ηu : S.StaircaseCycles (ν.twoMul + 1),
          S.staircaseHomologyMk (ν.twoMul + 1) ηu =
            S.homologyDecompEquiv (ν.twoMul + 1) α u ∧
          S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) ηu.1) ≤
            ((M - dotIntReal κ u.1 : ℝ) : EReal) := by
      by_cases hu : S.homologyDecompEquiv (ν.twoMul + 1) α u = 0
      · refine ⟨0, by rw [map_zero, hu], ?_⟩
        change S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) 0) ≤ _
        rw [map_zero, multiChainSpectral_def]
        refine sSup_le ?_; rintro _ ⟨k, hk, _⟩; exact absurd rfl hk
      · have hbot_u := (S.staircaseSpectral_trichotomy hϖ E κ ħ ν hu).2.2 hgt
        rw [S.multiSpectralNumber_staircaseEmbed] at hbot_u
        have hle_m : sInf { S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) η.1) |
              (η : S.StaircaseCycles (ν.twoMul + 1))
              (_ : S.staircaseHomologyMk (ν.twoMul + 1) η =
                S.homologyDecompEquiv (ν.twoMul + 1) α u) } <
            ((M - dotIntReal κ u.1 : ℝ) : EReal) := by
          rw [hbot_u]; exact EReal.bot_lt_coe _
        obtain ⟨_, ⟨ηu', hηu', rfl⟩, hlt_u⟩ := sInf_lt_iff.mp hle_m
        exact ⟨ηu', hηu', hlt_u.le⟩
    choose η hη_rep hη_le using hper_u
    let ξ : S.MultiCycles (ν.twoMul + 1) := (S.cyclesDecompEquiv (ν.twoMul + 1)).symm η
    have hξ_rep : S.multiHomologyMk (ν.twoMul + 1) ξ = α := by
      apply (S.homologyDecompEquiv (ν.twoMul + 1)).injective; ext u; rw [S.homologyDecompEquiv_mk]
      change S.staircaseHomologyMk (ν.twoMul + 1)
          (S.cyclesDecompEquiv (ν.twoMul + 1)
            ((S.cyclesDecompEquiv (ν.twoMul + 1)).symm η) u) = _
      rw [(S.cyclesDecompEquiv (ν.twoMul + 1)).apply_symm_apply]; exact hη_rep u
    have hξ_le := S.cyclesDecompEquiv_symm_bound E κ ħ ν η hη_le (B := M) (fun u _ ↦ by linarith)
    rw [multiSpectralNumber_def]
    exact (sInf_le (Set.mem_ofPred_eq.mpr ⟨ξ, hξ_rep, rfl⟩)).trans hξ_le
  have heq_fn : E = c →
      ({ u : ZeroSumSubgroup m | S.homologyDecompEquiv (ν.twoMul + 1) α u ≠ 0 }).Finite →
      ∃ v : ℝ, S.multiSpectralNumber E κ ħ ν α = (v : EReal) := fun heq hfin_supp ↦ by
    classical
    have hnot_bot : S.multiSpectralNumber E κ ħ ν α ≠ ⊥ := by
      obtain ⟨vu₀, hvu₀⟩ := (S.staircaseSpectral_trichotomy hϖ E κ ħ ν hu₀).2.1 heq
      intro hbot
      have hle_bot : ((vu₀ + dotIntReal κ u₀.1 : ℝ) : EReal) ≤ ⊥ := by
        rw [← hbot, multiSpectralNumber_def]; refine le_sInf ?_; rintro _ ⟨ξ, hξ, rfl⟩
        let ξu : S.StaircaseCycles (ν.twoMul + 1) :=
          S.staircaseOddCycleOfChain ν (S.chainDecompEquiv (ν.twoMul + 1) ξ.1 u₀)
        have hrep_u : S.staircaseHomologyMk (ν.twoMul + 1) ξu = αu := by
          dsimp only [αu, ξu]; rw [← hξ, S.homologyDecompEquiv_mk]; rfl
        have hle_u : (vu₀ : EReal) ≤
            S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) ξu.1) := by
          rw [← hvu₀, S.multiSpectralNumber_staircaseEmbed]
          exact sInf_le (Set.mem_ofPred_eq.mpr ⟨ξu, hrep_u, rfl⟩)
        have hle_ξ := S.multiChainSpectral_cosetProj_le E κ ħ ν u₀ ξ.1
        change S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) ξu.1) +
            (dotIntReal κ u₀.1 : EReal) ≤ S.multiChainSpectral E κ ħ ν ξ.1 at hle_ξ
        rw [EReal.coe_add]
        exact (add_le_add_left hle_u (dotIntReal κ u₀.1 : EReal)).trans hle_ξ
      exact absurd hle_bot (not_le_of_gt (EReal.bot_lt_coe _))
    have hnot_top : S.multiSpectralNumber E κ ħ ν α ≠ ⊤ := by
      have hper_u (u : ZeroSumSubgroup m) :
          ∃ ηu : S.StaircaseCycles (ν.twoMul + 1),
            S.staircaseHomologyMk (ν.twoMul + 1) ηu =
              S.homologyDecompEquiv (ν.twoMul + 1) α u ∧
            ∃ M : ℝ, S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) ηu.1) ≤
              (M : EReal) := by
        by_cases hu : S.homologyDecompEquiv (ν.twoMul + 1) α u = 0
        · refine ⟨0, by rw [map_zero, hu], 0, ?_⟩
          change S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) 0) ≤ _
          rw [map_zero, multiChainSpectral_def]
          refine sSup_le ?_; rintro _ ⟨k, hk, _⟩; exact absurd rfl hk
        · obtain ⟨vu, hvu⟩ := (S.staircaseSpectral_trichotomy hϖ E κ ħ ν hu).2.1 heq
          rw [S.multiSpectralNumber_staircaseEmbed] at hvu
          have hlt_top : sInf { S.multiChainSpectral E κ ħ ν
                (S.staircaseEmbed (ν.twoMul + 1) η.1) |
              (η : S.StaircaseCycles (ν.twoMul + 1))
              (_ : S.staircaseHomologyMk (ν.twoMul + 1) η =
                S.homologyDecompEquiv (ν.twoMul + 1) α u) } <
              ((vu + 1 : ℝ) : EReal) := by
            rw [hvu]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
          obtain ⟨_, ⟨ηu, hηu, rfl⟩, hlt⟩ := sInf_lt_iff.mp hlt_top
          exact ⟨ηu, hηu, vu + 1, hlt.le⟩
      choose η hη_rep Mu hη_le using hper_u
      let ηfin : ZeroSumSubgroup m → S.StaircaseCycles (ν.twoMul + 1) :=
        fun u ↦ if S.homologyDecompEquiv (ν.twoMul + 1) α u = 0 then 0 else η u
      let F : Finset (ZeroSumSubgroup m) := hfin_supp.toFinset
      let B : ℝ := F.sup' ⟨u₀, hfin_supp.mem_toFinset.mpr hu₀⟩
        (fun u ↦ Mu u + dotIntReal κ u.1)
      let ξ : S.MultiCycles (ν.twoMul + 1) := (S.cyclesDecompEquiv (ν.twoMul + 1)).symm ηfin
      have hξ_rep : S.multiHomologyMk (ν.twoMul + 1) ξ = α := by
        apply (S.homologyDecompEquiv (ν.twoMul + 1)).injective; ext u; rw [S.homologyDecompEquiv_mk]
        change S.staircaseHomologyMk (ν.twoMul + 1)
            (S.cyclesDecompEquiv (ν.twoMul + 1)
              ((S.cyclesDecompEquiv (ν.twoMul + 1)).symm ηfin) u) = _
        rw [(S.cyclesDecompEquiv (ν.twoMul + 1)).apply_symm_apply]
        dsimp only [ηfin]
        split_ifs with hu
        · rw [map_zero, hu]
        · exact hη_rep u
      have hηfin_le (u : ZeroSumSubgroup m) :
          S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) (ηfin u).1) ≤
            ((if S.homologyDecompEquiv (ν.twoMul + 1) α u = 0 then 0 else Mu u : ℝ) : EReal) := by
        dsimp only [ηfin]; split_ifs with hu
        · change S.multiChainSpectral E κ ħ ν (S.staircaseEmbed (ν.twoMul + 1) 0) ≤ _
          rw [map_zero, multiChainSpectral_def]
          refine sSup_le ?_; rintro _ ⟨k, hk, _⟩; exact absurd rfl hk
        · exact hη_le u
      have hMB (u : ZeroSumSubgroup m) (hne : (ηfin u).1 ≠ 0) :
          (if S.homologyDecompEquiv (ν.twoMul + 1) α u = 0 then 0 else Mu u) +
            dotIntReal κ u.1 ≤ B := by
        have hu : S.homologyDecompEquiv (ν.twoMul + 1) α u ≠ 0 := fun h0 ↦ by
          apply hne; dsimp only [ηfin]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; rfl
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
        exact Finset.le_sup' (fun v ↦ Mu v + dotIntReal κ v.1) (hfin_supp.mem_toFinset.mpr hu)
      have hξ_le := S.cyclesDecompEquiv_symm_bound E κ ħ ν ηfin hηfin_le hMB
      intro htop
      have hle_B : S.multiSpectralNumber E κ ħ ν α ≤ (B : EReal) := by
        rw [multiSpectralNumber_def]
        exact (sInf_le (Set.mem_ofPred_eq.mpr ⟨ξ, hξ_rep, rfl⟩)).trans hξ_le
      rw [htop] at hle_B; exact EReal.top_ne_coe _ (le_antisymm hle_B le_top)
    cases hval : S.multiSpectralNumber E κ ħ ν α with
    | bot => exact absurd hval hnot_bot
    | top => exact absurd hval hnot_top
    | coe v => exact ⟨v, rfl⟩
  exact ⟨htop_fn, heq_fn, hbot_fn⟩

/-- Ambient odd-degree finiteness implies `E = ∑ i, (κ i - ħ / 2) * ϖ i` for every
`0 ≠ α : S.MultiHomology (ν.twoMul + 1)` without restricting `α` to the staircase subcomplex. -/
theorem eq_sum_of_multiSpectralNumber_ne_top_ne_bot (hϖ : ∀ i, 0 < ϖ i)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    {α : S.MultiHomology (ν.twoMul + 1)} (hα : α ≠ 0)
    (hntop : S.multiSpectralNumber E κ ħ ν α ≠ ⊤)
    (hnbot : S.multiSpectralNumber E κ ħ ν α ≠ ⊥) :
    E = ∑ i : Fin m, (κ i - ħ / 2) * ϖ i := by
  rcases lt_trichotomy E (∑ i : Fin m, (κ i - ħ / 2) * ϖ i) with hlt | heq | hgt
  · exact absurd ((S.multiSpectralNumber_trichotomy hϖ E κ ħ ν hα).1 hlt) hntop
  · exact heq
  · exact absurd ((S.multiSpectralNumber_trichotomy hϖ E κ ħ ν hα).2.2 hgt) hnbot

/-- Shift reduction for `EReal`-valued spectral numbers: shifting by `r : Fin m → ℤ` changes
`σ` by the finite real constant `⟨κ, r⟩` and therefore preserves finiteness. -/
theorem multiSpectralNumber_shift_isFinite_iff (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (r : Fin m → ℤ) {α : S.MultiHomology (ν.twoMul + 1)} (hα : α ≠ 0) :
    (S.multiSpectralNumber E κ ħ (ν.shift (zetaVec r))
        (S.multiHomologyCast (by rw [ShiftedIndex.twoMul_shift]; omega)
          (S.multiShiftHomology r (ν.twoMul + 1) α)) ≠ ⊤ ∧
      S.multiSpectralNumber E κ ħ (ν.shift (zetaVec r))
        (S.multiHomologyCast (by rw [ShiftedIndex.twoMul_shift]; omega)
          (S.multiShiftHomology r (ν.twoMul + 1) α)) ≠ ⊥) ↔
      (S.multiSpectralNumber E κ ħ ν α ≠ ⊤ ∧ S.multiSpectralNumber E κ ħ ν α ≠ ⊥) := by
  rw [S.multiSpectralNumber_shift E κ ħ ν r hα, isFinite_ereal_add_coe]

end SpectralNumbers

end MultiOscillatorSpectrum

/-! ### Theorem B: Tate Rabinowitz Quantized Energy Values for `m` Uncoupled Oscillators -/

/-- Predicate that a nonvanishing odd-degree homology class `α ∈ H_{2ν+1}` admits a
well-defined circle-valued spectral number in `AddCircle ħ = ℝ / ħ ℤ` along its
`ℤ[ℤ^m]`-orbit `𝔲^r α`. -/
def HasMultiCircleSpectralNumber {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (α : S.MultiHomology (ν.twoMul + 1)) : Prop :=
  α ≠ 0 ∧ ∃ s : AddCircle ħ, ∀ r : Fin m → ℤ, ∃ v : ℝ,
    S.multiSpectralNumber E κ ħ (ν.shift (zetaVec r))
      (S.multiHomologyCast (by rw [ShiftedIndex.twoMul_shift]; omega)
        (S.multiShiftHomology r (ν.twoMul + 1) α)) = (v : EReal) ∧
      (v : AddCircle ħ) = s

theorem hasMultiCircleSpectralNumber_def {m : ℕ} {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (α : S.MultiHomology (ν.twoMul + 1)) :
    HasMultiCircleSpectralNumber S E κ ħ ν α ↔
      α ≠ 0 ∧ ∃ s : AddCircle ħ, ∀ r : Fin m → ℤ, ∃ v : ℝ,
        S.multiSpectralNumber E κ ħ (ν.shift (zetaVec r))
          (S.multiHomologyCast (by rw [ShiftedIndex.twoMul_shift]; omega)
            (S.multiShiftHomology r (ν.twoMul + 1) α)) = (v : EReal) ∧
          (v : AddCircle ħ) = s :=
  Iff.rfl

/-- Degree-uniform predicate across all `n : ℤ` and `α : S.MultiHomology n` that `α ≠ 0` admits
a well-defined circle-valued spectral number in `AddCircle ħ = ℝ / ħ ℤ` along its
`ℤ[ℤ^m]`-orbit `𝔲^r α`. -/
def HasMultiCircleSpectralNumberDeg {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) {n : ℤ} (α : S.MultiHomology n) : Prop :=
  α ≠ 0 ∧ ∃ s : AddCircle ħ, ∀ r : Fin m → ℤ, ∃ v : ℝ,
    S.multiSpectralNumberDeg E κ ħ (S.multiShiftHomology r n α) = (v : EReal) ∧
      (v : AddCircle ħ) = s

theorem hasMultiCircleSpectralNumberDeg_def {m : ℕ} {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) {n : ℤ}
    (α : S.MultiHomology n) :
    HasMultiCircleSpectralNumberDeg S E κ ħ α ↔
      α ≠ 0 ∧ ∃ s : AddCircle ħ, ∀ r : Fin m → ℤ, ∃ v : ℝ,
        S.multiSpectralNumberDeg E κ ħ (S.multiShiftHomology r n α) = (v : EReal) ∧
          (v : AddCircle ħ) = s :=
  Iff.rfl

/-- Even-degree homology `H_{2ν} = {0}` carries no circle-valued spectral numbers. -/
theorem not_hasMultiCircleSpectralNumberDeg_even {m : ℕ} {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (α : S.MultiHomology ν.twoMul) :
    ¬ HasMultiCircleSpectralNumberDeg S E κ ħ α :=
  fun h ↦ h.1 (@Subsingleton.elim _ (S.instSubsingletonMultiHomologyEven ν) α 0)

theorem hasMultiCircleSpectralNumberDeg_twoMul_add_one_iff {m : ℕ} {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ν : ShiftedIndex m) (α : S.MultiHomology (ν.twoMul + 1)) :
    HasMultiCircleSpectralNumberDeg S E κ ħ α ↔
      HasMultiCircleSpectralNumber S E κ ħ ν α := by
  have hcast : ∀ (r : Fin m → ℤ),
      S.multiSpectralNumberDeg E κ ħ (S.multiShiftHomology r (ν.twoMul + 1) α) =
        S.multiSpectralNumber E κ ħ (ν.shift (zetaVec r))
          (S.multiHomologyCast (by rw [ShiftedIndex.twoMul_shift]; omega)
            (S.multiShiftHomology r (ν.twoMul + 1) α)) := fun r ↦ by
    rw [← S.multiSpectralNumberDeg_twoMul_add_one, S.multiSpectralNumberDeg_cast]
  simp only [HasMultiCircleSpectralNumberDeg, HasMultiCircleSpectralNumber, hcast]

namespace MultiOscillatorSpectrum

private theorem exists_odd_shiftedIndex_of_ne_zero {m : ℕ} {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) {n : ℤ} {α : S.MultiHomology n} (hα : α ≠ 0) :
    ∃ ν : ShiftedIndex m, n = ν.twoMul + 1 := by
  by_cases hn : (n - ((m : ℤ) - 1)) % 2 = 0
  · obtain ⟨ν, rfl⟩ := (ShiftedIndex.exists_twoMul_iff_mod n).mpr hn
    exact absurd (@Subsingleton.elim _ (S.instSubsingletonMultiHomologyEven ν) α 0) hα
  · refine ⟨⟨(n - (m : ℤ)) / 2⟩, ?_⟩
    rw [ShiftedIndex.twoMul_def]
    dsimp only
    omega

/-- Necessary conditions for `HasMultiCircleSpectralNumberDeg` on **arbitrary**
`α : S.MultiHomology n`: `α ≠ 0`, `E = ∑ i, (κ i - ħ / 2) * ϖ i`, and `κ i ∈ ħ ℤ`
for all `i : Fin m`. -/
theorem hasMultiCircleSpectralNumberDeg_mp {m : ℕ} {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) (hϖ : ∀ i, 0 < ϖ i)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) {n : ℤ} {α : S.MultiHomology n}
    (hcirc : HasMultiCircleSpectralNumberDeg S E κ ħ α) :
    α ≠ 0 ∧ E = ∑ i : Fin m, (κ i - ħ / 2) * ϖ i ∧
      ∀ i : Fin m, ∃ z : ℤ, κ i = (z : ℝ) * ħ := by
  have hα : α ≠ 0 := hcirc.1
  obtain ⟨ν, rfl⟩ := S.exists_odd_shiftedIndex_of_ne_zero hα
  have hcirc' : HasMultiCircleSpectralNumber S E κ ħ ν α :=
    (hasMultiCircleSpectralNumberDeg_twoMul_add_one_iff S E κ ħ ν α).mp hcirc
  obtain ⟨_, s, hs⟩ := hcirc'
  obtain ⟨v₀, hv₀, hv₀s⟩ := hs 0
  have h0_eq : S.multiSpectralNumber E κ ħ ν α = (v₀ : EReal) := by
    have hsh0 := S.multiSpectralNumber_shift E κ ħ ν 0 hα
    rw [dotIntReal_def] at hsh0
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
      EReal.coe_zero, add_zero] at hsh0
    rwa [hsh0] at hv₀
  have hE_eq : E = ∑ i : Fin m, (κ i - ħ / 2) * ϖ i := by
    refine S.eq_sum_of_multiSpectralNumber_ne_top_ne_bot hϖ E κ ħ ν hα ?_ ?_
    · rw [h0_eq]; exact EReal.coe_ne_top v₀
    · rw [h0_eq]; exact EReal.coe_ne_bot v₀
  refine ⟨hα, hE_eq, fun i ↦ ?_⟩
  obtain ⟨vi, hvi, hvis⟩ := hs (stdBasisInt m i)
  have hsh_i := S.multiSpectralNumber_shift E κ ħ ν (stdBasisInt m i) hα
  rw [dotIntReal_stdBasisInt, hvi, h0_eq, ← EReal.coe_add] at hsh_i
  have hvi_eq : vi = v₀ + κ i := EReal.coe_eq_coe_iff.mp hsh_i
  have hκ_circle : (κ i : AddCircle ħ) = 0 := by
    have heq_s : ((v₀ + κ i : ℝ) : AddCircle ħ) = (v₀ : AddCircle ħ) := by
      rw [← hvi_eq, hvis, hv₀s]
    rw [QuotientAddGroup.mk_add] at heq_s
    exact add_left_cancel (heq_s.trans (add_zero _).symm)
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
    ((QuotientAddGroup.eq_zero_iff (κ i)).mp hκ_circle)
  rw [zsmul_eq_mul] at hz
  exact ⟨z, hz.symm⟩

end MultiOscillatorSpectrum

/-- Exact algebraic characterization of `HasMultiCircleSpectralNumber` on embedded staircase
classes `staircaseHomologyEmbed _ αB`: it holds iff `αB ≠ 0`, `E = ∑ i, (κ i - ħ / 2) * ϖ i`,
and `κ i ∈ ħ ℤ` for all `i : Fin m`. -/
theorem hasMultiCircleSpectralNumber_staircaseEmbed_iff {m : ℕ}
    {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ) (hϖ : ∀ i, 0 < ϖ i)
    (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (αB : S.StaircaseHomology (ν.twoMul + 1)) :
    HasMultiCircleSpectralNumber S E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) ↔
      αB ≠ 0 ∧ E = ∑ i : Fin m, (κ i - ħ / 2) * ϖ i ∧
        ∀ i : Fin m, ∃ z : ℤ, κ i = (z : ℝ) * ħ := by
  constructor
  · intro hcirc
    have hα_emb := hcirc.1
    have hα : αB ≠ 0 := fun h ↦ hα_emb (by rw [h, map_zero])
    rw [← hasMultiCircleSpectralNumberDeg_twoMul_add_one_iff] at hcirc
    obtain ⟨_, hE_eq, hκ_int⟩ := S.hasMultiCircleSpectralNumberDeg_mp hϖ E κ ħ hcirc
    exact ⟨hα, hE_eq, hκ_int⟩
  · rintro ⟨hα, hE_eq, hκ_int⟩
    have hα_emb : S.staircaseHomologyEmbed (ν.twoMul + 1) αB ≠ 0 := by
      rwa [Ne, S.staircaseHomologyEmbed_eq_zero_iff]
    have hfin := (S.staircaseSpectral_isFinite_iff hϖ E κ ħ ν hα).mpr hE_eq
    cases h0 : S.multiSpectralNumber E κ ħ ν (S.staircaseHomologyEmbed (ν.twoMul + 1) αB) with
    | bot => exact absurd h0 hfin.2
    | top => exact absurd h0 hfin.1
    | coe v₀ =>
      refine ⟨hα_emb, (v₀ : AddCircle ħ), fun r ↦ ⟨v₀ + dotIntReal κ r, ?_, ?_⟩⟩
      · rw [S.multiSpectralNumber_shift E κ ħ ν r hα_emb, h0, ← EReal.coe_add]
      · rw [QuotientAddGroup.mk_add]
        have hdot_zero : (dotIntReal κ r : AddCircle ħ) = 0 := by
          choose z hz using hκ_int
          rw [dotIntReal_def]
          have hsum : ∑ i : Fin m, κ i * (r i : ℝ) =
              ((∑ i : Fin m, r i * z i : ℤ) : ℝ) * ħ := by
            push_cast; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i]; ring
          rw [hsum, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
          exact ⟨∑ i : Fin m, r i * z i, by rw [zsmul_eq_mul]⟩
        rw [hdot_zero, add_zero]

/-- The `ℤ[ℤ^m]`-quantization condition for `m` uncoupled harmonic oscillators with respect to a
given period spectrum `S : MultiOscillatorSpectrum ϖ` at energy `E > 0` and Planck constant `ħ`:
there exist positive parameters `κ : Fin m → ℝ` (`κ_i > 0`) and a nonvanishing homology class
`α ∈ H_n` (`n : ℤ`) whose `ℤ[ℤ^m]`-orbit carries a well-defined circle-valued spectral number in
`AddCircle ħ = ℝ / ħ ℤ`. -/
def IsMultiTateQuantizedEnergy {m : ℕ} (ϖ : Fin m → ℝ) (S : MultiOscillatorSpectrum ϖ)
    (ħ E : ℝ) : Prop :=
  0 < E ∧ ∃ κ : Fin m → ℝ, (∀ i, 0 < κ i) ∧
    ∃ (n : ℤ) (α : S.MultiHomology n), HasMultiCircleSpectralNumberDeg S E κ ħ α

lemma isMultiTateQuantizedEnergy_def {m : ℕ} (ϖ : Fin m → ℝ)
    (S : MultiOscillatorSpectrum ϖ) (ħ E : ℝ) :
    IsMultiTateQuantizedEnergy ϖ S ħ E ↔
      0 < E ∧ ∃ κ : Fin m → ℝ, (∀ i, 0 < κ i) ∧
        ∃ (n : ℤ) (α : S.MultiHomology n), HasMultiCircleSpectralNumberDeg S E κ ħ α :=
  Iff.rfl

/-- Canonical spectrum-binder-free Tate Rabinowitz quantized energy predicate for `m` uncoupled
harmonic oscillators of positive frequencies `ϖ : Fin m → ℝ` (`hϖ : ∀ i, 0 < ϖ i`): `E > 0`
for which there exist `κ : Fin m → ℝ` with `∀ i, 0 < κ i` and a nonvanishing homology class
`α ∈ H_n` of the canonical spectrum admitting a well-defined circle-valued spectral number in
`AddCircle ħ = ℝ / ħ ℤ`. -/
def IsMultiOscillatorQuantizedEnergy {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) (ħ E : ℝ) : Prop :=
  0 < E ∧ ∃ κ : Fin m → ℝ, (∀ i, 0 < κ i) ∧
    ∃ (n : ℤ) (α : (MultiOscillatorSpectrum.canonicalSpectrum hϖ).MultiHomology n),
      HasMultiCircleSpectralNumberDeg (MultiOscillatorSpectrum.canonicalSpectrum hϖ) E κ ħ α

lemma isMultiOscillatorQuantizedEnergy_def {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) (ħ E : ℝ) :
    IsMultiOscillatorQuantizedEnergy hϖ ħ E ↔
      0 < E ∧ ∃ κ : Fin m → ℝ, (∀ i, 0 < κ i) ∧
        ∃ (n : ℤ) (α : (MultiOscillatorSpectrum.canonicalSpectrum hϖ).MultiHomology n),
          HasMultiCircleSpectralNumberDeg (MultiOscillatorSpectrum.canonicalSpectrum hϖ) E κ ħ α :=
  Iff.rfl

namespace MultiOscillatorSpectrum

/-- Quantized energy levels of `m` uncoupled harmonic oscillators for any period spectrum
`S : MultiOscillatorSpectrum ϖ`: for `hϖ : ∀ i, 0 < ϖ i`, `hħ : 0 < ħ`, and `[NeZero m]`,
an energy `E` satisfies `IsMultiTateQuantizedEnergy ϖ S ħ E` if and only if there exists
`n : Fin m → ℕ+` such that `E = ∑ i : Fin m, ((n i : ℝ) - 1 / 2) * ϖ i * ħ`. -/
theorem isMultiTateQuantizedEnergy_iff {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) (hϖ : ∀ i, 0 < ϖ i) {ħ : ℝ} (hħ : 0 < ħ) (E : ℝ) :
    IsMultiTateQuantizedEnergy ϖ S ħ E ↔
      ∃ n : Fin m → ℕ+, E = ∑ i : Fin m, ((n i : ℝ) - 1 / 2) * ϖ i * ħ := by
  constructor
  · rintro ⟨_, κ, hκ_pos, k, α, hcirc⟩
    obtain ⟨_, hE_eq, hκ_int⟩ := S.hasMultiCircleSpectralNumberDeg_mp hϖ E κ ħ hcirc
    choose z hz using hκ_int
    have hz_pos : ∀ i, 0 < z i := fun i ↦ by
      have hp : 0 < (z i : ℝ) * ħ := by rw [← hz i]; exact hκ_pos i
      have h0 : (0 : ℝ) < (z i : ℝ) := (mul_pos_iff_of_pos_right hħ).mp hp
      exact_mod_cast h0
    refine ⟨fun i ↦ ⟨(z i).toNat, by have := hz_pos i; omega⟩, ?_⟩
    rw [hE_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzi : (((z i).toNat : ℕ) : ℝ) = (z i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hz_pos i).le
    change (κ i - ħ / 2) * ϖ i = ((((z i).toNat : ℕ) : ℝ) - 1 / 2) * ϖ i * ħ
    rw [hzi, hz i]
    ring
  · rintro ⟨n, rfl⟩
    let κ : Fin m → ℝ := fun i ↦ (n i : ℝ) * ħ
    obtain ⟨αB, βB, hne⟩ :=
      (inferInstance : Nontrivial (S.StaircaseHomology ((ShiftedIndex.negHalfDim m).twoMul + 1)))
    have hE_pos : 0 < ∑ i : Fin m, ((n i : ℝ) - 1 / 2) * ϖ i * ħ := by
      refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
      have hn1 : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast (n i).pos
      exact mul_pos (mul_pos (by linarith) (hϖ i)) hħ
    have hE_eq : ∑ i : Fin m, ((n i : ℝ) - 1 / 2) * ϖ i * ħ =
        ∑ i : Fin m, (κ i - ħ / 2) * ϖ i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [κ]; ring
    by_cases h0 : αB = 0
    · have hβ0 : βB ≠ 0 := fun h ↦ hne (by rw [h0, h])
      exact ⟨hE_pos, κ, fun i ↦ mul_pos (by exact_mod_cast (n i).pos) hħ,
        (ShiftedIndex.negHalfDim m).twoMul + 1, S.staircaseHomologyEmbed _ βB,
        (hasMultiCircleSpectralNumberDeg_twoMul_add_one_iff S _ κ ħ _ _).mpr
          ((hasMultiCircleSpectralNumber_staircaseEmbed_iff S hϖ _ κ ħ _ βB).mpr
            ⟨hβ0, hE_eq, fun i ↦ ⟨(n i : ℤ), by simp [κ]⟩⟩)⟩
    · exact ⟨hE_pos, κ, fun i ↦ mul_pos (by exact_mod_cast (n i).pos) hħ,
        (ShiftedIndex.negHalfDim m).twoMul + 1, S.staircaseHomologyEmbed _ αB,
        (hasMultiCircleSpectralNumberDeg_twoMul_add_one_iff S _ κ ħ _ _).mpr
          ((hasMultiCircleSpectralNumber_staircaseEmbed_iff S hϖ _ κ ħ _ αB).mpr
            ⟨h0, hE_eq, fun i ↦ ⟨(n i : ℤ), by simp [κ]⟩⟩)⟩

/-- Spectrum independence of `IsMultiTateQuantizedEnergy`: for every `S : MultiOscillatorSpectrum ϖ`
and `hħ : 0 < ħ`, `IsMultiOscillatorQuantizedEnergy hϖ ħ E ↔ IsMultiTateQuantizedEnergy ϖ S ħ E`.
-/
theorem isMultiOscillatorQuantizedEnergy_iff_tate {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (S : MultiOscillatorSpectrum ϖ) (hϖ : ∀ i, 0 < ϖ i) {ħ : ℝ} (hħ : 0 < ħ) (E : ℝ) :
    IsMultiOscillatorQuantizedEnergy hϖ ħ E ↔ IsMultiTateQuantizedEnergy ϖ S ħ E := by
  have hcanon : IsMultiOscillatorQuantizedEnergy hϖ ħ E ↔
      IsMultiTateQuantizedEnergy ϖ (MultiOscillatorSpectrum.canonicalSpectrum hϖ) ħ E := Iff.rfl
  rw [hcanon, isMultiTateQuantizedEnergy_iff _ hϖ hħ, isMultiTateQuantizedEnergy_iff S hϖ hħ]
end MultiOscillatorSpectrum

/-- Quantized energy spectrum of `m` uncoupled harmonic oscillators (`m ≥ 1`) with positive
frequencies `ϖ : Fin m → ℝ`: for every `ħ > 0`, an energy `E` is a Tate Rabinowitz quantized
energy value if and only if `E = ∑ i : Fin m, (n_i - 1 / 2) * ϖ_i * ħ` for some `n : Fin m → ℕ+`. -/
theorem multiOscillator_quantized_energy_iff {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) {ħ : ℝ} (hħ : 0 < ħ) (E : ℝ) :
    IsMultiOscillatorQuantizedEnergy hϖ ħ E ↔
      ∃ n : Fin m → ℕ+, E = ∑ i : Fin m, ((n i : ℝ) - 1 / 2) * ϖ i * ħ := by
  rw [isMultiOscillatorQuantizedEnergy_def]
  exact (MultiOscillatorSpectrum.canonicalSpectrum hϖ).isMultiTateQuantizedEnergy_iff hϖ hħ E

/-- Set formulation of the quantized energy spectrum of `m` uncoupled harmonic oscillators:
`{ E : ℝ | IsMultiOscillatorQuantizedEnergy hϖ ħ E } =
Set.range fun n : Fin m → ℕ+ ↦ ∑ i : Fin m, (n i - 1 / 2) * ϖ i * ħ`. -/
theorem setOf_isMultiOscillatorQuantizedEnergy {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) {ħ : ℝ} (hħ : 0 < ħ) :
    { E : ℝ | IsMultiOscillatorQuantizedEnergy hϖ ħ E } =
      Set.range fun n : Fin m → ℕ+ ↦ ∑ i : Fin m, ((n i : ℝ) - 1 / 2) * ϖ i * ħ := by
  ext E
  rw [Set.mem_ofPred_eq, multiOscillator_quantized_energy_iff hϖ hħ, Set.mem_range]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩
end Papers.arxiv_2609_39951
