module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sheldy Ombrosi and Guillermo Rey,
"Improved weighted bounds for the strong maximal function", arXiv:2609.17246v1,
https://arxiv.org/abs/2609.17246. Original paper copyright (c) 2026 Sheldy Ombrosi and
Guillermo Rey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_17246.AllDimsBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Continuous Weighted Strong Maximal Bounds (Theorems 1.1 & 1.2)

This module formalizes Theorems 1.1 and 1.2 of Ombrosi–Rey (`arXiv:2609.17246v1`, Section 1):

1. **Theorem 1.1**: transferring the uniform dyadic strong-type `(p, p)`
   bound (`eLpNorm_dyadicStrongMaximal_allDims_le`, Corollary 2.8) to the continuous strong
   maximal operator `strongMaximal` via the `3^d`-grid shifting lemma (`SliceTransfer`), yielding
   `‖ℳ_ℛ‖_{L^p(w) → L^p(w)} ≲_{p, d} [w]_{A_p(ℛ)}^α` with
   `α = d / (p - 1) - ⌊d / 2⌋ / (2p(p - 1))`.
2. **Theorem 1.2**: transferring the uniform dyadic weak-type `(p, p)`
   bound (`rpow_mul_withDensity_lt_dyadicStrongMaximal_allDims_le`, Corollary 2.9) to
   `strongMaximal`, yielding `‖ℳ_ℛ‖_{L^p(w) → L^{p, ∞}(w)} ≲_{p, d} [w]_{A_p(ℛ)}^β` with
   `β = 1 / p + (d - 1) / (p - 1) - ⌊d / 2⌋ / (2p(p - 1))`.
3. **Concrete two-dimensional continuous benchmark**: verifying `α = 7 / 4` and `β = 5 / 4` at
   `d = 2, p = 2` on `[0, 1) × [0, 1)` with unit weight `w ≡ 1`.

## Main declarations

* `Papers.arxiv_2609_17246.strongMainConst`,
  `Papers.arxiv_2609_17246.eLpNorm_strongMaximal_withDensity_le`: Theorem 1.1.
* `Papers.arxiv_2609_17246.weakMainConst`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_lt_strongMaximal_le`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_le_strongMaximal_le`,
  `Papers.arxiv_2609_17246.eLorentzNorm_strongMaximal_withDensity_le`: Theorem 1.2.
* `Papers.arxiv_2609_17246.strongMaximal_two_unitBox_benchmark`: concrete benchmark at
  `d = 2, p = 2, w ≡ 1`.

## Source correspondence

* `\label{MainTheorem}` (`arXiv:2609.17246v1`, Section 1, Theorem 1.1):
  `Papers.arxiv_2609_17246.eLpNorm_strongMaximal_withDensity_le`.
* `\label{MainWeakTheorem}` (`arXiv:2609.17246v1`, Section 1, Theorem 1.2):
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_lt_strongMaximal_le`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_le_strongMaximal_le`,
  `Papers.arxiv_2609_17246.eLorentzNorm_strongMaximal_withDensity_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_17246

section ContinuousMainTheorems

/-- Prefactor `C_main_strong(d, p) > 0` for Theorem 1.1 (`\label{MainTheorem}`,
`arXiv:2609.17246v1`). -/
noncomputable def strongMainConst (d : ℕ) (p : ℝ) : ℝ :=
  (18 : ℝ) ^ d * iteratedPairStrongConst d p

theorem strongMainConst_def (d : ℕ) (p : ℝ) :
    strongMainConst d p = (18 : ℝ) ^ d * iteratedPairStrongConst d p :=
  rfl

/-- Positivity of `strongMainConst d p` for every `d : ℕ` and `1 < p`. -/
theorem strongMainConst_pos (d : ℕ) {p : ℝ} (hp : 1 < p) : 0 < strongMainConst d p := by
  have hs := iteratedPairStrongConst_pos d hp
  rw [strongMainConst_def]
  positivity

/-- **Theorem 1.1 (`\label{MainTheorem}`, `arXiv:2609.17246v1`, Section 1).**
For every dimension `d : ℕ`, `1 < p`, strong Muckenhoupt weight `w ∈ IsStrongMuckenhouptWeight d p`,
and `f : (Fin d → ℝ) → F` (`[NormedAddCommGroup F]`),
`eLpNorm (strongMaximal f) (ENNReal.ofReal p) (volume.withDensity w) ≤
ENNReal.ofReal (strongMainConst d p) *
strongMuckenhouptConst d p w ^ strongAllDimsExponent d p *
eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)`, where
`strongAllDimsExponent d p = d / (p - 1) - ⌊d / 2⌋ / (2p(p - 1))`. -/
theorem eLpNorm_strongMaximal_withDensity_le {d : ℕ} {p : ℝ} (hp : 1 < p)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsStrongMuckenhouptWeight d p w)
    {F : Type*} [NormedAddCommGroup F] (f : (Fin d → ℝ) → F) :
    eLpNorm (strongMaximal f) (ENNReal.ofReal p) (volume.withDensity w) ≤
      ENNReal.ofReal (strongMainConst d p) *
        strongMuckenhouptConst d p w ^ strongAllDimsExponent d p *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp_nonneg : 0 ≤ strongAllDimsExponent d p := by
    rw [strongAllDimsExponent_def]
    have hhalf : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d 2
    have h1 : ((d / 2 : ℕ) : ℝ) / (2 * p * (p - 1)) ≤ (d : ℝ) / (p - 1) := by
      rw [div_le_div_iff₀ (by positivity) hp1]
      calc ((d / 2 : ℕ) : ℝ) * (p - 1) ≤ (d : ℝ) * (p - 1) :=
            mul_le_mul_of_nonneg_right hhalf hp1.le
        _ ≤ ((d : ℝ) * (2 * p)) * (p - 1) :=
            mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hp1.le
        _ = (d : ℝ) * (2 * p * (p - 1)) := by ring
    linarith
  have htr := eLpNorm_strongMaximal_withDensity_le_of_dyadic hp.le
    (le_rfl : strongMuckenhouptConst d p w ≤ _) f
    (fun 𝒟 h𝒟 ↦ by
      have hw𝒟 : IsDyadicStrongMuckenhouptWeight 𝒟 p w :=
        ⟨hw.1, hw.2.1, h𝒟.trans_lt hw.2.2⟩
      exact (eLpNorm_dyadicStrongMaximal_allDims_le 𝒟 hp hw𝒟 f).trans
        (mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow h𝒟 hexp_nonneg) _)
          (eLpNorm f (ENNReal.ofReal p) (volume.withDensity w))))
  refine htr.trans_eq ?_
  rw [strongMainConst_def, ENNReal.ofReal_mul (pow_nonneg (by norm_num) d), ← mul_assoc]

/-- Prefactor `C_main_weak(d, p) > 0` for Theorem 1.2 (`\label{MainWeakTheorem}`,
`arXiv:2609.17246v1`). -/
noncomputable def weakMainConst (d : ℕ) (p : ℝ) : ℝ :=
  (54 : ℝ) ^ ((d : ℝ) * p) * weakDyadicAllDimsConst d p

theorem weakMainConst_def (d : ℕ) (p : ℝ) :
    weakMainConst d p = (54 : ℝ) ^ ((d : ℝ) * p) * weakDyadicAllDimsConst d p :=
  rfl

/-- Positivity of `weakMainConst d p` for every `d : ℕ` and `1 < p`. -/
theorem weakMainConst_pos (d : ℕ) {p : ℝ} (hp : 1 < p) : 0 < weakMainConst d p := by
  have hw := weakDyadicAllDimsConst_pos d hp
  rw [weakMainConst_def]
  positivity

/-- **Theorem 1.2 (`\label{MainWeakTheorem}`, `arXiv:2609.17246v1`, Section 1),
strict level-set form.** For every `2 ≤ d`, `1 < p`, `w ∈ IsStrongMuckenhouptWeight d p`,
`f : (Fin d → ℝ) → F` (`[ENorm F]`), and `t > 0`,
`ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t < strongMaximal f x} ≤
ENNReal.ofReal (weakMainConst d p) *
strongMuckenhouptConst d p w ^ (weakAllDimsExponent d p * p) *
∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w)`, where
`weakAllDimsExponent d p = 1 / p + (d - 1) / (p - 1) - ⌊d / 2⌋ / (2p(p - 1))`. -/
theorem rpow_mul_withDensity_lt_strongMaximal_le {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 < p) {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsStrongMuckenhouptWeight d p w)
    {F : Type*} [ENorm F] (f : (Fin d → ℝ) → F) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t < strongMaximal f x} ≤
      ENNReal.ofReal (weakMainConst d p) *
        strongMuckenhouptConst d p w ^ (weakAllDimsExponent d p * p) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp_nonneg : 0 ≤ weakAllDimsExponent d p * p := by
    rw [weakAllDimsExponent_mul_eq hd hp]
    have h1 : 0 ≤ strongAllDimsExponent (d - 2) p := by
      rw [strongAllDimsExponent_def]
      have hhalf : (((d - 2) / 2 : ℕ) : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_le_self (d - 2) 2
      have h2 : (((d - 2) / 2 : ℕ) : ℝ) / (2 * p * (p - 1)) ≤ ((d - 2 : ℕ) : ℝ) / (p - 1) := by
        rw [div_le_div_iff₀ (by positivity) hp1]
        calc (((d - 2) / 2 : ℕ) : ℝ) * (p - 1) ≤ ((d - 2 : ℕ) : ℝ) * (p - 1) :=
              mul_le_mul_of_nonneg_right hhalf hp1.le
          _ ≤ ((d - 2 : ℕ) : ℝ) * (2 * p) * (p - 1) :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hp1.le
          _ = ((d - 2 : ℕ) : ℝ) * (2 * p * (p - 1)) := by ring
      linarith
    positivity
  have htr := rpow_mul_withDensity_lt_strongMaximal_le_of_dyadic hp.le
    (le_rfl : strongMuckenhouptConst d p w ≤ _) f
    (fun 𝒟 s h𝒟 hs ↦ by
      have hw𝒟 : IsDyadicStrongMuckenhouptWeight 𝒟 p w :=
        ⟨hw.1, hw.2.1, h𝒟.trans_lt hw.2.2⟩
      exact (rpow_mul_withDensity_lt_dyadicStrongMaximal_allDims_le hd 𝒟 hp hw𝒟 f hs).trans
        (mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow h𝒟 hexp_nonneg) _)
          (∫⁻ x, ‖f x‖ₑ ^ p ∂volume.withDensity w))) ht
  refine htr.trans_eq ?_
  rw [weakMainConst_def, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← mul_assoc]

/-- **Theorem 1.2 (`\label{MainWeakTheorem}`, `arXiv:2609.17246v1`, Section 1),
non-strict level-set form.** -/
theorem rpow_mul_withDensity_le_strongMaximal_le {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 < p) {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsStrongMuckenhouptWeight d p w)
    {F : Type*} [ENorm F] (f : (Fin d → ℝ) → F) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t ≤ strongMaximal f x} ≤
      ENNReal.ofReal (weakMainConst d p) *
        strongMuckenhouptConst d p w ^ (weakAllDimsExponent d p * p) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp_nonneg : 0 ≤ weakAllDimsExponent d p * p := by
    rw [weakAllDimsExponent_mul_eq hd hp]
    have h1 : 0 ≤ strongAllDimsExponent (d - 2) p := by
      rw [strongAllDimsExponent_def]
      have hhalf : (((d - 2) / 2 : ℕ) : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_le_self (d - 2) 2
      have h2 : (((d - 2) / 2 : ℕ) : ℝ) / (2 * p * (p - 1)) ≤ ((d - 2 : ℕ) : ℝ) / (p - 1) := by
        rw [div_le_div_iff₀ (by positivity) hp1]
        calc (((d - 2) / 2 : ℕ) : ℝ) * (p - 1) ≤ ((d - 2 : ℕ) : ℝ) * (p - 1) :=
              mul_le_mul_of_nonneg_right hhalf hp1.le
          _ ≤ ((d - 2 : ℕ) : ℝ) * (2 * p) * (p - 1) :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hp1.le
          _ = ((d - 2 : ℕ) : ℝ) * (2 * p * (p - 1)) := by ring
      linarith
    positivity
  have htr := rpow_mul_withDensity_le_strongMaximal_le_of_dyadic hp.le
    (le_rfl : strongMuckenhouptConst d p w ≤ _) f
    (fun 𝒟 s h𝒟 hs ↦ by
      have hw𝒟 : IsDyadicStrongMuckenhouptWeight 𝒟 p w :=
        ⟨hw.1, hw.2.1, h𝒟.trans_lt hw.2.2⟩
      exact (rpow_mul_withDensity_lt_dyadicStrongMaximal_allDims_le hd 𝒟 hp hw𝒟 f hs).trans
        (mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow h𝒟 hexp_nonneg) _)
          (∫⁻ x, ‖f x‖ₑ ^ p ∂volume.withDensity w))) ht
  refine htr.trans_eq ?_
  rw [weakMainConst_def, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← mul_assoc]

/-- **Theorem 1.2 (`\label{MainWeakTheorem}`, `arXiv:2609.17246v1`, Section 1),
Lorentz `L^{p, ∞}(w)` operator-norm form.** -/
theorem eLorentzNorm_strongMaximal_withDensity_le {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 < p) {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsStrongMuckenhouptWeight d p w)
    {F : Type*} [TopologicalSpace F] [ContinuousENorm F] (f : (Fin d → ℝ) → F) :
    eLorentzNorm (strongMaximal f) (ENNReal.ofReal p) ∞ (volume.withDensity w) ≤
      ENNReal.ofReal (weakMainConst d p ^ ((1 : ℝ) / p)) *
        strongMuckenhouptConst d p w ^ weakAllDimsExponent d p *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hAw_pos : 0 < strongMuckenhouptConst d p w :=
    zero_lt_one.trans_le
      ((one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1).trans
        (dyadicStrongMuckenhouptConst_le_strongMuckenhouptConst
          (fun (_ : Fin d) ↦ DyadicGrid.standard) p w))
  let ν : Measure (Fin d → ℝ) := volume.withDensity w
  by_cases hf : AEStronglyMeasurable f ν
  · rw [eLorentzNorm_top_right_eq_iSup_meas_lt (strongMaximal f) hp0 hpt ν,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf,
      ENNReal.toReal_ofReal hp_pos.le]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    have hpinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp_pos.le, one_div]
    rw [hpinv]
    simp only [eNorm_eq_self]
    have hlevel := rpow_mul_withDensity_lt_strongMaximal_le hd hp hw f ht
    have hrpow := ENNReal.rpow_le_rpow hlevel (one_div_nonneg.mpr hp_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ENNReal.ofReal_rpow_of_pos (weakMainConst_pos d hp),
      ← ENNReal.rpow_mul, mul_assoc (weakAllDimsExponent d p) p (1 / p),
      mul_one_div_cancel hp_pos.ne', mul_one] at hrpow
    simpa only [ν] using hrpow
  · change eLorentzNorm (strongMaximal f) (ENNReal.ofReal p) ∞ ν ≤
      ENNReal.ofReal (weakMainConst d p ^ ((1 : ℝ) / p)) *
        strongMuckenhouptConst d p w ^ weakAllDimsExponent d p *
        eLpNorm f (ENNReal.ofReal p) ν
    have hCpos : (0 : ℝ≥0∞) < ENNReal.ofReal (weakMainConst d p ^ ((1 : ℝ) / p)) *
        strongMuckenhouptConst d p w ^ weakAllDimsExponent d p :=
      ENNReal.mul_pos
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (weakMainConst_pos d hp) _)).ne'
        (ENNReal.rpow_pos hAw_pos hw.2.2.ne).ne'
    rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top hCpos.ne']
    exact le_top

end ContinuousMainTheorems

/-! ### 4. Concrete Two-Dimensional Continuous Strong & Weak Benchmarks -/

section Benchmarks

/-- The constant unit weight `w ≡ 1` has `strongMuckenhouptConst d p (fun _ ↦ 1) = 1` for
every dimension `d` and `1 < p`. -/
theorem strongMuckenhouptConst_const_one (d : ℕ) {p : ℝ} (hp : 1 < p) :
    strongMuckenhouptConst d p (fun _ : Fin d → ℝ ↦ (1 : ℝ≥0∞)) = 1 := by
  refine le_antisymm ?_
    ((dyadicStrongMuckenhouptConst_const_one
      (fun (_ : Fin d) ↦ DyadicGrid.standard) hp).symm.trans_le
      (dyadicStrongMuckenhouptConst_le_strongMuckenhouptConst _ p _))
  refine strongMuckenhouptConst_le_iff.mpr fun R hR ↦ ?_
  simp only [ENNReal.one_rpow, setLAverage_one hR.volume_pos.ne' hR.volume_ne_top, mul_one, le_refl]

/-- The constant unit weight `w ≡ 1` belongs to `IsStrongMuckenhouptWeight d p` for every
dimension `d` and `1 < p`. -/
theorem isStrongMuckenhouptWeight_const_one (d : ℕ) {p : ℝ} (hp : 1 < p) :
    IsStrongMuckenhouptWeight d p (fun _ : Fin d → ℝ ↦ (1 : ℝ≥0∞)) := by
  refine ⟨aemeasurable_const, .of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩, ?_⟩
  rw [strongMuckenhouptConst_const_one d hp]
  exact ENNReal.one_lt_top

/-- **Concrete two-dimensional continuous benchmark for Theorems 1.1 and 1.2.**
For `d = 2`, `p = 2`, unit weight `w ≡ 1`, and `f = 1_{[0, 1) × [0, 1)}`:
`strongAllDimsExponent 2 2 = 7 / 4`, `weakAllDimsExponent 2 2 = 5 / 4`,
`0 < strongMainConst 2 2`, `0 < weakMainConst 2 2`, `IsStrongMuckenhouptWeight 2 2 w`,
`eLpNorm f (ENNReal.ofReal 2) (volume.withDensity w) = 1`,
`eLpNorm (strongMaximal f) (ENNReal.ofReal 2) (volume.withDensity w) ≤
ENNReal.ofReal (strongMainConst 2 2)`, and
`eLorentzNorm (strongMaximal f) (ENNReal.ofReal 2) ∞ (volume.withDensity w) ≤
ENNReal.ofReal (weakMainConst 2 2 ^ ((1 : ℝ) / 2))`. -/
theorem strongMaximal_two_unitBox_benchmark :
    let w : (Fin 2 → ℝ) → ℝ≥0∞ := fun _ ↦ 1
    let U : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico (0 : ℝ) 1, Ico (0 : ℝ) 1]
    let f : (Fin 2 → ℝ) → ℝ := U.indicator 1
    strongAllDimsExponent 2 2 = 7 / 4 ∧
      weakAllDimsExponent 2 2 = 5 / 4 ∧
      0 < strongMainConst 2 2 ∧
      0 < weakMainConst 2 2 ∧
      IsStrongMuckenhouptWeight 2 2 w ∧
      eLpNorm f (ENNReal.ofReal 2) (volume.withDensity w) = 1 ∧
      eLpNorm (strongMaximal f) (ENNReal.ofReal 2) (volume.withDensity w) ≤
        ENNReal.ofReal (strongMainConst 2 2) ∧
      eLorentzNorm (strongMaximal f) (ENNReal.ofReal 2) ∞ (volume.withDensity w) ≤
        ENNReal.ofReal (weakMainConst 2 2 ^ ((1 : ℝ) / 2)) := by
  let w : (Fin 2 → ℝ) → ℝ≥0∞ := fun _ ↦ 1
  let U : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico (0 : ℝ) 1, Ico (0 : ℝ) 1]
  let f : (Fin 2 → ℝ) → ℝ := U.indicator 1
  have hp : (1 : ℝ) < 2 := by norm_num
  have hw : IsStrongMuckenhouptWeight 2 2 w := isStrongMuckenhouptWeight_const_one 2 hp
  have hwith : volume.withDensity w = volume := withDensity_one
  have hU_meas : MeasurableSet U :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ico
  have hU_vol : volume U = 1 := by
    rw [volume_pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Ico]
  have hf_meas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_const.indicator hU_meas
  have hLp : eLpNorm f (ENNReal.ofReal 2) (volume.withDensity w) = 1 := by
    rw [hwith, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top hf_meas,
      ENNReal.toReal_ofReal (by norm_num)]
    have hint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume = 1 := by
      rw [← hU_vol, ← setLIntegral_one, ← lintegral_indicator hU_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ U <;> simp [f, hx, ENNReal.zero_rpow_of_pos two_pos]
    rw [hint, ENNReal.one_rpow]
  refine ⟨strongAllDimsExponent_two_two, weakAllDimsExponent_two_two,
    strongMainConst_pos 2 hp, weakMainConst_pos 2 hp, hw, hLp, ?_, ?_⟩
  · have hbound := eLpNorm_strongMaximal_withDensity_le hp hw f
    rw [strongMuckenhouptConst_const_one 2 hp, ENNReal.one_rpow, mul_one, hLp, mul_one] at hbound
    exact hbound
  · have hweak := eLorentzNorm_strongMaximal_withDensity_le le_rfl hp hw f
    rw [strongMuckenhouptConst_const_one 2 hp, ENNReal.one_rpow, mul_one, hLp, mul_one] at hweak
    exact hweak

end Benchmarks

end Papers.arxiv_2609_17246
