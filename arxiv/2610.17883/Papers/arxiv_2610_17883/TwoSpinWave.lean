module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17883.OneSpinWave

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two-Spin-Wave Expected Energy Error Bound

This module computes the exact commutator remainder and norm lower bound for a two-magnon state
`S^+(k₁) S^+(k₂) Ω` (`L ≥ 3`, `d ≥ 1`, `S ≥ 1/2`), proving the uniform-in-`S` energy expectation
error bound `\eqref{eq:2spinwaveenergy}` (`twoSpinWave_expected_energy_bound`).

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`, Section 1.2
  (`\eqref{eq:2spinwaveenergy}`, lines 241–258).
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix

section TwoSpinWave

private lemma spinWaveOp_twice_vacuum_eq {d L twoS : ℕ} [NeZero L]
    (k₁ k₂ : Fin d → ℤ) :
    spinWaveOp d L twoS k₁ (spinWaveOp d L twoS k₂ (vacuumState d L twoS)) =
      ∑ x : Site d L, ∑ y : Site d L, (sitePhase d L k₁ x * sitePhase d L k₂ y) •
        spinPlusAt d L twoS x (spinPlusAt d L twoS y (vacuumState d L twoS)) := by
  rw [spinWaveOp_def, spinWaveOp_def, sum_apply]
  simp only [smul_apply, sum_apply, map_sum, map_smul, smul_smul, sitePhase_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_comm]

private lemma inner_twoSpinWaveState_pair {d L twoS : ℕ} [NeZero L]
    (hS : 1 ≤ twoS) (k₁ k₂ : Fin d → ℤ) {u v : Site d L} (huv : u ≠ v) :
    ⟪spinPlusAt d L twoS u (spinPlusAt d L twoS v (vacuumState d L twoS)),
        spinWaveOp d L twoS k₁ (spinWaveOp d L twoS k₂ (vacuumState d L twoS))⟫_ℂ =
      ((twoS : ℝ) ^ 2 : ℂ) *
        (sitePhase d L k₁ u * sitePhase d L k₂ v + sitePhase d L k₁ v * sitePhase d L k₂ u) := by
  rw [spinWaveOp_twice_vacuum_eq]
  simp_rw [inner_sum, inner_smul_right, inner_spinPlus_pair_vacuum_left hS huv]
  let f := fun x y ↦ sitePhase d L k₁ x * sitePhase d L k₂ y * ((twoS : ℝ) ^ 2 : ℂ)
  have h1 : ∀ x : Site d L, (∑ y : Site d L,
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then f x y else 0) =
      (if x = u then f u v else 0) + (if x = v then f v u else 0) := by
    intro x
    by_cases hxu : x = u <;> by_cases hxv : x = v
    · exact absurd (hxu.symm.trans hxv) huv
    · subst hxu; simp [hxv]
    · subst hxv; simp [hxu]
    · simp [hxu, hxv]
  simp only [mul_ite, mul_zero]
  change (∑ x : Site d L, ∑ y : Site d L,
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then f x y else 0) = _
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  dsimp only [f]
  ring

private lemma norm_sitePhase {d L : ℕ} (k : Fin d → ℤ) (x : Site d L) :
    ‖sitePhase d L k x‖ = 1 := by
  rw [sitePhase_def, show (2 * Real.pi * Complex.I *
      (∑ j : Fin d, (k j : ℂ) * ((x j).val : ℂ)) / L) =
      (((2 * Real.pi * (∑ j : Fin d, (k j : ℝ) * ((x j).val : ℝ)) / L : ℝ) : ℂ) *
        Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_sq_twoSpinWaveState_ge {d L twoS : ℕ} [NeZero L]
    (hS : 1 ≤ twoS) (k₁ k₂ : Fin d → ℤ) :
    4 * spinVal twoS * ((L ^ d : ℕ) : ℝ) * (spinVal twoS * ((L ^ d : ℕ) : ℝ) - 1) ≤
      ‖spinWaveOp d L twoS k₁ (spinWaveOp d L twoS k₂ (vacuumState d L twoS))‖ ^ 2 := by
  classical
  have hcard : Fintype.card (Site d L) = L ^ d := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  let Φ := spinWaveOp d L twoS k₁ (spinWaveOp d L twoS k₂ (vacuumState d L twoS))
  let φ := sitePhase d L k₁
  let ψ := sitePhase d L k₂
  let χ : Site d L → ℂ := fun x ↦ φ x * starRingEnd ℂ (ψ x)
  have hnorm1 : ∀ x, ‖φ x‖ = 1 := fun x ↦ norm_sitePhase k₁ x
  have hnorm2 : ∀ y, ‖ψ y‖ = 1 := fun y ↦ norm_sitePhase k₂ y
  have hu1 : ∀ x, starRingEnd ℂ (φ x) * φ x = 1 := fun x ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
  have hu2 : ∀ y, starRingEnd ℂ (ψ y) * ψ y = 1 := fun y ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm2]; norm_num
  have hΦ_eq : Φ = ∑ x : Site d L, ∑ y : Site d L, (φ x * ψ y) •
      spinPlusAt d L twoS x (spinPlusAt d L twoS y (vacuumState d L twoS)) :=
    spinWaveOp_twice_vacuum_eq k₁ k₂
  have hsq : (‖Φ‖ ^ 2 : ℂ) = ⟪Φ, Φ⟫_ℂ := (inner_self_eq_norm_sq_to_K Φ).symm
  have hdiag_inner : ∀ x : Site d L,
      ⟪spinPlusAt d L twoS x (spinPlusAt d L twoS x (vacuumState d L twoS)), Φ⟫_ℂ =
        φ x * ψ x * ((2 * twoS * (twoS - 1) : ℕ) : ℂ) := by
    intro x
    rw [hΦ_eq, inner_sum, Finset.sum_eq_single x]
    · rw [inner_sum, Finset.sum_eq_single x]
      · rw [inner_smul_right, spinPlusAt_sq_vacuum_eq]
        by_cases h2 : 2 ≤ twoS
        · simp only [h2, ↓reduceDIte, inner_smul_left, inner_smul_right,
            inner_configKet_left, configKet_apply, ↓reduceIte, mul_one]
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          push_cast; ring
        · have ht1 : twoS = 1 := by omega
          subst ht1
          simp [Nat.not_ofNat_le_one]
      · intro y _ hyx
        rw [inner_smul_right, inner_spinPlus_pair_vacuum hS hyx.symm]
        have hor : ¬ ((x = x ∧ x = y) ∨ (x = y ∧ x = x)) := fun h ↦ by
          rcases h with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact hyx h2'.symm
          · exact hyx h1'.symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hor, mul_zero]
      · simp
    · intro x' _ hx'
      rw [inner_sum]
      refine Finset.sum_eq_zero fun y' _ ↦ ?_
      rw [inner_smul_right]
      by_cases hxy' : x' = y'
      · subst hxy'
        simp_rw [spinPlusAt_sq_vacuum_eq]
        by_cases h2 : 2 ≤ twoS
        · simp only [h2, ↓reduceDIte, inner_smul_left, inner_smul_right, inner_configKet_left]
          have hne : Function.update (fun _ : Site d L ↦ (0 : Fin (twoS + 1))) x' ⟨2, by omega⟩ ≠
              Function.update (fun _ ↦ 0) x ⟨2, by omega⟩ := by
            intro heq
            have hx0 := congrArg (fun f ↦ (f x).1) heq
            rw [Function.update_of_ne hx'.symm, Function.update_self] at hx0
            simp at hx0
          simp only [configKet_apply, hne.symm, ↓reduceIte]
          simp
        · simp [h2]
      · rw [inner_spinPlus_pair_vacuum hS hxy']
        have hor : ¬ ((x = x' ∧ x = y') ∨ (x = y' ∧ x = x')) := fun h ↦ by
          rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hxy' (h1'.symm.trans h2')
          · exact hxy' (h2'.symm.trans h1')
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hor, mul_zero]
    · simp
  have hΦ_inner : ⟪Φ, Φ⟫_ℂ =
      ((L ^ d : ℕ) : ℂ) * ((2 * twoS * (twoS - 1) : ℕ) : ℂ) +
        ((twoS : ℝ) ^ 2 : ℂ) *
          (((L ^ d : ℕ) : ℂ) * (((L ^ d : ℕ) : ℂ) - 1) +
            Complex.ofReal (‖∑ u : Site d L, χ u‖ ^ 2) - ((L ^ d : ℕ) : ℂ)) := by
    rw (occs := [1]) [hΦ_eq]
    simp_rw [sum_inner]
    have hsplit_uv : ∀ x : Site d L,
        (∑ y : Site d L, ⟪(φ x * ψ y) •
            spinPlusAt d L twoS x (spinPlusAt d L twoS y (vacuumState d L twoS)), Φ⟫_ℂ) =
          ⟪(φ x * ψ x) • spinPlusAt d L twoS x (spinPlusAt d L twoS x (vacuumState d L twoS)),
              Φ⟫_ℂ +
            ∑ y ∈ Finset.univ.erase x,
              ⟪(φ x * ψ y) •
                spinPlusAt d L twoS x (spinPlusAt d L twoS y (vacuumState d L twoS)), Φ⟫_ℂ :=
      fun x ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ x)).symm
    have hsum_split : (∑ x : Site d L, ∑ y : Site d L, ⟪(φ x * ψ y) •
        spinPlusAt d L twoS x (spinPlusAt d L twoS y (vacuumState d L twoS)), Φ⟫_ℂ) =
        (∑ x : Site d L, ⟪(φ x * ψ x) •
          spinPlusAt d L twoS x (spinPlusAt d L twoS x (vacuumState d L twoS)), Φ⟫_ℂ) +
        ∑ x : Site d L, ∑ y ∈ Finset.univ.erase x, ⟪(φ x * ψ y) •
          spinPlusAt d L twoS x (spinPlusAt d L twoS y (vacuumState d L twoS)), Φ⟫_ℂ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ hsplit_uv x
    rw [hsum_split]
    congr 1
    · have hterm : ∀ x : Site d L,
          ⟪(φ x * ψ x) • spinPlusAt d L twoS x (spinPlusAt d L twoS x (vacuumState d L twoS)),
              Φ⟫_ℂ = ((2 * twoS * (twoS - 1) : ℕ) : ℂ) := by
        intro x
        rw [inner_smul_left, hdiag_inner x, map_mul]
        calc (starRingEnd ℂ (φ x) * starRingEnd ℂ (ψ x)) *
              (φ x * ψ x * ((2 * twoS * (twoS - 1) : ℕ) : ℂ))
          _ = (starRingEnd ℂ (φ x) * φ x) * (starRingEnd ℂ (ψ x) * ψ x) *
                ((2 * twoS * (twoS - 1) : ℕ) : ℂ) := by ring
          _ = ((2 * twoS * (twoS - 1) : ℕ) : ℂ) := by rw [hu1, hu2]; ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    · have hoff : ∀ x : Site d L, ∀ y ∈ Finset.univ.erase x,
          ⟪(φ x * ψ y) • spinPlusAt d L twoS x (spinPlusAt d L twoS y (vacuumState d L twoS)),
              Φ⟫_ℂ = ((twoS : ℝ) ^ 2 : ℂ) * (1 + starRingEnd ℂ (χ x) * χ y) := by
        intro x y hy
        rw [inner_smul_left, inner_twoSpinWaveState_pair hS k₁ k₂ (Finset.ne_of_mem_erase hy).symm]
        have h1' : starRingEnd ℂ (φ x * ψ y) * (φ x * ψ y) = 1 := by
          rw [map_mul]
          calc starRingEnd ℂ (φ x) * starRingEnd ℂ (ψ y) * (φ x * ψ y)
            _ = (starRingEnd ℂ (φ x) * φ x) * (starRingEnd ℂ (ψ y) * ψ y) := by ring
            _ = 1 := by rw [hu1, hu2, mul_one]
        have h2 : starRingEnd ℂ (φ x * ψ y) * (φ y * ψ x) = starRingEnd ℂ (χ x) * χ y := by
          simp only [χ, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        rw [mul_left_comm, mul_add, h1', h2]
      calc ∑ x : Site d L, ∑ y ∈ Finset.univ.erase x,
              ⟪(φ x * ψ y) •
                spinPlusAt d L twoS x (spinPlusAt d L twoS y (vacuumState d L twoS)), Φ⟫_ℂ
        _ = ((twoS : ℝ) ^ 2 : ℂ) * ∑ x : Site d L, ∑ y ∈ Finset.univ.erase x,
              (1 + starRingEnd ℂ (χ x) * χ y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y hy ↦ hoff x y hy
        _ = ((twoS : ℝ) ^ 2 : ℂ) *
              (((L ^ d : ℕ) : ℂ) * (((L ^ d : ℕ) : ℂ) - 1) +
                Complex.ofReal (‖∑ u : Site d L, χ u‖ ^ 2) - ((L ^ d : ℕ) : ℂ)) := by
            congr 1
            have herr : ∀ x : Site d L, ∑ y ∈ Finset.univ.erase x,
                (1 + starRingEnd ℂ (χ x) * χ y) =
                (((L ^ d : ℕ) : ℂ) - 1) +
                  ((∑ y : Site d L, starRingEnd ℂ (χ x) * χ y) - starRingEnd ℂ (χ x) * χ x) := by
              intro x
              rw [Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ x),
                Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
              have hpos : 1 ≤ L ^ d := Nat.one_le_pow d L (NeZero.pos L)
              rw [Nat.cast_sub hpos, Finset.sum_erase_eq_sub (Finset.mem_univ x)]
              simp
            simp_rw [herr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, hcard, nsmul_eq_mul]
            have hchi : ∀ x : Site d L, starRingEnd ℂ (χ x) * χ x = 1 := fun x ↦ by
              simp only [χ, map_mul]
              have hs : starRingEnd ℂ (starRingEnd ℂ (ψ x)) = ψ x := star_star _
              rw [hs]
              calc (starRingEnd ℂ (φ x) * ψ x) * (φ x * starRingEnd ℂ (ψ x))
                _ = (starRingEnd ℂ (φ x) * φ x) * (starRingEnd ℂ (ψ x) * ψ x) := by ring
                _ = 1 := by rw [hu1, hu2, mul_one]
            simp_rw [hchi, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
            have hnorm_sum : (∑ x : Site d L, ∑ y : Site d L, starRingEnd ℂ (χ x) * χ y) =
                Complex.ofReal (‖∑ u : Site d L, χ u‖ ^ 2) := by
              have hprod : (∑ x : Site d L, ∑ y : Site d L, starRingEnd ℂ (χ x) * χ y) =
                  starRingEnd ℂ (∑ x : Site d L, χ x) * (∑ y : Site d L, χ y) := by
                rw [map_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
              rw [hprod, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hnorm_sum]
            ring
  have hre := congrArg Complex.re hsq
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  rw [hre, hΦ_inner]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.one_re, Complex.ofReal_re, mul_zero, sub_zero, spinVal_def]
  have hn : ((2 * twoS * (twoS - 1) : ℕ) : ℝ) = 2 * (twoS : ℝ) * ((twoS : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hS]; push_cast; rfl
  have h2re : ((twoS : ℝ) ^ 2 : ℂ).re = (twoS : ℝ) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h2im : ((twoS : ℝ) ^ 2 : ℂ).im = 0 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [hn, h2re, h2im]
  simp only [zero_mul, sub_zero]
  nlinarith [sq_nonneg (‖∑ u : Site d L, χ u‖), sq_nonneg (twoS : ℝ)]

private lemma heisenbergHam_spinWaveOp_twice {d L twoS : ℕ} [NeZero L]
    (hL : 3 ≤ L) (k₁ k₂ : Fin d → ℤ) :
    heisenbergHam d L twoS
        (spinWaveOp d L twoS k₁ (spinWaveOp d L twoS k₂ (vacuumState d L twoS))) =
      ((spinVal twoS * (magnonDispersion d L k₁ + magnonDispersion d L k₂) : ℝ) : ℂ) •
          (spinWaveOp d L twoS k₁ (spinWaveOp d L twoS k₂ (vacuumState d L twoS))) +
        ∑ x : Site d L, ∑ j : Fin d,
          ((sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))) *
            (sitePhase d L k₂ x - sitePhase d L k₂ (Function.update x j (x j + 1)))) •
            spinPlusAt d L twoS x
              (spinPlusAt d L twoS (Function.update x j (x j + 1)) (vacuumState d L twoS)) := by
  have hLne2 : L ≠ 2 := by omega
  let Φ₁ := spinWaveOp d L twoS k₂ (vacuumState d L twoS)
  have hS1 : spinWaveOp d L twoS k₁ =
      ∑ x : Site d L, sitePhase d L k₁ x • spinPlusAt d L twoS x := by
    rw [spinWaveOp_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sitePhase_def]
  have hS2 : Φ₁ = ∑ y : Site d L, sitePhase d L k₂ y •
      spinPlusAt d L twoS y (vacuumState d L twoS) := by
    dsimp [Φ₁]; rw [spinWaveOp_def, sum_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [smul_apply, sitePhase_def]
  have hcomm := congrArg (fun f ↦ f Φ₁)
    (comm_heisenbergHam_linearSpinPlus (twoS := twoS) hL (sitePhase d L k₁))
  simp only [sub_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply] at hcomm
  have heig2 : ∑ x : Site d L, sitePhase d L k₁ x • spinPlusAt d L twoS x
      (heisenbergHam d L twoS Φ₁) =
      ((spinVal twoS * magnonDispersion d L k₂ : ℝ) : ℂ) •
        (spinWaveOp d L twoS k₁ Φ₁) := by
    have h0 : (∑ x : Site d L, sitePhase d L k₁ x • spinPlusAt d L twoS x)
        (heisenbergHam d L twoS Φ₁) =
        ∑ x : Site d L, sitePhase d L k₁ x • spinPlusAt d L twoS x (heisenbergHam d L twoS Φ₁) := by
      simp only [sum_apply, smul_apply]
    rw [← h0, ← hS1, heisenbergHam_spinWaveOp_vacuum d L twoS hLne2 k₂, map_smul]
  have hcomm_eq : heisenbergHam d L twoS (spinWaveOp d L twoS k₁ Φ₁) =
      ((spinVal twoS * magnonDispersion d L k₂ : ℝ) : ℂ) • (spinWaveOp d L twoS k₁ Φ₁) +
        ∑ x : Site d L, ∑ j : Fin d,
          (sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))) •
            ((spinThreeAt d L twoS x)
                ((spinPlusAt d L twoS (Function.update x j (x j + 1))) Φ₁) -
              (spinPlusAt d L twoS x)
                ((spinThreeAt d L twoS (Function.update x j (x j + 1))) Φ₁)) := by
    conv_lhs => rw [hS1, sum_apply]
    simp only [smul_apply]
    rw [eq_add_of_sub_eq hcomm, heig2, add_comm]
  rw [hcomm_eq]
  have hterm : ∀ {u v : Site d L}, u ≠ v →
      (spinThreeAt d L twoS u) ((spinPlusAt d L twoS v) Φ₁) -
        (spinPlusAt d L twoS u) ((spinThreeAt d L twoS v) Φ₁) =
      (spinVal twoS : ℂ) • (spinPlusAt d L twoS u Φ₁ - spinPlusAt d L twoS v Φ₁) +
        (sitePhase d L k₂ u - sitePhase d L k₂ v) •
          spinPlusAt d L twoS u (spinPlusAt d L twoS v (vacuumState d L twoS)) := by
    intro u v huv
    have h3s : ∀ (w z y : Site d L), w ≠ z →
        (spinThreeAt d L twoS w) ((spinPlusAt d L twoS z) (spinPlusAt d L twoS y
            (vacuumState d L twoS))) =
          -(spinVal twoS : ℂ) • (spinPlusAt d L twoS z (spinPlusAt d L twoS y
              (vacuumState d L twoS))) +
            (if w = y then spinPlusAt d L twoS w (spinPlusAt d L twoS z
              (vacuumState d L twoS)) else 0) := by
      intro w z y hwz
      have hcomm_wz : (spinThreeAt d L twoS w).comp (spinPlusAt d L twoS z) =
          (spinPlusAt d L twoS z).comp (spinThreeAt d L twoS w) := by
        simp only [spinThreeAt_def, spinPlusAt_def]; exact spinSiteOp_commute _ _ hwz
      have h1 := congrArg (fun f ↦ f (spinPlusAt d L twoS y (vacuumState d L twoS))) hcomm_wz
      have h2 := congrArg (fun f ↦ f (vacuumState d L twoS))
        (comm_spinThreeAt_spinPlusAt (d := d) (L := L) (twoS := twoS) w y)
      simp only [ContinuousLinearMap.comp_apply, sub_apply] at h1 h2
      have h3y : (spinThreeAt d L twoS w) ((spinPlusAt d L twoS y) (vacuumState d L twoS)) =
          -(spinVal twoS : ℂ) • ((spinPlusAt d L twoS y) (vacuumState d L twoS)) +
            if w = y then (spinPlusAt d L twoS w) (vacuumState d L twoS) else 0 := by
        have hstep := eq_add_of_sub_eq h2
        rw [hstep, spinThreeAt_vacuum, map_smul, add_comm]
        split_ifs <;> rfl
      rw [h1, h3y, map_add, map_smul]
      congr 1
      split_ifs
      · change ((spinPlusAt d L twoS z).comp (spinPlusAt d L twoS w)) (vacuumState d L twoS) =
          ((spinPlusAt d L twoS w).comp (spinPlusAt d L twoS z)) (vacuumState d L twoS)
        rw [spinPlusAt_commute]
      · simp
    rw [hS2, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    simp only [map_smul]
    have hsplit_y : ∀ y : Site d L,
        sitePhase d L k₂ y • ((spinThreeAt d L twoS u) ((spinPlusAt d L twoS v)
              (spinPlusAt d L twoS y (vacuumState d L twoS))) -
            (spinPlusAt d L twoS u) ((spinThreeAt d L twoS v)
              (spinPlusAt d L twoS y (vacuumState d L twoS)))) =
          (spinVal twoS : ℂ) • (sitePhase d L k₂ y • (spinPlusAt d L twoS u
              (spinPlusAt d L twoS y (vacuumState d L twoS)) -
            spinPlusAt d L twoS v (spinPlusAt d L twoS y (vacuumState d L twoS)))) +
          ((if u = y then sitePhase d L k₂ y else 0) -
            (if v = y then sitePhase d L k₂ y else 0)) •
            spinPlusAt d L twoS u (spinPlusAt d L twoS v (vacuumState d L twoS)) := by
      intro y
      have h1 := h3s u v y huv
      have hcomm_uv : spinPlusAt d L twoS v (spinPlusAt d L twoS u (vacuumState d L twoS)) =
          spinPlusAt d L twoS u (spinPlusAt d L twoS v (vacuumState d L twoS)) := by
        change ((spinPlusAt d L twoS v).comp (spinPlusAt d L twoS u)) (vacuumState d L twoS) =
          ((spinPlusAt d L twoS u).comp (spinPlusAt d L twoS v)) (vacuumState d L twoS)
        rw [spinPlusAt_commute]
      rw [h1]
      have hsub_u : (spinPlusAt d L twoS u) ((spinThreeAt d L twoS v)
          ((spinPlusAt d L twoS y) (vacuumState d L twoS))) =
          -(spinVal twoS : ℂ) • (spinPlusAt d L twoS u (spinPlusAt d L twoS y
              (vacuumState d L twoS))) +
            (if v = y then spinPlusAt d L twoS u (spinPlusAt d L twoS v
              (vacuumState d L twoS)) else 0) := by
        have h3y2 := congrArg (fun f ↦ f (vacuumState d L twoS))
          (comm_spinThreeAt_spinPlusAt (d := d) (L := L) (twoS := twoS) v y)
        simp only [ContinuousLinearMap.comp_apply, sub_apply] at h3y2
        have hstep := eq_add_of_sub_eq h3y2
        rw [hstep, spinThreeAt_vacuum, map_smul, map_add, map_smul, add_comm]
        congr 1
        split_ifs
        · rfl
        · simp
      rw [hsub_u]
      split_ifs with huy hvy
      · exact absurd (huy.trans hvy.symm) huv
      · simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, sub_zero, add_zero]
        rw [mul_comm (sitePhase d L k₂ y) (spinVal twoS : ℂ)]
        abel
      · simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, zero_sub, add_zero]
        rw [mul_comm (sitePhase d L k₂ y) (spinVal twoS : ℂ)]
        abel
      · simp only [sub_self, zero_smul, smul_sub, smul_neg, neg_smul, smul_smul, add_zero]
        rw [mul_comm (sitePhase d L k₂ y) (spinVal twoS : ℂ)]
        abel
    simp_rw [← smul_sub]
    have hmain_sum : (∑ y : Site d L, sitePhase d L k₂ y •
        ((spinThreeAt d L twoS u) ((spinPlusAt d L twoS v)
            ((spinPlusAt d L twoS y) (vacuumState d L twoS))) -
          (spinPlusAt d L twoS u) ((spinThreeAt d L twoS v)
            ((spinPlusAt d L twoS y) (vacuumState d L twoS))))) =
        (∑ y : Site d L, (spinVal twoS : ℂ) • (sitePhase d L k₂ y • (spinPlusAt d L twoS u
            (spinPlusAt d L twoS y (vacuumState d L twoS)) -
          spinPlusAt d L twoS v (spinPlusAt d L twoS y (vacuumState d L twoS))))) +
        ∑ y : Site d L, ((if u = y then sitePhase d L k₂ y else 0) -
          (if v = y then sitePhase d L k₂ y else 0)) •
          spinPlusAt d L twoS u (spinPlusAt d L twoS v (vacuumState d L twoS)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ hsplit_y y
    rw [hmain_sum, ← Finset.smul_sum, ← Finset.sum_smul]
    congr 1
    · congr 1
      simp_rw [smul_sub, Finset.sum_sub_distrib, map_sum, map_smul]
    · simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum_terms :
      ∑ x : Site d L, ∑ j : Fin d,
        (sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))) •
          ((spinThreeAt d L twoS x) ((spinPlusAt d L twoS (Function.update x j (x j + 1))) Φ₁) -
            (spinPlusAt d L twoS x) ((spinThreeAt d L twoS (Function.update x j (x j + 1))) Φ₁)) =
      ((spinVal twoS * magnonDispersion d L k₁ : ℝ) : ℂ) • spinWaveOp d L twoS k₁ Φ₁ +
        ∑ x : Site d L, ∑ j : Fin d,
          ((sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))) *
            (sitePhase d L k₂ x - sitePhase d L k₂ (Function.update x j (x j + 1)))) •
            spinPlusAt d L twoS x
              (spinPlusAt d L twoS (Function.update x j (x j + 1)) (vacuumState d L twoS)) := by
    have hpt : ∀ x : Site d L, ∀ j : Fin d,
        (sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))) •
          ((spinThreeAt d L twoS x)
              ((spinPlusAt d L twoS (Function.update x j (x j + 1))) Φ₁) -
            (spinPlusAt d L twoS x)
              ((spinThreeAt d L twoS (Function.update x j (x j + 1))) Φ₁)) =
        (spinVal twoS : ℂ) •
          ((sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))) •
            (spinPlusAt d L twoS x Φ₁ -
              spinPlusAt d L twoS (Function.update x j (x j + 1)) Φ₁)) +
        ((sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))) *
          (sitePhase d L k₂ x - sitePhase d L k₂ (Function.update x j (x j + 1)))) •
          spinPlusAt d L twoS x
            (spinPlusAt d L twoS (Function.update x j (x j + 1)) (vacuumState d L twoS)) := by
      intro x j
      rw [hterm (site_update_add_one_ne (by omega) x j), smul_add, smul_comm, smul_smul, smul_smul]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.smul_sum,
      sum_phase_diff_spinPlus_eq k₁ (fun x ↦ spinPlusAt d L twoS x Φ₁)]
    congr 1
    rw [smul_smul, hS1, sum_apply]
    simp only [smul_apply]
    push_cast
    rfl
  rw [hsum_terms, ← add_assoc, ← add_smul]
  congr 2
  push_cast
  ring

private lemma norm_one_sub_exp_mul_I_le (θ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
  have hnorm_sq : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [Complex.exp_mul_I]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.sub_im, Complex.one_im,
      Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, mul_one, zero_add, zero_sub]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos := Real.cos_two_mul (θ / 2)
    have hsin2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hcos
    nlinarith
  have hsq : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hnorm_sq]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq1 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2))]) hsin
    rw [sq_abs]
    linarith
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (abs_nonneg θ)) |>.trans_eq'
    (abs_of_nonneg (norm_nonneg _))

/-- Exact energy-expectation identity and `\eqref{eq:2spinwaveenergy}` error bound for a normalized
two-spin-wave state `N S^+(k₁) S^+(k₂) Ω` (`L ≥ 3`, `d ≥ 1`, `S ≥ 1/2`), uniform in `S`. -/
theorem twoSpinWave_expected_energy_bound {d L twoS : ℕ} [NeZero L]
    (hd : 1 ≤ d) (hL : 3 ≤ L) (hS : 1 ≤ twoS) (k₁ k₂ : Fin d → ℤ) :
    let Φ := spinWaveOp d L twoS k₁ (spinWaveOp d L twoS k₂ (vacuumState d L twoS))
    let N := (‖Φ‖ : ℂ)⁻¹
    let Ψ := N • Φ
    ‖Ψ‖ = 1 ∧
      ‖⟪Ψ, heisenbergHam d L twoS Ψ⟫_ℂ -
          ((spinVal twoS * (magnonDispersion d L k₁ + magnonDispersion d L k₂) : ℝ) : ℂ)‖ ≤
        (12 * Real.pi ^ 2) *
          ((∑ j : Fin d, ((k₁ j : ℝ) / L) ^ 2) + (∑ j : Fin d, ((k₂ j : ℝ) / L) ^ 2)) /
            ((L ^ d : ℕ) : ℝ) := by
  intro Φ N Ψ
  have hLd_ge : (3 : ℝ) ≤ (L ^ d : ℕ) := by
    have hp : 3 ≤ L ^ d := by
      calc 3 ≤ L := hL
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ d := Nat.pow_le_pow_right (by omega) hd
    exact_mod_cast hp
  have hS_ge : (1 / 2 : ℝ) ≤ spinVal twoS := by
    rw [spinVal_def]
    have : (1 : ℝ) ≤ (twoS : ℝ) := by exact_mod_cast hS
    linarith
  have hnorm_ge := norm_sq_twoSpinWaveState_ge (d := d) (L := L) hS k₁ k₂
  have hnorm_sq_pos : 0 < ‖Φ‖ ^ 2 := by
    have hlb :
        0 < 4 * spinVal twoS * ((L ^ d : ℕ) : ℝ) * (spinVal twoS * ((L ^ d : ℕ) : ℝ) - 1) := by
      have h1 : (3 / 2 : ℝ) ≤ spinVal twoS * ((L ^ d : ℕ) : ℝ) := by nlinarith
      nlinarith
    linarith
  have hnorm_pos : 0 < ‖Φ‖ := by
    by_contra hle
    push Not at hle
    have : ‖Φ‖ = 0 := le_antisymm hle (norm_nonneg Φ)
    rw [this, sq, mul_zero] at hnorm_sq_pos
    exact lt_irrefl 0 hnorm_sq_pos
  have hΨ_norm : ‖Ψ‖ = 1 := by
    dsimp [Ψ, N]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  refine ⟨hΨ_norm, ?_⟩
  let E := spinVal twoS * (magnonDispersion d L k₁ + magnonDispersion d L k₂)
  let Δ := ∑ x : Site d L, ∑ j : Fin d,
    ((sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))) *
      (sitePhase d L k₂ x - sitePhase d L k₂ (Function.update x j (x j + 1)))) •
      spinPlusAt d L twoS x
        (spinPlusAt d L twoS (Function.update x j (x j + 1)) (vacuumState d L twoS))
  have hHΦ : heisenbergHam d L twoS Φ = (E : ℂ) • Φ + Δ :=
    heisenbergHam_spinWaveOp_twice hL k₁ k₂
  have hdiff : ⟪Ψ, heisenbergHam d L twoS Ψ⟫_ℂ - (E : ℂ) =
      ((‖Φ‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪Φ, Δ⟫_ℂ := by
    dsimp [Ψ, N]
    have hinner : ⟪Φ, Φ⟫_ℂ = (‖Φ‖ : ℂ) ^ 2 := by
      simp [Complex.coe_algebraMap]
    rw [map_smul, inner_smul_left, inner_smul_right, hHΦ, inner_add_right, inner_smul_right,
      hinner]
    have hconj : starRingEnd ℂ ((‖Φ‖ : ℂ)⁻¹) = ((‖Φ‖ : ℂ)⁻¹) := by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal]
    rw [hconj]
    have hnorm0 : (‖Φ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    simp only [Complex.ofReal_pow]
    field_simp [hnorm0]
    ring
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖Φ‖)]
  have hΔ_bound : ‖⟪Φ, Δ⟫_ℂ‖ ≤
      ((L ^ d : ℕ) : ℝ) * (8 * spinVal twoS ^ 2) *
        (2 * Real.pi ^ 2 *
          ((∑ j : Fin d, ((k₁ j : ℝ) / L) ^ 2) + (∑ j : Fin d, ((k₂ j : ℝ) / L) ^ 2))) := by
    have hpair_bound : ∀ x : Site d L, ∀ j : Fin d,
        ‖⟪Φ, spinPlusAt d L twoS x
          (spinPlusAt d L twoS (Function.update x j (x j + 1)) (vacuumState d L twoS))⟫_ℂ‖ ≤
          8 * spinVal twoS ^ 2 := by
      intro x j
      rw [← inner_conj_symm, Complex.norm_conj,
        inner_twoSpinWaveState_pair hS k₁ k₂ (site_update_add_one_ne (by omega) x j)]
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_natCast]
      have htri : ‖sitePhase d L k₁ x * sitePhase d L k₂ (Function.update x j (x j + 1)) +
          sitePhase d L k₁ (Function.update x j (x j + 1)) * sitePhase d L k₂ x‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_sitePhase, norm_sitePhase, norm_sitePhase, norm_sitePhase]
        norm_num
      have hsq : (twoS : ℝ) ^ 2 = 4 * spinVal twoS ^ 2 := by rw [spinVal_def]; ring
      nlinarith [sq_nonneg (twoS : ℝ)]
    have hphase_bound : ∀ (k : Fin d → ℤ) (x : Site d L) (j : Fin d),
        ‖sitePhase d L k x - sitePhase d L k (Function.update x j (x j + 1))‖ ≤
          2 * Real.pi * |(k j : ℝ) / L| := by
      intro k x j
      rw [site_phase_step d L k x j,
        show sitePhase d L k x - sitePhase d L k x *
            Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) / L) =
          sitePhase d L k x * (1 - Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) / L)) by
          ring,
        norm_mul, norm_sitePhase, one_mul]
      have harg : 2 * Real.pi * Complex.I * (k j : ℂ) / L =
          (((2 * Real.pi * ((k j : ℝ) / L) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg]
      refine (norm_one_sub_exp_mul_I_le _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    dsimp only [Δ]
    simp_rw [inner_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x : Site d L, ‖∑ j : Fin d,
          ⟪Φ, ((sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))) *
            (sitePhase d L k₂ x - sitePhase d L k₂ (Function.update x j (x j + 1)))) •
            spinPlusAt d L twoS x
              (spinPlusAt d L twoS (Function.update x j (x j + 1)) (vacuumState d L twoS))⟫_ℂ‖
      _ ≤ ∑ x : Site d L, ∑ j : Fin d,
            (8 * spinVal twoS ^ 2) *
              (2 * Real.pi ^ 2 * (((k₁ j : ℝ) / L) ^ 2 + ((k₂ j : ℝ) / L) ^ 2)) := by
          refine Finset.sum_le_sum fun x _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [inner_smul_right, norm_mul, norm_mul]
          have hp1 := hphase_bound k₁ x j
          have hp2 := hphase_bound k₂ x j
          have hpair := hpair_bound x j
          have hprod : (2 * Real.pi * |(k₁ j : ℝ) / L|) * (2 * Real.pi * |(k₂ j : ℝ) / L|) ≤
              2 * Real.pi ^ 2 * (((k₁ j : ℝ) / L) ^ 2 + ((k₂ j : ℝ) / L) ^ 2) := by
            have h2ab : 2 * (|(k₁ j : ℝ) / L| * |(k₂ j : ℝ) / L|) ≤
                ((k₁ j : ℝ) / L) ^ 2 + ((k₂ j : ℝ) / L) ^ 2 := by
              rw [← mul_assoc]
              simpa [sq_abs] using two_mul_le_add_sq |(k₁ j : ℝ) / L| |(k₂ j : ℝ) / L|
            nlinarith [sq_nonneg Real.pi]
          have hprod_le : ‖sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))‖ *
              ‖sitePhase d L k₂ x - sitePhase d L k₂ (Function.update x j (x j + 1))‖ ≤
              2 * Real.pi ^ 2 * (((k₁ j : ℝ) / L) ^ 2 + ((k₂ j : ℝ) / L) ^ 2) :=
            (mul_le_mul hp1 hp2 (norm_nonneg _) (by positivity)).trans hprod
          calc (‖sitePhase d L k₁ x - sitePhase d L k₁ (Function.update x j (x j + 1))‖ *
                ‖sitePhase d L k₂ x - sitePhase d L k₂ (Function.update x j (x j + 1))‖) *
                ‖⟪Φ, spinPlusAt d L twoS x
                  (spinPlusAt d L twoS (Function.update x j (x j + 1)) (vacuumState d L twoS))⟫_ℂ‖
            _ ≤ (2 * Real.pi ^ 2 * (((k₁ j : ℝ) / L) ^ 2 + ((k₂ j : ℝ) / L) ^ 2)) *
                  (8 * spinVal twoS ^ 2) :=
                mul_le_mul hprod_le hpair (norm_nonneg _) (by positivity)
            _ = (8 * spinVal twoS ^ 2) *
                  (2 * Real.pi ^ 2 * (((k₁ j : ℝ) / L) ^ 2 + ((k₂ j : ℝ) / L) ^ 2)) := mul_comm _ _
      _ = ((L ^ d : ℕ) : ℝ) * (8 * spinVal twoS ^ 2) *
            (2 * Real.pi ^ 2 *
              ((∑ j : Fin d, ((k₁ j : ℝ) / L) ^ 2) + (∑ j : Fin d, ((k₂ j : ℝ) / L) ^ 2))) := by
          have hcard : Fintype.card (Site d L) = L ^ d := by
            simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_assoc]
          congr 1
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hden_ge : (4 / 3 : ℝ) * spinVal twoS ^ 2 * ((L ^ d : ℕ) : ℝ) ^ 2 ≤ ‖Φ‖ ^ 2 := by
    have hSL : (3 / 2 : ℝ) ≤ spinVal twoS * ((L ^ d : ℕ) : ℝ) := by nlinarith
    have hsub : spinVal twoS * ((L ^ d : ℕ) : ℝ) / 3 ≤ spinVal twoS * ((L ^ d : ℕ) : ℝ) - 1 := by
      linarith
    have hmul : 4 * spinVal twoS * ((L ^ d : ℕ) : ℝ) * (spinVal twoS * ((L ^ d : ℕ) : ℝ) / 3) ≤
        4 * spinVal twoS * ((L ^ d : ℕ) : ℝ) * (spinVal twoS * ((L ^ d : ℕ) : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    linarith
  have hden_pos : 0 < (4 / 3 : ℝ) * spinVal twoS ^ 2 * ((L ^ d : ℕ) : ℝ) ^ 2 := by positivity
  calc (‖Φ‖ ^ 2)⁻¹ * ‖⟪Φ, Δ⟫_ℂ‖
    _ ≤ ((4 / 3 : ℝ) * spinVal twoS ^ 2 * ((L ^ d : ℕ) : ℝ) ^ 2)⁻¹ *
          (((L ^ d : ℕ) : ℝ) * (8 * spinVal twoS ^ 2) *
            (2 * Real.pi ^ 2 *
              ((∑ j : Fin d, ((k₁ j : ℝ) / L) ^ 2) + (∑ j : Fin d, ((k₂ j : ℝ) / L) ^ 2)))) :=
        mul_le_mul (inv_anti₀ hden_pos hden_ge) hΔ_bound (norm_nonneg _) (by positivity)
    _ = (12 * Real.pi ^ 2) *
          ((∑ j : Fin d, ((k₁ j : ℝ) / L) ^ 2) + (∑ j : Fin d, ((k₂ j : ℝ) / L) ^ 2)) /
            ((L ^ d : ℕ) : ℝ) := by
        have hS0 : spinVal twoS ≠ 0 := by linarith
        have hL0 : ((L ^ d : ℕ) : ℝ) ≠ 0 := by linarith
        field_simp [hS0, hL0]
        ring

end TwoSpinWave

end Papers.arxiv_2610_17883
