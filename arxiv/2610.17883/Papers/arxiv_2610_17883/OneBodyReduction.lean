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

public import Papers.arxiv_2610_17883.TwoBodyReduction
public import Papers.arxiv_2610_17883.OneBodySpace

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.Exponential
import Papers.arxiv_2610_17883.OneSpinWave

/-!
# One-Body Reduction of Two-Magnon Dynamics and Wave-Packet Normalization

This module formalizes the relative-motion ansatz (`\eqref{eq:ansatz}`), the scaled isometry
`\mathcal{U}_K` (`\eqref{eq:norm_vector_Uk}`), Proposition 2.3 (`\label{h_lambda_K_def}`,
`\eqref{eq_onebody_Ham}`), Corollary 2.4, and the wave-packet reduction
and normalization identities (`\eqref{initial-step}`, `\eqref{special_case_psi_K^0}`,
`\eqref{eq:normalization}`) of `arXiv:2610.17883v1`.

## Main declarations

- `Papers.arxiv_2610_17883.ansatzWaveFn`, `ansatzWaveFn_diag`, `ansatzWaveFn_symm`,
  `ansatzWaveFn_isTwoBodyWaveFn`, `ansatzWaveFn_eq_int`: relative-motion two-body ansatz
  `\eqref{eq:ansatz}` and integer-coordinate periodicity.
- `Papers.arxiv_2610_17883.ansatzWaveMap`, `oneBodyAnsatzMap`, `inner_oneBodyAnsatzMap`,
  `norm_sq_oneBodyAnsatzMap`: continuous linear ansatz embedding `\mathcal{U}_K` and its
  exact `\sqrt{2L}` inner-product scaling (`\eqref{eq:norm_vector_Uk}`).
- `Papers.arxiv_2610_17883.twoBodyHamFun_ansatzWaveFn`, `twoBodyHamOp_ansatzWaveMap`,
  `heisenbergHam_oneBodyAnsatzMap`, `exp_oneBodyHamOp_mem_oneBodySpace`,
  `wave_exp_twoBody_ansatzWaveMap`, `wave_exp_twoBody_ansatzWaveFn`,
  `wave_exp_oneBodyAnsatzMap`: Proposition 2.3 (`\eqref{h_lambda_K_def}`) and Corollary 2.4
  (`\eqref{e^h_lambda,P}`).
- `Papers.arxiv_2610_17883.twoMagnonBasisState_eq_oneBodyAnsatzMap`, `wavePacketInitVec`,
  `wavePacketFreeVec`, `wavePacketInitVec_mem_oneBodySpace`, `wavePacketFreeVec_mem_oneBodySpace`,
  `wavePacketInit_eq_oneBodyAnsatzMap`, `wavePacketExact_eq_oneBodyAnsatzMap`,
  `wavePacketFree_eq_oneBodyAnsatzMap`: reduction of two-magnon basis states and wave packets
  (`\eqref{initial-step}`, `\eqref{special_case_psi_K^0}`).
- `Papers.arxiv_2610_17883.norm_sq_wavePacketInit`, `norm_zero_mode_le_one_of_norm_eq_one`:
  initial-state normalization identity `\eqref{eq:normalization}` and the bound `|c_{K,0}| ≤ 1`.

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`:
  Section 2.2 (lines 460–580: `\eqref{initial-step}`–`\eqref{e^h_lambda,P}`, Proposition 2.3,
  Corollary 2.4) and Section 4 (lines 1060–1105 and 1228–1257: `\eqref{eq:normalization}` and
  `|c_{K,0}| ≤ 1`).

## Formalization Notes

None. For `L = 2`, the nearest-neighbor graph `latticeGraph 1 2` has degree `1` rather than `2`,
so Proposition 2.3 (`\eqref{h_lambda_K_def}`) and Corollary 2.4 (`\eqref{e^h_lambda,P}`) require
`L ≥ 3` (which holds for all theorems in the paper).
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix

/-! ### Private Algebraic and Modular Helpers -/

section Helpers

private lemma neg_one_zpow_mul_conj_self (n : ℤ) :
    starRingEnd ℂ ((-1 : ℂ) ^ n) * (-1 : ℂ) ^ n = 1 := by
  rw [map_zpow₀, map_neg, map_one, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show n + n = 2 * n by ring, zpow_mul]; norm_num

private lemma conj_exp_I_mul_exp_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  ring_nf; exact Complex.exp_zero

private lemma exp_I_add_exp_neg_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * (Real.cos θ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos, show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring]
  ring

private lemma zmod_intCast_val_eq_emod {L : ℕ} (hL : 1 ≤ L) (a : ℤ) :
    (((a : ZMod L).val : ℤ)) = a % (L : ℤ) := by
  have : NeZero L := ⟨by omega⟩
  have hr0 := Int.emod_nonneg a (by omega : (L : ℤ) ≠ 0)
  have hrL := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < L)
  have hcast : (a : ZMod L) = (((a % (L : ℤ)).toNat : ℕ) : ZMod L) := by
    have h2 := congrArg (Int.cast : ℤ → ZMod L)
      (show a = (L : ℤ) * (a / (L : ℤ)) + (((a % (L : ℤ)).toNat : ℕ) : ℤ) by
        have := Int.mul_ediv_add_emod a (L : ℤ); omega)
    rwa [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add,
      Int.cast_natCast] at h2
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (a % (L : ℤ)).toNat < L)]; omega

private lemma zmod_intCast_inj_of_lt {L : ℕ} (hL : 1 ≤ L) {u v : ℤ}
    (hu0 : 0 ≤ u) (huL : u < L) (hv0 : 0 ≤ v) (hvL : v < L) (heq : (u : ZMod L) = (v : ZMod L)) :
    u = v := by
  have hv := congrArg (fun z : ZMod L ↦ (z.val : ℤ)) heq
  rwa [zmod_intCast_val_eq_emod hL u, zmod_intCast_val_eq_emod hL v,
    Int.emod_eq_of_lt hu0 huL, Int.emod_eq_of_lt hv0 hvL] at hv

private lemma extendOneBodyFn_add (L : ℕ) (K : ℤ) (f g : Fin (L - 1) → ℂ) (X : ℤ) :
    extendOneBodyFn L K (f + g) X = extendOneBodyFn L K f X + extendOneBodyFn L K g X := by
  rw [extendOneBodyFn_def, extendOneBodyFn_def, extendOneBodyFn_def]; split_ifs <;> simp [mul_add]

private lemma extendOneBodyFn_smul (L : ℕ) (K : ℤ) (c : ℂ) (f : Fin (L - 1) → ℂ) (X : ℤ) :
    extendOneBodyFn L K (c • f) X = c * extendOneBodyFn L K f X := by
  rw [extendOneBodyFn_def, extendOneBodyFn_def]; split_ifs <;> simp [mul_left_comm]

private lemma extendOneBodyFn_add_mul_L (L : ℕ) (K : ℤ) (f : Fin (L - 1) → ℂ) (X q : ℤ) :
    extendOneBodyFn L K f (X + (L : ℤ) * q) = (-1 : ℂ) ^ (K * q) * extendOneBodyFn L K f X := by
  rw [extendOneBodyFn_def, extendOneBodyFn_def]
  by_cases hL : 1 ≤ L
  · have hLne : (L : ℤ) ≠ 0 := by omega
    have hmod : (X + (L : ℤ) * q) % (L : ℤ) = X % (L : ℤ) := Int.add_mul_emod_self_left X L q
    have hdiv : (X + (L : ℤ) * q) / (L : ℤ) = X / (L : ℤ) + q := Int.add_mul_ediv_left X q hLne
    by_cases hr : X % (L : ℤ) = 0
    · simp [hL, hmod, hr]
    · have hidx : (⟨((X + (L : ℤ) * q) % (L : ℤ) - 1).toNat, by
            have := Int.emod_nonneg (X + (L : ℤ) * q) hLne
            have := Int.emod_lt_of_pos (X + (L : ℤ) * q) (by omega : (0 : ℤ) < L); omega⟩ :
            Fin (L - 1)) = ⟨(X % (L : ℤ) - 1).toNat, by
            have := Int.emod_nonneg X hLne
            have := Int.emod_lt_of_pos X (by omega : (0 : ℤ) < L); omega⟩ :=
        Fin.ext (by simp [hmod])
      rw [dite_eq_left_of_eq_true (eq_true ⟨hL, by rw [hmod]; exact hr⟩),
        dite_eq_left_of_eq_true (eq_true ⟨hL, hr⟩), hdiv, hidx, mul_add,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
  · simp [hL]

private lemma mem_relMomentaSet_nonneg' {L : ℕ} {K : ℤ} {k : ℚ} (hk : k ∈ relMomentaSet L K) :
    0 ≤ k := by
  rw [relMomentaSet_def] at hk; split_ifs at hk <;>
  · rcases Finset.mem_image.mp hk with ⟨m, _, rfl⟩; positivity

private lemma zero_mem_relMomentaSet_iff {L : ℕ} (hL : 2 ≤ L) (K : ℤ) :
    (0 : ℚ) ∈ relMomentaSet L K ↔ Even K := by
  rw [relMomentaSet_def]
  by_cases hLe : Even L <;> by_cases hK : Even K <;>
    simp only [hLe, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range, iff_true, iff_false]
  · exact ⟨0, by omega, by simp⟩
  · rintro ⟨m, _, hm⟩; linarith [show (0 : ℚ) ≤ m from Nat.cast_nonneg m]
  · rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩; exact ⟨0, by omega, by simp⟩
  · rintro ⟨m, _, hm⟩; linarith [show (0 : ℚ) ≤ m from Nat.cast_nonneg m]

end Helpers

/-! ### 1. Relative-Motion Ansatz `\eqref{eq:ansatz}` and Isometry `\eqref{eq:norm_vector_Uk}` -/

section RelativeAnsatz

/-- Relative-motion two-body ansatz `\phi_K(x, y) = e^{\pi i K (x + y) / L} f_K(x - y)`
(`\eqref{eq:ansatz}`), extending `f : Fin (L - 1) → ℂ` to `ℤ` via `extendOneBodyFn`. -/
noncomputable def ansatzWaveFn (L : ℕ) (K : ℤ) (f : Fin (L - 1) → ℂ) (x y : ZMod L) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (K : ℂ) * ((x.val : ℂ) + (y.val : ℂ)) / (L : ℂ)) *
    extendOneBodyFn L K f ((x.val : ℤ) - (y.val : ℤ))

theorem ansatzWaveFn_def (L : ℕ) (K : ℤ) (f : Fin (L - 1) → ℂ) (x y : ZMod L) :
    ansatzWaveFn L K f x y =
      Complex.exp (Real.pi * Complex.I * (K : ℂ) * ((x.val : ℂ) + (y.val : ℂ)) / (L : ℂ)) *
        extendOneBodyFn L K f ((x.val : ℤ) - (y.val : ℤ)) := by rfl

/-- The relative-motion ansatz vanishes on the diagonal `x = y`. -/
theorem ansatzWaveFn_diag (L : ℕ) (K : ℤ) (f : Fin (L - 1) → ℂ) (x : ZMod L) :
    ansatzWaveFn L K f x x = 0 := by
  rw [ansatzWaveFn_def, sub_self, extendOneBodyFn_zero, mul_zero]

/-- Symmetry `\phi_K(x, y) = \phi_K(y, x)` for `f` satisfying `IsOneBodySymm L K f`. -/
theorem ansatzWaveFn_symm {L : ℕ} {K : ℤ} {f : Fin (L - 1) → ℂ} (hf : IsOneBodySymm L K f)
    (x y : ZMod L) : ansatzWaveFn L K f x y = ansatzWaveFn L K f y x := by
  rw [ansatzWaveFn_def, ansatzWaveFn_def, add_comm (x.val : ℂ),
    show (y.val : ℤ) - (x.val : ℤ) = -((x.val : ℤ) - (y.val : ℤ)) by ring,
    extendOneBodyFn_neg hf]

/-- For `f` satisfying `IsOneBodySymm L K f`, `ansatzWaveFn L K f` belongs to the two-body
wave-function space (`\eqref{psi_conditions}`). -/
theorem ansatzWaveFn_isTwoBodyWaveFn {L : ℕ} {K : ℤ} {f : Fin (L - 1) → ℂ}
    (hf : IsOneBodySymm L K f) : IsTwoBodyWaveFn L (ansatzWaveFn L K f) :=
  (isTwoBodyWaveFn_iff L _).mpr ⟨ansatzWaveFn_diag L K f, ansatzWaveFn_symm hf⟩

/-- Periodicity of `\eqref{eq:ansatz}` in integer representatives: for `L ≥ 1` and any `a, b : ℤ`,
`ansatzWaveFn L K f (a : ZMod L) (b : ZMod L)` equals the integer-argument ansatz formula. -/
theorem ansatzWaveFn_eq_int {L : ℕ} (hL : 1 ≤ L) (K : ℤ) (f : Fin (L - 1) → ℂ) (a b : ℤ) :
    ansatzWaveFn L K f (a : ZMod L) (b : ZMod L) =
      Complex.exp (Real.pi * Complex.I * (K : ℂ) * ((a : ℂ) + (b : ℂ)) / (L : ℂ)) *
        extendOneBodyFn L K f (a - b) := by
  have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  set r₁ : ℤ := ((a : ZMod L).val : ℤ); set r₂ : ℤ := ((b : ZMod L).val : ℤ)
  set q₁ : ℤ := a / (L : ℤ); set q₂ : ℤ := b / (L : ℤ)
  have ha : a = r₁ + (L : ℤ) * q₁ := by
    linarith [zmod_intCast_val_eq_emod hL a, Int.mul_ediv_add_emod a (L : ℤ)]
  have hb : b = r₂ + (L : ℤ) * q₂ := by
    linarith [zmod_intCast_val_eq_emod hL b, Int.mul_ediv_add_emod b (L : ℤ)]
  have hadd_c : (a : ℂ) + (b : ℂ) = ((r₁ : ℂ) + (r₂ : ℂ)) + (L : ℂ) * ((q₁ : ℂ) + (q₂ : ℂ)) := by
    exact_mod_cast (by linarith : a + b = (r₁ + r₂) + (L : ℤ) * (q₁ + q₂))
  have hexp :
      Complex.exp (Real.pi * Complex.I * (K : ℂ) * ((a : ℂ) + (b : ℂ)) / (L : ℂ)) =
        Complex.exp (Real.pi * Complex.I * (K : ℂ) * ((r₁ : ℂ) + (r₂ : ℂ)) / (L : ℂ)) *
          (-1 : ℂ) ^ (K * (q₁ + q₂)) := by
    rw [hadd_c,
      show Real.pi * Complex.I * (K : ℂ) *
            (((r₁ : ℂ) + (r₂ : ℂ)) + (L : ℂ) * ((q₁ : ℂ) + (q₂ : ℂ))) / (L : ℂ) =
          Real.pi * Complex.I * (K : ℂ) * ((r₁ : ℂ) + (r₂ : ℂ)) / (L : ℂ) +
            ((K * (q₁ + q₂) : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; field_simp [hLne],
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hsign : (-1 : ℂ) ^ (K * (q₁ + q₂)) * (-1 : ℂ) ^ (K * (q₁ - q₂)) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show K * (q₁ + q₂) + K * (q₁ - q₂) = 2 * (K * q₁) by ring, zpow_mul]; norm_num
  rw [ansatzWaveFn_def, hexp, show a - b = (r₁ - r₂) + (L : ℤ) * (q₁ - q₂) by linarith,
    extendOneBodyFn_add_mul_L, show (((a : ZMod L).val : ℂ)) = (r₁ : ℂ) by simp [r₁],
    show (((b : ZMod L).val : ℂ)) = (r₂ : ℂ) by simp [r₂]]
  linear_combination
    -Complex.exp (Real.pi * Complex.I * (K : ℂ) * ((r₁ : ℂ) + (r₂ : ℂ)) / (L : ℂ)) *
      extendOneBodyFn L K f (r₁ - r₂) * hsign

/-- Continuous linear map embedding a one-body vector `f` into the two-body wave-function space
`EuclideanSpace ℂ (ZMod L × ZMod L)` via `\eqref{eq:ansatz}`. -/
noncomputable def ansatzWaveMap (L : ℕ) [NeZero L] (K : ℤ) :
    EuclideanSpace ℂ (Fin (L - 1)) →L[ℂ] EuclideanSpace ℂ (ZMod L × ZMod L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ WithLp.toLp 2 (Function.uncurry (ansatzWaveFn L K f.ofLp))
      map_add' := fun f g ↦ by
        ext ⟨x, y⟩
        change ansatzWaveFn L K (f.ofLp + g.ofLp) x y =
          ansatzWaveFn L K f.ofLp x y + ansatzWaveFn L K g.ofLp x y
        rw [ansatzWaveFn_def, ansatzWaveFn_def, ansatzWaveFn_def, extendOneBodyFn_add, mul_add]
      map_smul' := fun c f ↦ by
        ext ⟨x, y⟩
        change ansatzWaveFn L K (c • f.ofLp) x y = c * ansatzWaveFn L K f.ofLp x y
        rw [ansatzWaveFn_def, ansatzWaveFn_def, extendOneBodyFn_smul]; ring }

theorem ansatzWaveMap_def (L : ℕ) [NeZero L] (K : ℤ) (f : EuclideanSpace ℂ (Fin (L - 1))) :
    ansatzWaveMap L K f = WithLp.toLp 2 (Function.uncurry (ansatzWaveFn L K f.ofLp)) := by rfl

@[simp]
theorem ansatzWaveMap_apply (L : ℕ) [NeZero L] (K : ℤ) (f : EuclideanSpace ℂ (Fin (L - 1)))
    (p : ZMod L × ZMod L) : (ansatzWaveMap L K f).ofLp p = ansatzWaveFn L K f.ofLp p.1 p.2 := by rfl

/-- `ansatzWaveMap L K` sends `OneBodySpace L K` into `TwoBodyWaveSpace L`. -/
theorem ansatzWaveMap_mem_twoBodyWaveSpace {L : ℕ} [NeZero L] {K : ℤ}
    {f : EuclideanSpace ℂ (Fin (L - 1))} (hf : f ∈ OneBodySpace L K) :
    ansatzWaveMap L K f ∈ TwoBodyWaveSpace L :=
  (mem_twoBodyWaveSpace_iff L _).mpr (ansatzWaveFn_isTwoBodyWaveFn (mem_oneBodySpace_iff.mp hf))

/-- Continuous linear map `\mathcal{U}_K` sending a relative-motion vector `f` to the two-magnon
many-body state `∑_{x,y} \phi_K(x, y) S^+_x S^+_y Ω` (`\eqref{eq:ansatz}`). -/
noncomputable def oneBodyAnsatzMap (L : ℕ) [NeZero L] (K : ℤ) :
    EuclideanSpace ℂ (Fin (L - 1)) →L[ℂ] SpinChainSpace 1 L 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ twoExcState L (ansatzWaveFn L K f.ofLp)
      map_add' := fun f g ↦ by
        rw [← twoExcState_add]; congr 1; ext x y
        rw [ansatzWaveFn_def, ansatzWaveFn_def, ansatzWaveFn_def, WithLp.ofLp_add,
          extendOneBodyFn_add, mul_add]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]; rw [← twoExcState_smul]; congr 1; ext x y
        rw [ansatzWaveFn_def, ansatzWaveFn_def, WithLp.ofLp_smul, extendOneBodyFn_smul]; ring }

theorem oneBodyAnsatzMap_def (L : ℕ) [NeZero L] (K : ℤ) (f : EuclideanSpace ℂ (Fin (L - 1))) :
    oneBodyAnsatzMap L K f = twoExcState L (ansatzWaveFn L K f.ofLp) := by rfl

/-- Exact inner-product scaling `\eqref{eq:norm_vector_Uk}`:
`⟪\mathcal{U}_K f, \mathcal{U}_K g⟫ = 2 L ⟪f, g⟫` for `f, g ∈ \mathcal{H}_{K,L}^{(1)}`. -/
theorem inner_oneBodyAnsatzMap {L : ℕ} [NeZero L] {K : ℤ}
    {f g : EuclideanSpace ℂ (Fin (L - 1))}
    (hf : f ∈ OneBodySpace L K) (hg : g ∈ OneBodySpace L K) :
    ⟪oneBodyAnsatzMap L K f, oneBodyAnsatzMap L K g⟫_ℂ = (2 * (L : ℝ) : ℂ) * ⟪f, g⟫_ℂ := by
  rw [oneBodyAnsatzMap_def, oneBodyAnsatzMap_def, inner_twoExcState L
    (ansatzWaveFn_isTwoBodyWaveFn (mem_oneBodySpace_iff.mp hf))
    (ansatzWaveFn_isTwoBodyWaveFn (mem_oneBodySpace_iff.mp hg))]
  have hphase (x y : ZMod L) :
      starRingEnd ℂ (ansatzWaveFn L K f.ofLp x y) * ansatzWaveFn L K g.ofLp x y =
        starRingEnd ℂ (extendOneBodyFn L K f.ofLp ((x.val : ℤ) - (y.val : ℤ))) *
          extendOneBodyFn L K g.ofLp ((x.val : ℤ) - (y.val : ℤ)) := by
    rw [ansatzWaveFn_def, ansatzWaveFn_def, map_mul]
    set θ : ℝ := Real.pi * (K : ℝ) * ((x.val : ℝ) + (y.val : ℝ)) / (L : ℝ)
    rw [show Real.pi * Complex.I * (K : ℂ) * ((x.val : ℂ) + (y.val : ℂ)) / (L : ℂ) =
        (θ : ℂ) * Complex.I by dsimp [θ]; push_cast; ring]
    linear_combination (starRingEnd ℂ (extendOneBodyFn L K f.ofLp ((x.val : ℤ) - (y.val : ℤ))) *
      extendOneBodyFn L K g.ofLp ((x.val : ℤ) - (y.val : ℤ))) * conj_exp_I_mul_exp_I θ
  simp_rw [hphase]; rw [Finset.sum_comm]
  have hinner_y (y : ZMod L) :
      ∑ x : ZMod L, starRingEnd ℂ (extendOneBodyFn L K f.ofLp ((x.val : ℤ) - (y.val : ℤ))) *
          extendOneBodyFn L K g.ofLp ((x.val : ℤ) - (y.val : ℤ)) = ⟪f, g⟫_ℂ := by
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    have hshift (d : ZMod L) :
        starRingEnd ℂ (extendOneBodyFn L K f.ofLp (((Equiv.addRight y d).val : ℤ) - (y.val : ℤ))) *
            extendOneBodyFn L K g.ofLp (((Equiv.addRight y d).val : ℤ) - (y.val : ℤ)) =
          starRingEnd ℂ (extendOneBodyFn L K f.ofLp (d.val : ℤ)) *
            extendOneBodyFn L K g.ofLp (d.val : ℤ) := by
      set q : ℤ := if d.val + y.val < L then (0 : ℤ) else -1
      have hval : (d + y).val =
          if d.val + y.val < L then d.val + y.val else d.val + y.val - L := by
        rw [ZMod.val_add]; have := ZMod.val_lt d; have := ZMod.val_lt y
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hdiff : (((Equiv.addRight y d).val : ℤ) - (y.val : ℤ)) = (d.val : ℤ) + (L : ℤ) * q := by
        change ((d + y).val : ℤ) - (y.val : ℤ) = _; rw [hval]; dsimp [q]; split_ifs <;> omega
      rw [hdiff, extendOneBodyFn_add_mul_L, extendOneBodyFn_add_mul_L, map_mul]
      linear_combination (starRingEnd ℂ (extendOneBodyFn L K f.ofLp (d.val : ℤ)) *
        extendOneBodyFn L K g.ofLp (d.val : ℤ)) * neg_one_zpow_mul_conj_self (K * q)
    simp_rw [hshift]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod L)), ZMod.val_zero,
      Nat.cast_zero, extendOneBodyFn_zero, map_zero, zero_mul, zero_add,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hpos {d : ZMod L} (hd : d ∈ Finset.univ.erase (0 : ZMod L)) : 0 < d.val :=
      Nat.pos_of_ne_zero fun h0 ↦ Finset.ne_of_mem_erase hd ((ZMod.val_eq_zero d).mp h0)
    refine Finset.sum_bij (fun d hd ↦ ⟨d.val - 1, by have := ZMod.val_lt d; have := hpos hd; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ by
        have hv : d₁.val - 1 = d₂.val - 1 := congrArg Fin.val heq
        have := hpos hd₁; have := hpos hd₂
        rw [← ZMod.natCast_zmod_val d₁, ← ZMod.natCast_zmod_val d₂, show d₁.val = d₂.val by omega])
      (fun i _ ↦ ⟨((i.1 + 1 : ℕ) : ZMod L), Finset.mem_erase.mpr ⟨fun h0 ↦ by
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by have := i.2; omega)] at hv
          omega, Finset.mem_univ _⟩, Fin.ext (by
          dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := i.2; omega)]; omega)⟩)
      (fun d hd ↦ by
        have := ZMod.val_lt d; have := hpos hd
        rw [show (d.val : ℤ) = (((d.val - 1 : ℕ) : ℤ) + 1) by omega,
          extendOneBodyFn_fin K f.ofLp ⟨d.val - 1, by omega⟩,
          extendOneBodyFn_fin K g.ofLp ⟨d.val - 1, by omega⟩]
        simp only [Pi.star_apply, RCLike.star_def, mul_comm])
  simp_rw [hinner_y, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; push_cast; ring

/-- Norm-squared scaling `\eqref{eq:norm_vector_Uk}`:
`‖\mathcal{U}_K f‖^2 = 2 L ‖f‖^2` for `f ∈ \mathcal{H}_{K,L}^{(1)}`. -/
theorem norm_sq_oneBodyAnsatzMap {L : ℕ} [NeZero L] {K : ℤ}
    {f : EuclideanSpace ℂ (Fin (L - 1))} (hf : f ∈ OneBodySpace L K) :
    ‖oneBodyAnsatzMap L K f‖ ^ 2 = 2 * (L : ℝ) * ‖f‖ ^ 2 := by
  have h := inner_oneBodyAnsatzMap hf hf
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h)

end RelativeAnsatz

/-! ### 2. Proposition 2.3 and Corollary 2.4 -/

section OneBodyIntertwining

private lemma latticeGraph_one_adj_iff_zmod {L : ℕ} (hL : 3 ≤ L) (x y : ZMod L) :
    (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y) ↔ y = x + 1 ∨ y = x - 1 := by
  have : NeZero L := ⟨by omega⟩
  rw [latticeGraph_adj_iff]
  refine ⟨fun ⟨j, hxy, _⟩ ↦ ?_, fun h ↦ ⟨0, ?_, fun heq ↦ ?_⟩⟩
  · rw [Fin.eq_zero j] at hxy
    exact hxy.elim (fun h ↦ Or.inl (by simpa using congrFun h 0))
      (fun h ↦ Or.inr (by simpa using congrFun h 0))
  · rcases h with rfl | rfl
    · left; ext i; rw [Fin.eq_zero i]; simp
    · right; ext i; rw [Fin.eq_zero i]; simp
  · have hxy : x = y := congrFun heq 0; subst hxy
    have h1 : (1 : ZMod L) = 0 := h.elim (fun h ↦ by linear_combination -h)
      (fun h ↦ by linear_combination h)
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Pointwise intertwining identity of **Proposition 2.3** (`\eqref{h_lambda_K_def}`):
for `L ≥ 3`, `h_Λ` acts on `\eqref{eq:ansatz}` via the one-body Hamiltonian `h_{Λ,K}`. -/
theorem twoBodyHamFun_ansatzWaveFn {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K : ℤ)
    (f : EuclideanSpace ℂ (Fin (L - 1))) (x y : ZMod L) :
    twoBodyHamFun L (ansatzWaveFn L K f.ofLp) x y =
      ansatzWaveFn L K (oneBodyHamOp L K f).ofLp x y := by
  have hL1 : 1 ≤ L := by omega
  have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  by_cases hxy : x = y
  · subst hxy; rw [twoBodyHamFun_diag, ansatzWaveFn_diag]
  · set ψ := ansatzWaveFn L K f.ofLp; set F := extendOneBodyFn L K f.ofLp
    set a : ℤ := (x.val : ℤ); set b : ℤ := (y.val : ℤ); set X : ℤ := a - b
    set θ : ℝ := Real.pi * (K : ℝ) / (L : ℝ)
    set P : ℂ := Complex.exp (Real.pi * Complex.I * (K : ℂ) * ((x.val : ℂ) + (y.val : ℂ)) / (L : ℂ))
    have hx_cast : ((a : ℤ) : ZMod L) = x := by simp [a]
    have hy_cast : ((b : ℤ) : ZMod L) = y := by simp [b]
    have hshift_fn (da db : ℤ) :
        ψ (x + (da : ZMod L)) (y + (db : ZMod L)) =
          P * Complex.exp (((da + db : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) * F (X + (da - db)) := by
      rw [show x + (da : ZMod L) = ((a + da : ℤ) : ZMod L) by rw [← hx_cast]; push_cast; rfl,
        show y + (db : ZMod L) = ((b + db : ℤ) : ZMod L) by rw [← hy_cast]; push_cast; rfl,
        show ψ ((a + da : ℤ) : ZMod L) ((b + db : ℤ) : ZMod L) =
          Complex.exp (Real.pi * Complex.I * (K : ℂ) *
            (((a + da : ℤ) : ℂ) + ((b + db : ℤ) : ℂ)) / (L : ℂ)) * F ((a + da) - (b + db)) from
          ansatzWaveFn_eq_int hL1 K f.ofLp (a + da) (b + db),
        show (a + da) - (b + db) = X + (da - db) by omega]
      congr 1; dsimp [P, a, b, θ]; rw [← Complex.exp_add]; congr 1
      push_cast; field_simp [hLne]; ring
    set r : ℤ := X % (L : ℤ); set q : ℤ := X / (L : ℤ)
    have hr0 := Int.emod_nonneg X (by omega : (L : ℤ) ≠ 0)
    have hrL := Int.emod_lt_of_pos X (by omega : (0 : ℤ) < L)
    have hXeq : X = r + (L : ℤ) * q := by linarith [Int.mul_ediv_add_emod X (L : ℤ)]
    have hr_ne : r ≠ 0 := fun hr0' ↦ hxy <| by
      have := ZMod.val_lt x; have := ZMod.val_lt y
      have hXb : -(L : ℤ) < X ∧ X < (L : ℤ) := by dsimp [X, a, b]; omega
      have hq0 : q = 0 := by nlinarith
      rw [← hx_cast, ← hy_cast, show a = b by
        rw [hr0', hq0, mul_zero, add_zero] at hXeq; dsimp [X] at hXeq; omega]
    have hFshift (d : ℤ) : F (X + d) = (-1 : ℂ) ^ (K * q) * F (r + d) := by
      rw [show X + d = (r + d) + (L : ℤ) * q by omega]
      exact extendOneBodyFn_add_mul_L L K f.ofLp (r + d) q
    have hFX : F X = (-1 : ℂ) ^ (K * q) * F r := by simpa using hFshift 0
    have hlap : (1 / 2 : ℂ) * negGraphLaplacian1 L ψ x y +
          (1 / 2 : ℂ) * negGraphLaplacian2 L ψ x y =
        P * ((-1 : ℂ) ^ (K * q) * (2 * F r - (Real.cos θ : ℂ) * (F (r + 1) + F (r - 1)))) := by
      rw [negGraphLaplacian1_eq_of_three_le L hL ψ x y,
        negGraphLaplacian2_eq_of_three_le L hL ψ x y,
        show ψ (x + 1) y = P * Complex.exp ((θ : ℂ) * Complex.I) * F (X + 1) by
          simpa using hshift_fn 1 0,
        show ψ (x - 1) y = P * Complex.exp (-((θ : ℂ) * Complex.I)) * F (X - 1) by
          simpa [sub_eq_add_neg] using hshift_fn (-1) 0,
        show ψ x (y + 1) = P * Complex.exp ((θ : ℂ) * Complex.I) * F (X - 1) by
          simpa [sub_eq_add_neg] using hshift_fn 0 1,
        show ψ x (y - 1) = P * Complex.exp (-((θ : ℂ) * Complex.I)) * F (X + 1) by
          simpa [sub_eq_add_neg] using hshift_fn 0 (-1),
        show ψ x y = P * F X from rfl, hFX, hFshift 1,
        show F (X - 1) = (-1 : ℂ) ^ (K * q) * F (r - 1) by
          simpa [sub_eq_add_neg] using hFshift (-1)]
      linear_combination -(1 / 2 : ℂ) * P * (-1 : ℂ) ^ (K * q) *
        (F (r + 1) + F (r - 1)) * exp_I_add_exp_neg_I θ
    let i : Fin (L - 1) := ⟨(r - 1).toNat, by omega⟩
    have hi_val : (i.1 : ℤ) + 1 = r := by dsimp [i]; omega
    have hFin (m : ℕ) (hm : m < L - 1) : F ((m : ℤ) + 1) = f.ofLp ⟨m, hm⟩ :=
      extendOneBodyFn_fin K f.ofLp ⟨m, hm⟩
    have hFr : F r = f.ofLp i := by rw [← hi_val]; exact extendOneBodyFn_fin K f.ofLp i
    have hrhs : ansatzWaveFn L K (oneBodyHamOp L K f).ofLp x y =
        P * ((-1 : ℂ) ^ (K * q) * (oneBodyHamOp L K f).ofLp i) := by
      rw [ansatzWaveFn_def, show (x.val : ℤ) - (y.val : ℤ) = r + (L : ℤ) * q from hXeq,
        extendOneBodyFn_add_mul_L, ← hi_val, extendOneBodyFn_fin]
    have hadj_iff : (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y) ↔ r = 1 ∨ r = (L : ℤ) - 1 := by
      rw [latticeGraph_one_adj_iff_zmod hL x y]
      have hsub_cast : ((r : ℤ) : ZMod L) = x - y := by
        rw [← hx_cast, ← hy_cast, show (a : ZMod L) - (b : ZMod L) = ((X : ℤ) : ZMod L) by
          push_cast [X]; rfl, hXeq]; simp
      refine ⟨fun h ↦ h.elim
          (fun h ↦ Or.inr (zmod_intCast_inj_of_lt hL1 hr0 hrL (by omega) (by omega)
            (by rw [hsub_cast, h]; push_cast; simp)))
          (fun h ↦ Or.inl (zmod_intCast_inj_of_lt hL1 hr0 hrL (by omega) (by omega)
            (by rw [hsub_cast, h]; push_cast; ring))),
        fun h ↦ h.elim (fun hr1 ↦ Or.inr (by
            have h1 : x - y = 1 := by rw [← hsub_cast, hr1]; simp
            linear_combination -h1))
          (fun hrlast ↦ Or.inl (by
            have h1 : x - y = -1 := by rw [← hsub_cast, hrlast]; push_cast; simp
            linear_combination -h1))⟩
    rw [hrhs, oneBodyHamOp_apply hL K f i]
    by_cases h0 : i.1 = 0
    · have hr1 : r = 1 := by omega
      rw [twoBodyHamFun_of_adj L ψ (hadj_iff.mpr (Or.inl hr1)), hlap,
        show ψ x y = P * F X from rfl, hFX, hFr,
        show F (r - 1) = 0 by rw [hr1, sub_self]; exact extendOneBodyFn_zero L K f.ofLp,
        show F (r + 1) = f.ofLp ⟨1, by omega⟩ by
          rw [show r + 1 = ((1 : ℕ) : ℤ) + 1 by omega]; exact hFin 1 _]
      simp only [h0, ↓reduceDIte]; dsimp [θ]; ring
    · by_cases hlast : i.1 + 1 = L - 1
      · have hrlast : r = (L : ℤ) - 1 := by omega
        rw [twoBodyHamFun_of_adj L ψ (hadj_iff.mpr (Or.inr hrlast)), hlap,
          show ψ x y = P * F X from rfl, hFX, hFr,
          show F (r + 1) = 0 by dsimp [F]; rw [hrlast, show ((L : ℤ) - 1) + 1 = 0 + (L : ℤ) by ring,
            extendOneBodyFn_add_L, extendOneBodyFn_zero, mul_zero],
          show F (r - 1) = f.ofLp ⟨i.1 - 1, by omega⟩ by
            rw [show r - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) by omega]; exact hFin (i.1 - 1) _]
        simp only [h0, hlast, ↓reduceDIte]; dsimp [θ]; ring
      · have hnadj : ¬ (latticeGraph 1 L).Adj (fun _ ↦ x) (fun _ ↦ y) := fun h ↦ by
          rcases hadj_iff.mp h with hr1 | hrlast <;> omega
        rw [twoBodyHamFun_of_not_adj L ψ hxy hnadj, hlap, hFr,
          show F (r + 1) = f.ofLp ⟨i.1 + 1, by omega⟩ by
            rw [show r + 1 = (((i.1 + 1 : ℕ) : ℤ) + 1) by omega]; exact hFin (i.1 + 1) _,
          show F (r - 1) = f.ofLp ⟨i.1 - 1, by omega⟩ by
            rw [show r - 1 = (((i.1 - 1 : ℕ) : ℤ) + 1) by omega]; exact hFin (i.1 - 1) _]
        simp only [h0, hlast, ↓reduceDIte]; dsimp [θ]

/-- Operator form of **Proposition 2.3** (`\eqref{h_lambda_K_def}`):
`twoBodyHamOp L (ansatzWaveMap L K f) = ansatzWaveMap L K (oneBodyHamOp L K f)`. -/
theorem twoBodyHamOp_ansatzWaveMap {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K : ℤ)
    (f : EuclideanSpace ℂ (Fin (L - 1))) :
    twoBodyHamOp L (ansatzWaveMap L K f) = ansatzWaveMap L K (oneBodyHamOp L K f) := by
  ext ⟨x, y⟩; rw [twoBodyHamOp_apply, ansatzWaveMap_apply]
  exact twoBodyHamFun_ansatzWaveFn hL K f x y

/-- **Proposition 2.3** (`\eqref{h_lambda_K_def}`): on `\mathcal{H}_{K,L}^{(1)}` (`L ≥ 3`), the
many-body Heisenberg Hamiltonian `H_Λ` intertwines with the one-body Hamiltonian `h_{Λ,K}` via
`\mathcal{U}_K`. -/
theorem heisenbergHam_oneBodyAnsatzMap {L : ℕ} [NeZero L] (hL : 3 ≤ L) {K : ℤ}
    {f : EuclideanSpace ℂ (Fin (L - 1))} (hf : f ∈ OneBodySpace L K) :
    heisenbergHam 1 L 1 (oneBodyAnsatzMap L K f) = oneBodyAnsatzMap L K (oneBodyHamOp L K f) := by
  rw [oneBodyAnsatzMap_def, oneBodyAnsatzMap_def,
    heisenbergHam_twoExcState L (ansatzWaveFn_isTwoBodyWaveFn (mem_oneBodySpace_iff.mp hf))]
  congr 1; ext x y; exact twoBodyHamFun_ansatzWaveFn hL K f x y

/-- Unitary (and complex-time) evolution generated by `oneBodyHamOp L K` preserves
`OneBodySpace L K`. -/
theorem exp_oneBodyHamOp_mem_oneBodySpace {L : ℕ} {K : ℤ} (z : ℂ)
    {f : EuclideanSpace ℂ (Fin (L - 1))} (hf : f ∈ OneBodySpace L K) :
    NormedSpace.exp (z • oneBodyHamOp L K) f ∈ OneBodySpace L K := by
  have hpow : ∀ n : ℕ, (oneBodyHamOp L K ^ n) f ∈ OneBodySpace L K := fun n ↦ by
    induction n with
    | zero => exact hf
    | succ n ih => rw [pow_succ']; exact oneBodyHamOp_mem_oneBodySpace ih
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • oneBodyHamOp L K)).map
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin (L - 1))) f)
    (ContinuousLinearMap.continuous _)
  exact (Submodule.isClosed_of_finiteDimensional (OneBodySpace L K)).mem_of_tendsto
    hsum.tendsto_sum_nat (Filter.Eventually.of_forall fun _ ↦
      (OneBodySpace L K).sum_mem fun n _ ↦ by
        change ((n.factorial : ℂ)⁻¹ • (z • oneBodyHamOp L K) ^ n) f ∈ OneBodySpace L K
        rw [smul_pow, smul_smul, smul_apply]; exact (OneBodySpace L K).smul_mem _ (hpow n))

/-- **Corollary 2.4** (vector wave-function form, `\eqref{e^h_lambda,P}`): for `L ≥ 3`,
`e^{-i t h_Λ} (ansatzWaveMap L K f) = ansatzWaveMap L K (e^{-i t h_{Λ,K}} f)`. -/
theorem wave_exp_twoBody_ansatzWaveMap {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K : ℤ)
    (f : EuclideanSpace ℂ (Fin (L - 1))) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • twoBodyHamOp L) (ansatzWaveMap L K f) =
      ansatzWaveMap L K (NormedSpace.exp ((-Complex.I * (t : ℂ)) • oneBodyHamOp L K) f) := by
  have hpow (n : ℕ) : (twoBodyHamOp L ^ n) (ansatzWaveMap L K f) =
      ansatzWaveMap L K ((oneBodyHamOp L K ^ n) f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change twoBodyHamOp L ((twoBodyHamOp L ^ n) (ansatzWaveMap L K f)) =
        ansatzWaveMap L K (oneBodyHamOp L K ((oneBodyHamOp L K ^ n) f))
      rw [ih, twoBodyHamOp_ansatzWaveMap hL K]
  let z : ℂ := -Complex.I * (t : ℂ)
  have hLsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (z • twoBodyHamOp L) ^ n)
        (ansatzWaveMap L K f))
      (NormedSpace.exp (z • twoBodyHamOp L) (ansatzWaveMap L K f)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • twoBodyHamOp L)).map
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (ZMod L × ZMod L)) (ansatzWaveMap L K f))
      (ContinuousLinearMap.continuous _)
  have hRsum : HasSum (fun n : ℕ ↦ ansatzWaveMap L K
        (((n.factorial : ℂ)⁻¹ • (z • oneBodyHamOp L K) ^ n) f))
      (ansatzWaveMap L K (NormedSpace.exp (z • oneBodyHamOp L K) f)) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • oneBodyHamOp L K)).map
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin (L - 1))) f)
      (ContinuousLinearMap.continuous _)).map (ansatzWaveMap L K) (ansatzWaveMap L K).continuous
  have hterm (n : ℕ) :
      ((n.factorial : ℂ)⁻¹ • (z • twoBodyHamOp L) ^ n) (ansatzWaveMap L K f) =
        ansatzWaveMap L K (((n.factorial : ℂ)⁻¹ • (z • oneBodyHamOp L K) ^ n) f) := by
    rw [smul_pow, smul_pow]; simp only [smul_apply, map_smul, hpow n]
  simp_rw [hterm] at hLsum; exact hLsum.unique hRsum

/-- **Corollary 2.4** (pointwise form, `\eqref{e^h_lambda,P}`): for `L ≥ 3`,
`(e^{-i t h_Λ} \phi_K^0)(x, y) = e^{\pi i K (x + y) / L} (e^{-i t h_{Λ,K}} f)(x - y)`. -/
theorem wave_exp_twoBody_ansatzWaveFn {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K : ℤ)
    (f : EuclideanSpace ℂ (Fin (L - 1))) (t : ℝ) (x y : ZMod L) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • twoBodyHamOp L) (ansatzWaveMap L K f)).ofLp (x, y) =
      ansatzWaveFn L K (NormedSpace.exp ((-Complex.I * (t : ℂ)) • oneBodyHamOp L K) f).ofLp x y :=
  congrArg (fun v : EuclideanSpace ℂ (ZMod L × ZMod L) ↦ v.ofLp (x, y))
    (wave_exp_twoBody_ansatzWaveMap hL K f t)

/-- **Corollary 2.4** (many-body form, `\eqref{e^h_lambda,P}`): for `L ≥ 3` and
`f ∈ \mathcal{H}_{K,L}^{(1)}`,
`e^{-i t H_Λ} (\mathcal{U}_K f) = \mathcal{U}_K (e^{-i t h_{Λ,K}} f)`. -/
theorem wave_exp_oneBodyAnsatzMap {L : ℕ} [NeZero L] (hL : 3 ≤ L) {K : ℤ}
    {f : EuclideanSpace ℂ (Fin (L - 1))} (hf : f ∈ OneBodySpace L K) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • heisenbergHam 1 L 1) (oneBodyAnsatzMap L K f) =
      oneBodyAnsatzMap L K (NormedSpace.exp ((-Complex.I * (t : ℂ)) • oneBodyHamOp L K) f) := by
  have h1 := wave_exp_twoExcState L (ansatzWaveMap_mem_twoBodyWaveSpace hf) t
  rw [wave_exp_twoBody_ansatzWaveMap hL K f t] at h1
  rw [oneBodyAnsatzMap_def, oneBodyAnsatzMap_def]; exact h1

end OneBodyIntertwining

/-! ### 3. Spin-Wave Packet Reduction and Normalization (`\eqref{eq:normalization}`) -/

section WavePacketReduction

private lemma extendOneBodyFn_cosModeVec_of_lt {L : ℕ} {K : ℤ} {k : ℚ}
    (hk : k ∈ relMomentaSet L K) {X : ℤ} (hX0 : X ≠ 0) (hXlo : -(L : ℤ) < X) (hXhi : X < L) :
    extendOneBodyFn L K (cosModeVec L k).ofLp X =
      (Real.cos (2 * Real.pi * (k : ℝ) * (X : ℝ) / (L : ℝ)) : ℂ) := by
  by_cases hpos : 0 < X
  · rw [extendOneBodyFn_eq_apply K _ (by omega) hXhi, cosModeVec_apply]
    congr 2; have : (((X - 1).toNat : ℝ) + 1) = (X : ℝ) := by exact_mod_cast (by omega :
      (((X - 1).toNat : ℤ) + 1) = X)
    rw [this]
  · rw [← extendOneBodyFn_neg (mem_oneBodySpace_iff.mp (cosModeVec_mem_oneBodySpace hk)),
      extendOneBodyFn_eq_apply K _ (by omega) (by omega), cosModeVec_apply]
    have hcast : ((((-X - 1).toNat : ℝ) + 1)) = -(X : ℝ) := by exact_mod_cast (by omega :
      ((((-X - 1).toNat : ℤ) + 1)) = -X)
    rw [hcast, show 2 * Real.pi * (k : ℝ) * -(X : ℝ) / (L : ℝ) =
      -(2 * Real.pi * (k : ℝ) * (X : ℝ) / (L : ℝ)) by ring, Real.cos_neg]

/-- Reduction of a two-magnon basis state to the relative-motion ansatz (`\eqref{initial-step}`):
`Ψ_{K,k}^0 = \mathcal{U}_K (L⁻¹ w_k)` for `k ∈ \mathcal{K}_K`. -/
theorem twoMagnonBasisState_eq_oneBodyAnsatzMap {L : ℕ} [NeZero L] {K : ℤ} {k : ℚ}
    (hk : k ∈ relMomentaSet L K) :
    twoMagnonBasisState L 1 K k = oneBodyAnsatzMap L K (((L : ℂ)⁻¹) • cosModeVec L k) := by
  have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [twoMagnonBasisState_def, oneDimMomentumWaveOp_def, oneDimMomentumWaveOp_def,
    oneBodyAnsatzMap_def, twoExcState_def]
  simp only [sum_apply, smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  let e : ZMod L ≃ Site 1 L :=
    ⟨fun x _ ↦ x, fun s ↦ s 0, fun _ ↦ rfl, fun s ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
  rw [← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e, e, Equiv.coe_fn_mk]; rw [Finset.sum_comm]
  let S : ZMod L → ZMod L → SpinChainSpace 1 L 1 := fun x y ↦
    spinPlusAt 1 L 1 (fun _ ↦ x) (spinPlusAt 1 L 1 (fun _ ↦ y) (vacuumState 1 L 1))
  let c₀ : ZMod L → ZMod L → ℂ := fun x y ↦
    (L : ℂ)⁻¹ *
      (Complex.exp (2 * Real.pi * Complex.I * (((K : ℚ) / 2 - k : ℚ) : ℂ) * (y.val : ℂ) / (L : ℂ)) *
       Complex.exp (2 * Real.pi * Complex.I * (((K : ℚ) / 2 + k : ℚ) : ℂ) * (x.val : ℂ) / (L : ℂ)))
  have havg : (∑ x : ZMod L, ∑ y : ZMod L, c₀ x y • S x y) =
      ∑ x : ZMod L, ∑ y : ZMod L, ((2 : ℂ)⁻¹ * (c₀ x y + c₀ y x)) • S x y := by
    have h2 : (2 : ℂ) • (∑ x : ZMod L, ∑ y : ZMod L, c₀ x y • S x y) =
        ∑ x : ZMod L, ∑ y : ZMod L, (c₀ x y + c₀ y x) • S x y := by
      rw [two_smul]; conv_lhs =>
        rhs; rw [Finset.sum_comm]
        arg 2; ext y; arg 2; ext x
        rw [show S x y = S y x by
          simpa [S] using congrArg (fun f ↦ f (vacuumState 1 L 1))
            (spinPlusAt_commute (d := 1) (L := L) (twoS := 1) (fun _ ↦ x) (fun _ ↦ y))]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ (add_smul _ _ _).symm
    have h2' := congrArg ((2 : ℂ)⁻¹ • ·) h2
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at h2'
    simpa only [Finset.smul_sum, smul_smul] using h2'
  change (∑ x : ZMod L, ∑ y : ZMod L, c₀ x y • S x y) =
    ∑ x : ZMod L, ∑ y : ZMod L, ansatzWaveFn L K (((L : ℂ)⁻¹ • cosModeVec L k).ofLp) x y • S x y
  rw [havg]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    have h0 : S x x = 0 := by
      simpa [S] using congrArg (fun f ↦ f (vacuumState 1 L 1))
        (spinPlusAt_sq_half_eq_zero (d := 1) (L := L) (fun _ ↦ x))
    simp [h0]
  · congr 1
    have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
    have hX0 : (x.val : ℤ) - (y.val : ℤ) ≠ 0 := fun h0 ↦ hxy <| by
      rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, show x.val = y.val by omega]
    rw [ansatzWaveFn_def, WithLp.ofLp_smul, extendOneBodyFn_smul,
      extendOneBodyFn_cosModeVec_of_lt hk hX0 (by omega) (by omega)]
    set φ : ℝ := 2 * Real.pi * (k : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ) / (L : ℝ)
    have hc_xy : c₀ x y = (L : ℂ)⁻¹ *
        (Complex.exp (Real.pi * Complex.I * (K : ℂ) * ((x.val : ℂ) + (y.val : ℂ)) / (L : ℂ)) *
        Complex.exp ((φ : ℂ) * Complex.I)) := by
      dsimp [c₀, φ]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast
      field_simp [hLne]; ring
    have hc_yx : c₀ y x = (L : ℂ)⁻¹ *
        (Complex.exp (Real.pi * Complex.I * (K : ℂ) * ((x.val : ℂ) + (y.val : ℂ)) / (L : ℂ)) *
        Complex.exp (-((φ : ℂ) * Complex.I))) := by
      dsimp [c₀, φ]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast
      field_simp [hLne]; ring
    rw [hc_xy, hc_yx]; have hcos := exp_I_add_exp_neg_I φ; dsimp [φ] at hcos ⊢
    linear_combination (2 : ℂ)⁻¹ * (L : ℂ)⁻¹ *
      Complex.exp (Real.pi * Complex.I * (K : ℂ) * ((x.val : ℂ) + (y.val : ℂ)) / (L : ℂ)) * hcos

/-- Initial one-body wave-packet vector `f_K^0(X) = L⁻¹ ∑_{k ∈ 𝒦_K} c_{K,k} w_k(X)`
(Section 4, `\eqref{special_case_psi_K^0}`). -/
noncomputable def wavePacketInitVec (L : ℕ) (K : ℤ) (c : ℚ → ℂ) :
    EuclideanSpace ℂ (Fin (L - 1)) :=
  ∑ k ∈ relMomentaSet L K, (c k / (L : ℂ)) • cosModeVec L k

theorem wavePacketInitVec_def (L : ℕ) (K : ℤ) (c : ℚ → ℂ) :
    wavePacketInitVec L K c = ∑ k ∈ relMomentaSet L K, (c k / (L : ℂ)) • cosModeVec L k := by rfl

/-- Free-evolution one-body wave-packet vector
`f_K^{t,\mathrm{free}}(X) = L⁻¹ ∑_{k ∈ 𝒦_K} c_{K,k} e^{-i E_{K,k} t} w_k(X)` (Section 4). -/
noncomputable def wavePacketFreeVec (L : ℕ) (K : ℤ) (c : ℚ → ℂ) (t : ℝ) :
    EuclideanSpace ℂ (Fin (L - 1)) :=
  ∑ k ∈ relMomentaSet L K,
    (c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (t : ℂ)) / (L : ℂ)) •
      cosModeVec L k

theorem wavePacketFreeVec_def (L : ℕ) (K : ℤ) (c : ℚ → ℂ) (t : ℝ) :
    wavePacketFreeVec L K c t =
      ∑ k ∈ relMomentaSet L K,
        (c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (t : ℂ)) / (L : ℂ)) •
          cosModeVec L k := by rfl

/-- `f_K^0 ∈ \mathcal{H}_{K,L}^{(1)}`. -/
theorem wavePacketInitVec_mem_oneBodySpace (L : ℕ) (K : ℤ) (c : ℚ → ℂ) :
    wavePacketInitVec L K c ∈ OneBodySpace L K :=
  (OneBodySpace L K).sum_mem fun _ hk ↦
    (OneBodySpace L K).smul_mem _ (cosModeVec_mem_oneBodySpace hk)

/-- `f_K^{t,\mathrm{free}} ∈ \mathcal{H}_{K,L}^{(1)}`. -/
theorem wavePacketFreeVec_mem_oneBodySpace (L : ℕ) (K : ℤ) (c : ℚ → ℂ) (t : ℝ) :
    wavePacketFreeVec L K c t ∈ OneBodySpace L K :=
  (OneBodySpace L K).sum_mem fun _ hk ↦
    (OneBodySpace L K).smul_mem _ (cosModeVec_mem_oneBodySpace hk)

/-- Reduction of the initial wave packet `\eqref{initial-step}`/`\eqref{special_case_psi_K^0}`:
`Ψ_K^0 = \mathcal{U}_K f_K^0`. -/
theorem wavePacketInit_eq_oneBodyAnsatzMap (L : ℕ) [NeZero L] (K : ℤ) (c : ℚ → ℂ) :
    wavePacketInit L K c = oneBodyAnsatzMap L K (wavePacketInitVec L K c) := by
  rw [wavePacketInit_def, wavePacketInitVec_def, map_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [twoMagnonBasisState_eq_oneBodyAnsatzMap hk, map_smul, map_smul, smul_smul, div_eq_mul_inv]

/-- Reduction of the exact wave-packet time evolution for `L ≥ 3`:
`Ψ_K^t = \mathcal{U}_K (e^{-i t h_{Λ,K}} f_K^0)`. -/
theorem wavePacketExact_eq_oneBodyAnsatzMap {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K : ℤ)
    (c : ℚ → ℂ) (t : ℝ) :
    wavePacketExact L K c t =
      oneBodyAnsatzMap L K (NormedSpace.exp ((-Complex.I * (t : ℂ)) • oneBodyHamOp L K)
        (wavePacketInitVec L K c)) := by
  rw [wavePacketExact_def, wavePacketInit_eq_oneBodyAnsatzMap,
    wave_exp_oneBodyAnsatzMap hL (wavePacketInitVec_mem_oneBodySpace L K c)]

/-- Reduction of the free wave-packet evolution:
`Ψ_K^{t,\mathrm{free}} = \mathcal{U}_K f_K^{t,\mathrm{free}}`. -/
theorem wavePacketFree_eq_oneBodyAnsatzMap (L : ℕ) [NeZero L] (K : ℤ) (c : ℚ → ℂ) (t : ℝ) :
    wavePacketFree L K c t = oneBodyAnsatzMap L K (wavePacketFreeVec L K c t) := by
  rw [wavePacketFree_def, wavePacketFreeVec_def, map_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [twoMagnonBasisState_eq_oneBodyAnsatzMap hk, map_smul, map_smul, smul_smul, div_eq_mul_inv]

/-- Initial-state normalization identity `\eqref{eq:normalization}`:
`‖Ψ_K^0‖^2 = 1_{K even} |c_{K,0}|^2 + ∑_{k ∈ 𝒦_K} |c_{K,k}|^2 - (2/L) |∑_{k ∈ 𝒦_K} c_{K,k}|^2`. -/
theorem norm_sq_wavePacketInit {L : ℕ} [NeZero L] (hL : 2 ≤ L) (K : ℤ) (c : ℚ → ℂ) :
    ‖wavePacketInit L K c‖ ^ 2 =
      (if Even K then ‖c 0‖ ^ 2 else 0) +
        (∑ k ∈ relMomentaSet L K, ‖c k‖ ^ 2) -
        (2 / (L : ℝ)) * ‖∑ k ∈ relMomentaSet L K, c k‖ ^ 2 := by
  have hL_ne_c : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hL_ne_r : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [wavePacketInit_eq_oneBodyAnsatzMap,
    norm_sq_oneBodyAnsatzMap (wavePacketInitVec_mem_oneBodySpace L K c),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), wavePacketInitVec_def]
  have hmul_conj (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hexpand :
      ⟪∑ k ∈ relMomentaSet L K, (c k / (L : ℂ)) • cosModeVec L k,
        ∑ k' ∈ relMomentaSet L K, (c k' / (L : ℂ)) • cosModeVec L k'⟫_ℂ =
      ((1 / (2 * (L : ℝ)) : ℝ) : ℂ) *
          (if (0 : ℚ) ∈ relMomentaSet L K then starRingEnd ℂ (c 0) * c 0 else 0) +
      ((1 / (2 * (L : ℝ)) : ℝ) : ℂ) * (∑ k ∈ relMomentaSet L K, starRingEnd ℂ (c k) * c k) -
      ((1 / (L : ℝ) ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (∑ k ∈ relMomentaSet L K, c k) * (∑ k ∈ relMomentaSet L K, c k)) := by
    rw [sum_inner]; simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    have hterm (k k' : ℚ) (hk : k ∈ relMomentaSet L K) (hk' : k' ∈ relMomentaSet L K) :
        starRingEnd ℂ (c k / (L : ℂ)) * ((c k' / (L : ℂ)) * ⟪cosModeVec L k, cosModeVec L k'⟫_ℂ) =
          ((1 / (2 * (L : ℝ)) : ℝ) : ℂ) *
              (if k = 0 ∧ k' = 0 then starRingEnd ℂ (c k) * c k' else 0) +
          ((1 / (2 * (L : ℝ)) : ℝ) : ℂ) * (if k = k' then starRingEnd ℂ (c k) * c k' else 0) -
          ((1 / (L : ℝ) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (c k) * c k') := by
      rw [inner_cosModeVec_eq hk hk', map_div₀, map_natCast]
      have hk0 := mem_relMomentaSet_nonneg' hk; have hk'0 := mem_relMomentaSet_nonneg' hk'
      have hsum0 : k + k' = 0 ↔ k = 0 ∧ k' = 0 :=
        ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
      simp only [hsum0]; split_ifs <;> push_cast <;> field_simp [hL_ne_c] <;> ring
    rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun k' hk' ↦ hterm k k' hk hk']
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      · congr 1
        by_cases h0 : (0 : ℚ) ∈ relMomentaSet L K
        · simp only [h0, ↓reduceIte]
          rw [Finset.sum_eq_single (0 : ℚ) (fun k _ hk0 ↦ by simp [hk0]) (fun h ↦ absurd h0 h)]
          simp [Finset.sum_ite_eq', h0]
        · simp only [h0, ↓reduceIte]
          exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun k' _ ↦ by
            simp [show k ≠ 0 from fun h ↦ h0 (h ▸ hk)]
      · congr 1; exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.sum_ite_eq, hk]
    · congr 1; rw [map_sum, Finset.sum_mul]
  rw [hexpand, RCLike.re_eq_complex_re, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum, hmul_conj]
  simp_rw [hmul_conj, zero_mem_relMomentaSet_iff hL K]
  rw [show (if Even K then starRingEnd ℂ (c 0) * c 0 else 0).re =
      if Even K then ‖c 0‖ ^ 2 else 0 by split_ifs <;> simp [hmul_conj]]
  field_simp [hL_ne_r]

/-- Zero-mode bound from `\eqref{eq:normalization}` (Section 4, lines 1228–1257):
if `L ≥ 2`, `Even K`, and `‖Ψ_K^0‖ = 1`, then `‖c 0‖ ≤ 1`. -/
theorem norm_zero_mode_le_one_of_norm_eq_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) {K : ℤ}
    (hK : Even K) {c : ℚ → ℂ} (hnorm : ‖wavePacketInit L K c‖ = 1) :
    ‖c 0‖ ≤ 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hident := norm_sq_wavePacketInit hL K c
  simp only [hnorm, one_pow, hK, ↓reduceIte] at hident
  have hcs : ‖∑ k ∈ relMomentaSet L K, c k‖ ^ 2 ≤
      ((relMomentaSet L K).card : ℝ) * ∑ k ∈ relMomentaSet L K, ‖c k‖ ^ 2 := by
    calc ‖∑ k ∈ relMomentaSet L K, c k‖ ^ 2
        ≤ (∑ k ∈ relMomentaSet L K, (1 : ℝ) * ‖c k‖) ^ 2 := by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (relMomentaSet L K) c) 2
      _ ≤ (∑ _k ∈ relMomentaSet L K, (1 : ℝ) ^ 2) * ∑ k ∈ relMomentaSet L K, ‖c k‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ((relMomentaSet L K).card : ℝ) * ∑ k ∈ relMomentaSet L K, ‖c k‖ ^ 2 := by simp
  have hcard : 2 * ((relMomentaSet L K).card : ℝ) ≤ (L : ℝ) := by
    have h := (finrank_oneBodySpace L K).symm.trans (finrank_oneBodySpace_eq L K)
    exact_mod_cast (by rw [h]; split_ifs <;> omega : 2 * (relMomentaSet L K).card ≤ L)
  have hfrac : (2 / (L : ℝ)) * ((relMomentaSet L K).card : ℝ) ≤ 1 := by
    rw [show (2 / (L : ℝ)) * ((relMomentaSet L K).card : ℝ) =
        (2 * ((relMomentaSet L K).card : ℝ)) / (L : ℝ) by ring, div_le_one hLpos]; exact hcard
  have hS : 0 ≤ ∑ k ∈ relMomentaSet L K, ‖c k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : (2 / (L : ℝ)) * ‖∑ k ∈ relMomentaSet L K, c k‖ ^ 2 ≤
      ∑ k ∈ relMomentaSet L K, ‖c k‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hcs (by positivity)).trans (by
      rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hfrac hS).trans (one_mul _).le)
  nlinarith [norm_nonneg (c 0)]

end WavePacketReduction

end Papers.arxiv_2610_17883
