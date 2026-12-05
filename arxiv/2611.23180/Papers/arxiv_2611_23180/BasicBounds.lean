module

/- Source paper attribution (adapted work):
   Adapted from: Guy Blachar, Jonathan Hermon and Justin Salez, "Cutoff on abelian groups",
   arXiv:2611.23180 (v1), https://arxiv.org/abs/2611.23180.
   Copyright (c) 2026 Guy Blachar, Jonathan Hermon and Justin Salez,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2611_23180.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic

/-!
# Spectral Gap, Mixing-Time Bounds, Entropy, and Cutoff for Abelian Walks

Fourier spectral-gap characterization, classical mixing-time bounds, entropy/varentropy
definitions, cutoff predicate, and concrete non-vacuity witnesses for continuous-time abelian
random walks:

- `abelianWalkSpectralGap_eq_inf_char`: exact Fourier characterization
  `gap(μ) = min_{χ ≠ 1} (1 - Re(μ̂(χ)))`.
- `abelianWalkDist_ge_half_exp_neg_gap`, `abelianWalkSpectralGap_pos_of_isIrreducible`, and
  `tendsto_abelianWalkDist_zero`.
- `abelianWalkMixTime_le_ceil_log_mul_stdMixTime` (`t_mix(ε) ≤ ⌈log(1/ε)⌉ t_mix`),
  `one_le_abelianWalkSpectralGap_mul_stdMixTime` (`1 ≤ gap * t_mix`), `abelianWalkWmixBound`, and
  `exists_eta_log_card_le_abelianWalkStdMixTime` (`Lemma 2` / `lm:LB`).
- `abelianWalkEntropy`, `abelianWalkVarentropy`, `AbelianWalkHasCutoff`, and
  `hasContCutoff_of_abelianWalkHasCutoff`.
- Concrete non-symmetric witness on `ZMod 3`.

## Source correspondence

Corresponds to Section 2.1 (and classical bounds in Section 1 / Lemma 2) of Guy Blachar,
Jonathan Hermon, and Justin Salez, *Cutoff on abelian groups* (`arXiv:2611.23180v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped BigOperators ENNReal NNReal Matrix Topology

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

private lemma natCard_linearChar_multiplicative {G : Type*} [AddCommGroup G] [Finite G] :
    Nat.card (Multiplicative G →* ℂˣ) = Nat.card (ConjClasses (Multiplicative G)) := by
  have hdeg1 : ∀ i : Fin (Nat.card (ConjClasses (Multiplicative G))),
      TauCeti.characterDegree ℂ i = 1 :=
    (TauCeti.isMulCommutative_iff_forall_characterDegree_eq_one
      (k := ℂ) (G := Multiplicative G)).mp inferInstance
  rw [Nat.card_congr (TauCeti.linearCharEquivDegreeOneIndex ℂ (Multiplicative G)),
    Nat.card_congr (Equiv.subtypeUnivEquiv hdeg1), Nat.card_fin]

/-! ### 1. Fourier characterization of spectral gap and lower bound `1 ≤ gap * tmix` -/

section FourierGapAndLowerBound

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma norm_abelianFourier_le_one {μ : G → ℝ} (hμ : IsProbDist μ)
    (χ : Multiplicative G →* ℂˣ) :
    ‖abelianFourier μ χ‖ ≤ 1 := by
  calc ‖abelianFourier μ χ‖
      ≤ ∑ s : G, ‖(μ s : ℂ) * (χ (Multiplicative.ofAdd s) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ s : G, μ s := Finset.sum_congr rfl fun s _ ↦ by
        rw [norm_mul, Complex.norm_of_nonneg (hμ.nonneg s), norm_char_eq_one, mul_one]
    _ = 1 := hμ.sum_eq_one

omit [Fintype G] in
private lemma complex_linear_map_apply (T : ℂ →ₗ[ℂ] ℂ) (c : ℂ) : T c = c * T 1 := by
  simpa [smul_eq_mul] using map_smul T c (1 : ℂ)

omit [Fintype G] in
private lemma linearMap_complex_trace_eq (T : ℂ →ₗ[ℂ] ℂ) :
    LinearMap.trace ℂ ℂ T = T 1 := by
  have hT : T = T 1 • LinearMap.id := LinearMap.ext fun x ↦ by
    rw [complex_linear_map_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm]
  conv_lhs => rw [hT]
  rw [map_smul, LinearMap.trace_id, smul_eq_mul, Module.finrank_self, Nat.cast_one, mul_one]

private lemma card_conjClasses_multiplicative_eq :
    Nat.card (ConjClasses (Multiplicative G)) = Fintype.card G := by
  have hbij : Function.Bijective
      (ConjClasses.mk : Multiplicative G → ConjClasses (Multiplicative G)) :=
    ⟨fun a b hab ↦ by
      obtain ⟨c, hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hab
      simpa [mul_right_comm] using hc,
      ConjClasses.mk_surjective⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Multiplicative.toAdd : Multiplicative G ≃ G)

private lemma sum_nontrivial_char_eq_zero {χ : Multiplicative G →* ℂˣ} (hχ : χ ≠ 1) :
    ∑ x : G, (χ (Multiplicative.ofAdd x) : ℂ) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : G, (χ (Multiplicative.ofAdd g) : ℂ) ≠ 1 := by
    by_contra! hall
    apply hχ
    exact MonoidHom.ext fun m ↦ Units.ext (by simpa using hall (Multiplicative.toAdd m))
  have hmul : (χ (Multiplicative.ofAdd g) : ℂ) * ∑ x : G, (χ (Multiplicative.ofAdd x) : ℂ) =
      ∑ x : G, (χ (Multiplicative.ofAdd x) : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft g) _ _ fun x ↦ ?_
    simp [ofAdd_add, map_mul]
  exact mul_right_injective₀ (sub_ne_zero.mpr hg) (by linear_combination hmul)

/-- For any nontrivial character `χ ≠ 1`, `abelianWalkSpectralGap μ ≤ 1 - Re(μ̂(χ))`. -/
theorem abelianWalkSpectralGap_le_one_sub_re_abelianFourier
    {μ : G → ℝ} (hμ : IsProbDist μ) {χ : Multiplicative G →* ℂˣ} (hχ : χ ≠ 1) :
    abelianWalkSpectralGap μ ≤ 1 - (abelianFourier μ χ).re := by
  have hsum_char := sum_nontrivial_char_eq_zero hχ
  let f₁ : G → ℝ := fun x ↦ (χ (Multiplicative.ofAdd x) : ℂ).re
  let f₂ : G → ℝ := fun x ↦ (χ (Multiplicative.ofAdd x) : ℂ).im
  have hf1_sum : ∑ x : G, f₁ x = 0 := by
    have := congrArg Complex.re hsum_char
    simpa [f₁] using this
  have hf2_sum : ∑ x : G, f₂ x = 0 := by
    have := congrArg Complex.im hsum_char
    simpa [f₂] using this
  have hvar_sum : abelianVar f₁ + abelianVar f₂ = 1 := by
    rw [abelianVar_eq_sum_sq_of_sum_eq_zero hf1_sum,
      abelianVar_eq_sum_sq_of_sum_eq_zero hf2_sum, ← mul_add, ← Finset.sum_add_distrib]
    have hsq : ∀ x : G, f₁ x ^ 2 + f₂ x ^ 2 = 1 := fun x ↦ by
      have hn := norm_char_eq_one χ x
      have hsq' : ‖(χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 = 1 := by rw [hn, one_pow]
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq'
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)))
  have hE1 := abelianWalkSpectralGap_mul_abelianVar_le hμ f₁
  have hE2 := abelianWalkSpectralGap_mul_abelianVar_le hμ f₂
  have hE_sum :
      abelianDirichlet μ f₁ + abelianDirichlet μ f₂ = 1 - (abelianFourier μ χ).re := by
    rw [abelianDirichlet_def, abelianDirichlet_def, ← mul_add, ← Finset.sum_add_distrib]
    have hpt : ∀ x : G, (∑ s : G, μ s * (f₁ (x + s) - f₁ x) ^ 2) +
        (∑ s : G, μ s * (f₂ (x + s) - f₂ x) ^ 2) =
        2 * (1 - (abelianFourier μ χ).re) := fun x ↦ by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ s : G,
          μ s * (f₁ (x + s) - f₁ x) ^ 2 + μ s * (f₂ (x + s) - f₂ x) ^ 2 =
          2 * μ s * (1 - (χ (Multiplicative.ofAdd s) : ℂ).re) := fun s ↦ by
        have hmul : (χ (Multiplicative.ofAdd (x + s)) : ℂ) =
            (χ (Multiplicative.ofAdd x) : ℂ) * (χ (Multiplicative.ofAdd s) : ℂ) := by
          rw [ofAdd_add, map_mul, Units.val_mul]
        have hnorm_sub : (f₁ (x + s) - f₁ x) ^ 2 + (f₂ (x + s) - f₂ x) ^ 2 =
            ‖(χ (Multiplicative.ofAdd (x + s)) : ℂ) -
              (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [f₁, f₂, sq]
        have hnorm_fact : ‖(χ (Multiplicative.ofAdd (x + s)) : ℂ) -
            (χ (Multiplicative.ofAdd x) : ℂ)‖ =
            ‖(χ (Multiplicative.ofAdd s) : ℂ) - 1‖ := by
          rw [hmul, show (χ (Multiplicative.ofAdd x) : ℂ) * (χ (Multiplicative.ofAdd s) : ℂ) -
              (χ (Multiplicative.ofAdd x) : ℂ) =
              (χ (Multiplicative.ofAdd x) : ℂ) *
                ((χ (Multiplicative.ofAdd s) : ℂ) - 1) by ring,
            norm_mul, norm_char_eq_one, one_mul]
        have hs_sq : ‖(χ (Multiplicative.ofAdd s) : ℂ) - 1‖ ^ 2 =
            2 * (1 - (χ (Multiplicative.ofAdd s) : ℂ).re) := by
          have hn1 : ‖(χ (Multiplicative.ofAdd s) : ℂ)‖ ^ 2 = 1 := by
            rw [norm_char_eq_one, one_pow]
          rw [Complex.sq_norm, Complex.normSq_apply] at hn1 ⊢
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
          linarith [sq ((χ (Multiplicative.ofAdd s) : ℂ).re),
            sq ((χ (Multiplicative.ofAdd s) : ℂ).im)]
        rw [← mul_add, hnorm_sub, hnorm_fact, hs_sq]
        ring
      simp_rw [hterm]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ.sum_eq_one, mul_one]
      have hre : (abelianFourier μ χ).re =
          ∑ s : G, μ s * (χ (Multiplicative.ofAdd s) : ℂ).re := by
        simp [abelianFourier_def, Complex.re_sum, Complex.mul_re]
      rw [hre]
      simp_rw [mul_assoc (2 : ℝ)]
      rw [← Finset.mul_sum]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard]
  have hmul_sum : abelianWalkSpectralGap μ * (abelianVar f₁ + abelianVar f₂) ≤
      abelianDirichlet μ f₁ + abelianDirichlet μ f₂ := by
    rw [mul_add]; exact add_le_add hE1 hE2
  rw [hvar_sum, mul_one, hE_sum] at hmul_sum
  exact hmul_sum

omit [Fintype G] in
private lemma finite_linearChar_multiplicative [Finite G] :
    Finite (Multiplicative G →* ℂˣ) := by
  have hdeg1 : ∀ i : Fin (Nat.card (ConjClasses (Multiplicative G))),
      TauCeti.characterDegree ℂ i = 1 :=
    (TauCeti.isMulCommutative_iff_forall_characterDegree_eq_one
      (k := ℂ) (G := Multiplicative G)).mp inferInstance
  have e := (TauCeti.linearCharEquivDegreeOneIndex ℂ (Multiplicative G)).trans
    (Equiv.subtypeUnivEquiv hdeg1)
  exact Finite.of_equiv _ e.symm

omit [Fintype G] in
private lemma char_eq_star_neg [Finite G] (χ : Multiplicative G →* ℂˣ)
    (m : Multiplicative G) :
    (χ m : ℂ) =
      starRingEnd ℂ (χ (Multiplicative.ofAdd (-Multiplicative.toAdd m)) : ℂ) := by
  have hmul :
      (χ (Multiplicative.ofAdd (-Multiplicative.toAdd m)) : ℂ) * (χ m : ℂ) = 1 := by
    rw [ofAdd_neg, ← Units.val_mul, ← map_mul]; simp
  have hconj := Complex.mul_conj' (χ (Multiplicative.ofAdd (-Multiplicative.toAdd m)) : ℂ)
  rw [norm_char_eq_one, Complex.ofReal_one, one_pow] at hconj
  exact mul_left_cancel₀ (Units.ne_zero _) (by rw [hmul, hconj])

private lemma plancherel_sum_sq_real [Fintype (Multiplicative G →* ℂˣ)]
    (f : G → ℝ) :
    (Fintype.card G : ℝ) * ∑ x : G, (f x) ^ 2 =
      ∑ χ : Multiplicative G →* ℂˣ,
        ‖∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 := by
  classical
  let ρ : (Multiplicative G →* ℂˣ) → Representation ℂ (Multiplicative G) ℂ :=
    fun χ ↦ Representation.ofLinearCharacter χ
  have hind : Pairwise fun χ ψ ↦ IsEmpty ((ρ χ).Equiv (ρ ψ)) := fun χ ψ hne ↦
    ⟨fun e ↦ hne (MonoidHom.ext fun g ↦ Units.ext (by
      simpa [ρ] using congrFun (Representation.char_iso e) g))⟩
  have hcard : Nat.card (Multiplicative G →* ℂˣ) =
      Nat.card (ConjClasses (Multiplicative G)) := natCard_linearChar_multiplicative
  let fc : Multiplicative G → ℂ := fun m ↦ (f (Multiplicative.toAdd m) : ℂ)
  have hbil := TauCeti.plancherel_bilinear ρ hind hcard fc (fun m ↦ star (fc m⁻¹))
  have hGne : (Fintype.card (Multiplicative G) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlhs : (Fintype.card (Multiplicative G) : ℂ) * ∑ m : Multiplicative G,
      fc m * star (fc (m⁻¹)⁻¹) =
      (((Fintype.card G : ℝ) * ∑ x : G, (f x) ^ 2 : ℝ) : ℂ) := by
    push_cast
    congr 1
    · exact_mod_cast Fintype.card_congr (Multiplicative.toAdd : Multiplicative G ≃ G)
    · refine Fintype.sum_equiv (Multiplicative.toAdd : Multiplicative G ≃ G) _ _ fun m ↦ ?_
      simp [fc, sq]
  have hft_fc : ∀ χ : Multiplicative G →* ℂˣ,
      TauCeti.fourierTransform fc (ρ χ) (1 : ℂ) =
        ∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) := fun χ ↦ by
    rw [TauCeti.fourierTransform_apply]
    refine (Fintype.sum_equiv (Multiplicative.ofAdd : G ≃ Multiplicative G)
      (fun x ↦ (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ))
      (fun m ↦ fc m • ρ χ m (1 : ℂ)) fun x ↦ ?_).symm
    simp [ρ, fc, smul_eq_mul, mul_comm]
  have hft_star : ∀ χ : Multiplicative G →* ℂˣ,
      TauCeti.fourierTransform (fun m ↦ star (fc m⁻¹)) (ρ χ) (1 : ℂ) =
        star (∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)) := fun χ ↦ by
    rw [TauCeti.fourierTransform_apply, star_sum]
    refine Fintype.sum_equiv ((Equiv.inv (Multiplicative G)).trans
      (Multiplicative.toAdd : Multiplicative G ≃ G)) _ _ fun m ↦ ?_
    simp only [Equiv.trans_apply, Equiv.inv_apply, toAdd_inv, ρ, fc,
      Representation.ofLinearCharacter_apply, smul_eq_mul, mul_one, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← char_eq_star_neg χ m, mul_comm]
  have hrhs : ∑ χ : Multiplicative G →* ℂˣ, (Module.finrank ℂ ℂ : ℂ) *
        LinearMap.trace ℂ ℂ
          (TauCeti.fourierTransform fc (ρ χ) ∘ₗ
            TauCeti.fourierTransform (fun m ↦ star (fc m⁻¹)) (ρ χ)) =
      ((∑ χ : Multiplicative G →* ℂˣ,
        ‖∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [Module.finrank_self, Nat.cast_one, one_mul, linearMap_complex_trace_eq,
      LinearMap.comp_apply, hft_star χ, complex_linear_map_apply, hft_fc χ, mul_comm,
      Complex.star_def]
    exact Complex.mul_conj' (∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ))
  exact Complex.ofReal_injective (by
    rw [← hlhs, hbil, mul_inv_cancel_left₀ hGne, hrhs])

/-- Two real-valued functions on a finite abelian group with identical discrete Fourier
transforms are equal. -/
theorem eq_of_abelianFourier_eq {f₁ f₂ : G → ℝ}
    (h : ∀ χ : Multiplicative G →* ℂˣ,
      (∑ x : G, (f₁ x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)) =
        ∑ x : G, (f₂ x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)) :
    f₁ = f₂ := by
  classical
  let instFin : Finite (Multiplicative G →* ℂˣ) := finite_linearChar_multiplicative
  let instFintype : Fintype (Multiplicative G →* ℂˣ) := @Fintype.ofFinite _ instFin
  have hp := @plancherel_sum_sq_real G _ _ instFintype (fun x ↦ f₁ x - f₂ x)
  have hrhs : (@Finset.sum (Multiplicative G →* ℂˣ) ℝ _ Finset.univ fun χ ↦
      ‖∑ x : G, ((f₁ x - f₂ x : ℝ) : ℂ) *
        (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun χ _ ↦ ?_
    have hdiff : (∑ x : G, ((f₁ x - f₂ x : ℝ) : ℂ) *
        (χ (Multiplicative.ofAdd x) : ℂ)) = 0 := by
      simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h χ, sub_self]
    rw [hdiff, norm_zero, zero_pow two_ne_zero]
  rw [hrhs] at hp
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsum0 : ∑ x : G, (f₁ x - f₂ x) ^ 2 = 0 := by nlinarith
  ext x
  have hx0 : (f₁ x - f₂ x) ^ 2 = 0 :=
    le_antisymm ((Finset.single_le_sum (fun y _ ↦ sq_nonneg (f₁ y - f₂ y))
      (Finset.mem_univ x)).trans_eq hsum0) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx0)

private lemma fourier_sum_abelianConvPow [DecidableEq G] (μ : G → ℝ)
    (χ : Multiplicative G →* ℂˣ) :
    ∀ k : ℕ, ∑ x : G, (abelianConvPow μ k x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) =
      (abelianFourier μ χ) ^ k := by
  intro k
  induction k with
  | zero =>
    rw [abelianConvPow_zero, pow_zero]
    refine (Finset.sum_eq_single (0 : G)
      (fun x _ hx ↦ by rw [Pi.single_eq_of_ne hx, Complex.ofReal_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ (0 : G)) h)).trans ?_
    simp
  | succ k ih =>
    rw [pow_succ, ← ih]
    have hlhs_pow :
        ∑ x : G, (abelianConvPow μ (k + 1) x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) =
        ∑ s : G, ∑ x : G, (μ s : ℂ) * (abelianConvPow μ k (x - s) : ℂ) *
          (χ (Multiplicative.ofAdd x) : ℂ) := by
      simp_rw [abelianConvPow_succ, abelianConv_apply, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.sum_mul]
      exact Finset.sum_comm
    have hrhs_pow :
        (∑ y : G, (abelianConvPow μ k y : ℂ) * (χ (Multiplicative.ofAdd y) : ℂ)) *
        abelianFourier μ χ =
        ∑ s : G, (μ s : ℂ) * ((∑ y : G, (abelianConvPow μ k y : ℂ) *
          (χ (Multiplicative.ofAdd y) : ℂ)) * (χ (Multiplicative.ofAdd s) : ℂ)) := by
      rw [abelianFourier_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hlhs_pow, hrhs_pow]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    calc ∑ x : G, (μ s : ℂ) * (abelianConvPow μ k (x - s) : ℂ) *
          (χ (Multiplicative.ofAdd x) : ℂ)
        = (μ s : ℂ) * ∑ x : G, (abelianConvPow μ k (x - s) : ℂ) *
            (χ (Multiplicative.ofAdd x) : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (μ s : ℂ) * ((∑ y : G, (abelianConvPow μ k y : ℂ) *
            (χ (Multiplicative.ofAdd y) : ℂ)) * (χ (Multiplicative.ofAdd s) : ℂ)) := by
          congr 1
          rw [Finset.sum_mul]
          refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun x ↦ ?_
          simp only [Equiv.subRight_apply]
          rw [show x = (x - s) + s by abel, ofAdd_add, map_mul, Units.val_mul]
          simp only [sub_add_cancel]
          ring

theorem fourier_abelianWalkLaw [DecidableEq G] (μ : G → ℝ) (t : ℝ)
    (χ : Multiplicative G →* ℂˣ) :
    ∑ x : G, (abelianWalkLaw μ t x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) =
      Complex.exp ((t : ℂ) * (abelianFourier μ χ - 1)) := by
  have hhas : HasSum (fun k : ℕ ↦
      (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) : ℂ) * (abelianFourier μ χ) ^ k)
      (∑ x : G, (abelianWalkLaw μ t x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)) := by
    have hterm : ∀ x : G, HasSum (fun k : ℕ ↦
        (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) : ℂ) *
          ((abelianConvPow μ k x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)))
        ((abelianWalkLaw μ t x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)) := fun x ↦ by
      have hx := (hasSum_abelianWalkLaw μ t x).map Complex.ofRealHom Complex.continuous_ofReal
      simpa [mul_assoc] using hx.mul_right (χ (Multiplicative.ofAdd x) : ℂ)
    have htot := hasSum_sum fun x (_ : x ∈ (Finset.univ : Finset G)) ↦ hterm x
    refine htot.congr_fun fun k ↦ ?_
    rw [← Finset.mul_sum, fourier_sum_abelianConvPow μ χ k]
  have hexp_has : HasSum (fun k : ℕ ↦
      (Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) : ℂ) * (abelianFourier μ χ) ^ k)
      (Complex.exp ((t : ℂ) * (abelianFourier μ χ - 1))) := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
      ((t : ℂ) * abelianFourier μ χ)).mul_left (Complex.exp (-(t : ℂ)))
    have h2 : Complex.exp (-(t : ℂ)) * Complex.exp ((t : ℂ) * abelianFourier μ χ) =
        Complex.exp ((t : ℂ) * (abelianFourier μ χ - 1)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← Complex.exp_eq_exp_ℂ, h2] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, mul_pow, Complex.ofReal_exp, Complex.ofReal_neg]
    push_cast
    ring
  exact hhas.unique hexp_has

/-- Exact spectral gap formula via Fourier characters on `Multiplicative G`:
`gap(μ) = min_{χ ≠ 1} (1 - Re(μ̂(χ)))`. -/
theorem abelianWalkSpectralGap_eq_inf_char [Nontrivial G]
    {μ : G → ℝ} (hμ : IsProbDist μ) :
    ∃ χ : Multiplicative G →* ℂˣ, χ ≠ 1 ∧
      abelianWalkSpectralGap μ = 1 - (abelianFourier μ χ).re ∧
      ∀ ψ : Multiplicative G →* ℂˣ, ψ ≠ 1 →
        1 - (abelianFourier μ χ).re ≤ 1 - (abelianFourier μ ψ).re := by
  classical
  have _instFin : Finite (Multiplicative G →* ℂˣ) := finite_linearChar_multiplicative
  let _instFintype : Fintype (Multiplicative G →* ℂˣ) := Fintype.ofFinite _
  let ρ : (Multiplicative G →* ℂˣ) → Representation ℂ (Multiplicative G) ℂ :=
    fun χ ↦ Representation.ofLinearCharacter χ
  have hind : Pairwise fun χ ψ ↦ IsEmpty ((ρ χ).Equiv (ρ ψ)) := fun χ ψ hne ↦
    ⟨fun e ↦ hne (MonoidHom.ext fun g ↦ Units.ext (by
      simpa [ρ] using congrFun (Representation.char_iso e) g))⟩
  have hcard : Nat.card (Multiplicative G →* ℂˣ) =
      Nat.card (ConjClasses (Multiplicative G)) := natCard_linearChar_multiplicative
  have hcard_char : Fintype.card (Multiplicative G →* ℂˣ) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, hcard, card_conjClasses_multiplicative_eq]
  have hne_char : (Finset.univ.erase (1 : Multiplicative G →* ℂˣ)).Nonempty := by
    have hnt : 1 < Fintype.card (Multiplicative G →* ℂˣ) := by
      rw [hcard_char]; exact Fintype.one_lt_card
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  let S : Finset (Multiplicative G →* ℂˣ) := Finset.univ.erase 1
  obtain ⟨χ₀, hχ₀_mem, hχ₀_min⟩ :=
    Finset.exists_min_image S (fun χ ↦ 1 - (abelianFourier μ χ).re) hne_char
  have hχ₀_ne : χ₀ ≠ 1 := (Finset.mem_erase.mp hχ₀_mem).1
  refine ⟨χ₀, hχ₀_ne, ?_,
    fun ψ hψ ↦ hχ₀_min ψ (mem_erase.mpr ⟨hψ, mem_univ ψ⟩)⟩
  apply le_antisymm (abelianWalkSpectralGap_le_one_sub_re_abelianFourier hμ hχ₀_ne)
  rw [abelianWalkSpectralGap_eq_sInf hμ]
  refine le_csInf ?_ ?_
  · obtain ⟨a, _, _⟩ := exists_pair_ne G
    have hcard_gt : (1 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.one_lt_card
    let g : G → ℝ := fun x ↦ if x = a then 1 else 0
    let g0 : G → ℝ := fun x ↦ g x - (Fintype.card G : ℝ)⁻¹
    have hg0_sum : ∑ x : G, g0 x = 0 := by
      simp only [g0, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]
    have hvar_pos : 0 < (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g0 x) ^ 2 := by
      have hpos1 : 0 < (g0 a) ^ 2 := sq_pos_of_ne_zero (by
        simp only [g0, g, ↓reduceIte]
        exact sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ hcard_gt)))
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
        (lt_of_lt_of_le hpos1 (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)))
    let c := Real.sqrt ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g0 x) ^ 2)
    refine ⟨_, ⟨fun x ↦ g0 x / c, by rw [← Finset.sum_div, hg0_sum, zero_div], ?_, rfl⟩⟩
    have hsum_sq : (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g0 x / c) ^ 2 = 1 := by
      simp_rw [div_pow, ← Finset.sum_div, ← mul_div_assoc]
      rw [show c ^ 2 = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g0 x) ^ 2 from
        Real.sq_sqrt hvar_pos.le, div_self hvar_pos.ne']
    exact hsum_sq
  · rintro _ ⟨f, hf_sum, hf_norm, rfl⟩
    let fc : Multiplicative G → ℂ := fun m ↦ (f (Multiplicative.toAdd m) : ℂ)
    have hft_fc : ∀ χ : Multiplicative G →* ℂˣ,
        TauCeti.fourierTransform fc (ρ χ) (1 : ℂ) =
          ∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) := fun χ ↦ by
      rw [TauCeti.fourierTransform_apply]
      refine (Fintype.sum_equiv (Multiplicative.ofAdd : G ≃ Multiplicative G)
        (fun x ↦ (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ))
        (fun m ↦ fc m • ρ χ m (1 : ℂ)) fun x ↦ ?_).symm
      simp [ρ, fc, smul_eq_mul, mul_comm]
    have hplanc := plancherel_sum_sq_real f
    have hE_planc : (Fintype.card G : ℝ) * ∑ x : G, f x * (f x - ∑ s : G, μ s * f (x + s)) =
        ∑ χ ∈ S, ‖∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 *
          (1 - (abelianFourier μ χ).re) := by
      let Pf : G → ℝ := fun x ↦ ∑ s : G, μ s * f (x + s)
      let gp : Multiplicative G → ℂ := fun m ↦
        (f (Multiplicative.toAdd m) - Pf (Multiplicative.toAdd m) : ℂ)
      have hbil2 := TauCeti.plancherel_bilinear ρ hind hcard fc (fun m ↦ star (gp m⁻¹))
      have hlhs2 : (Fintype.card (Multiplicative G) : ℂ) * ∑ m : Multiplicative G,
          fc m * star (gp (m⁻¹)⁻¹) =
          (((Fintype.card G : ℝ) * ∑ x : G, f x * (f x - Pf x) : ℝ) : ℂ) := by
        push_cast
        congr 1
        · exact_mod_cast Fintype.card_congr (Multiplicative.toAdd : Multiplicative G ≃ G)
        · refine Fintype.sum_equiv (Multiplicative.toAdd : Multiplicative G ≃ G) _ _ fun m ↦ ?_
          simp [fc, gp, Pf]
      have hft_gp : ∀ χ : Multiplicative G →* ℂˣ,
          TauCeti.fourierTransform (fun m ↦ star (gp m⁻¹)) (ρ χ) (1 : ℂ) =
            star (∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)) *
              (1 - abelianFourier μ χ) := fun χ ↦ by
        rw [TauCeti.fourierTransform_apply]
        have hsum_gp : ∑ m : Multiplicative G, star (gp m⁻¹) • ρ χ m (1 : ℂ) =
            ∑ x : G, ((f x : ℂ) - (Pf x : ℂ)) * star (χ (Multiplicative.ofAdd x) : ℂ) := by
          refine Fintype.sum_equiv ((Equiv.inv (Multiplicative G)).trans
            (Multiplicative.toAdd : Multiplicative G ≃ G)) _ _ fun m ↦ ?_
          simp only [Equiv.trans_apply, Equiv.inv_apply, toAdd_inv, ρ, gp,
            Representation.ofLinearCharacter_apply, smul_eq_mul, mul_one, star_sub,
            Complex.star_def, Complex.conj_ofReal]
          rw [← char_eq_star_neg χ m, mul_comm]
        rw [hsum_gp]
        have hPf : ∑ x : G, (Pf x : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ) =
            (∑ x : G, (f x : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ)) *
              abelianFourier μ χ := by
          have hlhs_pf : ∑ x : G, (Pf x : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ) =
              ∑ s : G, ∑ x : G, (μ s : ℂ) * (f (x + s) : ℂ) *
                star (χ (Multiplicative.ofAdd x) : ℂ) := by
            simp_rw [Pf, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
            exact Finset.sum_comm
          have hrhs_pf : (∑ x : G, (f x : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ)) *
              abelianFourier μ χ =
              ∑ s : G, (μ s : ℂ) *
                ((∑ y : G, (f y : ℂ) * star (χ (Multiplicative.ofAdd y) : ℂ)) *
                  (χ (Multiplicative.ofAdd s) : ℂ)) := by
            rw [abelianFourier_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
          rw [hlhs_pf, hrhs_pf]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          calc ∑ x : G,
                (μ s : ℂ) * (f (x + s) : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ)
              = (μ s : ℂ) *
                  ∑ x : G, (f (x + s) : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = (μ s : ℂ) *
                  ((∑ y : G, (f y : ℂ) * star (χ (Multiplicative.ofAdd y) : ℂ)) *
                    (χ (Multiplicative.ofAdd s) : ℂ)) := by
                congr 1; rw [Finset.sum_mul]
                refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun x ↦ ?_
                simp only [Equiv.coe_addRight, ofAdd_add, map_mul, Units.val_mul]
                have hstar : star (χ (Multiplicative.ofAdd s) : ℂ) *
                    (χ (Multiplicative.ofAdd s) : ℂ) = 1 := by
                  have h := Complex.mul_conj' (χ (Multiplicative.ofAdd s) : ℂ)
                  rw [norm_char_eq_one, Complex.ofReal_one, one_pow, ← Complex.star_def] at h
                  rwa [mul_comm]
                calc (f (x + s) : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ)
                    = (f (x + s) : ℂ) * (star (χ (Multiplicative.ofAdd x) : ℂ) *
                        (star (χ (Multiplicative.ofAdd s) : ℂ) *
                          (χ (Multiplicative.ofAdd s) : ℂ))) := by rw [hstar, mul_one]
                  _ = (f (x + s) : ℂ) * (star ((χ (Multiplicative.ofAdd x) : ℂ) *
                        (χ (Multiplicative.ofAdd s) : ℂ))) *
                        (χ (Multiplicative.ofAdd s) : ℂ) := by
                      rw [star_mul']; ring
        have hstar_f : ∑ x : G, (f x : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ) =
            star (∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)) := by
          rw [star_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by simp [star_mul']
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [hPf, hstar_f]
        ring
      have hreal2 : ((Fintype.card G : ℝ) * ∑ x : G, f x * (f x - Pf x) : ℂ) =
          ∑ χ : Multiplicative G →* ℂˣ,
            ((‖∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 : ℝ) : ℂ) *
              (1 - abelianFourier μ χ) := by
        have hGne : (Fintype.card (Multiplicative G) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        calc ((Fintype.card G : ℝ) * ∑ x : G, f x * (f x - Pf x) : ℂ)
            = (((Fintype.card G : ℝ) * ∑ x : G, f x * (f x - Pf x) : ℝ) : ℂ) := by
              push_cast; rfl
          _ = (Fintype.card (Multiplicative G) : ℂ) * ∑ m : Multiplicative G,
                fc m * star (gp (m⁻¹)⁻¹) := hlhs2.symm
          _ = ∑ χ : Multiplicative G →* ℂˣ, (Module.finrank ℂ ℂ : ℂ) *
                LinearMap.trace ℂ ℂ (TauCeti.fourierTransform fc (ρ χ) ∘ₗ
                  TauCeti.fourierTransform (fun m ↦ star (gp m⁻¹)) (ρ χ)) := by
              rw [hbil2, mul_inv_cancel_left₀ hGne]
          _ = ∑ χ : Multiplicative G →* ℂˣ, ((‖∑ x : G,
                  (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 : ℝ) : ℂ) *
                  (1 - abelianFourier μ χ) := by
              refine Finset.sum_congr rfl fun χ _ ↦ ?_
              rw [Module.finrank_self, Nat.cast_one, one_mul, linearMap_complex_trace_eq,
                LinearMap.comp_apply, hft_gp χ, complex_linear_map_apply, hft_fc χ]
              have hmc := Complex.mul_conj'
                (∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ))
              rw [← Complex.star_def] at hmc
              calc (star (∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)) *
                      (1 - abelianFourier μ χ)) *
                    (∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ))
                  = ((∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)) *
                      star (∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ))) *
                      (1 - abelianFourier μ χ) := by ring
                _ = ((‖∑ x : G,
                      (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 : ℝ) : ℂ) *
                      (1 - abelianFourier μ χ) := by rw [hmc]; push_cast; rfl
      have hre := congrArg Complex.re hreal2
      have h1_zero : ∑ x : G, (f x : ℂ) * ((1 : Multiplicative G →* ℂˣ)
          (Multiplicative.ofAdd x) : ℂ) = 0 := by
        simp [← Complex.ofReal_sum, hf_sum]
      simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.sub_re, Complex.one_re] at hre
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Multiplicative G →* ℂˣ)),
        h1_zero, norm_zero, sq, zero_mul, zero_mul, zero_add] at hre
      exact hre
    have hnorm_sum : ∑ χ ∈ S,
        ‖∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 =
        (Fintype.card G : ℝ) ^ 2 := by
      have h1_zero : ∑ x : G, (f x : ℂ) * ((1 : Multiplicative G →* ℂˣ)
          (Multiplicative.ofAdd x) : ℂ) = 0 := by
        simp [← Complex.ofReal_sum, hf_sum]
      have hplanc2 := hplanc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Multiplicative G →* ℂˣ)),
        h1_zero, norm_zero, sq, zero_mul, zero_add] at hplanc2
      have hf_sq : ∑ x : G, (f x) ^ 2 = (Fintype.card G : ℝ) := by
        have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        calc ∑ x : G, (f x) ^ 2
            = (Fintype.card G : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2) := by
              rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
          _ = (Fintype.card G : ℝ) := by rw [hf_norm, mul_one]
      rw [hf_sq, ← sq] at hplanc2
      exact hplanc2.symm
    have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have hle : (1 - (abelianFourier μ χ₀).re) * (Fintype.card G : ℝ) ^ 2 ≤
        (Fintype.card G : ℝ) * ∑ x : G, f x * (f x - ∑ s : G, μ s * f (x + s)) := by
      rw [hE_planc, ← hnorm_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ψ hψ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hχ₀_min ψ hψ) (sq_nonneg _)
    have hdiv := div_le_div_of_nonneg_right hle (sq_nonneg (Fintype.card G : ℝ))
    field_simp [hcard_pos.ne'] at hdiv ⊢
    linarith

private lemma abelianWalkLaw_sub_uniform_fourier [DecidableEq G] (μ : G → ℝ) (t : ℝ)
    {χ : Multiplicative G →* ℂˣ} (hχ : χ ≠ 1) :
    ∑ x : G, ((abelianWalkLaw μ t x - TauCeti.uniformProb G x : ℝ) : ℂ) *
        (χ (Multiplicative.ofAdd x) : ℂ) =
      ∑ x : G, (abelianWalkLaw μ t x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) := by
  simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, TauCeti.uniformProb_apply,
    Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum,
    sum_nontrivial_char_eq_zero hχ, mul_zero, sub_zero]

/-- Lower bound `d(t) ≥ (1 / 2) * exp(-gap * t)` for all `t ≥ 0` on nontrivial `G`. -/
theorem abelianWalkDist_ge_half_exp_neg_gap [DecidableEq G] [Nontrivial G]
    {μ : G → ℝ} (hμ : IsProbDist μ) {t : ℝ} (_ht : 0 ≤ t) :
    (1 / 2 : ℝ) * Real.exp (-(abelianWalkSpectralGap μ * t)) ≤ abelianWalkDist μ t := by
  classical
  obtain ⟨χ, hχ_ne, hgap_eq, _⟩ := abelianWalkSpectralGap_eq_inf_char hμ
  have hchar_law := fourier_abelianWalkLaw μ t χ
  have hnorm_char :
      ‖∑ x : G, (abelianWalkLaw μ t x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ =
      Real.exp (-(abelianWalkSpectralGap μ * t)) := by
    rw [hchar_law, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.one_re, hgap_eq]
    congr 1
    ring
  have hle_tv : Real.exp (-(abelianWalkSpectralGap μ * t)) ≤ 2 * abelianWalkDist μ t := by
    rw [← hnorm_char, ← abelianWalkLaw_sub_uniform_fourier μ t hχ_ne]
    calc ‖∑ x : G, ((abelianWalkLaw μ t x - TauCeti.uniformProb G x : ℝ) : ℂ) *
            (χ (Multiplicative.ofAdd x) : ℂ)‖
        ≤ ∑ x : G, ‖((abelianWalkLaw μ t x - TauCeti.uniformProb G x : ℝ) : ℂ) *
            (χ (Multiplicative.ofAdd x) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ x : G, |abelianWalkLaw μ t x - TauCeti.uniformProb G x| :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_char_eq_one, mul_one]
      _ = 2 * abelianWalkDist μ t := by
          rw [abelianWalkDist_def, tvDistVec_apply]; ring
  linarith

/-- Irreducibility implies `abelianWalkSpectralGap > 0` on nontrivial `G`. -/
theorem abelianWalkSpectralGap_pos_of_isIrreducible [Nontrivial G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ) :
    0 < abelianWalkSpectralGap μ := by
  classical
  obtain ⟨χ, hχ_ne, hgap_eq, _⟩ := abelianWalkSpectralGap_eq_inf_char hμ
  rw [hgap_eq]
  by_contra! hle
  have hge1 : 1 ≤ (abelianFourier μ χ).re := by linarith
  have hle1 : (abelianFourier μ χ).re ≤ 1 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_abelianFourier_le_one hμ χ))
  have heq1 : (abelianFourier μ χ).re = 1 := le_antisymm hle1 hge1
  have hzero : ∑ s : G, μ s * (1 - (χ (Multiplicative.ofAdd s) : ℂ).re) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hμ.sum_eq_one,
      show ∑ s : G, μ s * (χ (Multiplicative.ofAdd s) : ℂ).re = (abelianFourier μ χ).re by
        simp [abelianFourier_def, Complex.re_sum, Complex.mul_re], heq1, sub_self]
  have hterm_nn : ∀ s : G, 0 ≤ μ s * (1 - (χ (Multiplicative.ofAdd s) : ℂ).re) := fun s ↦
    mul_nonneg (hμ.nonneg s) (sub_nonneg.mpr ((le_abs_self _).trans
      ((Complex.abs_re_le_norm _).trans (le_of_eq (norm_char_eq_one χ s)))))
  have hchar_one : ∀ s ∈ abelianWalkSupport μ, (χ (Multiplicative.ofAdd s) : ℂ) = 1 := by
    intro s hs
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nn x).mp hzero s
      (Finset.mem_univ s)
    have hre1 : (χ (Multiplicative.ofAdd s) : ℂ).re = 1 := by
      have hspos := (mem_abelianWalkSupport_iff μ s).mp hs
      linarith [(mul_eq_zero.mp h0).resolve_left hspos.ne']
    have him0 : (χ (Multiplicative.ofAdd s) : ℂ).im = 0 := by
      have hn : ‖(χ (Multiplicative.ofAdd s) : ℂ)‖ ^ 2 = 1 := by
        rw [norm_char_eq_one, one_pow]
      rw [Complex.sq_norm, Complex.normSq_apply, hre1] at hn
      nlinarith [sq ((χ (Multiplicative.ofAdd s) : ℂ).im)]
    exact Complex.ext hre1 him0
  apply hχ_ne
  have hm : ∀ m : Multiplicative G,
      Multiplicative.toAdd m ∈ AddSubgroup.closure (abelianWalkSupport μ : Set G) := fun m ↦ by
    rw [hirr]; trivial
  have hall : ∀ g ∈ AddSubgroup.closure (abelianWalkSupport μ : Set G),
      (χ (Multiplicative.ofAdd g) : ℂ) = 1 := by
    intro g hg
    induction hg using AddSubgroup.closure_induction with
    | mem x hx => exact hchar_one x hx
    | zero => simp
    | add x y _ _ hx hy => rw [ofAdd_add, map_mul, Units.val_mul, hx, hy, mul_one]
    | neg x _ hx =>
      rw [ofAdd_neg, map_inv, Units.val_inv_eq_inv_val, hx, inv_one]
  exact MonoidHom.ext fun m ↦ Units.ext (by simpa using hall (Multiplicative.toAdd m) (hm m))

/-- Mixing convergence `d(t) → 0` as `t → ∞` for an irreducible abelian random walk. -/
theorem tendsto_abelianWalkDist_zero [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (hirr : IsIrreducibleAbelianWalk μ) :
    Tendsto (abelianWalkDist μ) atTop (𝓝 0) := by
  by_cases hnt : Nontrivial G
  · classical
    have _instFin : Finite (Multiplicative G →* ℂˣ) := finite_linearChar_multiplicative
    let _instFintype : Fintype (Multiplicative G →* ℂˣ) := Fintype.ofFinite _
    have hgap := abelianWalkSpectralGap_pos_of_isIrreducible hμ hirr
    have hcard : Nat.card (Multiplicative G →* ℂˣ) =
        Nat.card (ConjClasses (Multiplicative G)) := natCard_linearChar_multiplicative
    have hcard_char : Fintype.card (Multiplicative G →* ℂˣ) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, hcard, card_conjClasses_multiplicative_eq]
    have hbound : ∀ t : ℝ, 0 ≤ t →
        4 * (abelianWalkDist μ t) ^ 2 ≤
          (Fintype.card G : ℝ) * Real.exp (-(2 * abelianWalkSpectralGap μ * t)) := by
      intro t ht
      have hcs : 4 * (abelianWalkDist μ t) ^ 2 ≤ (Fintype.card G : ℝ) *
          ∑ x : G, (abelianWalkLaw μ t x - TauCeti.uniformProb G x) ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun x : G ↦ |abelianWalkLaw μ t x - TauCeti.uniformProb G x|)
        simp only [Finset.card_univ, sq_abs] at h
        rw [abelianWalkDist_def, tvDistVec_apply]
        linarith
      have hplanc := plancherel_sum_sq_real
        (fun x : G ↦ abelianWalkLaw μ t x - TauCeti.uniformProb G x)
      have hterm : ∀ χ : Multiplicative G →* ℂˣ,
          ‖∑ x : G, ((abelianWalkLaw μ t x - TauCeti.uniformProb G x : ℝ) : ℂ) *
            (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 ≤
          Real.exp (-(2 * abelianWalkSpectralGap μ * t)) := fun χ ↦ by
        by_cases hχ : χ = 1
        · subst hχ
          have hlaw := isProbDist_abelianWalkLaw hμ ht
          have h0 : ∑ x : G, ((abelianWalkLaw μ t x - TauCeti.uniformProb G x : ℝ) : ℂ) *
              ((1 : Multiplicative G →* ℂˣ) (Multiplicative.ofAdd x) : ℂ) = 0 := by
            simp only [MonoidHom.one_apply, Units.val_one, mul_one, ← Complex.ofReal_sum]
            rw [Finset.sum_sub_distrib, hlaw.sum_eq_one,
              (TauCeti.isProbDist_uniformProb (G := G)).sum_eq_one, sub_self, Complex.ofReal_zero]
          rw [h0, norm_zero, sq, zero_mul]
          exact (Real.exp_pos _).le
        · rw [abelianWalkLaw_sub_uniform_fourier μ t hχ, fourier_abelianWalkLaw,
            Complex.norm_exp, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have hgap_le := abelianWalkSpectralGap_le_one_sub_re_abelianFourier hμ hχ
          have hre : ((t : ℂ) * (abelianFourier μ χ - 1)).re =
              -t * (1 - (abelianFourier μ χ).re) := by
            simp [Complex.mul_re]; ring
          rw [hre]
          push_cast
          nlinarith
      calc 4 * (abelianWalkDist μ t) ^ 2
          ≤ (Fintype.card G : ℝ) *
              ∑ x : G, (abelianWalkLaw μ t x - TauCeti.uniformProb G x) ^ 2 := hcs
        _ = ∑ χ : Multiplicative G →* ℂˣ,
              ‖∑ x : G, ((abelianWalkLaw μ t x - TauCeti.uniformProb G x : ℝ) : ℂ) *
                (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 := hplanc
        _ ≤ ∑ _χ : Multiplicative G →* ℂˣ,
              Real.exp (-(2 * abelianWalkSpectralGap μ * t)) :=
            Finset.sum_le_sum fun χ _ ↦ hterm χ
        _ = (Fintype.card G : ℝ) * Real.exp (-(2 * abelianWalkSpectralGap μ * t)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_char]
    have hlim : Tendsto (fun t : ℝ ↦
        Real.sqrt ((Fintype.card G : ℝ) / 4 *
          Real.exp (-(2 * abelianWalkSpectralGap μ * t)))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * abelianWalkSpectralGap μ * t)))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop (by positivity : 0 < 2 * abelianWalkSpectralGap μ) tendsto_id))
      have hmul : Tendsto (fun t : ℝ ↦
          (Fintype.card G : ℝ) / 4 * Real.exp (-(2 * abelianWalkSpectralGap μ * t)))
          atTop (𝓝 ((Fintype.card G : ℝ) / 4 * 0)) :=
        tendsto_const_nhds.mul hexp
      rw [mul_zero] at hmul
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t ↦ abelianWalkDist_nonneg μ t) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsq := hbound t ht
    have hle_sqrt : (abelianWalkDist μ t) ^ 2 ≤
        (Fintype.card G : ℝ) / 4 * Real.exp (-(2 * abelianWalkSpectralGap μ * t)) := by
      linarith
    exact (Real.sqrt_sq (abelianWalkDist_nonneg μ t)).symm.trans_le (Real.sqrt_le_sqrt hle_sqrt)
  · have hsub : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
    have hcard1 : Fintype.card G = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub) Fintype.card_pos
    have hzero : ∀ t : ℝ, 0 ≤ t → abelianWalkDist μ t = 0 := fun t ht ↦ by
      have hlaw := isProbDist_abelianWalkLaw hμ ht
      rw [abelianWalkDist_def, tvDistVec_apply]
      have h0 : ∀ x : G, abelianWalkLaw μ t x = TauCeti.uniformProb G x := fun x ↦ by
        have hsum1 : abelianWalkLaw μ t x = 1 := by
          have hs := hlaw.sum_eq_one
          rwa [Finset.sum_eq_single x (fun y _ hy ↦ absurd (hsub.elim y x) hy)
            (fun hx ↦ absurd (Finset.mem_univ x) hx)] at hs
        have hsum2 : TauCeti.uniformProb G x = 1 := by
          simp [TauCeti.uniformProb_apply, hcard1]
        rw [hsum1, hsum2]
      simp [h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hzero t ht).symm

theorem exists_abelianWalkDist_le [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (hirr : IsIrreducibleAbelianWalk μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ abelianWalkDist μ t ≤ ε := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp (tendsto_abelianWalkDist_zero hμ hirr)) ε hε
  refine ⟨max T 0, le_max_right T 0, ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg (abelianWalkDist_nonneg μ (max T 0))] using
    (hT (max T 0) (le_max_left T 0)).le

theorem abelianWalkMixTime_nonneg [DecidableEq G] (μ : G → ℝ) (ε : ℝ) :
    0 ≤ abelianWalkMixTime μ ε :=
  Real.sInf_nonneg fun _ h ↦ h.1

theorem abelianWalkMixTime_le_of_le [DecidableEq G] {μ : G → ℝ} {ε t : ℝ} (ht : 0 ≤ t)
    (hle : abelianWalkDist μ t ≤ ε) : abelianWalkMixTime μ ε ≤ t :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht, hle⟩

theorem abelianWalkDist_abelianWalkMixTime_le [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (hirr : IsIrreducibleAbelianWalk μ) {ε : ℝ} (hε : 0 < ε) :
    abelianWalkDist μ (abelianWalkMixTime μ ε) ≤ ε := by
  have hcl : IsClosed {t : ℝ | 0 ≤ t ∧ abelianWalkDist μ t ≤ ε} :=
    isClosed_Ici.inter (isClosed_le (continuous_abelianWalkDist μ) continuous_const)
  exact (hcl.csInf_mem (exists_abelianWalkDist_le hμ hirr hε) ⟨0, fun _ h ↦ h.1⟩).2

theorem abelianWalkMixTime_le_iff [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (hirr : IsIrreducibleAbelianWalk μ) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    abelianWalkMixTime μ ε ≤ t ↔ abelianWalkDist μ t ≤ ε := by
  refine ⟨fun h ↦ ?_, abelianWalkMixTime_le_of_le ht⟩
  exact (abelianWalkDist_antitone hμ h).trans (abelianWalkDist_abelianWalkMixTime_le hμ hirr hε)

theorem abelianWalkMixTime_antitone_eps [DecidableEq G] {μ : G → ℝ}
    (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    abelianWalkMixTime μ ε₂ ≤ abelianWalkMixTime μ ε₁ := by
  exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩
    (exists_abelianWalkDist_le hμ hirr hε₁) fun _ ⟨ht, hle⟩ ↦ ⟨ht, hle.trans hε⟩

theorem abelianWalkMixWindow_nonneg [DecidableEq G] {μ : G → ℝ}
    (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    0 ≤ abelianWalkMixWindow μ ε :=
  sub_nonneg.mpr (abelianWalkMixTime_antitone_eps hμ hirr hε0 (by linarith))

/-- Classical mixing-time boost: `t_mix(ε) ≤ ⌈log(1 / ε)⌉₊ * t_mix` (`ε ∈ (0, 1)`). -/
theorem abelianWalkMixTime_le_ceil_log_mul_stdMixTime [DecidableEq G] {μ : G → ℝ}
    (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    abelianWalkMixTime μ ε ≤
      (Nat.ceil (Real.log (1 / ε)) : ℝ) * abelianWalkStdMixTime μ := by
  set k : ℕ := Nat.ceil (Real.log (1 / ε))
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).2 hε1)
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr hlog_pos
  have hk_ge : Real.log (1 / ε) ≤ k := Nat.le_ceil _
  set t := abelianWalkStdMixTime μ
  have ht_nn : 0 ≤ t := abelianWalkMixTime_nonneg μ _
  have hdt : abelianWalkDist μ t ≤ 1 / (2 * Real.exp 1) :=
    abelianWalkDist_abelianWalkMixTime_le hμ hirr (by positivity)
  have h2dt : 2 * abelianWalkDist μ t ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    calc 2 * abelianWalkDist μ t ≤ 2 * (1 / (2 * Real.exp 1)) := by linarith
      _ = (Real.exp 1)⁻¹ := by field_simp
  have hd_mul : abelianWalkDist μ ((k : ℝ) * t) ≤ ε := by
    calc abelianWalkDist μ ((k : ℝ) * t)
        ≤ (1 / 2 : ℝ) * (2 * abelianWalkDist μ t) ^ k :=
          abelianWalkDist_nat_mul_le hμ ht_nn k hk_pos
      _ ≤ (1 / 2 : ℝ) * (Real.exp (-1)) ^ k := by
          gcongr
          exact mul_nonneg zero_le_two (abelianWalkDist_nonneg μ t)
      _ = (1 / 2 : ℝ) * Real.exp (-(k : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 2 : ℝ) * Real.exp (-Real.log (1 / ε)) := by
          gcongr
      _ = ε / 2 := by
          rw [Real.exp_neg, Real.exp_log (div_pos one_pos hε0)]
          field_simp
      _ ≤ ε := by linarith
  exact abelianWalkMixTime_le_of_le (mul_nonneg (Nat.cast_nonneg k) ht_nn) hd_mul

/-- Lower bound `1 ≤ gap * t_mix` for irreducible walks on nontrivial finite abelian groups. -/
theorem one_le_abelianWalkSpectralGap_mul_stdMixTime [DecidableEq G] [Nontrivial G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ) :
    1 ≤ abelianWalkSpectralGap μ * abelianWalkStdMixTime μ := by
  have hdt : abelianWalkDist μ (abelianWalkStdMixTime μ) ≤ 1 / (2 * Real.exp 1) :=
    abelianWalkDist_abelianWalkMixTime_le hμ hirr (by positivity)
  have hlb := abelianWalkDist_ge_half_exp_neg_gap hμ
    (abelianWalkMixTime_nonneg μ (1 / (2 * Real.exp 1)))
  rw [← abelianWalkStdMixTime_def] at hlb
  have hexp : Real.exp (-(abelianWalkSpectralGap μ * abelianWalkStdMixTime μ)) ≤
      Real.exp (-1) := by
    calc Real.exp (-(abelianWalkSpectralGap μ * abelianWalkStdMixTime μ))
        = 2 * ((1 / 2 : ℝ) *
            Real.exp (-(abelianWalkSpectralGap μ * abelianWalkStdMixTime μ))) := by ring
      _ ≤ 2 * abelianWalkDist μ (abelianWalkStdMixTime μ) := by linarith
      _ ≤ 2 * (1 / (2 * Real.exp 1)) := by linarith
      _ = Real.exp (-1) := by rw [Real.exp_neg]; field_simp
  linarith [Real.exp_le_exp.mp hexp]

theorem inv_abelianWalkSpectralGap_le_stdMixTime [DecidableEq G] [Nontrivial G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ) :
    (abelianWalkSpectralGap μ)⁻¹ ≤ abelianWalkStdMixTime μ :=
  (inv_le_iff_one_le_mul₀ (abelianWalkSpectralGap_pos_of_isIrreducible hμ hirr)).mpr
    (by rw [mul_comm]; exact one_le_abelianWalkSpectralGap_mul_stdMixTime hμ hirr)

/-- Mixing-window upper-bound quantity from Theorem 1 (`th:wmix`), with factor `C`:
`C * sqrt ((t_mix / gap) * max 1 (log (1 / (μ_⋆ * t_mix))))`. -/
noncomputable def abelianWalkWmixBound [DecidableEq G] (μ : G → ℝ) (hμ : IsProbDist μ)
    (C : ℝ) : ℝ :=
  C * Real.sqrt ((abelianWalkStdMixTime μ / abelianWalkSpectralGap μ) *
    max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * abelianWalkStdMixTime μ))))

lemma abelianWalkWmixBound_def [DecidableEq G] (μ : G → ℝ) (hμ : IsProbDist μ) (C : ℝ) :
    abelianWalkWmixBound μ hμ C =
      C * Real.sqrt ((abelianWalkStdMixTime μ / abelianWalkSpectralGap μ) *
        max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * abelianWalkStdMixTime μ)))) :=
  rfl

theorem abelianWalkWmixBound_nonneg [DecidableEq G] (μ : G → ℝ) (hμ : IsProbDist μ)
    {C : ℝ} (hC : 0 ≤ C) : 0 ≤ abelianWalkWmixBound μ hμ C :=
  mul_nonneg hC (Real.sqrt_nonneg _)

end FourierGapAndLowerBound

section SparseLowerBound

private def boundedCompositions : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | d + 1, r =>
    (Finset.range (r + 1)).biUnion fun k ↦
      (boundedCompositions d (r - k)).image (k :: ·)

private lemma mem_boundedCompositions_length :
    ∀ (d r : ℕ) {l : List ℕ}, l ∈ boundedCompositions d r → l.length = d
  | 0, _, l, hl => by simp [boundedCompositions] at hl; simp [hl]
  | d + 1, r, l, hl => by
    simp only [boundedCompositions, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hl
    rcases hl with ⟨k, _, l', hl', rfl⟩
    simp [mem_boundedCompositions_length d (r - k) hl']

private lemma boundedCompositions_mono_r :
    ∀ (d : ℕ) {r₁ r₂ : ℕ},
      r₁ ≤ r₂ → boundedCompositions d r₁ ⊆ boundedCompositions d r₂
  | 0, _, _, _, l, hl => by simpa [boundedCompositions] using hl
  | d + 1, r₁, r₂, hr, l, hl => by
    simp only [boundedCompositions, mem_biUnion, mem_range, mem_image] at hl ⊢
    rcases hl with ⟨k, hk, l', hl', rfl⟩
    exact ⟨k, lt_of_lt_of_le hk (Nat.add_le_add_right hr 1), l',
      boundedCompositions_mono_r d (Nat.sub_le_sub_right hr k) hl', rfl⟩

private lemma zero_mem_boundedCompositions :
    ∀ (d r : ℕ), List.replicate d 0 ∈ boundedCompositions d r
  | 0, _ => by simp [boundedCompositions]
  | d + 1, r => by
    simp only [boundedCompositions, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨0, Nat.succ_pos _, List.replicate d 0, zero_mem_boundedCompositions d (r - 0), rfl⟩

private lemma sum_range_add_choose (d : ℕ) :
    ∀ r : ℕ, ∑ m ∈ Finset.range (r + 1), (m + d).choose d = (r + d + 1).choose (d + 1)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, sum_range_add_choose d r, Nat.add_right_comm r 1 d,
      Nat.choose_succ_succ (r + d + 1) d, add_comm]

private lemma card_boundedCompositions_le :
    ∀ (d r : ℕ), (boundedCompositions d r).card ≤ (r + d).choose r
  | 0, r => by simp [boundedCompositions]
  | d + 1, r => by
    simp only [boundedCompositions]
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ k ∈ Finset.range (r + 1), ((boundedCompositions d (r - k)).image (k :: ·)).card
        ≤ ∑ k ∈ Finset.range (r + 1), (boundedCompositions d (r - k)).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ k ∈ Finset.range (r + 1), ((r - k) + d).choose (r - k) :=
          Finset.sum_le_sum fun k _ ↦ card_boundedCompositions_le d (r - k)
      _ = ∑ m ∈ Finset.range (r + 1), (m + d).choose m := by
          refine Finset.sum_bij (fun k _ ↦ r - k)
            (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
            (fun k₁ hk₁ k₂ hk₂ h ↦ by
              have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
            (fun m hm ↦ ⟨r - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
              by have := Finset.mem_range.mp hm; omega⟩)
            (fun _ _ ↦ rfl)
      _ = ∑ m ∈ Finset.range (r + 1), (m + d).choose d :=
          Finset.sum_congr rfl fun _ _ ↦ Nat.choose_symm_add
      _ = (r + d + 1).choose (d + 1) := sum_range_add_choose d r
      _ = (r + (d + 1)).choose r := by
          rw [add_assoc r d 1, add_comm d 1, Nat.choose_symm_add]

private def evalNatList {G : Type*} [AddCommMonoid G] : List G → List ℕ → G
  | g :: gs, k :: ks => k • g + evalNatList gs ks
  | _, _ => 0

private def bumpListAt : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, k :: ks => (k + 1) :: ks
  | i + 1, k :: ks => k :: bumpListAt i ks

private lemma bumpListAt_mem {d : ℕ} :
    ∀ (r i : ℕ) (_ : i < d) {l : List ℕ},
      l ∈ boundedCompositions d r → bumpListAt i l ∈ boundedCompositions d (r + 1) := by
  induction d with
  | zero => intro _ _ hi; omega
  | succ d ih =>
    intro r i hi l hl
    simp only [boundedCompositions, mem_biUnion, mem_range, mem_image] at hl ⊢
    rcases hl with ⟨k, hk, l', hl', rfl⟩
    cases i with
    | zero => exact ⟨k + 1, by omega, l', by simpa [Nat.add_sub_add_right] using hl', rfl⟩
    | succ i =>
      exact ⟨k, lt_of_lt_of_le hk (Nat.le_succ _), bumpListAt i l',
        (show r + 1 - k = (r - k) + 1 by omega) ▸ ih (r - k) i (by omega) hl', rfl⟩

private lemma evalNatList_bumpListAt {G : Type*} [AddCommMonoid G] :
    ∀ (gs : List G) (i : ℕ) (_ : i < gs.length) (l : List ℕ) (_ : l.length = gs.length),
      evalNatList gs (bumpListAt i l) = gs[i] + evalNatList gs l
  | [], i, hi, _, _ => by simp at hi
  | _ :: _, _, _, [], hl => by simp at hl
  | g :: gs, 0, _, k :: ks, _ => by
    simp only [evalNatList, bumpListAt, List.getElem_cons_zero, succ_nsmul']; abel
  | g :: gs, i + 1, hi, k :: ks, hl => by
    simp only [evalNatList, bumpListAt, List.getElem_cons_succ]
    rw [evalNatList_bumpListAt gs i (by simpa using hi) ks (by simpa using hl)]; abel

private lemma abelianConvPow_support_subset_ball {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ) :
    ∀ (k : ℕ) (x : G), 0 < abelianConvPow μ k x →
      ∃ l ∈ boundedCompositions (abelianWalkSupport μ).toList.length k,
        x = evalNatList (abelianWalkSupport μ).toList l := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [abelianConvPow_zero] at hx
    have hx0 : x = 0 := by
      by_contra hne; rw [Pi.single_eq_of_ne hne] at hx; exact lt_irrefl 0 hx
    subst hx0
    refine ⟨List.replicate (abelianWalkSupport μ).toList.length 0,
      zero_mem_boundedCompositions _ 0, ?_⟩
    clear hx
    induction (abelianWalkSupport μ).toList with
    | nil => simp [evalNatList]
    | cons g gs ih => simp [evalNatList, List.replicate_succ, ih]
  | succ k ih =>
    intro x hx
    rw [abelianConvPow_succ, abelianConv_apply] at hx
    have hex : ∃ y : G, 0 < μ y * abelianConvPow μ k (x - y) := by
      by_contra hnone; push Not at hnone
      linarith [Finset.sum_nonpos (s := (Finset.univ : Finset G)) fun y _ ↦ hnone y]
    rcases hex with ⟨y, hy⟩
    have hy_pos : 0 < μ y := by
      by_contra hle; have h0 : μ y = 0 := le_antisymm (not_lt.mp hle) (hμ.nonneg y)
      simp [h0] at hy
    have hrem_pos : 0 < abelianConvPow μ k (x - y) := by
      by_contra hle
      have h0 : abelianConvPow μ k (x - y) = 0 :=
        le_antisymm (not_lt.mp hle) ((isProbDist_abelianConvPow hμ k).nonneg _)
      simp [h0] at hy
    obtain ⟨l, hl_mem, hxy⟩ := ih (x - y) hrem_pos
    have hs_mem : y ∈ (abelianWalkSupport μ).toList :=
      (Finset.mem_toList).mpr ((mem_abelianWalkSupport_iff μ y).mpr hy_pos)
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hs_mem
    refine ⟨bumpListAt i l, bumpListAt_mem k i hi hl_mem, ?_⟩
    rw [evalNatList_bumpListAt _ i hi l (mem_boundedCompositions_length _ k hl_mem), hgi, ← hxy]
    abel

private lemma poisson_prefix_sum_ge_three_fourths {t : ℝ} (ht : 0 ≤ t)
    {r : ℕ} (hr : 4 * t < (r : ℝ) + 1) :
    (3 / 4 : ℝ) ≤
      ∑ k ∈ Finset.range (r + 1), Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) := by
  let p : ℕ → ℝ := fun k ↦ Real.exp (-t) * (t ^ k / (k.factorial : ℝ))
  have hp_nn : ∀ k : ℕ, 0 ≤ p k := fun k ↦
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht k) (Nat.cast_nonneg _))
  have hp_has : HasSum p 1 := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).mul_left (Real.exp (-t))
    have h2 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← Real.exp_eq_exp_ℝ, h2] at h1
    exact h1.congr_fun fun k ↦ by simp only [p, smul_eq_mul, div_eq_mul_inv]; ring
  have hkp_has : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) t := by
    rw [← hasSum_nat_add_iff' (f := fun k : ℕ ↦ (k : ℝ) * p k) 1]
    have hshift : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * p (k + 1)) t := by
      have hmul := hp_has.mul_left t
      rw [mul_one] at hmul
      refine hmul.congr_fun fun k ↦ ?_
      simp only [p, Nat.factorial_succ, pow_succ]; push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hfac]
    simpa using hshift
  let tail : ℕ → ℝ := fun k ↦ if r + 1 ≤ k then p k else 0
  have htail_summ : Summable tail := hp_has.summable.of_nonneg_of_le
    (fun k ↦ by simp only [tail]; split_ifs; exacts [hp_nn k, le_rfl])
    (fun k ↦ by simp only [tail]; split_ifs; exacts [le_rfl, hp_nn k])
  have htail_eq : ∑' k : ℕ, tail k = 1 - ∑ k ∈ Finset.range (r + 1), p k := by
    have hpre : Summable (fun k : ℕ ↦ if k ∈ Finset.range (r + 1) then p k else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (r + 1)) fun k hk ↦ by simp [hk]
    have hsum_add := hpre.tsum_add htail_summ
    have hpre_eq : ∑' k : ℕ, (if k ∈ Finset.range (r + 1) then p k else 0) =
        ∑ k ∈ Finset.range (r + 1), p k := by
      rw [tsum_eq_sum (s := Finset.range (r + 1)) fun k hk ↦ by simp [hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    have htot : (fun k : ℕ ↦ (if k ∈ Finset.range (r + 1) then p k else 0) + tail k) = p :=
      funext fun k ↦ by
        simp only [tail, Finset.mem_range]; split_ifs with h1 h2 <;> [omega; ring; ring; omega]
    rw [htot, hp_has.tsum_eq, hpre_eq] at hsum_add; linarith
  have hmarkov : (∑' k : ℕ, tail k) * ((r : ℝ) + 1) ≤ t := by
    rw [mul_comm, ← tsum_mul_left, ← hkp_has.tsum_eq]
    refine (htail_summ.mul_left ((r : ℝ) + 1)).tsum_le_tsum (fun k ↦ ?_) hkp_has.summable
    simp only [tail]; split_ifs with hk
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (hp_nn k)
    · rw [mul_zero]; exact mul_nonneg (Nat.cast_nonneg k) (hp_nn k)
  have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have htail_le : ∑' k : ℕ, tail k ≤ 1 / 4 := by
    refine ((le_div_iff₀ hr_pos).mpr hmarkov).trans ?_
    rw [div_le_div_iff₀ hr_pos (by norm_num)]; linarith
  linarith

private lemma choose_add_le_exp {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    ((r + d).choose r : ℝ) ≤
      Real.exp ((r : ℝ) + (r : ℝ) * Real.log (1 + (d : ℝ) / (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let x : ℝ := (r : ℝ) / (d : ℝ)
  have hx_pos : 0 < x := div_pos hr_pos hd_pos
  have hbin : ((r + d).choose r : ℝ) * x ^ r ≤ (1 + x) ^ (r + d) := by
    have hpow := add_pow x (1 : ℝ) (r + d)
    simp only [one_pow, mul_one] at hpow
    have hle := Finset.single_le_sum (f := fun m ↦ x ^ m * ((r + d).choose m : ℝ))
      (fun m _ ↦ mul_nonneg (pow_nonneg hx_pos.le m) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by omega : r < r + d + 1))
    rw [mul_comm]
    rw [add_comm x 1] at hpow
    linarith [hpow]
  have hchoose_le : ((r + d).choose r : ℝ) ≤ (1 + (d : ℝ) / (r : ℝ)) ^ r * (1 + x) ^ d := by
    rw [← le_div_iff₀ (pow_pos hx_pos r)] at hbin
    refine hbin.trans_eq ?_
    rw [pow_add, mul_div_right_comm, ← div_pow]
    congr 1; simp only [x]; field_simp [hr_pos.ne', hd_pos.ne']; ring
  have h1 : (1 + x) ^ d ≤ Real.exp (r : ℝ) := by
    calc (1 + x) ^ d ≤ (Real.exp x) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) d
      _ = Real.exp ((d : ℝ) * x) := (Real.exp_nat_mul x d).symm
      _ = Real.exp (r : ℝ) := by congr 1; simp only [x]; field_simp [hd_pos.ne']
  have h2 : (1 + (d : ℝ) / (r : ℝ)) ^ r =
      Real.exp ((r : ℝ) * Real.log (1 + (d : ℝ) / (r : ℝ))) := by
    conv_lhs => rw [← Real.exp_log (by positivity : 0 < 1 + (d : ℝ) / (r : ℝ))]
    rw [← Real.exp_nat_mul]
  calc ((r + d).choose r : ℝ) ≤ (1 + (d : ℝ) / (r : ℝ)) ^ r * (1 + x) ^ d := hchoose_le
    _ ≤ Real.exp ((r : ℝ) * Real.log (1 + (d : ℝ) / (r : ℝ))) * Real.exp (r : ℝ) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp ((r : ℝ) + (r : ℝ) * Real.log (1 + (d : ℝ) / (r : ℝ))) := by
        rw [← Real.exp_add, add_comm]

/-- Lower bound on the mixing time of sparse abelian random walks (`Lemma 2` / `lm:LB`). -/
theorem exists_eta_log_card_le_abelianWalkStdMixTime :
    ∀ a : ℝ, 0 < a → ∃ η : ℝ, 0 < η ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (μ : G → ℝ),
        IsProbDist μ → IsIrreducibleAbelianWalk μ →
        ((abelianWalkSupport μ).card : ℝ) ≤ a * Real.log (Fintype.card G : ℝ) →
        η * Real.log (Fintype.card G : ℝ) ≤ abelianWalkStdMixTime μ := by
  intro a ha
  refine ⟨min (1 / 64 : ℝ) (1 / (4096 * a)), lt_min (by norm_num) (by positivity), ?_⟩
  intro G _ _ _ μ hμ hirr hsupp
  let η : ℝ := min (1 / 64 : ℝ) (1 / (4096 * a))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 64 := min_le_left _ _
  have hη2 : η ≤ 1 / (4096 * a) := min_le_right _ _
  by_cases hcard_le : Fintype.card G ≤ 1
  · have hcard1 : Fintype.card G = 1 := le_antisymm hcard_le Fintype.card_pos
    rw [hcard1, Nat.cast_one, Real.log_one, mul_zero, abelianWalkStdMixTime_def]
    exact abelianWalkMixTime_nonneg _ _
  · have hcard_ge2 : 2 ≤ Fintype.card G := by omega
    have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have hlog_pos : 0 < Real.log (Fintype.card G : ℝ) :=
      Real.log_pos (by exact_mod_cast hcard_ge2)
    let t : ℝ := η * Real.log (Fintype.card G : ℝ)
    have ht_pos : 0 < t := mul_pos hη_pos hlog_pos
    let r : ℕ := Nat.floor (4 * t)
    have hr_le : (r : ℝ) ≤ 4 * t := Nat.floor_le (by positivity)
    have hr_gt : 4 * t < (r : ℝ) + 1 := Nat.lt_floor_add_one (4 * t)
    let Slist := (abelianWalkSupport μ).toList
    let A : Finset G := (boundedCompositions Slist.length r).image (evalNatList Slist)
    have hA_conv : ∀ k ≤ r, ∀ x : G, 0 < abelianConvPow μ k x → x ∈ A := by
      intro k hk x hx
      obtain ⟨l, hl, rfl⟩ := abelianConvPow_support_subset_ball hμ k x hx
      exact Finset.mem_image.mpr ⟨l, boundedCompositions_mono_r Slist.length hk hl, rfl⟩
    have hprob_A : (3 / 4 : ℝ) ≤ ∑ x ∈ A, abelianWalkLaw μ t x := by
      have hsum_A : HasSum (fun k : ℕ ↦ ∑ x ∈ A,
          Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * abelianConvPow μ k x)
          (∑ x ∈ A, abelianWalkLaw μ t x) :=
        hasSum_sum (s := A) (f := fun (x : G) (k : ℕ) ↦
          Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * abelianConvPow μ k x)
          fun x _ ↦ hasSum_abelianWalkLaw μ t x
      have hle_sum : ∀ k ∈ Finset.range (r + 1),
          Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) ≤
            ∑ x ∈ A, Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * abelianConvPow μ k x := by
        intro k hk
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsum_pow : ∑ x ∈ A, abelianConvPow μ k x = 1 := by
          have hsub : ∑ x ∈ A, abelianConvPow μ k x =
              ∑ x ∈ (Finset.univ : Finset G), abelianConvPow μ k x :=
            Finset.sum_subset (Finset.subset_univ A) fun x _ hxA ↦ by
              by_contra hne
              exact hxA (hA_conv k hkr x
                (lt_of_le_of_ne ((isProbDist_abelianConvPow hμ k).nonneg x) (Ne.symm hne)))
          rw [hsub]
          exact (isProbDist_abelianConvPow hμ k).sum_eq_one
        rw [← Finset.mul_sum, hsum_pow, mul_one]
      have hnn : ∀ k : ℕ, 0 ≤ ∑ x ∈ A,
          Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * abelianConvPow μ k x := fun k ↦
        Finset.sum_nonneg fun x _ ↦
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht_pos.le k)
            (Nat.cast_nonneg _))) ((isProbDist_abelianConvPow hμ k).nonneg x)
      have hfin_le := hsum_A.summable.sum_le_tsum (Finset.range (r + 1)) fun k _ ↦ hnn k
      rw [hsum_A.tsum_eq] at hfin_le
      exact (poisson_prefix_sum_ge_three_fourths ht_pos.le hr_gt).trans
        ((Finset.sum_le_sum hle_sum).trans hfin_le)
    have hA_card : (A.card : ℝ) ≤ ((r + (abelianWalkSupport μ).card).choose r : ℝ) := by
      have h1 : A.card ≤ (boundedCompositions Slist.length r).card := Finset.card_image_le
      have hlen : Slist.length = (abelianWalkSupport μ).card := Finset.length_toList _
      have h2 := card_boundedCompositions_le (abelianWalkSupport μ).card r
      rw [hlen] at h1
      exact_mod_cast h1.trans h2
    have hfrac_lt : (A.card : ℝ) / (Fintype.card G : ℝ) < (11 / 20 : ℝ) := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · have hle1 : (A.card : ℝ) ≤ 1 := by simpa [hr0] using hA_card
        calc (A.card : ℝ) / (Fintype.card G : ℝ)
            ≤ 1 / (Fintype.card G : ℝ) := div_le_div_of_nonneg_right hle1 hcard_pos.le
          _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hcard_ge2)
          _ < 11 / 20 := by norm_num
      · let d := (abelianWalkSupport μ).card
        have hd_pos : 1 ≤ d := Finset.Nonempty.card_pos (abelianWalkSupport_nonempty hμ)
        have hchoose := choose_add_le_exp hr_pos hd_pos
        have hlog_sqrt : ∀ y : ℝ, 0 ≤ y → Real.log (1 + y) ≤ 2 * Real.sqrt y := by
          intro y hy
          have h1 : Real.log (1 + y) = 2 * Real.log (Real.sqrt (1 + y)) := by
            rw [← Real.sq_sqrt (by linarith : 0 ≤ 1 + y), Real.log_pow]; norm_num
          have h2 : Real.log (Real.sqrt (1 + y)) ≤ Real.sqrt (1 + y) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
          have h3 : Real.sqrt (1 + y) ≤ 1 + Real.sqrt y := Real.sqrt_le_iff.mpr
            ⟨by positivity, by nlinarith [Real.sq_sqrt hy, Real.sqrt_nonneg y]⟩
          linarith
        have hy_nn : 0 ≤ (d : ℝ) / (r : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hr_rpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
        have hlog_term : (r : ℝ) * Real.log (1 + (d : ℝ) / (r : ℝ)) ≤
            2 * Real.sqrt ((r : ℝ) * (d : ℝ)) := by
          have hsq_eq : (r : ℝ) * Real.sqrt ((d : ℝ) / (r : ℝ)) =
              Real.sqrt ((r : ℝ) * (d : ℝ)) := by
            have hsq :
                ((r : ℝ) * Real.sqrt ((d : ℝ) / (r : ℝ))) ^ 2 = (r : ℝ) * (d : ℝ) := by
              rw [mul_pow, Real.sq_sqrt hy_nn]; field_simp [hr_rpos.ne']
            rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)), hsq]
          calc (r : ℝ) * Real.log (1 + (d : ℝ) / (r : ℝ))
              ≤ (r : ℝ) * (2 * Real.sqrt ((d : ℝ) / (r : ℝ))) :=
                mul_le_mul_of_nonneg_left (hlog_sqrt _ hy_nn) hr_rpos.le
            _ = 2 * ((r : ℝ) * Real.sqrt ((d : ℝ) / (r : ℝ))) := by ring
            _ = 2 * Real.sqrt ((r : ℝ) * (d : ℝ)) := by rw [hsq_eq]
        have hrd_le : (r : ℝ) * (d : ℝ) ≤
            (4 * η * a) * (Real.log (Fintype.card G : ℝ)) ^ 2 := by
          calc (r : ℝ) * (d : ℝ)
              ≤ (4 * t) * (a * Real.log (Fintype.card G : ℝ)) :=
                mul_le_mul hr_le hsupp (Nat.cast_nonneg _) (by positivity)
            _ = (4 * η * a) * (Real.log (Fintype.card G : ℝ)) ^ 2 := by simp only [t]; ring
        have hsqrt_le : 2 * Real.sqrt ((r : ℝ) * (d : ℝ)) ≤
            (1 / 16 : ℝ) * Real.log (Fintype.card G : ℝ) := by
          have haη : 4 * η * a ≤ 1 / 1024 := by
            calc 4 * η * a ≤ 4 * (1 / (4096 * a)) * a := by gcongr
              _ = 1 / 1024 := by field_simp [ha.ne']; norm_num
          have hsq : (r : ℝ) * (d : ℝ) ≤
              ((1 / 32 : ℝ) * Real.log (Fintype.card G : ℝ)) ^ 2 := by
            calc (r : ℝ) * (d : ℝ)
                ≤ (4 * η * a) * (Real.log (Fintype.card G : ℝ)) ^ 2 := hrd_le
              _ ≤ (1 / 1024 : ℝ) * (Real.log (Fintype.card G : ℝ)) ^ 2 := by gcongr
              _ = ((1 / 32 : ℝ) * Real.log (Fintype.card G : ℝ)) ^ 2 := by ring
          have hsr := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq (by positivity)] at hsr; linarith
        have hexp_arg : (r : ℝ) + (r : ℝ) * Real.log (1 + (d : ℝ) / (r : ℝ)) ≤
            (1 / 8 : ℝ) * Real.log (Fintype.card G : ℝ) := by
          have hr_bd : (r : ℝ) ≤ (1 / 16 : ℝ) * Real.log (Fintype.card G : ℝ) := by
            calc (r : ℝ) ≤ 4 * η * Real.log (Fintype.card G : ℝ) := by
                  simpa [t, mul_assoc] using hr_le
              _ ≤ 4 * (1 / 64 : ℝ) * Real.log (Fintype.card G : ℝ) := by gcongr
              _ = (1 / 16 : ℝ) * Real.log (Fintype.card G : ℝ) := by ring
          linarith [hlog_term.trans hsqrt_le]
        have hA_rpow : (A.card : ℝ) ≤ (Fintype.card G : ℝ) ^ (1 / 8 : ℝ) := by
          calc (A.card : ℝ) ≤ ((r + d).choose r : ℝ) := hA_card
            _ ≤ Real.exp ((r : ℝ) + (r : ℝ) * Real.log (1 + (d : ℝ) / (r : ℝ))) := hchoose
            _ ≤ Real.exp ((1 / 8 : ℝ) * Real.log (Fintype.card G : ℝ)) :=
                Real.exp_le_exp.mpr hexp_arg
            _ = (Fintype.card G : ℝ) ^ (1 / 8 : ℝ) := by
                rw [Real.rpow_def_of_pos hcard_pos, mul_comm]
        have hdiv_rpow :
            (A.card : ℝ) / (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ (-(7 / 8 : ℝ)) := by
          calc (A.card : ℝ) / (Fintype.card G : ℝ)
              ≤ (Fintype.card G : ℝ) ^ (1 / 8 : ℝ) / (Fintype.card G : ℝ) :=
                div_le_div_of_nonneg_right hA_rpow hcard_pos.le
            _ = (Fintype.card G : ℝ) ^ (-(7 / 8 : ℝ)) := by
                conv_lhs => rhs; rw [← Real.rpow_one (Fintype.card G : ℝ)]
                rw [← Real.rpow_sub hcard_pos]; norm_num
            _ ≤ (2 : ℝ) ^ (-(7 / 8 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hcard_ge2)
                  (by norm_num)
        have hpow_lt : (2 : ℝ) ^ (-(7 / 8 : ℝ)) < (11 / 20 : ℝ) := by
          have h8 : ((2 : ℝ) ^ (-(7 / 8 : ℝ))) ^ (8 : ℕ) < (11 / 20 : ℝ) ^ (8 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          exact lt_of_pow_lt_pow_left₀ 8 (by positivity) h8
        exact hdiv_rpow.trans_lt hpow_lt
    have hdist_gt : 1 / (2 * Real.exp 1) < abelianWalkDist μ t := by
      have hmax := Finset.le_sup' (fun B : Finset G ↦
        |∑ x ∈ B, abelianWalkLaw μ t x - (B.card : ℝ) / (Fintype.card G : ℝ)|) (mem_univ A)
      rw [← abelianWalkDist_eq_max_finset hμ t] at hmax
      have hge := (le_abs_self _).trans hmax
      have h15 : (1 / 5 : ℝ) < abelianWalkDist μ t := by linarith
      have hexp1 : (2.5 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have heps : 1 / (2 * Real.exp 1) < (1 / 5 : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact heps.trans h15
    have hnonempty :
        ({u : ℝ | 0 ≤ u ∧ abelianWalkDist μ u ≤ 1 / (2 * Real.exp 1)}).Nonempty :=
      exists_abelianWalkDist_le hμ hirr (by positivity)
    rw [abelianWalkStdMixTime_def, abelianWalkMixTime_def]
    refine le_csInf hnonempty fun u ⟨_, hu_le⟩ ↦ ?_
    by_contra hlt
    have hanti := abelianWalkDist_antitone hμ (not_le.mp hlt).le
    linarith

end SparseLowerBound

/-! ### 2. Entropy, varentropy, and cutoff along abelian random walks -/

section EntropyAndCutoff

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Time-`t` law as a `Measure G` (with the discrete measurable space `⊤`) when `t ≥ 0`. -/
def abelianWalkMeasure [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht : 0 ≤ t) : @Measure G ⊤ :=
  @PMF.toMeasure G ⊤ (isProbDist_abelianWalkLaw hμ ht).toPMF

lemma abelianWalkMeasure_def [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht : 0 ≤ t) :
    abelianWalkMeasure hμ ht = @PMF.toMeasure G ⊤ (isProbDist_abelianWalkLaw hμ ht).toPMF := rfl

@[simp]
theorem abelianWalkMeasure_real_singleton [DecidableEq G] {μ : G → ℝ}
    (hμ : IsProbDist μ) {t : ℝ} (ht : 0 ≤ t) (g : G) :
    (@Measure.real G ⊤ (abelianWalkMeasure hμ ht) {g}) = abelianWalkLaw μ t g := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  rw [abelianWalkMeasure_def, Measure.real_def,
    PMF.toMeasure_apply_singleton _ g (measurableSet_singleton g),
    IsProbDist.toPMF_apply, ENNReal.toReal_ofReal ((isProbDist_abelianWalkLaw hμ ht).nonneg g)]

/-- Shannon entropy `Ent(X_t) = - ∑ g, μ_t(g) log μ_t(g)` at time `t ≥ 0`. -/
def abelianWalkEntropy [DecidableEq G] (μ : G → ℝ) (t : ℝ) : ℝ :=
  ∑ g : G, Real.negMulLog (abelianWalkLaw μ t g)

lemma abelianWalkEntropy_def [DecidableEq G] (μ : G → ℝ) (t : ℝ) :
    abelianWalkEntropy μ t = ∑ g : G, Real.negMulLog (abelianWalkLaw μ t g) := rfl

/-- `abelianWalkEntropy` equals `InformationTheory.shannonEntropyReal` of `abelianWalkMeasure`. -/
theorem abelianWalkEntropy_eq_shannonEntropyReal [DecidableEq G] {μ : G → ℝ}
    (hμ : IsProbDist μ) {t : ℝ} (ht : 0 ≤ t) :
    abelianWalkEntropy μ t =
      @InformationTheory.shannonEntropyReal G _ ⊤ (abelianWalkMeasure hμ ht) := by
  rw [abelianWalkEntropy_def, @InformationTheory.shannonEntropyReal_def G _ ⊤]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [abelianWalkMeasure_real_singleton]

/-- Varentropy `Varent(X_t) = Var_{μ_t}(-log μ_t)` at time `t ≥ 0`. -/
def abelianWalkVarentropy [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht : 0 ≤ t) : ℝ :=
  @InformationTheory.varentropy G ⊤ (abelianWalkMeasure hμ ht)

lemma abelianWalkVarentropy_def [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht : 0 ≤ t) :
    abelianWalkVarentropy hμ ht =
      @InformationTheory.varentropy G ⊤ (abelianWalkMeasure hμ ht) := rfl

theorem abelianWalkVarentropy_eq_relVarentropy [DecidableEq G] {μ : G → ℝ}
    (hμ : IsProbDist μ) {t : ℝ} (ht : 0 ≤ t) :
    abelianWalkVarentropy hμ ht =
      @InformationTheory.relVarentropy G ⊤ (abelianWalkMeasure hμ ht)
        (@PMF.toMeasure G ⊤ (PMF.uniformFintype G)) := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let _instProb : IsProbabilityMeasure (abelianWalkMeasure hμ ht) :=
    PMF.toMeasure.isProbabilityMeasure _
  exact (InformationTheory.relVarentropy_uniformFintype (abelianWalkMeasure hμ ht)).symm

/-- Cutoff along a sequence of finite abelian random walks `(G_n, μ_n)`:
`∀ ε ∈ (0, 1/2), w_mix^(n)(ε) / t_mix^(n) → 0` as `n → ∞`. -/
def AbelianWalkHasCutoff (G : ℕ → Type*) [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)]
    [∀ n, DecidableEq (G n)] (μ : ∀ n, G n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    Tendsto (fun n ↦ abelianWalkMixWindow (μ n) ε / abelianWalkStdMixTime (μ n)) atTop (𝓝 0)

lemma abelianWalkHasCutoff_def (G : ℕ → Type*) [∀ n, AddCommGroup (G n)]
    [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)] (μ : ∀ n, G n → ℝ) :
    AbelianWalkHasCutoff G μ ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        Tendsto (fun n ↦ abelianWalkMixWindow (μ n) ε / abelianWalkStdMixTime (μ n))
          atTop (𝓝 0) := Iff.rfl

/-- `AbelianWalkHasCutoff` with `tmix → ∞` implies `HasContCutoff` for the distance profile. -/
theorem hasContCutoff_of_abelianWalkHasCutoff (G : ℕ → Type*) [∀ n, AddCommGroup (G n)]
    [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)] (μ : ∀ n, G n → ℝ)
    (hμ : ∀ n, IsProbDist (μ n)) (hirr : ∀ n, IsIrreducibleAbelianWalk (μ n))
    (hcut : AbelianWalkHasCutoff G μ)
    (htmix : Tendsto (fun n ↦ abelianWalkStdMixTime (μ n)) atTop atTop) :
    HasContCutoff (fun n t ↦ abelianWalkDist (μ n) t)
      (fun n ↦ abelianWalkStdMixTime (μ n)) := by
  have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hc0 : (0 : ℝ) < 1 / (2 * Real.exp 1) := by positivity
  have hc12 : 1 / (2 * Real.exp 1) < 1 / 2 := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  have hε_aux : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ,
      0 < ε ∧ ε ≤ 1 / (2 * Real.exp 1) ∧ ε < 1 / 2 ∧ ε < δ := fun δ hδ ↦
    ⟨min (δ / 2) (1 / (2 * Real.exp 1)), lt_min (half_pos hδ) hc0, min_le_right _ _,
      (min_le_right _ _).trans_lt hc12, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
  refine ⟨htmix, fun η hη ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_,
    fun η hη₀ hη₁ ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  · obtain ⟨ε, hε0, _, hε12, hε_lt⟩ := hε_aux δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((htmix.eventually (eventually_gt_atTop 0)).and
      ((hcut ε hε0 hε12).eventually (Iio_mem_nhds hη)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨htn, hwn⟩ := hN n hn
    rw [abelianWalkMixWindow_def] at hwn
    have hlo_le : abelianWalkMixTime (μ n) (1 - ε) ≤ abelianWalkStdMixTime (μ n) :=
      abelianWalkMixTime_antitone_eps (hμ n) (hirr n) hc0 (by linarith)
    have hup_ratio : (abelianWalkMixTime (μ n) ε - abelianWalkStdMixTime (μ n)) /
        abelianWalkStdMixTime (μ n) < η :=
      (div_le_div_of_nonneg_right (by linarith) htn.le).trans_lt hwn
    have ht_le : abelianWalkMixTime (μ n) ε ≤ (1 + η) * abelianWalkStdMixTime (μ n) := by
      have h1 := (div_lt_iff₀ htn).mp hup_ratio; linarith
    have harg_nn : 0 ≤ (1 + η) * abelianWalkStdMixTime (μ n) := mul_nonneg (by linarith) htn.le
    have hd_le : abelianWalkDist (μ n) ((1 + η) * abelianWalkStdMixTime (μ n)) ≤ ε :=
      (abelianWalkMixTime_le_iff (hμ n) (hirr n) hε0 harg_nn).mp ht_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (abelianWalkDist_nonneg (μ n) _)]
    exact hd_le.trans_lt hε_lt
  · obtain ⟨ε, hε0, hε_le, hε12, hε_lt⟩ := hε_aux δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((htmix.eventually (eventually_gt_atTop 0)).and
      ((hcut ε hε0 hε12).eventually (Iio_mem_nhds hη₀)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨htn, hwn⟩ := hN n hn
    rw [abelianWalkMixWindow_def] at hwn
    have hup_ge : abelianWalkStdMixTime (μ n) ≤ abelianWalkMixTime (μ n) ε :=
      abelianWalkMixTime_antitone_eps (hμ n) (hirr n) hε0 hε_le
    have hlo_ratio : (abelianWalkStdMixTime (μ n) - abelianWalkMixTime (μ n) (1 - ε)) /
        abelianWalkStdMixTime (μ n) < η :=
      (div_le_div_of_nonneg_right (by linarith) htn.le).trans_lt hwn
    have ht_lt : (1 - η) * abelianWalkStdMixTime (μ n) < abelianWalkMixTime (μ n) (1 - ε) := by
      have h1 := (div_lt_iff₀ htn).mp hlo_ratio; linarith
    have harg_nn : 0 ≤ (1 - η) * abelianWalkStdMixTime (μ n) :=
      mul_nonneg (sub_nonneg.mpr hη₁.le) htn.le
    have hd_gt : 1 - ε < abelianWalkDist (μ n) ((1 - η) * abelianWalkStdMixTime (μ n)) := by
      by_contra hle
      have h1 := (abelianWalkMixTime_le_iff (hμ n) (hirr n) (by linarith) harg_nn).mpr
        (not_lt.mp hle)
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [abelianWalkDist_le_one (hμ n) harg_nn]⟩

end EntropyAndCutoff

/-! ### 3. Concrete `[Nontrivial]` non-symmetric witness on `ZMod 3` -/

section Witness

/-- Non-symmetric jump distribution `μ(1) = 2/3, μ(2) = 1/3, μ(0) = 0` on `ZMod 3`. -/
def zmodThreeBiasedStep : ZMod 3 → ℝ :=
  fun x ↦ if x = 1 then 2 / 3 else if x = 2 then 1 / 3 else 0

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private lemma zmodThreeBiasedStep_vals :
    zmodThreeBiasedStep 0 = 0 ∧ zmodThreeBiasedStep 1 = 2 / 3 ∧
      zmodThreeBiasedStep 2 = 1 / 3 := by
  simp [zmodThreeBiasedStep, (by decide : (0 : ZMod 3) ≠ 1),
    (by decide : (0 : ZMod 3) ≠ 2), (by decide : (2 : ZMod 3) ≠ 1)]

theorem isProbDist_zmodThreeBiasedStep : IsProbDist zmodThreeBiasedStep := by
  rw [isProbDist_iff]
  have hv := zmodThreeBiasedStep_vals
  refine ⟨fun x ↦ ?_, ?_⟩
  · rcases zmod3_cases x with rfl | rfl | rfl <;> linarith
  · rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    linarith

theorem isIrreducibleAbelianWalk_zmodThreeBiasedStep :
    IsIrreducibleAbelianWalk zmodThreeBiasedStep := by
  rw [isIrreducibleAbelianWalk_iff, eq_top_iff]
  have hv := zmodThreeBiasedStep_vals
  intro x _
  have h1 : (1 : ZMod 3) ∈ AddSubgroup.closure {s : ZMod 3 | 0 < zmodThreeBiasedStep s} :=
    AddSubgroup.subset_closure (by simp only [Set.mem_ofPred_eq, hv.2.1]; norm_num)
  have h2 : (2 : ZMod 3) ∈ AddSubgroup.closure {s : ZMod 3 | 0 < zmodThreeBiasedStep s} :=
    AddSubgroup.subset_closure (by simp only [Set.mem_ofPred_eq, hv.2.2]; norm_num)
  rcases zmod3_cases x with rfl | rfl | rfl <;> [exact zero_mem _; exact h1; exact h2]

theorem witness_zmodThreeBiasedStep :
    IsProbDist zmodThreeBiasedStep ∧ IsIrreducibleAbelianWalk zmodThreeBiasedStep ∧
      abelianWalkMinProb zmodThreeBiasedStep isProbDist_zmodThreeBiasedStep = 1 / 3 ∧
      0 < abelianWalkSpectralGap zmodThreeBiasedStep ∧
      1 ≤ abelianWalkSpectralGap zmodThreeBiasedStep *
        abelianWalkStdMixTime zmodThreeBiasedStep := by
  have hv := zmodThreeBiasedStep_vals
  refine ⟨isProbDist_zmodThreeBiasedStep, isIrreducibleAbelianWalk_zmodThreeBiasedStep, ?_,
    abelianWalkSpectralGap_pos_of_isIrreducible isProbDist_zmodThreeBiasedStep
      isIrreducibleAbelianWalk_zmodThreeBiasedStep,
    one_le_abelianWalkSpectralGap_mul_stdMixTime isProbDist_zmodThreeBiasedStep
      isIrreducibleAbelianWalk_zmodThreeBiasedStep⟩
  refine le_antisymm (abelianWalkMinProb_le_of_pos isProbDist_zmodThreeBiasedStep
    (s := (2 : ZMod 3)) (by rw [hv.2.2]; norm_num)) ?_
  rw [abelianWalkMinProb_def, Finset.le_inf'_iff]
  intro s hs; rw [mem_abelianWalkSupport_iff] at hs
  rcases zmod3_cases s with rfl | rfl | rfl <;> linarith

end Witness

end Papers.arxiv_2611_23180
