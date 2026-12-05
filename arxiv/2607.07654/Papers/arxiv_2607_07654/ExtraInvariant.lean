module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Balk, "Extra Invariant in
   Magnetohydrodynamics of Planets and Stars", arXiv:2607.07654 (v1),
   https://arxiv.org/abs/2607.07654v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07654.DimensionlessInvariant

/-!
# Exact Three-Wave Conservation and Linear Independence of the MHD Extra Invariant

This module formalizes the main magnetohydrodynamic conservation theorems and linear
independence results of Sections 1–3 of Alexander M. Balk, *Extra Invariant in
Magnetohydrodynamics of Planets and Stars* (`arXiv:2607.07654v1`):

- `mhdExtraKernel_threeWave`: via the rescaling $P = \mathsf{m}\sqrt{\alpha}\, p$,
  $Q = \mathsf{m}\, q$, the magnetohydrodynamic kernel $\varphi(p, q)$ is an
  exact three-wave invariant for the Padé slow magneto-Rossby dispersion relation
  $\omega_{\mathrm{Pade}}(p, q)$.
- `modifiedExtraKernel_threeWave`: the modified kernel $\tilde\varphi(p, q)$
  is likewise an exact three-wave invariant for $\omega_{\mathrm{Pade}}(p, q)$.
- `rossbyExtraKernel_stdRossby_threeWave`: the dimensionless kernel $\Phi(P, Q)$ is also an
  exact three-wave invariant for the standard Rossby dispersion relation
  $\Omega_{\mathrm{std}}(P, Q) = P / (1 + P^2 + Q^2) = P - \Omega(P, Q)$.
- `rossbyExtraKernel_linear_independent` and `mhdExtraKernel_linear_independent`: $\Phi$ and
  $\varphi$ are nontrivial extra invariants linearly independent of $p$, $q$, and the wave
  frequency $\omega$.

## Source correspondence

- `adiabatic3.tex`:
  - `\label{3w}`, `\label{ArcTan}` (Section 1)
  - `\label{Pade}`, `\label{RossbyExtra}` (Section 2)
  - `\label{tildePhi}` (Section 3)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07654

/-! ### Three-wave conservation of `mhdExtraKernel` and `modifiedExtraKernel` -/

/-- Main theorem of Section 1–2: the MHD kernel
$\varphi(p, q)$ is an exact three-wave invariant for the Padé slow magneto-Rossby dispersion
relation $\omega_{\mathrm{Pade}}(p, q)$. -/
theorem mhdExtraKernel_threeWave {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) :
    isThreeWaveInvariant (fun k ↦ padeSlowFreq f β A c k.1 k.2)
      (fun k ↦ mhdExtraKernel f β A c k.1 k.2) := by
  have hm_ne : magRossbyRadius f β A c ≠ 0 := magRossbyRadius_ne_zero hf hβ hA hc
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hs_ne : Real.sqrt (anisotropyRatio A c) ≠ 0 := (Real.sqrt_pos.2 hα_pos).ne'
  have hpref_ne : A ^ 2 / (β * magRossbyRadius f β A c ^ 3 * Real.sqrt (anisotropyRatio A c)) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hA)
      (mul_ne_zero (mul_ne_zero hβ (pow_ne_zero 3 hm_ne)) hs_ne)
  let scale : ℝ × ℝ → ℝ × ℝ := fun k ↦
    (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * k.1,
      magRossbyRadius f β A c * k.2)
  have hscale_ne : ∀ k : ℝ × ℝ, k ≠ 0 → scale k ≠ 0 := by
    intro k hk h0
    apply hk
    ext
    · have := congrArg Prod.fst h0
      dsimp only [scale] at this
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hm_ne hs_ne)
    · have := congrArg Prod.snd h0
      dsimp only [scale] at this
      exact (mul_eq_zero.1 this).resolve_left hm_ne
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ ⟨hk, hω⟩
  dsimp only at hω ⊢
  rw [mhdExtraKernel_eq_rossbyExtraKernel hf hβ hA hc,
    mhdExtraKernel_eq_rossbyExtraKernel hf hβ hA hc,
    mhdExtraKernel_eq_rossbyExtraKernel hf hβ hA hc]
  apply rossbyExtraKernel_threeWave (scale k₁) (scale k₂) (scale k₃)
    (hscale_ne k₁ hk₁) (hscale_ne k₂ hk₂) (hscale_ne k₃ hk₃)
  refine ⟨?_, ?_⟩
  · ext
    · dsimp only [scale, Prod.fst_add]
      have := congrArg Prod.fst hk
      simp only [Prod.fst_add] at this
      linear_combination (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c)) * this
    · dsimp only [scale, Prod.snd_add]
      have := congrArg Prod.snd hk
      simp only [Prod.snd_add] at this
      linear_combination magRossbyRadius f β A c * this
  · dsimp only [scale]
    rw [padeSlowFreq_rescale hf hβ hA hc, padeSlowFreq_rescale hf hβ hA hc,
      padeSlowFreq_rescale hf hβ hA hc] at hω
    apply mul_left_cancel₀ hpref_ne
    linarith

/-- Three-wave conservation of the modified extra invariant $\tilde\varphi(p, q)$ for
$\omega_{\mathrm{Pade}}(p, q)$. -/
theorem modifiedExtraKernel_threeWave {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) :
    isThreeWaveInvariant (fun k ↦ padeSlowFreq f β A c k.1 k.2)
      (fun k ↦ modifiedExtraKernel f β A c k.1 k.2) := by
  have h1 := isThreeWaveInvariant_linear_comb 1
    (-(2 * magRossbyRadius f β A c * Real.sqrt (3 * anisotropyRatio A c)))
    (mhdExtraKernel_threeWave hf hβ hA hc)
    (fst_isThreeWaveInvariant (fun k ↦ padeSlowFreq f β A c k.1 k.2))
  have h2 := isThreeWaveInvariant_linear_comb 1
    (2 * magRossbyRadius f β A c ^ 3 * Real.sqrt (3 * anisotropyRatio A c) * (β / A ^ 2))
    h1
    (freq_isThreeWaveInvariant (fun k ↦ padeSlowFreq f β A c k.1 k.2))
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ hres
  have h3 := h2 k₁ k₂ k₃ hk₁ hk₂ hk₃ hres
  dsimp only at h3 ⊢
  rw [modifiedExtraKernel_apply, modifiedExtraKernel_apply, modifiedExtraKernel_apply]
  linarith

/-- Exact three-wave conservation of `rossbyExtraKernel` for the standard Rossby dispersion
relation $\Omega_{\mathrm{std}}(P, Q) = P / (1 + P^2 + Q^2) = P - \Omega(P, Q)$. -/
theorem rossbyExtraKernel_stdRossby_threeWave :
    isThreeWaveInvariant (fun k ↦ stdRossbyFreq k.1 k.2)
      (fun k ↦ rossbyExtraKernel k.1 k.2) := by
  rw [isThreeWaveInvariant_def]
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ hres
  rw [isThreeWaveResonant_stdRossbyFreq_iff] at hres
  exact rossbyExtraKernel_threeWave k₁ k₂ k₃ hk₁ hk₂ hk₃ hres

/-! ### Linear independence from $p$, $q$, and $\omega$ -/

private lemma rossbyFreq_zero_fst' (Q : ℝ) : rossbyFreq 0 Q = 0 := by
  rw [rossbyFreq_apply]
  ring

private lemma rossbyExtraKernel_zero_fst' (Q : ℝ) : rossbyExtraKernel 0 Q = 0 := by
  rw [rossbyExtraKernel_apply]
  ring

private lemma rossbyExtraKernel_one_zero :
    rossbyExtraKernel 1 0 = 2 * Real.pi / 3 := by
  rw [rossbyExtraKernel_apply]
  have h1 : (0 + Real.sqrt 3 * 1) / (1 ^ 2 + 0 ^ 2) = Real.sqrt 3 := by ring
  have h2 : (0 - Real.sqrt 3 * 1) / (1 ^ 2 + 0 ^ 2) = -Real.sqrt 3 := by ring
  rw [h1, h2, Real.arctan_neg, Real.arctan_sqrt_three]
  ring

private lemma rossbyExtraKernel_sqrt3_zero :
    rossbyExtraKernel (Real.sqrt 3) 0 = Real.pi / 2 := by
  rw [rossbyExtraKernel_apply]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (0 + Real.sqrt 3 * Real.sqrt 3) / (Real.sqrt 3 ^ 2 + 0 ^ 2) = 1 := by
    rw [← sq, hs3]; norm_num
  have h2 : (0 - Real.sqrt 3 * Real.sqrt 3) / (Real.sqrt 3 ^ 2 + 0 ^ 2) = -1 := by
    have : 0 - Real.sqrt 3 * Real.sqrt 3 = -(Real.sqrt 3 ^ 2) := by ring
    rw [this, hs3]; norm_num
  rw [h1, h2, Real.arctan_neg, Real.arctan_one]
  ring

private lemma rossbyExtraKernel_three_zero :
    rossbyExtraKernel 3 0 = Real.pi / 3 := by
  rw [rossbyExtraKernel_apply]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (0 + Real.sqrt 3 * 3) / (3 ^ 2 + 0 ^ 2) = (Real.sqrt 3)⁻¹ := by
    have : Real.sqrt 3 * (Real.sqrt 3 * Real.sqrt 3) = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
    calc
      (0 + Real.sqrt 3 * 3) / (3 ^ 2 + 0 ^ 2) = Real.sqrt 3 / 3 := by ring
      _ = Real.sqrt 3 / Real.sqrt 3 ^ 2 := by rw [hs3]
      _ = (Real.sqrt 3)⁻¹ := by rw [sq, div_self_mul_self']
  have h2 : (0 - Real.sqrt 3 * 3) / (3 ^ 2 + 0 ^ 2) = -((Real.sqrt 3)⁻¹) := by
    have : (0 - Real.sqrt 3 * 3) / (3 ^ 2 + 0 ^ 2) =
        -((0 + Real.sqrt 3 * 3) / (3 ^ 2 + 0 ^ 2)) := by ring
    rw [this, h1]
  rw [h1, h2, Real.arctan_neg, Real.arctan_inv_sqrt_three]
  ring

/-- $\Phi(P, Q)$ is linearly independent of $P$, $Q$, and $\Omega(P, Q)$ on $\mathbb{R}^2$. -/
theorem rossbyExtraKernel_linear_independent {a b c d : ℝ}
    (h : ∀ P Q : ℝ, a * P + b * Q + c * rossbyFreq P Q + d * rossbyExtraKernel P Q = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hb : b = 0 := by
    have h01 := h 0 1
    rw [rossbyFreq_zero_fst', rossbyExtraKernel_zero_fst'] at h01
    linarith
  have heq1 : a + (1 / 2) * c + (2 * Real.pi / 3) * d = 0 := by
    have h10 := h 1 0
    have hω10 : rossbyFreq 1 0 = 1 / 2 := by rw [rossbyFreq_apply]; norm_num
    rw [hb, hω10, rossbyExtraKernel_one_zero] at h10
    linarith
  have heq2 : Real.sqrt 3 * a + (3 * Real.sqrt 3 / 4) * c + (Real.pi / 2) * d = 0 := by
    have hs0 := h (Real.sqrt 3) 0
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hωs0 : rossbyFreq (Real.sqrt 3) 0 = 3 * Real.sqrt 3 / 4 := by
      rw [rossbyFreq_apply, hs3]; ring
    rw [hb, hωs0, rossbyExtraKernel_sqrt3_zero] at hs0
    linarith
  have heq3 : 3 * a + (27 / 10) * c + (Real.pi / 3) * d = 0 := by
    have h30 := h 3 0
    have hω30 : rossbyFreq 3 0 = 27 / 10 := by rw [rossbyFreq_apply]; norm_num
    rw [hb, hω30, rossbyExtraKernel_three_zero] at h30
    linarith
  have hc_rel : c = (25 * Real.pi / 18) * d := by linarith
  have ha_rel : a = -(49 * Real.pi / 36) * d := by linarith
  have hd_eq : ((36 - 23 * Real.sqrt 3) / 72) * Real.pi * d = 0 := by
    rw [ha_rel, hc_rel] at heq2
    linarith
  have hfac_ne : (36 - 23 * Real.sqrt 3) / 72 ≠ 0 := by
    intro h0
    have hsq : (23 * Real.sqrt 3) ^ 2 = 36 ^ 2 := by
      have : 23 * Real.sqrt 3 = 36 := by linarith
      rw [this]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hval : (23 * Real.sqrt 3) ^ 2 = 1587 := by
      calc
        (23 * Real.sqrt 3) ^ 2 = 529 * Real.sqrt 3 ^ 2 := by ring
        _ = 1587 := by rw [hs3]; norm_num
    linarith
  have hd : d = 0 := by
    have h1 := mul_eq_zero.1 hd_eq
    rcases h1 with h12 | hd0
    · exact absurd (mul_eq_zero.1 h12 |>.resolve_left hfac_ne) Real.pi_ne_zero
    · exact hd0
  exact ⟨by rw [ha_rel, hd]; ring, hb, by rw [hc_rel, hd]; ring, hd⟩

/-- $\varphi(p, q)$ is linearly independent of $p$, $q$, and $\omega_{\mathrm{Pade}}(p, q)$ on
$\mathbb{R}^2$ for any nonzero parameters $f, \beta, A, c$. -/
theorem mhdExtraKernel_linear_independent {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) {a b c₀ d : ℝ}
    (h : ∀ p q : ℝ,
      a * p + b * q + c₀ * padeSlowFreq f β A c p q + d * mhdExtraKernel f β A c p q = 0) :
    a = 0 ∧ b = 0 ∧ c₀ = 0 ∧ d = 0 := by
  have hm_ne : magRossbyRadius f β A c ≠ 0 := magRossbyRadius_ne_zero hf hβ hA hc
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hs_ne : Real.sqrt (anisotropyRatio A c) ≠ 0 := (Real.sqrt_pos.2 hα_pos).ne'
  have hms_ne : magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) ≠ 0 :=
    mul_ne_zero hm_ne hs_ne
  let a' : ℝ := a / (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c))
  let b' : ℝ := b / magRossbyRadius f β A c
  let c' : ℝ := c₀ * (A ^ 2 /
    (β * magRossbyRadius f β A c ^ 3 * Real.sqrt (anisotropyRatio A c)))
  have h' : ∀ P Q : ℝ, a' * P + b' * Q + c' * rossbyFreq P Q + d * rossbyExtraKernel P Q = 0 := by
    intro P Q
    have hinst := h (P / (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c)))
      (Q / magRossbyRadius f β A c)
    rw [padeSlowFreq_rescale hf hβ hA hc, mhdExtraKernel_eq_rossbyExtraKernel hf hβ hA hc] at hinst
    have hP : magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) *
        (P / (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c))) = P :=
      mul_div_cancel₀ P hms_ne
    have hQ : magRossbyRadius f β A c * (Q / magRossbyRadius f β A c) = Q :=
      mul_div_cancel₀ Q hm_ne
    rw [hP, hQ] at hinst
    dsimp only [a', b', c']
    have ha_eq : a / (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c)) * P =
        a * (P / (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c))) := by ring
    have hb_eq : b / magRossbyRadius f β A c * Q = b * (Q / magRossbyRadius f β A c) := by ring
    have hc_eq : c₀ * (A ^ 2 / (β * magRossbyRadius f β A c ^ 3 *
        Real.sqrt (anisotropyRatio A c))) * rossbyFreq P Q =
        c₀ * ((A ^ 2 / (β * magRossbyRadius f β A c ^ 3 *
          Real.sqrt (anisotropyRatio A c))) * rossbyFreq P Q) := by ring
    rw [ha_eq, hb_eq, hc_eq]
    exact hinst
  obtain ⟨ha', hb', hc', hd⟩ := rossbyExtraKernel_linear_independent h'
  have hpref_ne : A ^ 2 / (β * magRossbyRadius f β A c ^ 3 * Real.sqrt (anisotropyRatio A c)) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hA)
      (mul_ne_zero (mul_ne_zero hβ (pow_ne_zero 3 hm_ne)) hs_ne)
  exact ⟨(div_eq_zero_iff.1 ha').resolve_right hms_ne,
    (div_eq_zero_iff.1 hb').resolve_right hm_ne,
    (mul_eq_zero.1 hc').resolve_right hpref_ne, hd⟩

end Papers.arxiv_2607_07654
