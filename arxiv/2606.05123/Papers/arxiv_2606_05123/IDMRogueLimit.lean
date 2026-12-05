module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coppini, Barbara Prinari, "Novel
   periodic solutions and rogue waves of the defocusing scalar and coupled Ablowitz-Ladik
   systems on a nonzero background", arXiv:2606.05123 (v1), https://arxiv.org/abs/2606.05123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05123.IDMCounterBreather
public import Papers.arxiv_2606_05123.IDMRogueWave

/-!
# Long-Wave Limit (`k → 0`) from Counter-Propagating IDM Breathers to Rational Rogue Waves

This module formalizes the `k → 0` long-wave limit taking the counter-propagating Akhmediev-type
breather solution (`idmCounterSol1`, `idmCounterSol2` at `ε = -1`) to the rational rogue-wave
solution (`idmRogueSol1`, `idmRogueSol2`) of the defocusing Integrable Discrete Manakov system
in `arXiv:2606.05123v1` (Section 3.2*, `paper.tex:1174-1191`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.tendsto_idmCounterF_div_sq`:
  `idmCounterF ρ₁ ρ₂ k₀ k (sig k) (-1) n t / k ^ 2 → idmRogueF ρ₁ ρ₂ sig₀ n t` as `k → 0`.
* `Papers.arxiv_2606_05123.tendsto_idmCounterG1_div_sq`, `tendsto_idmCounterG2_div_sq`:
  `idmCounterG1 / k ^ 2 → idmRogueG1` and `idmCounterG2 / k ^ 2 → idmRogueG2` as `k → 0`.
* `Papers.arxiv_2606_05123.tendsto_idmCounterSol1_rogue`, `tendsto_idmCounterSol2_rogue`:
  pointwise convergence of the physical counter-propagating breather fields at `ε = -1` to the
  coupled rational rogue wave as `k → 0`.

## Source correspondence

* `paper.tex:1174-1191`: `tendsto_idmCounterF_div_sq`,
  `tendsto_idmCounterG1_div_sq`, `tendsto_idmCounterG2_div_sq`,
  `tendsto_idmCounterSol1_rogue`, `tendsto_idmCounterSol2_rogue`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex Filter

private lemma tendsto_sin_div_self :
    Tendsto (fun k : ℝ ↦ Real.sin k / k) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using h

private lemma tendsto_exp_sub_one_div_complex {w : ℝ → ℂ} {L : ℂ}
    (hw : Tendsto (fun k : ℝ ↦ w k / (k : ℂ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L)) :
    Tendsto (fun k : ℝ ↦ (Complex.exp (w k) - 1) / (k : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L) := by
  have hw0 : Tendsto w (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have hk : Tendsto (fun k : ℝ ↦ (k : ℂ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul := hw.mul hk
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk_ne
    exact div_mul_cancel₀ (w k) (Complex.ofReal_ne_zero.mpr hk_ne)
  have hderiv : HasDerivAt Complex.exp 1 (0 : ℂ) := by
    simpa [Complex.exp_zero] using Complex.hasDerivAt_exp (0 : ℂ)
  have hslope : Tendsto (fun z : ℂ ↦ if z = 0 then (1 : ℂ) else (Complex.exp z - 1) / z)
      (nhds 0) (nhds 1) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    have hs := hderiv.tendsto_slope_zero
    rw [Metric.tendsto_nhdsWithin_nhds] at hs
    rcases hs ε hε with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    by_cases h0 : z = 0
    · simp [h0, hε]
    · simp only [h0, ↓reduceIte]
      have := hball (show z ∈ {(0 : ℂ)}ᶜ from h0) hz
      simpa [smul_eq_mul, div_eq_inv_mul] using this
  have hcomp := (hslope.comp hw0).mul hw
  rw [one_mul] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk_ne
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
  dsimp only [Function.comp_apply]
  by_cases h0 : w k = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    field_simp [h0, hkc]

private lemma tendsto_exp_sub_one_div_real {w : ℝ → ℝ} {L : ℝ}
    (hw : Tendsto (fun k : ℝ ↦ w k / k) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L)) :
    Tendsto (fun k : ℝ ↦ (Real.exp (w k) - 1) / k)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L) := by
  have hwC : Tendsto (fun k : ℝ ↦ (w k : ℂ) / (k : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (L : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto L).comp hw
    exact h.congr (fun k ↦ by simp only [Function.comp_apply, Complex.ofReal_div])
  have hc := tendsto_exp_sub_one_div_complex hwC
  have hre := (Complex.continuous_re.tendsto (L : ℂ)).comp hc
  rw [Complex.ofReal_re] at hre
  exact hre.congr (fun k ↦ by
    simp only [Function.comp_apply, ← Complex.ofReal_exp, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re])

private lemma eventually_sin_ne_zero :
    ∀ᶠ k : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, Real.sin k ≠ 0 := by
  have h := tendsto_sin_div_self.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h, self_mem_nhdsWithin] with k hpos _ h0
  rw [h0, zero_div] at hpos
  exact lt_irrefl 0 hpos

private lemma eventually_im_ne_zero {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hsig : Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀)) (him : sig₀.im ≠ 0) :
    ∀ᶠ k : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, (sig k).im ≠ 0 :=
  ((Complex.continuous_im.tendsto sig₀).comp hsig).eventually (isOpen_ne.mem_nhds him)

private lemma tendsto_sigmaR_div (t : ℝ) {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hsig : Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀)) :
    Tendsto (fun k : ℝ ↦ idmCounterSigmaR k (sig k) * t / k)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (t * idmRogueSigmaR sig₀)) := by
  have h : Tendsto (fun k : ℝ ↦ 4 * (sig k).im * (Real.sin k / k) * t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (4 * sig₀.im * 1 * t)) :=
    (((tendsto_const_nhds.mul ((Complex.continuous_im.tendsto sig₀).comp hsig)).mul
      tendsto_sin_div_self).mul tendsto_const_nhds)
  refine (h.congr' ?_).trans (by rw [idmRogueSigmaR_apply]; ring_nf; exact tendsto_id)
  filter_upwards [self_mem_nhdsWithin] with k _
  rw [idmCounterSigmaR_apply]; ring

private lemma tendsto_phase_div (n : ℤ) (t : ℝ) {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hsig : Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀)) :
    Tendsto (fun k : ℝ ↦ (2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t) / k)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * (n : ℝ) + t * idmRogueSigmaI sig₀)) := by
  have h : Tendsto (fun k : ℝ ↦ 2 * (n : ℝ) + (-4 * (sig k).re) * (Real.sin k / k) * t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * (n : ℝ) + (-4 * sig₀.re) * 1 * t)) :=
    tendsto_const_nhds.add
      (((tendsto_const_nhds.mul ((Complex.continuous_re.tendsto sig₀).comp hsig)).mul
        tendsto_sin_div_self).mul tendsto_const_nhds)
  refine (h.congr' ?_).trans (by rw [idmRogueSigmaI_apply]; ring_nf; exact tendsto_id)
  filter_upwards [self_mem_nhdsWithin] with k hk_ne
  have hk0 : k ≠ 0 := hk_ne
  rw [idmCounterSigmaI_apply]; field_simp [hk0]

private lemma tendsto_one_sub_cos_div_sq {w : ℝ → ℝ} {L : ℝ}
    (hw : Tendsto (fun k : ℝ ↦ w k / k) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L)) :
    Tendsto (fun k : ℝ ↦ (1 - Real.cos (w k)) / k ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (L ^ 2 / 2)) := by
  have hw0 : Tendsto (fun k : ℝ ↦ w k / 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have hk : Tendsto (fun k : ℝ ↦ k / 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      simpa using ((continuous_id.div_const 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hmul := hw.mul hk
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk_ne
    have hk0 : k ≠ 0 := hk_ne
    field_simp [hk0]
  have hsin_slope : Tendsto (fun u : ℝ ↦ if u = 0 then (1 : ℝ) else Real.sin u / u)
      (nhds 0) (nhds 1) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    have hs := tendsto_sin_div_self
    rw [Metric.tendsto_nhdsWithin_nhds] at hs
    rcases hs ε hε with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    by_cases h0 : u = 0
    · simp [h0, hε]
    · simp only [h0, ↓reduceIte]
      exact hball (show u ∈ {(0 : ℝ)}ᶜ from h0) hu
  have hsin_div : Tendsto (fun k : ℝ ↦ Real.sin (w k / 2) / k)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (L / 2)) := by
    have hcomp := (hsin_slope.comp hw0).mul (hw.div_const 2)
    rw [one_mul] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk_ne
    have hk0 : k ≠ 0 := hk_ne
    dsimp only [Function.comp_apply]
    by_cases h0 : w k / 2 = 0
    · have hwz : w k = 0 := by linarith
      simp [hwz]
    · have hwk : w k ≠ 0 := fun hz ↦ h0 (by rw [hz, zero_div])
      simp only [h0, ↓reduceIte]
      field_simp [hwk, hk0]
  have hsq : Tendsto (fun k : ℝ ↦ 2 * (Real.sin (w k / 2) / k) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * (L / 2) ^ 2)) :=
    tendsto_const_nhds.mul (hsin_div.pow 2)
  refine (hsq.congr' ?_).trans (by ring_nf; exact tendsto_id)
  filter_upwards [self_mem_nhdsWithin] with k hk_ne
  have hk0 : k ≠ 0 := hk_ne
  have hcos : 1 - Real.cos (w k) = 2 * Real.sin (w k / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (w k / 2)
    rw [show 2 * (w k / 2) = w k by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (w k / 2)]
  rw [hcos]; field_simp [hk0]

/-- Exact `k → 0` scaling limit `f_n(t; ε = -1) / k² → f̃_n(t)` (`paper.tex:1174-1190`). -/
theorem tendsto_idmCounterF_div_sq {ρ₁ ρ₂ k₀ : ℝ} {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀)) (him : sig₀.im ≠ 0)
    (hP4 : ∀ᶠ k : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, idmQuarticPoly ρ₁ ρ₂ k₀ k (sig k) = 0)
    (n : ℤ) (t : ℝ) :
    Tendsto (fun k : ℝ ↦ idmCounterF ρ₁ ρ₂ k₀ k (sig k) (-1) n t / k ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueF ρ₁ ρ₂ sig₀ n t)) := by
  have hYdiv := tendsto_sigmaR_div t hsig
  have hXdiv := tendsto_phase_div n t hsig
  have hY0 : Tendsto (fun k : ℝ ↦ idmCounterSigmaR k (sig k) * t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have hk : Tendsto (fun k : ℝ ↦ k) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
      (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul := hYdiv.mul hk
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk_ne
    exact div_mul_cancel₀ _ hk_ne
  have heY1 : Tendsto (fun k : ℝ ↦ Real.exp (idmCounterSigmaR k (sig k) * t))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hY0
    rw [Real.exp_zero] at h
    exact h
  have he2Y1 : Tendsto (fun k : ℝ ↦ Real.exp (2 * idmCounterSigmaR k (sig k) * t))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h2Y0 : Tendsto (fun k : ℝ ↦ 2 * idmCounterSigmaR k (sig k) * t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      simpa [mul_assoc, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hY0
    have h := (Real.continuous_exp.tendsto 0).comp h2Y0
    rw [Real.exp_zero] at h
    exact h
  have hterm1 : Tendsto (fun k : ℝ ↦ ((Real.exp (idmCounterSigmaR k (sig k) * t) - 1) / k) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((t * idmRogueSigmaR sig₀) ^ 2)) :=
    (tendsto_exp_sub_one_div_real hYdiv).pow 2
  have hterm2 : Tendsto (fun k : ℝ ↦ 2 * Real.exp (idmCounterSigmaR k (sig k) * t) *
        ((1 - Real.cos (2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t)) / k ^ 2))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (2 * 1 * ((2 * (n : ℝ) + t * idmRogueSigmaI sig₀) ^ 2 / 2))) :=
    (tendsto_const_nhds.mul heY1).mul (tendsto_one_sub_cos_div_sq hXdiv)
  have hterm3 : Tendsto (fun k : ℝ ↦
        ((idmCounterGammaS ρ₁ ρ₂ k (sig k) - 1) / k ^ 2) *
          Real.exp (2 * idmCounterSigmaR k (sig k) * t))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueGamma ρ₁ ρ₂ sig₀ * 1)) :=
    (tendsto_idmCounterGammaS_sub_one_div_sq ρ₁ ρ₂ hsig him).mul he2Y1
  have hsum := (hterm3.add hterm2).add hterm1
  have hlim : idmRogueGamma ρ₁ ρ₂ sig₀ * 1 +
      2 * 1 * ((2 * (n : ℝ) + t * idmRogueSigmaI sig₀) ^ 2 / 2) +
      (t * idmRogueSigmaR sig₀) ^ 2 = idmRogueF ρ₁ ρ₂ sig₀ n t := by
    rw [idmRogueF_apply]; ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [hP4, eventually_sin_ne_zero, eventually_im_ne_zero hsig him,
    self_mem_nhdsWithin] with k hkP hsk hkim hk_ne
  have hk0 : k ≠ 0 := hk_ne
  have hgam : idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k (sig k))
      (idmCounterB ρ₁ ρ₂ k₀ k (sig k)) = idmCounterGammaS ρ₁ ρ₂ k (sig k) :=
    idmCounterGamma_eq_idmCounterGammaS hR hρ hc0 hsk hkim hkP
  have hexp2 : Real.exp (2 * idmCounterSigmaR k (sig k) * t) =
      Real.exp (idmCounterSigmaR k (sig k) * t) ^ 2 := by
    rw [show 2 * idmCounterSigmaR k (sig k) * t =
      idmCounterSigmaR k (sig k) * t + idmCounterSigmaR k (sig k) * t by ring,
      Real.exp_add, sq]
  rw [idmCounterF_apply, hgam]
  have hid : 1 + 2 * (-1) * Real.exp (idmCounterSigmaR k (sig k) * t) *
        Real.cos (2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t) +
      (-1) ^ 2 * idmCounterGammaS ρ₁ ρ₂ k (sig k) *
        Real.exp (2 * idmCounterSigmaR k (sig k) * t) =
      (idmCounterGammaS ρ₁ ρ₂ k (sig k) - 1) * Real.exp (2 * idmCounterSigmaR k (sig k) * t) +
      2 * Real.exp (idmCounterSigmaR k (sig k) * t) *
        (1 - Real.cos (2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t)) +
      (Real.exp (idmCounterSigmaR k (sig k) * t) - 1) ^ 2 := by
    rw [hexp2]; ring
  rw [hid]; field_simp [hk0]

/-- Exact `k → 0` scaling limit `g_n^{(1)}(t; ε = -1) / k² → g̃_n^{(1)}(t)`
(`paper.tex:1174-1190`). -/
theorem tendsto_idmCounterG1_div_sq {ρ₁ ρ₂ k₀ : ℝ} {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀)) (him : sig₀.im ≠ 0)
    (hP4 : ∀ᶠ k : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, idmQuarticPoly ρ₁ ρ₂ k₀ k (sig k) = 0)
    (n : ℤ) (t : ℝ) :
    Tendsto (fun k : ℝ ↦ idmCounterG1 ρ₁ ρ₂ k₀ k (sig k) (-1) n t / (k : ℂ) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueG1 ρ₁ ρ₂ k₀ sig₀ n t)) := by
  let a_fn : ℝ → ℂ := fun k ↦ idmCounterA ρ₁ ρ₂ k₀ k (sig k)
  let ac_fn : ℝ → ℂ := fun k ↦ starRingEnd ℂ (a_fn k)
  let α_fn : ℝ → ℂ := fun k ↦ a_fn k - 1
  let αc_fn : ℝ → ℂ := fun k ↦ starRingEnd ℂ (α_fn k)
  let wP : ℝ → ℂ := fun k ↦ ((idmCounterSigmaR k (sig k) * t : ℝ) : ℂ) +
    I * ((2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t : ℝ) : ℂ)
  let wM : ℝ → ℂ := fun k ↦ ((idmCounterSigmaR k (sig k) * t : ℝ) : ℂ) -
    I * ((2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t : ℝ) : ℂ)
  let Z : ℂ := ((t * idmRogueSigmaR sig₀ : ℝ) : ℂ) +
    I * ((2 * (n : ℝ) + t * idmRogueSigmaI sig₀ : ℝ) : ℂ)
  let Zc : ℂ := ((t * idmRogueSigmaR sig₀ : ℝ) : ℂ) -
    I * ((2 * (n : ℝ) + t * idmRogueSigmaI sig₀ : ℝ) : ℂ)
  have hYdiv : Tendsto (fun k : ℝ ↦ ((idmCounterSigmaR k (sig k) * t : ℝ) : ℂ) / (k : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((t * idmRogueSigmaR sig₀ : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp (tendsto_sigmaR_div t hsig)).congr
      (fun k ↦ by simp only [Function.comp_apply, Complex.ofReal_div])
  have hXdiv : Tendsto (fun k : ℝ ↦
        ((2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t : ℝ) : ℂ) / (k : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((2 * (n : ℝ) + t * idmRogueSigmaI sig₀ : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp (tendsto_phase_div n t hsig)).congr
      (fun k ↦ by simp only [Function.comp_apply, Complex.ofReal_div])
  have hwPdiv : Tendsto (fun k : ℝ ↦ wP k / (k : ℂ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds Z) := by
    have h := hYdiv.add (tendsto_const_nhds (x := I).mul hXdiv)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk_ne
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
    dsimp only [wP]; field_simp [hkc]
  have hwMdiv : Tendsto (fun k : ℝ ↦ wM k / (k : ℂ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds Zc) := by
    have h := hYdiv.sub (tendsto_const_nhds (x := I).mul hXdiv)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk_ne
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
    dsimp only [wM]; field_simp [hkc]
  have hEPdiv := tendsto_exp_sub_one_div_complex hwPdiv
  have hEMdiv := tendsto_exp_sub_one_div_complex hwMdiv
  have hk0c : Tendsto (fun k : ℝ ↦ (k : ℂ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hEP1 : Tendsto (fun k : ℝ ↦ Complex.exp (wP k)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h := (hEPdiv.mul hk0c).add (tendsto_const_nhds (x := (1 : ℂ)))
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk_ne
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
    rw [div_mul_cancel₀ _ hkc]; ring
  have hEM1 : Tendsto (fun k : ℝ ↦ Complex.exp (wM k)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h := (hEMdiv.mul hk0c).add (tendsto_const_nhds (x := (1 : ℂ)))
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk_ne
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
    rw [div_mul_cancel₀ _ hkc]; ring
  have hαdiv : Tendsto (fun k : ℝ ↦ α_fn k / (k : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueA ρ₁ ρ₂ k₀ sig₀)) :=
    tendsto_idmCounterA_sub_one_div ρ₁ ρ₂ k₀ hsig him
  have hαcdiv : Tendsto (fun k : ℝ ↦ αc_fn k / (k : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig₀))) := by
    have h := (Complex.continuous_conj.tendsto _).comp hαdiv
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k _
    dsimp only [Function.comp_apply, αc_fn]
    rw [map_div₀, Complex.conj_ofReal]
  have hα0 : Tendsto α_fn (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have h := hαdiv.mul hk0c
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk_ne
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hk_ne)
  have ha1 : Tendsto a_fn (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h := hα0.add (tendsto_const_nhds (x := (1 : ℂ)))
    rw [zero_add] at h
    exact h.congr (fun k ↦ by dsimp only [α_fn]; ring)
  have hac1 : Tendsto ac_fn (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h := (Complex.continuous_conj.tendsto 1).comp ha1
    rw [map_one] at h
    exact h
  have hgamdiv : Tendsto
      (fun k : ℝ ↦ ((idmCounterGammaS ρ₁ ρ₂ k (sig k) - 1 : ℝ) : ℂ) / (k : ℂ) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueGamma ρ₁ ρ₂ sig₀ : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_idmCounterGammaS_sub_one_div_sq ρ₁ ρ₂ hsig him)).congr
      (fun k ↦ by simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_pow])
  have hnum_lim : Tendsto (fun k : ℝ ↦
      ((Complex.exp (wP k) - 1) / (k : ℂ)) * ((Complex.exp (wM k) - 1) / (k : ℂ)) +
      (((idmCounterGammaS ρ₁ ρ₂ k (sig k) - 1 : ℝ) : ℂ) / (k : ℂ) ^ 2) *
        (Complex.exp (wP k) * Complex.exp (wM k)) +
      (α_fn k / (k : ℂ)) * Complex.exp (wP k) * ((Complex.exp (wM k) - 1) / (k : ℂ)) +
      α_fn k * (((idmCounterGammaS ρ₁ ρ₂ k (sig k) - 1 : ℝ) : ℂ) / (k : ℂ) ^ 2) *
        (Complex.exp (wP k) * Complex.exp (wM k)) -
      (αc_fn k / (k : ℂ)) * ((Complex.exp (wP k) - 1) / (k : ℂ)) -
      (α_fn k / (k : ℂ)) * (αc_fn k / (k : ℂ)) * Complex.exp (wP k))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (Z * Zc + (idmRogueGamma ρ₁ ρ₂ sig₀ : ℂ) * (1 * 1) +
        idmRogueA ρ₁ ρ₂ k₀ sig₀ * 1 * Zc + 0 * (idmRogueGamma ρ₁ ρ₂ sig₀ : ℂ) * (1 * 1) -
        starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig₀) * Z -
        idmRogueA ρ₁ ρ₂ k₀ sig₀ * starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig₀) * 1)) :=
    (((((hEPdiv.mul hEMdiv).add (hgamdiv.mul (hEP1.mul hEM1))).add
      ((hαdiv.mul hEP1).mul hEMdiv)).add
      ((hα0.mul hgamdiv).mul (hEP1.mul hEM1))).sub
      (hαcdiv.mul hEPdiv)).sub
      ((hαdiv.mul hαcdiv).mul hEP1)
  have hdiv := hnum_lim.div hac1 one_ne_zero
  have hlim_eq : (Z * Zc + (idmRogueGamma ρ₁ ρ₂ sig₀ : ℂ) * (1 * 1) +
        idmRogueA ρ₁ ρ₂ k₀ sig₀ * 1 * Zc + 0 * (idmRogueGamma ρ₁ ρ₂ sig₀ : ℂ) * (1 * 1) -
        starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig₀) * Z -
        idmRogueA ρ₁ ρ₂ k₀ sig₀ * starRingEnd ℂ (idmRogueA ρ₁ ρ₂ k₀ sig₀) * 1) / 1 =
      idmRogueG1 ρ₁ ρ₂ k₀ sig₀ n t := by
    rw [idmRogueG1_apply]; dsimp only [Z, Zc]; push_cast; ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hP4, eventually_sin_ne_zero, eventually_im_ne_zero hsig him,
    self_mem_nhdsWithin] with k hkP hsk hkim hk_ne
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
  have ha_ne : a_fn k ≠ 0 := idmCounterA_ne_zero ρ₁ ρ₂ k₀ k hkim
  have hac_ne : ac_fn k ≠ 0 := star_ne_zero.mpr ha_ne
  have hgam : idmCounterGamma ρ₁ ρ₂ k (a_fn k) (idmCounterB ρ₁ ρ₂ k₀ k (sig k)) =
      idmCounterGammaS ρ₁ ρ₂ k (sig k) :=
    idmCounterGamma_eq_idmCounterGammaS hR hρ hc0 hsk hkim hkP
  have hEEc : Complex.exp (wP k) * Complex.exp (wM k) =
      (Real.exp (2 * idmCounterSigmaR k (sig k) * t) : ℂ) := by
    rw [← Complex.exp_add]
    have hadd : wP k + wM k = ((2 * idmCounterSigmaR k (sig k) * t : ℝ) : ℂ) := by
      dsimp only [wP, wM]; push_cast; ring
    rw [hadd, Complex.ofReal_exp]
  have hEP_eq : Complex.exp (wP k) = (Real.exp (idmCounterSigmaR k (sig k) * t) : ℂ) *
      Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t : ℝ) : ℂ)) := by
    dsimp only [wP]; rw [Complex.exp_add, Complex.ofReal_exp]
  have hEM_eq : Complex.exp (wM k) = (Real.exp (idmCounterSigmaR k (sig k) * t) : ℂ) *
      Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t : ℝ) : ℂ)) := by
    dsimp only [wM]; rw [sub_eq_add_neg, ← neg_mul, Complex.exp_add, Complex.ofReal_exp]
  have ha_eq : a_fn k = 1 + α_fn k := by dsimp only [α_fn]; ring
  have hac_eq : ac_fn k = 1 + αc_fn k := by
    dsimp only [ac_fn, αc_fn, α_fn]; rw [map_sub, map_one]; ring
  rw [idmCounterG1_apply]
  have hcast : ((-1 : ℝ) : ℂ) = (-1 : ℂ) := by norm_num
  rw [hcast]
  change _ / ac_fn k = (1 + (-1 : ℂ) * (Real.exp (idmCounterSigmaR k (sig k) * t) : ℂ) *
      (a_fn k * Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t : ℝ) : ℂ)) +
        (ac_fn k)⁻¹ *
          Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t : ℝ) : ℂ))) +
      (-1 : ℂ) ^ 2 * (a_fn k / ac_fn k) *
        (idmCounterGamma ρ₁ ρ₂ k (a_fn k) (idmCounterB ρ₁ ρ₂ k₀ k (sig k)) : ℂ) *
        (Real.exp (2 * idmCounterSigmaR k (sig k) * t) : ℂ)) / (k : ℂ) ^ 2
  dsimp only
  rw [hgam, ← hEEc, show (-1 : ℂ) * (Real.exp (idmCounterSigmaR k (sig k) * t) : ℂ) *
        (a_fn k * Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t : ℝ) : ℂ)) +
          (ac_fn k)⁻¹ *
            Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k (sig k) * t : ℝ) : ℂ))) =
        -(a_fn k * Complex.exp (wP k) + (ac_fn k)⁻¹ * Complex.exp (wM k)) by
      rw [hEP_eq, hEM_eq]; ring]
  field_simp [hkc, hac_ne]
  rw [ha_eq, hac_eq]; push_cast; ring

/-- Exact `k → 0` scaling limit `g_n^{(2)}(t; ε = -1) / k² → g̃_n^{(2)}(t)`
(`paper.tex:1174-1190`). -/
theorem tendsto_idmCounterG2_div_sq {ρ₁ ρ₂ k₀ : ℝ} {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀)) (him : sig₀.im ≠ 0)
    (hP4 : ∀ᶠ k : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, idmQuarticPoly ρ₁ ρ₂ k₀ k (sig k) = 0)
    (n : ℤ) (t : ℝ) :
    Tendsto (fun k : ℝ ↦ idmCounterG2 ρ₁ ρ₂ k₀ k (sig k) (-1) n t / (k : ℂ) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueG2 ρ₁ ρ₂ k₀ sig₀ n t)) := by
  have h1 := tendsto_idmCounterG1_div_sq (ρ₁ := ρ₂) (ρ₂ := ρ₁) (k₀ := -k₀)
    (by rwa [idmR0_comm]) (by linarith) (by simpa using hc0) hsig him
    (by filter_upwards [hP4] with k hk; rwa [idmQuarticPoly_swap]) n t
  have hG2_eq : idmRogueG1 ρ₂ ρ₁ (-k₀) sig₀ n t = idmRogueG2 ρ₁ ρ₂ k₀ sig₀ n t := by
    rw [idmRogueG2_eq_idmRogueG1_neg, idmRogueG1_apply, idmRogueG1_apply,
      idmRogueGamma_apply, idmRogueGamma_apply, idmRogueA_apply, idmRogueA_apply,
      idmR0_comm ρ₂ ρ₁]
  rw [hG2_eq] at h1
  refine h1.congr' ?_
  filter_upwards with k
  rw [idmCounterG2_eq_idmCounterG1_swap]

/-- Pointwise convergence `q_n^{(1)}(t; k, ε = -1) → q̃_n^{(1)}(t)` as `k → 0`
(`paper.tex:1174-1190`). -/
theorem tendsto_idmCounterSol1_rogue {ρ₁ ρ₂ k₀ : ℝ} {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀)) (him : sig₀.im ≠ 0)
    (hP4 : ∀ᶠ k : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, idmQuarticPoly ρ₁ ρ₂ k₀ k (sig k) = 0)
    (n : ℤ) (t : ℝ) (hf₀ : idmRogueF ρ₁ ρ₂ sig₀ n t ≠ 0) :
    Tendsto (fun k : ℝ ↦ idmCounterSol1 ρ₁ ρ₂ k₀ k (sig k) (-1) n t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueSol1 ρ₁ ρ₂ k₀ sig₀ n t)) := by
  have hF : Tendsto (fun k : ℝ ↦ ((idmCounterF ρ₁ ρ₂ k₀ k (sig k) (-1) n t / k ^ 2 : ℝ) : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueF ρ₁ ρ₂ sig₀ n t : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_idmCounterF_div_sq hR hρ hc0 hsig him hP4 n t)
  have hG := tendsto_idmCounterG1_div_sq hR hρ hc0 hsig him hP4 n t
  have hq := (tendsto_const_nhds (x := (ρ₁ : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (n : ℂ) +
      (idmVectorDispersion ρ₁ ρ₂ k₀ : ℂ) * (t : ℂ))))).mul
      (hG.div hF (Complex.ofReal_ne_zero.mpr hf₀))
  rw [← idmVectorAnsatz_apply, ← idmRogueSol1_apply] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk_ne
  have hkc : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk_ne)
  rw [idmCounterSol1_apply, idmVectorAnsatz_apply, Pi.div_apply, Complex.ofReal_div,
    Complex.ofReal_pow, div_div_div_cancel_right₀ hkc]

/-- Pointwise convergence `q_n^{(2)}(t; k, ε = -1) → q̃_n^{(2)}(t)` as `k → 0`
(`paper.tex:1174-1190`). -/
theorem tendsto_idmCounterSol2_rogue {ρ₁ ρ₂ k₀ : ℝ} {sig : ℝ → ℂ} {sig₀ : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsig : Tendsto sig (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds sig₀)) (him : sig₀.im ≠ 0)
    (hP4 : ∀ᶠ k : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, idmQuarticPoly ρ₁ ρ₂ k₀ k (sig k) = 0)
    (n : ℤ) (t : ℝ) (hf₀ : idmRogueF ρ₁ ρ₂ sig₀ n t ≠ 0) :
    Tendsto (fun k : ℝ ↦ idmCounterSol2 ρ₁ ρ₂ k₀ k (sig k) (-1) n t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueSol2 ρ₁ ρ₂ k₀ sig₀ n t)) := by
  have hF : Tendsto (fun k : ℝ ↦ ((idmCounterF ρ₁ ρ₂ k₀ k (sig k) (-1) n t / k ^ 2 : ℝ) : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (idmRogueF ρ₁ ρ₂ sig₀ n t : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_idmCounterF_div_sq hR hρ hc0 hsig him hP4 n t)
  have hG := tendsto_idmCounterG2_div_sq hR hρ hc0 hsig him hP4 n t
  have hq := (tendsto_const_nhds (x := (ρ₂ : ℂ) * Complex.exp (I * (((-k₀ : ℝ) : ℂ) * (n : ℂ) +
      (idmVectorDispersion ρ₁ ρ₂ (-k₀) : ℂ) * (t : ℂ))))).mul
      (hG.div hF (Complex.ofReal_ne_zero.mpr hf₀))
  rw [← idmVectorAnsatz_apply, ← idmRogueSol2_apply] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk_ne
  have hkc : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk_ne)
  rw [idmCounterSol2_apply, idmVectorAnsatz_apply, Pi.div_apply, Complex.ofReal_div,
    Complex.ofReal_pow, div_div_div_cancel_right₀ hkc]

end Papers.arxiv_2606_05123

end
