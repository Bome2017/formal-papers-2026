module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.FrequencyIntegrability

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Lower Half-Plane Residues and Rectangular Contour Theorem

Computes the residues of `freqIntegrandD` at $-i a_1$ (`res0`) and the Matsubara poles
(`res1`, `res2`), and proves the finite-box residue theorem `rect_residue_freqIntegrandD`
(`main.tex`, lines 1709–1748).
-/

namespace Papers.arxiv_2601_22140

open Complex Filter MeasureTheory Set
open scoped Real Topology

public section

/-- Positive Matsubara frequency $\omega_n = 2\pi(n + 1)/(\hbar\beta)$. -/
@[expose] noncomputable def matFreq (hb : ℝ) (n : ℕ) : ℂ :=
  ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / hb : ℝ) : ℂ)

/-- Definitional unfolding of `matFreq`. -/
theorem matFreq_def (hb : ℝ) (n : ℕ) :
    matFreq hb n = ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / hb : ℝ) : ℂ) := rfl

/-- Residue of `freqIntegrandD` at the physical lower half-plane pole $z_0 = -i a_1$. -/
@[expose] noncomputable def res0 (a₁ a₂ : ℂ) (hb ω : ℝ) : ℂ :=
  Complex.I * ((hb : ℂ) / 2) * (a₁ * (a₁ - Complex.I * (ω : ℂ)) /
      (a₁ + a₂ - Complex.I * (ω : ℂ))) *
    (Complex.cot ((hb : ℂ) / 2 * (a₁ - Complex.I * (ω : ℂ))) - Complex.cot ((hb : ℂ) / 2 * a₁))

/-- Definitional unfolding of `res0`. -/
theorem res0_def (a₁ a₂ : ℂ) (hb ω : ℝ) :
    res0 a₁ a₂ hb ω = Complex.I * ((hb : ℂ) / 2) *
      (a₁ * (a₁ - Complex.I * (ω : ℂ)) / (a₁ + a₂ - Complex.I * (ω : ℂ))) *
      (Complex.cot ((hb : ℂ) / 2 * (a₁ - Complex.I * (ω : ℂ))) -
        Complex.cot ((hb : ℂ) / 2 * a₁)) := rfl

/-- Residue of `freqIntegrandD` at the Matsubara pole $-i \omega_n$. -/
@[expose] noncomputable def res1 (a₁ a₂ : ℂ) (hb ω : ℝ) (n : ℕ) : ℂ :=
  let w := matFreq hb n
  Complex.I * (w * (w - Complex.I * (ω : ℂ)) / ((a₁ - w) * (a₂ - Complex.I * (ω : ℂ) + w)))

/-- Definitional unfolding of `res1`. -/
theorem res1_def (a₁ a₂ : ℂ) (hb ω : ℝ) (n : ℕ) :
    res1 a₁ a₂ hb ω n = Complex.I * (matFreq hb n * (matFreq hb n - Complex.I * (ω : ℂ)) /
      ((a₁ - matFreq hb n) * (a₂ - Complex.I * (ω : ℂ) + matFreq hb n))) := rfl

/-- Residue of `freqIntegrandD` at the shifted Matsubara pole $\omega - i \omega_n$. -/
@[expose] noncomputable def res2 (a₁ a₂ : ℂ) (hb ω : ℝ) (n : ℕ) : ℂ :=
  let w := matFreq hb n
  (-Complex.I) * (w * (Complex.I * (ω : ℂ) + w) / ((a₂ + w) * (a₁ - Complex.I * (ω : ℂ) - w)))

/-- Definitional unfolding of `res2`. -/
theorem res2_def (a₁ a₂ : ℂ) (hb ω : ℝ) (n : ℕ) :
    res2 a₁ a₂ hb ω n = (-Complex.I) * (matFreq hb n * (Complex.I * (ω : ℂ) + matFreq hb n) /
      ((a₂ + matFreq hb n) * (a₁ - Complex.I * (ω : ℂ) - matFreq hb n))) := rfl

/-- Sum of residues of `freqIntegrandD` inside the lower half-plane box of height $R_N$. -/
@[expose] noncomputable def rectResSum (a₁ a₂ : ℂ) (hb ω : ℝ) (N : ℕ) : ℂ :=
  res0 a₁ a₂ hb ω + ∑ n ∈ Finset.range N, res1 a₁ a₂ hb ω n +
    ∑ n ∈ Finset.range N, res2 a₁ a₂ hb ω n

/-- Definitional unfolding of `rectResSum`. -/
theorem rectResSum_def (a₁ a₂ : ℂ) (hb ω : ℝ) (N : ℕ) :
    rectResSum a₁ a₂ hb ω N = res0 a₁ a₂ hb ω +
      ∑ n ∈ Finset.range N, res1 a₁ a₂ hb ω n + ∑ n ∈ Finset.range N, res2 a₁ a₂ hb ω n := rfl

/-- Oriented counterclockwise boundary integral of `F` around $[a, b] \times [c, d]$. -/
@[expose] noncomputable def rectIntegral (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F ((x : ℂ) + (c : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, F ((x : ℂ) + (d : ℂ) * Complex.I)) +
    Complex.I * (∫ y : ℝ in c..d, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I * (∫ y : ℝ in c..d, F ((a : ℂ) + (y : ℂ) * Complex.I))

/-- Definitional unfolding of `rectIntegral`. -/
theorem rectIntegral_def (F : ℂ → ℂ) (a b c d : ℝ) :
    rectIntegral F a b c d = (∫ x : ℝ in a..b, F ((x : ℂ) + (c : ℂ) * Complex.I)) -
      (∫ x : ℝ in a..b, F ((x : ℂ) + (d : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in c..d, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in c..d, F ((a : ℂ) + (y : ℂ) * Complex.I)) := rfl

private lemma sinh_eq_zero_iff_int {z : ℂ} :
    Complex.sinh z = 0 ↔ ∃ k : ℤ, z = (k : ℂ) * Real.pi * Complex.I := by
  refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp (by rw [Complex.sin_mul_I, hz, zero_mul])
    exact ⟨-k, by simpa [mul_assoc, Complex.I_mul_I] using congrArg (· * (-Complex.I)) hk⟩
  · rw [hk, Complex.sinh_mul_I, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero, zero_mul]

private lemma sinh_freq_zero_iff {hb : ℝ} (hhb : 0 < hb) (z : ℂ) :
    Complex.sinh ((hb : ℂ) * z / 2) = 0 ↔
      ∃ k : ℤ, z = Complex.I * ((2 * Real.pi * (k : ℝ) / hb : ℝ) : ℂ) := by
  rw [sinh_eq_zero_iff_int]; refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · have h1 := congrArg (· * (2 / (hb : ℂ))) hk
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hhb.ne'] at h1 ⊢; linear_combination h1
  · rw [hk]; push_cast; field_simp [hhb.ne']

private lemma sinh_freq_ne_zero_of_re_ne_zero {hb : ℝ} (hhb : 0 < hb) {z : ℂ} (hz : z.re ≠ 0) :
    Complex.sinh ((hb : ℂ) * z / 2) ≠ 0 := fun h0 ↦ by
  rcases (sinh_freq_zero_iff hhb z).mp h0 with ⟨k, rfl⟩; exact hz (by simp)

private lemma analyticAt_freqD_of_ne {hb : ℝ} (hhb : 0 < hb) {z : ℂ} (hz : z ≠ 0)
    (hsh : Complex.sinh ((hb : ℂ) * z / 2) ≠ 0) :
    AnalyticAt ℂ (fun w ↦ freqD (hb : ℂ) w) z := by
  have harg : AnalyticAt ℂ (fun w ↦ (hb : ℂ) * w / 2) z := by fun_prop
  have hne : (hb : ℂ) * z / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hhb.ne') hz) two_ne_zero
  have hquot : AnalyticAt ℂ (fun w ↦
      ((hb : ℂ) * w / 2) * (Complex.cosh ((hb : ℂ) * w / 2) /
        Complex.sinh ((hb : ℂ) * w / 2))) z :=
    harg.mul (((Complex.differentiable_cosh.analyticAt _).comp harg).div
      ((Complex.differentiable_sinh.analyticAt _).comp harg) hsh)
  refine hquot.congr (Eventually.mono
    ((isOpen_ne.preimage (by fun_prop : Continuous fun w : ℂ ↦
      (hb : ℂ) * w / 2)).mem_nhds hne) fun w hw ↦ ?_)
  dsimp only; rw [freqD_def, Complex.mulCoth_of_ne_zero hw, Complex.coth_def]

private lemma continuousAt_freqD {hb : ℝ} (hhb : 0 < hb) {z : ℂ}
    (hsh : z ≠ 0 → Complex.sinh ((hb : ℂ) * z / 2) ≠ 0) :
    ContinuousAt (fun w ↦ freqD (hb : ℂ) w) z := by
  by_cases hz : z = 0
  · subst hz; exact Complex.continuousAt_mulCoth_zero.comp_of_eq
      (by fun_prop : ContinuousAt (fun w : ℂ ↦ (hb : ℂ) * w / 2) 0) (by simp)
  · exact (analyticAt_freqD_of_ne hhb hz (hsh hz)).continuousAt

private lemma tendsto_div_sub_residue {A B : ℂ → ℂ} {s : ℂ}
    (hA : AnalyticAt ℂ A s) (hB : AnalyticAt ℂ B s) (hBs : B s = 0) (hB' : deriv B s ≠ 0) :
    ∃ L : ℂ, Tendsto (fun z : ℂ ↦ A z / B z - (A s / deriv B s) / (z - s)) (𝓝[≠] s) (𝓝 L) := by
  let Q : ℂ → ℂ := fun z ↦ A z / dslope B s z
  have hQ : AnalyticAt ℂ Q s := hA.div (hB.dslope s) (by simp [hB'])
  have hQd : Tendsto (dslope Q s) (𝓝[≠] s) (𝓝 (deriv Q s)) := by
    simpa [dslope_same] using
      (continuousAt_dslope_same.mpr hQ.differentiableAt).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨deriv Q s, hQd.congr' ?_⟩
  have hne : ∀ᶠ z in 𝓝[≠] s, dslope B s z ≠ 0 :=
    ((continuousAt_dslope_same.mpr hB.differentiableAt).eventually_ne
      (by simpa using hB')).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hne] with z hzs hdne
  rw [Set.mem_compl_singleton_iff] at hzs
  have hBz : B z = (z - s) * dslope B s z := by
    simpa [smul_eq_mul, hBs, sub_zero] using (sub_smul_dslope B s z).symm
  rw [dslope_of_ne Q hzs, slope_def_field]; dsimp only [Q]
  rw [dslope_same, hBz]; field_simp [sub_ne_zero.mpr hzs, hdne]

private lemma coth_mul_I (u : ℂ) : Complex.coth (u * Complex.I) = -Complex.I * Complex.cot u := by
  rw [Complex.coth_def, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cot_eq_cos_div_sin]
  by_cases hs : Complex.sin u = 0
  · simp [hs]
  · field_simp [hs, Complex.I_ne_zero]; linear_combination Complex.cos u * Complex.I_sq

private lemma matFreq_re_pos {hb : ℝ} (hhb : 0 < hb) (n : ℕ) : 0 < (matFreq hb n).re := by
  rw [(by simp [matFreq] : (matFreq hb n).re = 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / hb)]; positivity

private noncomputable def rectPoleSum (a₁ a₂ : ℂ) (hb ω : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  res0 a₁ a₂ hb ω / (z - (-Complex.I * a₁)) +
    ∑ n ∈ Finset.range N, res1 a₁ a₂ hb ω n / (z - (-Complex.I * matFreq hb n)) +
    ∑ n ∈ Finset.range N, res2 a₁ a₂ hb ω n / (z - ((ω : ℂ) - Complex.I * matFreq hb n))

private lemma res_limit_z0 {a₁ a₂ : ℂ} {hb ω : ℝ} (hhb : 0 < hb) (ha₁ : 0 < a₁.re)
    (ha₂ : 0 < a₂.re) (hnc : ∀ k : ℕ+, (hb : ℂ) * a₁ ≠ 2 * Real.pi * (k : ℂ) ∧
      (hb : ℂ) * (a₁ - Complex.I * (ω : ℂ)) ≠ 2 * Real.pi * (k : ℂ)) :
    ∃ L : ℂ, Tendsto (fun z ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) z -
      res0 a₁ a₂ hb ω / (z - (-Complex.I * a₁))) (𝓝[≠] (-Complex.I * a₁)) (𝓝 L) := by
  let z₀ : ℂ := -Complex.I * a₁
  have hIz₀ : Complex.I * z₀ = a₁ := by dsimp [z₀]; ring_nf; simp only [Complex.I_sq]; ring
  have havoid {w u : ℂ} (hw : 0 < w.im) (hu : u = -Complex.I * w)
      (hnu : ∀ k : ℕ+, (hb : ℂ) * u ≠ 2 * Real.pi * (k : ℂ)) :
      Complex.sinh ((hb : ℂ) * w / 2) ≠ 0 := fun h0 ↦ by
    rcases (sinh_freq_zero_iff hhb w).mp h0 with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      have him : w.im = 2 * Real.pi * (m : ℝ) / hb := by simp [hm]
      by_contra h; push Not at h
      have hm_le : (m : ℝ) ≤ 0 := by exact_mod_cast h
      linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        Real.two_pi_pos.le hm_le) hhb.le]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, m = ((n + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
    refine hnu ⟨n + 1, Nat.succ_pos n⟩ ?_; rw [hu, hm, hn]; simp only [PNat.mk_coe]; push_cast
    field_simp [hhb.ne']; ring_nf; simp only [Complex.I_sq]; ring
  have hsh1 : Complex.sinh ((hb : ℂ) * z₀ / 2) ≠ 0 := by
    rw [← neg_ne_zero, ← Complex.sinh_neg, show -((hb : ℂ) * z₀ / 2) = (hb : ℂ) * (-z₀) / 2 by ring]
    exact havoid (by simp [z₀, ha₁])
      (by dsimp [z₀]; ring_nf; simp only [Complex.I_sq]; ring) (fun k ↦ (hnc k).1)
  have hsh2 : Complex.sinh ((hb : ℂ) * ((ω : ℂ) - z₀) / 2) ≠ 0 := havoid (by simp [z₀, ha₁])
    (by dsimp [z₀]; ring_nf; simp only [Complex.I_sq]; ring) (fun k ↦ (hnc k).2)
  have hden2 : a₂ - Complex.I * ((ω : ℂ) - z₀) ≠ 0 :=
    fun h ↦ by linarith [(by simpa [z₀] using congrArg Complex.re h : a₂.re + a₁.re = 0)]
  let A : ℂ → ℂ := fun z ↦
    (Complex.I * z * (((hb : ℂ) * ((ω : ℂ) - z) / 2) *
        (Complex.cosh ((hb : ℂ) * ((ω : ℂ) - z) / 2) /
          Complex.sinh ((hb : ℂ) * ((ω : ℂ) - z) / 2))) +
      Complex.I * ((ω : ℂ) - z) * (((hb : ℂ) * z / 2) *
        (Complex.cosh ((hb : ℂ) * z / 2) / Complex.sinh ((hb : ℂ) * z / 2)))) /
      (a₂ - Complex.I * ((ω : ℂ) - z))
  let B : ℂ → ℂ := fun z ↦ a₁ - Complex.I * z
  have hA : AnalyticAt ℂ A z₀ := AnalyticAt.div
    (((by fun_prop : AnalyticAt ℂ (fun z ↦ Complex.I * z) z₀).mul
      ((by fun_prop : AnalyticAt ℂ (fun z ↦ (hb : ℂ) * ((ω : ℂ) - z) / 2) z₀).mul
        (AnalyticAt.div (by fun_prop) (by fun_prop) hsh2))).add
      ((by fun_prop : AnalyticAt ℂ (fun z ↦ Complex.I * ((ω : ℂ) - z)) z₀).mul
        ((by fun_prop : AnalyticAt ℂ (fun z ↦ (hb : ℂ) * z / 2) z₀).mul
          (AnalyticAt.div (by fun_prop) (by fun_prop) hsh1)))) (by fun_prop) hden2
  have hB' : deriv B z₀ = -Complex.I :=
    ((hasDerivAt_const z₀ a₁).sub ((hasDerivAt_id z₀).const_mul Complex.I)).deriv.trans (by ring)
  obtain ⟨L, hL⟩ := tendsto_div_sub_residue hA (by dsimp only [B]; fun_prop)
    (show B z₀ = 0 by dsimp only [B]; rw [hIz₀, sub_self]) (by rw [hB']; simp)
  refine ⟨L, hL.congr' ?_⟩
  have hmem : ({0, (ω : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 z₀ :=
    (isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds
      (by rintro (h0 | h0) <;> exact ha₁.ne' (by simpa [z₀] using congrArg Complex.im h0))
  filter_upwards [nhdsWithin_le_nhds hmem] with z hz
  have hhbC : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhb.ne'
  have hfz : freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) z = A z / B z := by
    rw [freqIntegrandD_def, freqD_def, freqD_def,
      Complex.mulCoth_of_ne_zero (div_ne_zero (mul_ne_zero hhbC (fun h ↦ hz (Or.inl h)))
        two_ne_zero), Complex.mulCoth_of_ne_zero (div_ne_zero (mul_ne_zero hhbC
        (sub_ne_zero.mpr fun h ↦ hz (Or.inr h.symm))) two_ne_zero),
      Complex.coth_def, Complex.coth_def]
    dsimp only [A, B]; rw [div_div, mul_comm (a₂ - _)]
  have hc1 : Complex.cosh ((hb : ℂ) * z₀ / 2) / Complex.sinh ((hb : ℂ) * z₀ / 2) =
      Complex.I * Complex.cot ((hb : ℂ) / 2 * a₁) := by
    rw [← Complex.coth_def, show (hb : ℂ) * z₀ / 2 = -(((hb : ℂ) / 2 * a₁) * Complex.I) by
      dsimp [z₀]; ring, Complex.coth_neg, coth_mul_I]; ring
  have hc2 : Complex.cosh ((hb : ℂ) * ((ω : ℂ) - z₀) / 2) /
      Complex.sinh ((hb : ℂ) * ((ω : ℂ) - z₀) / 2) =
      -Complex.I * Complex.cot ((hb : ℂ) / 2 * (a₁ - Complex.I * (ω : ℂ))) := by
    rw [← Complex.coth_def, show (hb : ℂ) * ((ω : ℂ) - z₀) / 2 =
      ((hb : ℂ) / 2 * (a₁ - Complex.I * (ω : ℂ))) * Complex.I by
        dsimp [z₀]; ring_nf; simp only [Complex.I_sq]; ring, coth_mul_I]
  have hd_eq : a₂ - Complex.I * ((ω : ℂ) - z₀) = a₁ + a₂ - Complex.I * (ω : ℂ) := by
    rw [mul_sub, hIz₀]; ring
  have hres : A z₀ / deriv B z₀ = res0 a₁ a₂ hb ω := by
    rw [hB']; dsimp only [A, res0]; rw [hc1, hc2, hd_eq]; dsimp [z₀]
    field_simp [show a₁ + a₂ - Complex.I * (ω : ℂ) ≠ 0 by simpa [hd_eq] using hden2]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hfz, hres]

private lemma tendsto_freqD_pole {P Q L : ℂ → ℂ} {hb : ℝ} {s l' : ℂ} (hhb : 0 < hb)
    (hP : AnalyticAt ℂ P s) (hQ : AnalyticAt ℂ Q s) (hQs : Q s ≠ 0) (hL : HasDerivAt L l' s)
    (hl' : l' ≠ 0) (hL_an : AnalyticAt ℂ L s) (hLs : L s ≠ 0)
    (hsh : Complex.sinh ((hb : ℂ) * L s / 2) = 0) :
    ∃ C, Tendsto (fun z ↦ (P z * freqD (hb : ℂ) (L z)) / Q z -
      (P s * L s / (l' * Q s)) / (z - s)) (𝓝[≠] s) (𝓝 C) := by
  let A : ℂ → ℂ := fun z ↦ P z * ((hb : ℂ) * L z / 2) * Complex.cosh ((hb : ℂ) * L z / 2) / Q z
  let B : ℂ → ℂ := fun z ↦ Complex.sinh ((hb : ℂ) * L z / 2)
  have hB' : deriv B s = ((hb : ℂ) / 2 * l') * Complex.cosh ((hb : ℂ) * L s / 2) := by
    have hd := (hasDerivAt_sinh _).comp s ((hL.const_mul (hb : ℂ)).div_const 2)
    rw [show B = Complex.sinh ∘ (fun z ↦ (hb : ℂ) * L z / 2) from rfl, hd.deriv]; ring
  have hch_ne : Complex.cosh ((hb : ℂ) * L s / 2) ≠ 0 := fun hc0 ↦ by
    have hpy := Complex.cosh_sq_sub_sinh_sq ((hb : ℂ) * L s / 2)
    rw [hc0, hsh] at hpy; norm_num at hpy
  have harg_an : AnalyticAt ℂ (fun z ↦ (hb : ℂ) * L z / 2) s :=
    ((analyticAt_const (v := (hb : ℂ))).mul hL_an).div analyticAt_const two_ne_zero
  have hhbC : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhb.ne'
  obtain ⟨C, hC⟩ := tendsto_div_sub_residue
    (((hP.mul harg_an).mul ((Complex.differentiable_cosh.analyticAt _).comp harg_an)).div hQ hQs)
    ((Complex.differentiable_sinh.analyticAt _).comp harg_an) hsh
    (by
      change deriv B s ≠ 0
      rw [hB']
      exact mul_ne_zero (mul_ne_zero (div_ne_zero hhbC two_ne_zero) hl') hch_ne)
  refine ⟨C, hC.congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hL_an.continuousAt.eventually_ne hLs)] with z hLz
  have hfz : (P z * freqD (hb : ℂ) (L z)) / Q z = A z / B z := by
    rw [freqD_def, Complex.mulCoth_of_ne_zero (div_ne_zero (mul_ne_zero hhbC hLz) two_ne_zero),
      Complex.coth_def]
    dsimp only [A, B]; ring
  have hres : A s / deriv B s = P s * L s / (l' * Q s) := by
    rw [hB']; dsimp only [A]
    field_simp [hQs, hl', hch_ne, hhbC]
  change A z / B z - (A s / deriv B s) / (z - s) = _
  rw [hfz, hres]

private lemma res_limit_m1 {a₁ a₂ : ℂ} {hb ω : ℝ} (hhb : 0 < hb) (ha₂ : 0 < a₂.re)
    (hω : ω ≠ 0) (hnc1 : ∀ k : ℕ+, (hb : ℂ) * a₁ ≠ 2 * Real.pi * (k : ℂ)) (k : ℕ) :
    ∃ L : ℂ, Tendsto (fun z ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) z -
      res1 a₁ a₂ hb ω k / (z - (-Complex.I * matFreq hb k)))
      (𝓝[≠] (-Complex.I * matFreq hb k)) (𝓝 L) := by
  let s : ℂ := -Complex.I * matFreq hb k
  have hs_im : s.im < 0 := by
    rw [(by simp [s] : s.im = -(matFreq hb k).re)]; linarith [matFreq_re_pos hhb k]
  have hIs : Complex.I * s = matFreq hb k := by dsimp [s]; ring_nf; simp only [Complex.I_sq]; ring
  have hden1 : a₁ - Complex.I * s ≠ 0 := fun h ↦ hnc1 ⟨k + 1, Nat.succ_pos k⟩ <| by
    rw [show a₁ = matFreq hb k by rw [← hIs]; linear_combination h]; dsimp [matFreq]; push_cast
    field_simp [hhb.ne']
  have hden2 : a₂ - Complex.I * ((ω : ℂ) - s) ≠ 0 := fun h ↦ by
    linarith [(by simpa [s] using congrArg Complex.re h : a₂.re + (matFreq hb k).re = 0),
      matFreq_re_pos hhb k]
  have hsh2 := sinh_freq_ne_zero_of_re_ne_zero hhb (z := (ω : ℂ) - s)
    (by rw [(by simp [s, matFreq] : ((ω : ℂ) - s).re = ω)]; exact hω)
  let Q : ℂ → ℂ := fun z ↦ (a₁ - Complex.I * z) * (a₂ - Complex.I * ((ω : ℂ) - z))
  let f_oth : ℂ → ℂ := fun z ↦ (Complex.I * z * freqD (hb : ℂ) ((ω : ℂ) - z)) / Q z
  have hQ_an : AnalyticAt ℂ Q s := by dsimp only [Q]; fun_prop
  have hf_oth : ContinuousAt f_oth s := (AnalyticAt.div
    ((by fun_prop : AnalyticAt ℂ (fun z ↦ Complex.I * z) s).mul ((analyticAt_freqD_of_ne hhb
      (fun h ↦ by linarith [hs_im, (by simpa using congrArg Complex.im h : s.im = 0)])
      hsh2).comp_of_eq (by fun_prop) rfl))
    hQ_an (mul_ne_zero hden1 hden2)).continuousAt
  have hB1m : Complex.sinh ((hb : ℂ) * s / 2) = 0 := sinh_eq_zero_iff_int.mpr
    ⟨-((k + 1 : ℕ) : ℤ), by dsimp [s, matFreq]; push_cast; field_simp [hhb.ne']⟩
  obtain ⟨L₁, hL₁⟩ := tendsto_freqD_pole (P := fun z ↦ Complex.I * ((ω : ℂ) - z)) (Q := Q)
    (L := fun z ↦ z) hhb (by fun_prop) hQ_an (mul_ne_zero hden1 hden2)
    (hasDerivAt_id s) one_ne_zero analyticAt_id
    (fun h ↦ hs_im.ne (by simpa using congrArg Complex.im h)) hB1m
  refine ⟨f_oth s + L₁, ((hf_oth.tendsto.mono_left nhdsWithin_le_nhds).add hL₁).congr fun z ↦ ?_⟩
  have hQ_eq : Q s = (a₁ - matFreq hb k) * (a₂ - Complex.I * (ω : ℂ) + matFreq hb k) := by
    dsimp only [Q, s]; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
    ring
  have hQ0 : (a₁ - matFreq hb k) * (a₂ - Complex.I * (ω : ℂ) + matFreq hb k) ≠ 0 := by
    rw [← hQ_eq]; exact mul_ne_zero hden1 hden2
  have hres : Complex.I * ((ω : ℂ) - s) * s / (1 * Q s) = res1 a₁ a₂ hb ω k := by
    rw [hQ_eq]; dsimp only [res1, s]; field_simp [hQ0]; ring_nf; simp only [Complex.I_sq]; ring
  rw [hres, freqIntegrandD_def]; dsimp only [f_oth, Q]; ring

private lemma res_limit_m2 {a₁ a₂ : ℂ} {hb ω : ℝ} (hhb : 0 < hb) (ha₂ : 0 < a₂.re)
    (hω : ω ≠ 0) (hnc2 : ∀ k : ℕ+, (hb : ℂ) * (a₁ - Complex.I * (ω : ℂ)) ≠ 2 * Real.pi * (k : ℂ))
    (k : ℕ) :
    ∃ L : ℂ, Tendsto (fun z ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) z -
      res2 a₁ a₂ hb ω k / (z - ((ω : ℂ) - Complex.I * matFreq hb k)))
      (𝓝[≠] ((ω : ℂ) - Complex.I * matFreq hb k)) (𝓝 L) := by
  let s : ℂ := (ω : ℂ) - Complex.I * matFreq hb k
  have hs_im : s.im < 0 := by
    rw [(by simp [s] : s.im = -(matFreq hb k).re)]; linarith [matFreq_re_pos hhb k]
  have hIs : Complex.I * s = Complex.I * (ω : ℂ) + matFreq hb k := by
    dsimp [s]; ring_nf; simp only [Complex.I_sq]; ring
  have hden1 : a₁ - Complex.I * s ≠ 0 := fun h ↦ hnc2 ⟨k + 1, Nat.succ_pos k⟩ <| by
    rw [show a₁ - Complex.I * (ω : ℂ) = matFreq hb k by rw [hIs] at h; linear_combination h]
    dsimp [matFreq]; push_cast; field_simp [hhb.ne']
  have hden2 : a₂ - Complex.I * ((ω : ℂ) - s) ≠ 0 := fun h ↦ by
    linarith [(by simpa [s] using congrArg Complex.re h : a₂.re + (matFreq hb k).re = 0),
      matFreq_re_pos hhb k]
  have hsh1 := sinh_freq_ne_zero_of_re_ne_zero hhb (z := s)
    (by rw [(by simp [s, matFreq] : s.re = ω)]; exact hω)
  let Q : ℂ → ℂ := fun z ↦ (a₁ - Complex.I * z) * (a₂ - Complex.I * ((ω : ℂ) - z))
  let f_oth : ℂ → ℂ := fun z ↦ (Complex.I * ((ω : ℂ) - z) * freqD (hb : ℂ) z) / Q z
  have hQ_an : AnalyticAt ℂ Q s := by dsimp only [Q]; fun_prop
  have hf_oth : ContinuousAt f_oth s := (AnalyticAt.div
    ((by fun_prop : AnalyticAt ℂ (fun z ↦ Complex.I * ((ω : ℂ) - z)) s).mul
      (analyticAt_freqD_of_ne hhb (fun h ↦ hs_im.ne (by simpa using congrArg Complex.im h)) hsh1))
    hQ_an (mul_ne_zero hden1 hden2)).continuousAt
  have hB2m : Complex.sinh ((hb : ℂ) * ((ω : ℂ) - s) / 2) = 0 := sinh_eq_zero_iff_int.mpr
    ⟨((k + 1 : ℕ) : ℤ), by dsimp [s, matFreq]; push_cast; field_simp [hhb.ne']; ring⟩
  obtain ⟨L₂, hL₂⟩ := tendsto_freqD_pole (P := fun z ↦ Complex.I * z) (Q := Q)
    (L := fun z ↦ (ω : ℂ) - z) hhb (by fun_prop) hQ_an
    (mul_ne_zero hden1 hden2)
    (by simpa [sub_eq_add_neg] using ((hasDerivAt_id s).neg).const_add (ω : ℂ)) (by norm_num)
    (by fun_prop) (fun h ↦ by linarith [hs_im, (by simpa using congrArg Complex.im h : s.im = 0)])
    hB2m
  refine ⟨f_oth s + L₂, ((hf_oth.tendsto.mono_left nhdsWithin_le_nhds).add hL₂).congr fun z ↦ ?_⟩
  have hQ_eq : Q s = (a₂ + matFreq hb k) * (a₁ - Complex.I * (ω : ℂ) - matFreq hb k) := by
    dsimp only [Q, s]; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
    ring
  have hQ0 : (a₂ + matFreq hb k) * (a₁ - Complex.I * (ω : ℂ) - matFreq hb k) ≠ 0 := by
    rw [← hQ_eq]; exact mul_ne_zero hden1 hden2
  have hres : Complex.I * s * ((ω : ℂ) - s) / (-1 * Q s) = res2 a₁ a₂ hb ω k := by
    rw [hQ_eq]; dsimp only [res2, s]; field_simp [hQ0]; ring_nf; simp only [Complex.I_sq]; ring
  rw [hres, freqIntegrandD_def]; dsimp only [f_oth, Q]; ring

private def RectInt (F : ℂ → ℂ) (a b c d : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b ∧
    IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b ∧
    IntervalIntegrable (fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d ∧
    IntervalIntegrable (fun y : ℝ ↦ F ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d

private lemma rectInt_add {F G : ℂ → ℂ} {a b c d : ℝ}
    (hF : RectInt F a b c d) (hG : RectInt G a b c d) : RectInt (fun z ↦ F z + G z) a b c d :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.1.add hG.2.2.1, hF.2.2.2.add hG.2.2.2⟩

private lemma rectInt_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {a b c d : ℝ}
    (hF : ∀ i ∈ s, RectInt (F i) a b c d) : RectInt (fun z ↦ ∑ i ∈ s, F i z) a b c d :=
  ⟨by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun i hi ↦ (hF i hi).1,
    by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun i hi ↦ (hF i hi).2.1,
    by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun i hi ↦ (hF i hi).2.2.1,
    by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun i hi ↦ (hF i hi).2.2.2⟩

private lemma rectIntegral_sub {F G : ℂ → ℂ} {a b c d : ℝ}
    (hF : RectInt F a b c d) (hG : RectInt G a b c d) :
    rectIntegral (fun z ↦ F z - G z) a b c d = rectIntegral F a b c d - rectIntegral G a b c d := by
  dsimp only [rectIntegral]; rw [intervalIntegral.integral_sub hF.1 hG.1,
    intervalIntegral.integral_sub hF.2.1 hG.2.1, intervalIntegral.integral_sub hF.2.2.1 hG.2.2.1,
    intervalIntegral.integral_sub hF.2.2.2 hG.2.2.2]; ring

private lemma rectIntegral_add {F G : ℂ → ℂ} {a b c d : ℝ}
    (hF : RectInt F a b c d) (hG : RectInt G a b c d) :
    rectIntegral (fun z ↦ F z + G z) a b c d = rectIntegral F a b c d + rectIntegral G a b c d := by
  dsimp only [rectIntegral]; rw [intervalIntegral.integral_add hF.1 hG.1,
    intervalIntegral.integral_add hF.2.1 hG.2.1, intervalIntegral.integral_add hF.2.2.1 hG.2.2.1,
    intervalIntegral.integral_add hF.2.2.2 hG.2.2.2]; ring

private lemma rectIntegral_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {a b c d : ℝ}
    (hF : ∀ i ∈ s, RectInt (F i) a b c d) :
    rectIntegral (fun z ↦ ∑ i ∈ s, F i z) a b c d = ∑ i ∈ s, rectIntegral (F i) a b c d := by
  dsimp only [rectIntegral]
  rw [intervalIntegral.integral_finsetSum (fun i hi ↦ (hF i hi).1),
    intervalIntegral.integral_finsetSum (fun i hi ↦ (hF i hi).2.1),
    intervalIntegral.integral_finsetSum (fun i hi ↦ (hF i hi).2.2.1),
    intervalIntegral.integral_finsetSum (fun i hi ↦ (hF i hi).2.2.2),
    Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma rectIntegral_div_sub {a b c d : ℝ} {k s₀ : ℂ}
    (ha : a < s₀.re) (hb : s₀.re < b) (hc : c < s₀.im) (hd : s₀.im < d) :
    rectIntegral (fun z ↦ k / (z - s₀)) a b c d = 2 * Real.pi * Complex.I * k := by
  dsimp only [rectIntegral]; simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
  linear_combination k * Complex.integral_boundary_rect_inv_sub ha hb hc hd

private lemma rectInt_inv_sub {a b c d : ℝ} {k s₀ : ℂ}
    (ha : a < s₀.re) (hb : s₀.re < b) (hc : c < s₀.im) (hd : s₀.im < d) :
    RectInt (fun z ↦ k / (z - s₀)) a b c d :=
  ⟨(continuous_const.div (by fun_prop) fun _ h ↦
      hc.ne (by simpa [sub_eq_zero] using congrArg Complex.im h)).continuousOn.intervalIntegrable,
   (continuous_const.div (by fun_prop) fun _ h ↦
      hd.ne' (by simpa [sub_eq_zero] using congrArg Complex.im h)).continuousOn.intervalIntegrable,
   (continuous_const.div (by fun_prop) fun _ h ↦
      hb.ne' (by simpa [sub_eq_zero] using congrArg Complex.re h)).continuousOn.intervalIntegrable,
   (continuous_const.div (by fun_prop) fun _ h ↦
      ha.ne (by simpa [sub_eq_zero] using congrArg Complex.re h)).continuousOn.intervalIntegrable⟩

private lemma sinh_lower_zeros {hb R : ℝ} (hhb : 0 < hb) {N : ℕ}
    (hR : R = 2 * Real.pi * ((N : ℝ) + 1 / 2) / hb) {w : ℂ} (hw : w.im ∈ Icc (-R) 0)
    (hsh : Complex.sinh ((hb : ℂ) * w / 2) = 0) :
    w = 0 ∨ ∃ n ∈ Finset.range N, w = -Complex.I * matFreq hb n := by
  have hpi : 0 < 2 * Real.pi / hb := by positivity
  rw [sinh_freq_zero_iff hhb] at hsh; rcases hsh with ⟨k, hk⟩
  have him : w.im = 2 * Real.pi * (k : ℝ) / hb := by simp [hk]
  have hk_le0 : k ≤ 0 := by
    by_contra hk_gt; push Not at hk_gt
    linarith [hw.2, show (0 : ℝ) < 2 * Real.pi * (k : ℝ) / hb by positivity]
  have hk_ge : -(N : ℤ) ≤ k := by
    have h1 := hw.1
    rw [hR, him, show -(2 * Real.pi * ((N : ℝ) + 1 / 2) / hb) =
        -((N : ℝ) + 1 / 2) * (2 * Real.pi / hb) by ring,
      show 2 * Real.pi * (k : ℝ) / hb = (k : ℝ) * (2 * Real.pi / hb) by ring] at h1
    have h2 : -((N : ℝ) + 1 / 2) ≤ (k : ℝ) := by nlinarith
    by_contra hk_lt; push Not at hk_lt
    linarith [show (k : ℝ) ≤ -((N : ℝ) + 1) from by exact_mod_cast (by omega : k ≤ -((N : ℤ) + 1))]
  rcases eq_or_lt_of_le hk_le0 with rfl | hk_neg
  · left; simp [hk]
  · right; obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -((n + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    exact ⟨n, Finset.mem_range.mpr (by omega), by rw [hk, hn]; dsimp [matFreq]; push_cast; ring⟩

private lemma continuousAt_finset_sum_div {z : ℂ} (r p : ℕ → ℂ) (s : Finset ℕ)
    (hp : ∀ n ∈ s, z ≠ p n) : ContinuousAt (fun w ↦ ∑ n ∈ s, r n / (w - p n)) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert n s hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (hp n (Finset.mem_insert_self n s)))).add
      (ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))

/-- Rectangular Cauchy residue formula for `freqIntegrandD` on $[-L, L] \times [-R_N, 0]$. -/
theorem rect_residue_freqIntegrandD {a₁ a₂ : ℂ} {hb ω : ℝ}
    (hhb : 0 < hb) (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (hω : ω ≠ 0)
    (hnc : ∀ k : ℕ+, (hb : ℂ) * a₁ ≠ 2 * Real.pi * (k : ℂ) ∧
      (hb : ℂ) * (a₁ - Complex.I * (ω : ℂ)) ≠ 2 * Real.pi * (k : ℂ))
    {N : ℕ} (hRN : a₁.re < 2 * Real.pi * ((N : ℝ) + 1 / 2) / hb)
    {L : ℝ} (hL : max |ω| |a₁.im| < L) :
    let R : ℝ := 2 * Real.pi * ((N : ℝ) + 1 / 2) / hb
    rectIntegral (fun z ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) z) (-L) L (-R) 0 =
      2 * Real.pi * Complex.I * rectResSum a₁ a₂ hb ω N := by
  intro R
  let f : ℂ → ℂ := fun z ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) z
  let z₀ : ℂ := -Complex.I * a₁
  let m₁ (n : ℕ) : ℂ := -Complex.I * matFreq hb n
  let m₂ (n : ℕ) : ℂ := (ω : ℂ) - Complex.I * matFreq hb n
  have hL_pos : 0 < L := lt_of_le_of_lt (le_trans (abs_nonneg _) (le_max_left _ _)) hL
  have hR_pos : 0 < R := ha₁.trans hRN
  have hz₀_in : -L < z₀.re ∧ z₀.re < L ∧ -R < z₀.im ∧ z₀.im < 0 := by
    have : |a₁.im| < L := lt_of_le_of_lt (le_max_right _ _) hL
    have hre : z₀.re = a₁.im := by simp [z₀]
    have him : z₀.im = -a₁.re := by simp [z₀]
    exact ⟨by linarith [neg_abs_le a₁.im], by linarith [le_abs_self a₁.im],
      by linarith, by linarith⟩
  have hm_im (n : ℕ) (hn : n ∈ Finset.range N) :
      -R < -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) / hb) ∧
        -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) / hb) < 0 := by
    have h1 : ((n + 1 : ℕ) : ℝ) < (N : ℝ) + 1 / 2 := by
      have : (n : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hn
      push_cast; linarith
    have hlt : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / hb < R := by dsimp [R]; gcongr
    exact ⟨by linarith, by linarith [show 0 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / hb by positivity]⟩
  have hm₁_in (n : ℕ) (hn : n ∈ Finset.range N) :
      -L < (m₁ n).re ∧ (m₁ n).re < L ∧ -R < (m₁ n).im ∧ (m₁ n).im < 0 := by
    have him := hm_im n hn
    rw [(by simp [m₁, matFreq] : (m₁ n).re = 0),
      (by simp [m₁, matFreq] : (m₁ n).im = -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) / hb))]
    exact ⟨by linarith, hL_pos, him.1, him.2⟩
  have hm₂_in (n : ℕ) (hn : n ∈ Finset.range N) :
      -L < (m₂ n).re ∧ (m₂ n).re < L ∧ -R < (m₂ n).im ∧ (m₂ n).im < 0 := by
    have habs : |ω| < L := lt_of_le_of_lt (le_max_left _ _) hL
    have him := hm_im n hn
    rw [(by simp [m₂, matFreq] : (m₂ n).re = ω),
      (by simp [m₂, matFreq] : (m₂ n).im = -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) / hb))]
    exact ⟨by linarith [neg_abs_le ω], by linarith [le_abs_self ω], him.1, him.2⟩
  have hz₀_ne_m₁ (n : ℕ) : z₀ ≠ m₁ n := fun h ↦ (hnc ⟨n + 1, Nat.succ_pos n⟩).1 <| by
    have hI := congrArg (Complex.I * ·) h
    dsimp [z₀, m₁] at hI; ring_nf at hI; simp only [Complex.I_sq] at hI
    rw [show a₁ = matFreq hb n by linear_combination hI]; dsimp [matFreq]; push_cast
    field_simp [hhb.ne']
  have hz₀_ne_m₂ (n : ℕ) : z₀ ≠ m₂ n := fun h ↦ (hnc ⟨n + 1, Nat.succ_pos n⟩).2 <| by
    have hI := congrArg (Complex.I * ·) h
    dsimp [z₀, m₂] at hI; ring_nf at hI; simp only [Complex.I_sq] at hI
    rw [show a₁ - Complex.I * (ω : ℂ) = matFreq hb n by linear_combination hI]
    dsimp [matFreq]; push_cast; field_simp [hhb.ne']
  have hm₁_ne_m₂ (n m : ℕ) : m₁ n ≠ m₂ m := fun h ↦
    hω (by simpa [m₁, m₂, matFreq] using (congrArg Complex.re h).symm)
  have hm_inj_im {p : ℕ → ℂ} (hp : ∀ n, (p n).im = -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) / hb)) :
      Function.Injective p := fun n m h ↦ by
    have h1 := congrArg Complex.im h; rw [hp n, hp m] at h1
    exact Nat.succ.inj <| by
      exact_mod_cast mul_left_cancel₀ (by positivity : (2 * Real.pi / hb) ≠ 0)
        (by linear_combination -h1 :
          (2 * Real.pi / hb) * ((n + 1 : ℕ) : ℝ) = (2 * Real.pi / hb) * ((m + 1 : ℕ) : ℝ))
  have hm₁_inj := hm_inj_im (p := m₁) fun n ↦ by simp [m₁, matFreq]
  have hm₂_inj := hm_inj_im (p := m₂) fun n ↦ by simp [m₂, matFreq]
  let S : Finset ℂ := insert z₀ (Finset.image m₁ (Finset.range N) ∪
    Finset.image m₂ (Finset.range N))
  let g (z : ℂ) : ℂ := f z - rectPoleSum a₁ a₂ hb ω N z
  let g' (z : ℂ) : ℂ := if z ∈ S then limUnder (𝓝[≠] z) g else g z
  have hS_in : ∀ s ∈ S, -L < s.re ∧ s.re < L ∧ -R < s.im ∧ s.im < 0 := fun s hs ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hs
    rcases hs with rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    exacts [hz₀_in, hm₁_in n hn, hm₂_in n hn]
  have hf_at : ∀ z ∈ Icc (-L) L ×ℂ Icc (-R) 0, z ∉ S →
      ContinuousAt f z ∧ (z ≠ 0 → z ≠ (ω : ℂ) → DifferentiableAt ℂ f z) := by
    intro z hz hzS
    have hden1 : a₁ - Complex.I * z ≠ 0 := fun h0 ↦ hzS <| by
      have hI := congrArg (Complex.I * ·) h0
      rw [mul_sub, ← mul_assoc, Complex.I_mul_I] at hI
      rw [show z = z₀ by dsimp [z₀]; linear_combination hI]; exact Finset.mem_insert_self _ _
    have hden2 : a₂ - Complex.I * ((ω : ℂ) - z) ≠ 0 := fun h0 ↦
      by linarith [hz.2.2, (by simpa using congrArg Complex.re h0 : a₂.re - z.im = 0)]
    have hsh1 : z ≠ 0 → Complex.sinh ((hb : ℂ) * z / 2) ≠ 0 := fun hz0 h0 ↦ by
      rcases sinh_lower_zeros (N := N) hhb rfl hz.2 h0 with rfl | ⟨n, hn, rfl⟩
      · exact hz0 rfl
      · exact hzS (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)))
    have hsh2 : (ω : ℂ) - z ≠ 0 → Complex.sinh ((hb : ℂ) * ((ω : ℂ) - z) / 2) ≠ 0 :=
      fun hzw h0 ↦ by
        have h0' : Complex.sinh ((hb : ℂ) * (z - (ω : ℂ)) / 2) = 0 := by
          rw [show (hb : ℂ) * (z - (ω : ℂ)) / 2 = -((hb : ℂ) * ((ω : ℂ) - z) / 2) by ring,
            Complex.sinh_neg, h0, neg_zero]
        have hzim : (z - (ω : ℂ)).im ∈ Icc (-(2 * Real.pi * ((N : ℝ) + 1 / 2) / hb)) 0 :=
          ⟨by dsimp [R] at hz; simpa using hz.2.1, by simpa using hz.2.2⟩
        rcases sinh_lower_zeros (N := N) hhb rfl hzim h0' with h1 | ⟨n, hn, h1⟩
        · exact hzw (by linear_combination -h1)
        · exact hzS (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨n, hn, by linear_combination -h1⟩)))
    have h1_c := continuousAt_freqD hhb hsh1
    have h2_c : ContinuousAt (fun w ↦ freqD (hb : ℂ) ((ω : ℂ) - w)) z :=
      (continuousAt_freqD hhb hsh2).comp_of_eq (by fun_prop) rfl
    refine ⟨((by fun_prop : ContinuousAt (fun w ↦ Complex.I * w) z).mul h2_c |>.add
      ((by fun_prop : ContinuousAt (fun w ↦ Complex.I * ((ω : ℂ) - w)) z).mul h1_c)).div
      (by fun_prop) (mul_ne_zero hden1 hden2), fun hz0 hzw ↦ ?_⟩
    have hd1 := (analyticAt_freqD_of_ne hhb hz0 (hsh1 hz0)).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun w ↦ freqD (hb : ℂ) ((ω : ℂ) - w)) z :=
      ((analyticAt_freqD_of_ne hhb (sub_ne_zero.mpr hzw.symm)
        (hsh2 (sub_ne_zero.mpr hzw.symm))).comp_of_eq (by fun_prop) rfl).differentiableAt
    exact (((by fun_prop : DifferentiableAt ℂ (fun w ↦ Complex.I * w) z).mul hd2).add
      ((by fun_prop : DifferentiableAt ℂ (fun w ↦ Complex.I * ((ω : ℂ) - w)) z).mul hd1)).div
      (by fun_prop) (mul_ne_zero hden1 hden2)
  have hpole_diff : ∀ z, z ∉ S → DifferentiableAt ℂ (rectPoleSum a₁ a₂ hb ω N) z := fun z hzS ↦
    (((differentiableAt_const _).div (differentiableAt_id.sub_const z₀) (fun h ↦ hzS <| by
        simp only [id_eq, sub_eq_zero] at h
        rw [h]; exact Finset.mem_insert_self _ _)).add
      (DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).div
        (differentiableAt_id.sub_const (m₁ n)) (fun h ↦ hzS (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨n, hn, (sub_eq_zero.mp h).symm⟩)))))).add
      (DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).div
        (differentiableAt_id.sub_const (m₂ n)) (fun h ↦ hzS (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, hn, (sub_eq_zero.mp h).symm⟩)))))
  have hcont' : ContinuousOn g' (uIcc (-L) L ×ℂ uIcc (-R) 0) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    intro z hz
    by_cases hzS : z ∈ S
    · have hex : ∃ l : ℂ, Tendsto g (𝓝[≠] z) (𝓝 l) := by
        simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hzS
        rcases hzS with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
        · obtain ⟨L₀, hL₀⟩ := res_limit_z0 hhb ha₁ ha₂ hnc
          have hrc := (continuousAt_finset_sum_div (res1 a₁ a₂ hb ω) m₁ (Finset.range N)
              fun n _ ↦ hz₀_ne_m₁ n).add
            (continuousAt_finset_sum_div (res2 a₁ a₂ hb ω) m₂ (Finset.range N)
              fun n _ ↦ hz₀_ne_m₂ n)
          exact ⟨L₀ - _, (hL₀.sub (hrc.tendsto.mono_left nhdsWithin_le_nhds)).congr fun w ↦ by
            dsimp only [Pi.add_apply, g, rectPoleSum, m₁, m₂]; ring⟩
        · obtain ⟨L₁, hL₁⟩ := res_limit_m1 hhb ha₂ hω (fun j ↦ (hnc j).1) k
          have hrc := (((continuousAt_const (y := res0 a₁ a₂ hb ω)).div
              (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr (hz₀_ne_m₁ k).symm)).add
            (continuousAt_finset_sum_div (res1 a₁ a₂ hb ω) m₁ ((Finset.range N).erase k)
              fun n hn h ↦ (Finset.mem_erase.mp hn).1 (hm₁_inj h.symm))).add
            (continuousAt_finset_sum_div (res2 a₁ a₂ hb ω) m₂ (Finset.range N)
              fun n _ ↦ hm₁_ne_m₂ k n)
          refine ⟨L₁ - _, (hL₁.sub (hrc.tendsto.mono_left nhdsWithin_le_nhds)).congr fun w ↦ ?_⟩
          have hsplit := (Finset.add_sum_erase (Finset.range N)
            (fun n ↦ res1 a₁ a₂ hb ω n / (w - m₁ n)) hk).symm
          dsimp only [Pi.add_apply, Pi.div_apply, Pi.sub_apply, id_eq, g, rectPoleSum, z₀, m₁,
            m₂] at hsplit ⊢
          rw [hsplit]; ring
        · obtain ⟨L₂, hL₂⟩ := res_limit_m2 hhb ha₂ hω (fun j ↦ (hnc j).2) k
          have hrc := (((continuousAt_const (y := res0 a₁ a₂ hb ω)).div
              (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr (hz₀_ne_m₂ k).symm)).add
            (continuousAt_finset_sum_div (res1 a₁ a₂ hb ω) m₁ (Finset.range N)
              fun n _ ↦ (hm₁_ne_m₂ n k).symm)).add
            (continuousAt_finset_sum_div (res2 a₁ a₂ hb ω) m₂ ((Finset.range N).erase k)
              fun n hn h ↦ (Finset.mem_erase.mp hn).1 (hm₂_inj h.symm))
          refine ⟨L₂ - _, (hL₂.sub (hrc.tendsto.mono_left nhdsWithin_le_nhds)).congr fun w ↦ ?_⟩
          have hsplit := (Finset.add_sum_erase (Finset.range N)
            (fun n ↦ res2 a₁ a₂ hb ω n / (w - m₂ n)) hk).symm
          dsimp only [Pi.add_apply, Pi.div_apply, Pi.sub_apply, id_eq, g, rectPoleSum, z₀, m₁,
            m₂] at hsplit ⊢
          rw [hsplit]; ring
      obtain ⟨l, hl⟩ := hex
      have hlim : Tendsto g (𝓝[≠] z) (𝓝 (g' z)) := by
        simpa [g', hzS] using tendsto_nhds_limUnder ⟨l, hl⟩
      have heq : g' =ᶠ[𝓝[≠] z] g := by
        filter_upwards [nhdsWithin_le_nhds
          ((S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)),
          self_mem_nhdsWithin] with w hw hne
        simp [g', show w ∉ S from
          fun hwS ↦ hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hwS⟩))]
      exact (continuousWithinAt_compl_self.mp (hlim.congr' heq.symm)).continuousWithinAt
    · have hopen := S.finite_toSet.isClosed.isOpen_compl.eventually_mem hzS
      have hcg : ContinuousAt g z := ((hf_at z hz hzS).1).sub (hpole_diff z hzS).continuousAt
      exact (hcg.congr (hopen.mono fun w hw ↦ by simp [g', show w ∉ S from hw])).continuousWithinAt
  have hdiff' : ∀ z ∈ (Ioo (min (-L) L) (max (-L) L) ×ℂ Ioo (min (-R) 0) (max (-R) 0)) \
      (S : Set ℂ), DifferentiableAt ℂ g' z := by
    rintro z ⟨hz, hzS⟩
    rw [min_eq_left (by linarith), max_eq_right (by linarith),
      min_eq_left (by linarith), max_eq_right (by linarith)] at hz
    have hz0 : z ≠ 0 := fun h ↦ hz.2.2.ne (by simpa using congrArg Complex.im h)
    have hzw : z ≠ (ω : ℂ) := fun h ↦ hz.2.2.ne (by simpa using congrArg Complex.im h)
    have hdg : DifferentiableAt ℂ g z :=
      ((hf_at z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩ hzS).2 hz0 hzw).sub
        (hpole_diff z hzS)
    exact hdg.congr_of_eventuallyEq
      ((S.finite_toSet.isClosed.isOpen_compl.eventually_mem hzS).mono fun w hw ↦
        by simp [g', show w ∉ S from hw])
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    g' ⟨-L, -R⟩ ⟨L, 0⟩ (S : Set ℂ) S.countable_toSet hcont' hdiff'
  have hbot_S (x : ℝ) : (x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I ∉ S := fun h ↦
    by linarith [(hS_in _ h).2.2.1, (by simp : ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I).im = -R)]
  have htop_S (x : ℝ) : (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I ∉ S := fun h ↦
    by linarith [(hS_in _ h).2.2.2, (by simp : ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I).im = 0)]
  have hright_S (y : ℝ) : (L : ℂ) + (y : ℂ) * Complex.I ∉ S := fun h ↦
    by linarith [(hS_in _ h).2.1, (by simp : ((L : ℂ) + (y : ℂ) * Complex.I).re = L)]
  have hleft_S (y : ℝ) : ((-L : ℝ) : ℂ) + (y : ℂ) * Complex.I ∉ S := fun h ↦
    by linarith [(hS_in _ h).1, (by simp : (((-L : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -L)]
  have hg_rect : rectIntegral g (-L) L (-R) 0 = 0 := by
    have edge (p : ℝ → ℂ) (hpS : ∀ t, p t ∉ S) {u v : ℝ} :
        (∫ t in u..v, g' (p t)) = ∫ t in u..v, g (p t) :=
      intervalIntegral.integral_congr fun t _ ↦ by simp [g', hpS t]
    dsimp only [rectIntegral]
    rw [← edge _ hbot_S, ← edge _ htop_S, ← edge _ hright_S, ← edge _ hleft_S]
    simpa [smul_eq_mul] using hzero
  have hf_int : RectInt f (-L) L (-R) 0 := by
    have edge_int (u v : ℝ) (p : ℝ → ℂ) (hp_cont : Continuous p)
        (hp_mem : ∀ t ∈ uIcc u v, p t ∈ Icc (-L) L ×ℂ Icc (-R) 0) (hpS : ∀ t, p t ∉ S) :
        IntervalIntegrable (fun t ↦ f (p t)) volume u v :=
      ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.comp_continuousWithinAt
        (hf_at _ (hp_mem t ht) (hpS t)).1 hp_cont.continuousWithinAt
    refine ⟨edge_int (-L) L _ (by fun_prop) (fun t ht ↦ ?_) hbot_S,
      edge_int (-L) L _ (by fun_prop) (fun t ht ↦ ?_) htop_S,
      edge_int (-R) 0 _ (by fun_prop) (fun t ht ↦ ?_) hright_S,
      edge_int (-R) 0 _ (by fun_prop) (fun t ht ↦ ?_) hleft_S⟩ <;>
    · rw [uIcc_of_le (by linarith)] at ht
      first | exact ⟨by simpa using ht, by simp [hR_pos.le]⟩ |
        exact ⟨by simp [hL_pos.le], by simpa using ht⟩
  have hi0 := rectInt_inv_sub (k := res0 a₁ a₂ hb ω) hz₀_in.1 hz₀_in.2.1 hz₀_in.2.2.1 hz₀_in.2.2.2
  have hi1 (n : ℕ) (hn : n ∈ Finset.range N) := rectInt_inv_sub (k := res1 a₁ a₂ hb ω n)
    (hm₁_in n hn).1 (hm₁_in n hn).2.1 (hm₁_in n hn).2.2.1 (hm₁_in n hn).2.2.2
  have hi2 (n : ℕ) (hn : n ∈ Finset.range N) := rectInt_inv_sub (k := res2 a₁ a₂ hb ω n)
    (hm₂_in n hn).1 (hm₂_in n hn).2.1 (hm₂_in n hn).2.2.1 (hm₂_in n hn).2.2.2
  have hsub := rectIntegral_sub hf_int
    (rectInt_add (rectInt_add hi0 (rectInt_sum _ hi1)) (rectInt_sum _ hi2))
  have hg_eq : (fun z ↦ f z - (res0 a₁ a₂ hb ω / (z - z₀) +
      ∑ i ∈ Finset.range N, res1 a₁ a₂ hb ω i / (z - m₁ i) +
      ∑ i ∈ Finset.range N, res2 a₁ a₂ hb ω i / (z - m₂ i))) = g := rfl
  rw [hg_eq, hg_rect, eq_comm, sub_eq_zero] at hsub
  change rectIntegral f (-L) L (-R) 0 = _
  rw [hsub]; dsimp only [rectPoleSum, rectResSum]
  rw [rectIntegral_add (rectInt_add hi0 (rectInt_sum _ hi1)) (rectInt_sum _ hi2),
    rectIntegral_add hi0 (rectInt_sum _ hi1),
    rectIntegral_sum _ hi1, rectIntegral_sum _ hi2,
    rectIntegral_div_sub hz₀_in.1 hz₀_in.2.1 hz₀_in.2.2.1 hz₀_in.2.2.2,
    Finset.sum_congr rfl fun n hn ↦ rectIntegral_div_sub (hm₁_in n hn).1 (hm₁_in n hn).2.1
      (hm₁_in n hn).2.2.1 (hm₁_in n hn).2.2.2,
    Finset.sum_congr rfl fun n hn ↦ rectIntegral_div_sub (hm₂_in n hn).1 (hm₂_in n hn).2.1
      (hm₂_in n hn).2.2.1 (hm₂_in n hn).2.2.2,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end

end Papers.arxiv_2601_22140
