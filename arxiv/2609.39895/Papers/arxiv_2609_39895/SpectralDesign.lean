module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Exact
   Noise Limits for Bounded Scalar Stabilization Experiments", arXiv:2609.39895 (v1),
   https://arxiv.org/abs/2609.39895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_39895.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bounded Spectral Design Construction

Formalizes Lemma 3 (`\label{lem:design}`) and the Appendix (`\label{sec:appendix}`, "A Binary
Spectral Construction") of Peregudin and Dinh (`arXiv:2609.39895v1`), constructing a
deterministic zero-mean `{-1, 1}`-valued periodic sequence whose discrete power spectrum
approximates the critical mixture measure `μ_*` uniformly over all separation directions
`λ ∈ [-1, 1]` and dual weights `τ ∈ [0, 1]`.

## Main declarations

* `Papers.«arxiv-2609.39895».rhoParam`, `Papers.«arxiv-2609.39895».signCorr`,
  `Papers.«arxiv-2609.39895».dupCorr`, `Papers.«arxiv-2609.39895».genFuncN`: explicit binary
  Markov correlation family `R_j` and generating function `g_N(z)` (`\eqref{eq:binary-g}`).
* `Papers.«arxiv-2609.39895».dupCorr_generating_identity`: closed-form generating series
  `1 + 2 ∑_{j ≥ 1} z^j R_j = (1 - z^2) g_N(z)` for `1 ≤ N` and `|z| < 1`.
* `Papers.«arxiv-2609.39895».polyA`, `Papers.«arxiv-2609.39895».mixIndex`,
  `Papers.«arxiv-2609.39895».mixTheta`, `Papers.«arxiv-2609.39895».mixCorr`,
  `Papers.«arxiv-2609.39895».mixGenFunc`: critical two-component mixture
  `\eqref{eq:binary-mixture}`.
* `Papers.«arxiv-2609.39895».mixGenFunc_ratio_identity`,
  `Papers.«arxiv-2609.39895».mixCorr_ratio_le_one`: exact factorization `\eqref{eq:binary-ratio}`
  and ratio bound `∫ (D_r / D_z) dμ_* ≤ 1`.
* `Papers.«arxiv-2609.39895».mixWordProb`, `Papers.«arxiv-2609.39895».sum_mixWordProb_corr`:
  stationary binary `m`-word distribution realizing `mixCorr r j` for `r₀ + j < m`.

## Source correspondence

* `\label{sec:appendix}`, `\eqref{eq:binary-g}`: `rhoParam`, `signCorr`, `dupCorr`, `genFuncN`,
  `dupCorr_generating_identity`.
* `\eqref{eq:binary-mixture}`–`\eqref{eq:binary-ratio}`: `polyA`, `mixIndex`, `mixTheta`,
  `mixCorr`, `mixGenFunc`, `mixGenFunc_ratio_identity`, `mixCorr_ratio_le_one`,
  `mixWordProb`, `sum_mixWordProb_corr`.
* `\label{lem:design}`, `\eqref{eq:spectral-design}`: formalized in
  `BoundedSpectralDesign.lean`.
-/

public section

namespace Papers.arxiv_2609_39895

/-! ### Explicit Binary Correlation Family (`\eqref{eq:binary-g}`) -/

/-- Decay parameter `ρ_N = 1 - 2 / N` of the `N`-sign random-flip chain. -/
noncomputable def rhoParam (N : ℕ) : ℝ :=
  1 - 2 / (N : ℝ)

theorem rhoParam_def (N : ℕ) : rhoParam N = 1 - 2 / (N : ℝ) := by
  unfold rhoParam; rfl

/-- Autocorrelation `C_j` of the `N`-sign random-flip chain: `C_0 = 1` and
`C_j = -N⁻¹ ρ_N^{j - 1}` for `j ≥ 1`. -/
noncomputable def signCorr (N j : ℕ) : ℝ :=
  if j = 0 then 1 else -(1 / (N : ℝ)) * (rhoParam N) ^ (j - 1)

theorem signCorr_def (N j : ℕ) :
    signCorr N j = if j = 0 then 1 else -(1 / (N : ℝ)) * (rhoParam N) ^ (j - 1) := by
  unfold signCorr; rfl

@[simp]
theorem signCorr_zero (N : ℕ) : signCorr N 0 = 1 := by
  simp [signCorr]

@[simp]
theorem signCorr_succ (N m : ℕ) :
    signCorr N (m + 1) = -(1 / (N : ℝ)) * (rhoParam N) ^ m := by
  simp [signCorr]

/-- Autocorrelation `R_j` of the duplicated and phase-randomized binary process:
`R_{2m} = C_m` and `R_{2m+1} = (C_m + C_{m+1}) / 2`. -/
noncomputable def dupCorr (N j : ℕ) : ℝ :=
  if Even j then signCorr N (j / 2)
  else (signCorr N (j / 2) + signCorr N (j / 2 + 1)) / 2

theorem dupCorr_def (N j : ℕ) :
    dupCorr N j = if Even j then signCorr N (j / 2)
      else (signCorr N (j / 2) + signCorr N (j / 2 + 1)) / 2 := by
  unfold dupCorr; rfl

@[simp]
theorem dupCorr_zero (N : ℕ) : dupCorr N 0 = 1 := by
  simp [dupCorr]

theorem dupCorr_two_mul (N m : ℕ) : dupCorr N (2 * m) = signCorr N m := by
  have hev : Even (2 * m) := even_two_mul m
  simp [dupCorr, hev]

theorem dupCorr_two_mul_add_one (N m : ℕ) :
    dupCorr N (2 * m + 1) = (signCorr N m + signCorr N (m + 1)) / 2 := by
  have hodd : ¬Even (2 * m + 1) := by simp
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [dupCorr, hodd, hdiv]

/-- Generating function `g_N(z) = (N + (N - 1) z) / (N + (2 - N) z^2)`. -/
noncomputable def genFuncN (N : ℕ) (z : ℝ) : ℝ :=
  ((N : ℝ) + ((N : ℝ) - 1) * z) / ((N : ℝ) + (2 - (N : ℝ)) * z ^ 2)

theorem genFuncN_def (N : ℕ) (z : ℝ) :
    genFuncN N z = ((N : ℝ) + ((N : ℝ) - 1) * z) / ((N : ℝ) + (2 - (N : ℝ)) * z ^ 2) := by
  unfold genFuncN; rfl

/-- Denominator polynomial `A_t(z) = t + (2 - t) z^2`. -/
def polyA (t z : ℝ) : ℝ :=
  t + (2 - t) * z ^ 2

theorem polyA_def (t z : ℝ) : polyA t z = t + (2 - t) * z ^ 2 := by
  unfold polyA; rfl

private theorem abs_rhoParam_le_one {N : ℕ} (hN : 1 ≤ N) : |rhoParam N| ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  rw [rhoParam_def, abs_le]
  constructor
  · have h2 : 2 / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hNpos]
      linarith
    linarith
  · have hpos : 0 ≤ 2 / (N : ℝ) := div_nonneg (by norm_num) hNpos.le
    linarith

private theorem polyA_pos_of_one_le {t z : ℝ} (ht : 1 ≤ t) (hz : |z| ≤ 1) :
    0 < polyA t z := by
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [abs_le.mp hz]
  rw [polyA_def]
  nlinarith [sq_nonneg z]

private theorem polyA_ne_zero_of_one_le {t z : ℝ} (ht : 1 ≤ t) (hz : |z| ≤ 1) :
    polyA t z ≠ 0 :=
  (polyA_pos_of_one_le ht hz).ne'

private theorem abs_signCorr_le_one {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    |signCorr N j| ≤ 1 := by
  cases j with
  | zero => simp
  | succ m =>
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    rw [signCorr_succ, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hNpos, abs_pow]
    have h1 : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hNge1
    have h2 : |rhoParam N| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_rhoParam_le_one hN)
    calc
      1 / (N : ℝ) * |rhoParam N| ^ m ≤ 1 * 1 :=
        mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) m) zero_le_one
      _ = 1 := one_mul 1

private theorem abs_dupCorr_le_one {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    |dupCorr N j| ≤ 1 := by
  rw [dupCorr_def]
  split_ifs
  · exact abs_signCorr_le_one hN _
  · have h1 := abs_signCorr_le_one hN (j / 2)
    have h2 := abs_signCorr_le_one hN (j / 2 + 1)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

private theorem hasSum_signCorr_succ {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun m : ℕ ↦ (z ^ 2) ^ m * signCorr N (m + 1))
      (-(1 / ((N : ℝ) + (2 - (N : ℝ)) * z ^ 2))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz2 : z ^ 2 < 1 := by nlinarith [abs_lt.mp hz]
  have hr_norm : ‖rhoParam N * z ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg z)]
    nlinarith [abs_rhoParam_le_one hN, sq_nonneg z]
  have hgeom : HasSum (fun m : ℕ ↦ -(1 / (N : ℝ)) * (rhoParam N * z ^ 2) ^ m)
      (-(1 / (N : ℝ)) * (1 - rhoParam N * z ^ 2)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hr_norm).mul_left (-(1 / (N : ℝ)))
  have hfun : (fun m : ℕ ↦ (z ^ 2) ^ m * signCorr N (m + 1)) =
      (fun m : ℕ ↦ -(1 / (N : ℝ)) * (rhoParam N * z ^ 2) ^ m) := by
    ext m
    rw [signCorr_succ, mul_pow]
    ring
  rw [hfun]
  have hden : (N : ℝ) * (1 - rhoParam N * z ^ 2) = (N : ℝ) + (2 - (N : ℝ)) * z ^ 2 := by
    rw [rhoParam_def]
    field_simp [hNpos.ne']
    ring
  have hA : (N : ℝ) + (2 - (N : ℝ)) * z ^ 2 ≠ 0 :=
    polyA_ne_zero_of_one_le (Nat.one_le_cast.mpr hN) hz.le
  convert hgeom using 1
  rw [← hden]
  field_simp [hNpos.ne', hA]

private theorem hasSum_signCorr {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun m : ℕ ↦ (z ^ 2) ^ m * signCorr N m)
      (((N : ℝ) + (1 - (N : ℝ)) * z ^ 2) / ((N : ℝ) + (2 - (N : ℝ)) * z ^ 2)) := by
  have h1 := (hasSum_signCorr_succ hN hz).mul_left (z ^ 2)
  have h0 : HasSum (fun m : ℕ ↦ (z ^ 2) ^ (m + 1) * signCorr N (m + 1))
      (z ^ 2 * (-(1 / ((N : ℝ) + (2 - (N : ℝ)) * z ^ 2)))) := by
    convert h1 using 1
    ext m
    rw [pow_succ']
    ring
  rw [hasSum_nat_add_iff (f := fun m : ℕ ↦ (z ^ 2) ^ m * signCorr N m) 1] at h0
  simp only [Finset.sum_range_one, pow_zero, one_mul, signCorr_zero] at h0
  have hA : (N : ℝ) + (2 - (N : ℝ)) * z ^ 2 ≠ 0 :=
    polyA_ne_zero_of_one_le ((Nat.one_le_cast (α := ℝ)).mpr hN) hz.le
  convert h0 using 1
  rw [div_eq_iff hA, add_mul, one_mul, mul_neg, neg_mul, mul_assoc, div_mul_cancel₀ _ hA]
  ring

/-- Generating identity `\eqref{eq:binary-g}` for the duplicated correlation sequence `dupCorr N`:
`1 + 2 ∑_{j=0}^∞ z^{j+1} R_{j+1} = (1 - z^2) g_N(z)` for all `1 ≤ N` and `|z| < 1`. -/
theorem dupCorr_generating_identity {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : |z| < 1) :
    1 + 2 * ∑' j : ℕ, z ^ (j + 1) * dupCorr N (j + 1) = (1 - z ^ 2) * genFuncN N z := by
  have hS1 := hasSum_signCorr_succ hN hz
  have hS0 := hasSum_signCorr hN hz
  set D : ℝ := (N : ℝ) + (2 - (N : ℝ)) * z ^ 2
  have hD : D ≠ 0 := polyA_ne_zero_of_one_le ((Nat.one_le_cast (α := ℝ)).mpr hN) hz.le
  have heven : HasSum (fun m : ℕ ↦ z ^ (2 * m + 1) * dupCorr N (2 * m + 1))
      ((z / 2) * (((N : ℝ) + (1 - (N : ℝ)) * z ^ 2) / D + (-(1 / D)))) := by
    have hcomb := (hS0.add hS1).mul_left (z / 2)
    have hfn : (fun m : ℕ ↦ z ^ (2 * m + 1) * dupCorr N (2 * m + 1)) =
        (fun m : ℕ ↦ (z / 2) * ((z ^ 2) ^ m * signCorr N m +
          (z ^ 2) ^ m * signCorr N (m + 1))) := by
      ext m
      rw [dupCorr_two_mul_add_one]
      have hp : z ^ (2 * m + 1) = z * (z ^ 2) ^ m := by
        rw [pow_succ', ← pow_mul]
      rw [hp]
      ring
    rw [hfn]
    exact hcomb
  have hodd : HasSum (fun m : ℕ ↦ z ^ (2 * m + 2) * dupCorr N (2 * m + 2))
      (z ^ 2 * (-(1 / D))) := by
    have hmul := hS1.mul_left (z ^ 2)
    have hfn : (fun m : ℕ ↦ z ^ (2 * m + 2) * dupCorr N (2 * m + 2)) =
        (fun m : ℕ ↦ z ^ 2 * ((z ^ 2) ^ m * signCorr N (m + 1))) := by
      ext m
      have heq : 2 * m + 2 = 2 * (m + 1) := by ring
      rw [heq, dupCorr_two_mul]
      have hp : z ^ (2 * (m + 1)) = z ^ 2 * (z ^ 2) ^ m := by
        rw [mul_add, mul_one, pow_add, ← pow_mul]
        ring
      rw [hp]
      ring
    rw [hfn]
    exact hmul
  have htot : HasSum (fun j : ℕ ↦ z ^ (j + 1) * dupCorr N (j + 1))
      ((z / 2) * (((N : ℝ) + (1 - (N : ℝ)) * z ^ 2) / D + (-(1 / D))) +
        z ^ 2 * (-(1 / D))) := by
    refine HasSum.even_add_odd ?_ ?_
    · exact heven
    · have hodd' : (fun m : ℕ ↦ z ^ (2 * m + 1 + 1) * dupCorr N (2 * m + 1 + 1)) =
          (fun m : ℕ ↦ z ^ (2 * m + 2) * dupCorr N (2 * m + 2)) := by
        ext m
        have hm : 2 * m + 1 + 1 = 2 * m + 2 := by omega
        rw [hm]
      rw [hodd']
      exact hodd
  rw [htot.tsum_eq, genFuncN_def]
  change 1 + 2 * ((z / 2) * (((N : ℝ) + (1 - (N : ℝ)) * z ^ 2) / D + (-(1 / D))) +
    z ^ 2 * (-(1 / D))) = (1 - z ^ 2) * (((N : ℝ) + ((N : ℝ) - 1) * z) / D)
  field_simp [hD]
  dsimp [D]
  ring

/-! ### Critical Two-Component Mixture (`\eqref{eq:binary-mixture}`–`\eqref{eq:binary-ratio}`) -/

/-- Integer index `N = ⌊1 + 2 r / (1 - r^2)⌋` of the critical two-component mixture. -/
noncomputable def mixIndex (r : ℝ) : ℕ :=
  Nat.floor (1 + 2 * r / (1 - r ^ 2))

theorem mixIndex_def (r : ℝ) : mixIndex r = Nat.floor (1 + 2 * r / (1 - r ^ 2)) := by
  unfold mixIndex; rfl

/-- Fractional mixture parameter `θ = (1 + 2 r / (1 - r^2)) - N ∈ [0, 1)`. -/
noncomputable def mixTheta (r : ℝ) : ℝ :=
  (1 + 2 * r / (1 - r ^ 2)) - (mixIndex r : ℝ)

theorem mixTheta_def (r : ℝ) :
    mixTheta r = (1 + 2 * r / (1 - r ^ 2)) - (mixIndex r : ℝ) := by
  unfold mixTheta; rfl

/-- Autocorrelation sequence `R_j^*` of the critical two-component mixture
`\eqref{eq:binary-mixture}`. -/
noncomputable def mixCorr (r : ℝ) (j : ℕ) : ℝ :=
  let N := mixIndex r
  let theta := mixTheta r
  ((1 - theta) * polyA N r * dupCorr N j +
    theta * polyA (N + 1) r * dupCorr (N + 1) j) / (1 + r) ^ 2

theorem mixCorr_def (r : ℝ) (j : ℕ) :
    mixCorr r j =
      ((1 - mixTheta r) * polyA (mixIndex r) r * dupCorr (mixIndex r) j +
        mixTheta r * polyA ((mixIndex r : ℝ) + 1) r * dupCorr (mixIndex r + 1) j) /
        (1 + r) ^ 2 := by
  unfold mixCorr; norm_num

/-- Generating function `g(z)` of the critical two-component mixture `\eqref{eq:binary-mixture}`. -/
noncomputable def mixGenFunc (r z : ℝ) : ℝ :=
  let N := mixIndex r
  let theta := mixTheta r
  ((1 - theta) * polyA N r * genFuncN N z +
    theta * polyA (N + 1) r * genFuncN (N + 1) z) / (1 + r) ^ 2

theorem mixGenFunc_def (r z : ℝ) :
    mixGenFunc r z =
      ((1 - mixTheta r) * polyA (mixIndex r) r * genFuncN (mixIndex r) z +
        mixTheta r * polyA ((mixIndex r : ℝ) + 1) r * genFuncN (mixIndex r + 1) z) /
        (1 + r) ^ 2 := by
  unfold mixGenFunc; norm_num

private theorem one_le_mixIndex {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 1 ≤ mixIndex r := by
  rw [mixIndex_def, Nat.le_floor_iff]
  · have hden : 0 < 1 - r ^ 2 := by nlinarith
    have hfrac : 0 ≤ 2 * r / (1 - r ^ 2) := div_nonneg (by linarith) hden.le
    push_cast
    linarith
  · have hden : 0 < 1 - r ^ 2 := by nlinarith
    have hfrac : 0 ≤ 2 * r / (1 - r ^ 2) := div_nonneg (by linarith) hden.le
    linarith

private theorem mixTheta_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 ≤ mixTheta r := by
  rw [mixTheta_def, mixIndex_def]
  have hden : 0 < 1 - r ^ 2 := by nlinarith
  have hnonneg : 0 ≤ 1 + 2 * r / (1 - r ^ 2) := by
    have : 0 ≤ 2 * r / (1 - r ^ 2) := div_nonneg (by linarith) hden.le
    linarith
  linarith [Nat.floor_le hnonneg]

private theorem mixTheta_lt_one {r : ℝ} : mixTheta r < 1 := by
  rw [mixTheta_def, mixIndex_def]
  linarith [Nat.lt_floor_add_one (1 + 2 * r / (1 - r ^ 2))]

private theorem mixIndex_cast_eq {r : ℝ} :
    (mixIndex r : ℝ) = 1 + 2 * r / (1 - r ^ 2) - mixTheta r := by
  rw [mixTheta_def]
  ring

private theorem mixWeights_sum_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ((1 - mixTheta r) * polyA (mixIndex r) r +
      mixTheta r * polyA ((mixIndex r : ℝ) + 1) r) / (1 + r) ^ 2 = 1 := by
  have hr_pos : 0 < 1 + r := by linarith
  have h1mr : 1 - r ^ 2 ≠ 0 := by nlinarith
  rw [mixIndex_cast_eq, polyA_def, polyA_def]
  field_simp [hr_pos.ne', h1mr]
  ring

/-- Every critical-mixture correlation satisfies `|mixCorr r j| ≤ 1` for `0 ≤ r < 1`. -/
theorem abs_mixCorr_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    |mixCorr r j| ≤ 1 := by
  have hN := one_le_mixIndex hr0 hr1
  have hN0_real : (1 : ℝ) ≤ (mixIndex r : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hN
  have hN1_real : (1 : ℝ) ≤ (mixIndex r : ℝ) + 1 := by linarith
  have hth0 := mixTheta_nonneg hr0 hr1
  have hth1 : mixTheta r ≤ 1 := mixTheta_lt_one.le
  have hr_abs : |r| ≤ 1 := by rw [abs_of_nonneg hr0]; exact hr1.le
  have hA0 := (polyA_pos_of_one_le hN0_real hr_abs).le
  have hA1 := (polyA_pos_of_one_le hN1_real hr_abs).le
  have hw0 : 0 ≤ (1 - mixTheta r) * polyA (mixIndex r) r := mul_nonneg (by linarith) hA0
  have hw1 : 0 ≤ mixTheta r * polyA ((mixIndex r : ℝ) + 1) r := mul_nonneg hth0 hA1
  have hden : 0 < (1 + r) ^ 2 := by positivity
  rw [mixCorr_def, abs_div, abs_of_pos hden]
  have htri :
      |(1 - mixTheta r) * polyA (mixIndex r) r * dupCorr (mixIndex r) j +
        mixTheta r * polyA ((mixIndex r : ℝ) + 1) r * dupCorr (mixIndex r + 1) j| ≤
      (1 - mixTheta r) * polyA (mixIndex r) r +
        mixTheta r * polyA ((mixIndex r : ℝ) + 1) r := by
    calc
      _ ≤ |(1 - mixTheta r) * polyA (mixIndex r) r * dupCorr (mixIndex r) j| +
            |mixTheta r * polyA ((mixIndex r : ℝ) + 1) r * dupCorr (mixIndex r + 1) j| :=
          abs_add_le _ _
      _ = (1 - mixTheta r) * polyA (mixIndex r) r * |dupCorr (mixIndex r) j| +
            mixTheta r * polyA ((mixIndex r : ℝ) + 1) r * |dupCorr (mixIndex r + 1) j| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by linarith : 0 ≤ 1 - mixTheta r), abs_of_nonneg hA0,
            abs_of_nonneg hth0, abs_of_nonneg hA1]
      _ ≤ (1 - mixTheta r) * polyA (mixIndex r) r * 1 +
            mixTheta r * polyA ((mixIndex r : ℝ) + 1) r * 1 := by
          gcongr
          · exact abs_dupCorr_le_one hN j
          · exact abs_dupCorr_le_one (by omega) j
      _ = (1 - mixTheta r) * polyA (mixIndex r) r +
            mixTheta r * polyA ((mixIndex r : ℝ) + 1) r := by ring
  rw [div_le_one hden]
  have hsum := mixWeights_sum_one hr0 hr1
  rw [div_eq_one_iff_eq hden.ne'] at hsum
  linarith

private theorem polyB_pos {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hz : |z| ≤ 1) :
    0 < polyA ((mixIndex r : ℝ) + 1 - mixTheta r) z -
      mixTheta r * (1 - mixTheta r) * (1 + z) ^ 2 := by
  have hN : (1 : ℝ) ≤ (mixIndex r : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr (one_le_mixIndex hr0 hr1)
  have hth0 := mixTheta_nonneg hr0 hr1
  have hth1 : mixTheta r ≤ 1 := mixTheta_lt_one.le
  have hA_ge : 1 + z ^ 2 ≤ polyA ((mixIndex r : ℝ) + 1 - mixTheta r) z := by
    have hz2 : z ^ 2 ≤ 1 := by nlinarith [abs_le.mp hz]
    rw [polyA_def]
    nlinarith [sq_nonneg z]
  have hth_prod : mixTheta r * (1 - mixTheta r) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (mixTheta r - 1 / 2)]
  have hsq_le : (1 + z) ^ 2 ≤ 2 * (1 + z ^ 2) := by
    nlinarith [sq_nonneg (1 - z)]
  have h1z2 : 0 < 1 + z ^ 2 := by positivity
  nlinarith [sq_nonneg (1 + z)]

/-- Exact factorization `\eqref{eq:binary-ratio}` for the critical mixture generating function
`mixGenFunc r z`: `(1 - r z) g(z) - 1` vanishes to order one at `z = 0` and `z = r` and has
strictly controlled sign on `(-1, 1)`. -/
theorem mixGenFunc_ratio_identity {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℝ} (hz : |z| ≤ 1) :
    (1 - r * z) * mixGenFunc r z - 1 =
      -((1 - r) / (1 + r)) *
        (z * (z - r) *
          (polyA ((mixIndex r : ℝ) + 1 - mixTheta r) z -
            mixTheta r * (1 - mixTheta r) * (1 + z) ^ 2)) /
        (polyA (mixIndex r) z * polyA ((mixIndex r : ℝ) + 1) z) := by
  have hN := one_le_mixIndex hr0 hr1
  have hN0_real : (1 : ℝ) ≤ (mixIndex r : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hN
  have hN1_real : (1 : ℝ) ≤ (mixIndex r : ℝ) + 1 := by linarith
  have hA0_pos := polyA_pos_of_one_le hN0_real hz
  have hA1_pos := polyA_pos_of_one_le hN1_real hz
  have hrp_pos : 0 < 1 + r := by linarith
  have h1mr_pos : 0 < 1 - r ^ 2 := by nlinarith
  rw [mixGenFunc_def, genFuncN_def, genFuncN_def]
  push_cast
  simp only [polyA_def] at hA0_pos hA1_pos ⊢
  have hA0' : 0 < (mixIndex r : ℝ) + z ^ 2 * (2 - (mixIndex r : ℝ)) := by linarith
  have hA1' : 0 < (mixIndex r : ℝ) + 1 + z ^ 2 * (2 - ((mixIndex r : ℝ) + 1)) := by linarith
  field_simp
  rw [mixIndex_cast_eq]
  field_simp
  ring

/-- Generating identity and nonpositivity bound `\eqref{eq:binary-ratio}` for `mixCorr r` and
`mixGenFunc r`: for all `0 ≤ r < 1` and `|z| < 1`, the ratio integral `∫ (D_r / D_z) dμ_*`
is at most `1`. -/
theorem mixCorr_ratio_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℝ} (hz : |z| < 1) :
    (1 + 2 * ∑' j : ℕ, z ^ (j + 1) * mixCorr r (j + 1) = (1 - z ^ 2) * mixGenFunc r z) ∧
    (z ≠ 0 → ((z - r) / z) * ((1 - r * z) * mixGenFunc r z - 1) ≤ 0) ∧
    r * mixGenFunc r 0 ≤ 1 := by
  have hN := one_le_mixIndex hr0 hr1
  have hN0_real : (1 : ℝ) ≤ (mixIndex r : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hN
  have hN1_real : (1 : ℝ) ≤ (mixIndex r : ℝ) + 1 := by linarith
  have hr_abs : |r| ≤ 1 := by rw [abs_of_nonneg hr0]; exact hr1.le
  have hrp_sq : 0 < (1 + r) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h0 := dupCorr_generating_identity hN hz
    have h1 := dupCorr_generating_identity (by omega : 1 ≤ mixIndex r + 1) hz
    have hgeom : Summable (fun j : ℕ ↦ |z| ^ (j + 1)) :=
      (summable_geometric_of_lt_one (abs_nonneg z) hz).comp_injective (add_left_injective 1)
    have hsum0 : Summable (fun j : ℕ ↦ z ^ (j + 1) * dupCorr (mixIndex r) (j + 1)) := by
      refine Summable.of_norm_bounded hgeom fun j ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg z) _) (abs_dupCorr_le_one hN _)
    have hsum1 : Summable (fun j : ℕ ↦ z ^ (j + 1) * dupCorr (mixIndex r + 1) (j + 1)) := by
      refine Summable.of_norm_bounded hgeom fun j ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg z) _)
        (abs_dupCorr_le_one (by omega) _)
    set c0 : ℝ := ((1 - mixTheta r) * polyA (mixIndex r) r) / (1 + r) ^ 2
    set c1 : ℝ := (mixTheta r * polyA ((mixIndex r : ℝ) + 1) r) / (1 + r) ^ 2
    have hfun : (fun j : ℕ ↦ z ^ (j + 1) * mixCorr r (j + 1)) =
        (fun j : ℕ ↦ c0 * (z ^ (j + 1) * dupCorr (mixIndex r) (j + 1)) +
          c1 * (z ^ (j + 1) * dupCorr (mixIndex r + 1) (j + 1))) := by
      ext j
      rw [mixCorr_def]
      dsimp [c0, c1]
      ring
    rw [hfun, (hsum0.mul_left c0).tsum_add (hsum1.mul_left c1),
      tsum_mul_left, tsum_mul_left]
    have hweights : c0 + c1 = 1 := by
      dsimp [c0, c1]
      rw [← add_div]
      exact mixWeights_sum_one hr0 hr1
    have hg : mixGenFunc r z = c0 * genFuncN (mixIndex r) z +
        c1 * genFuncN (mixIndex r + 1) z := by
      rw [mixGenFunc_def]
      dsimp [c0, c1]
      ring
    rw [hg]
    calc
      1 + 2 * (c0 * ∑' j, z ^ (j + 1) * dupCorr (mixIndex r) (j + 1) +
            c1 * ∑' j, z ^ (j + 1) * dupCorr (mixIndex r + 1) (j + 1))
        = c0 * (1 + 2 * ∑' j, z ^ (j + 1) * dupCorr (mixIndex r) (j + 1)) +
            c1 * (1 + 2 * ∑' j, z ^ (j + 1) * dupCorr (mixIndex r + 1) (j + 1)) := by
          linear_combination -hweights
      _ = c0 * ((1 - z ^ 2) * genFuncN (mixIndex r) z) +
            c1 * ((1 - z ^ 2) * genFuncN (mixIndex r + 1) z) := by
          rw [h0, h1]
      _ = (1 - z ^ 2) * (c0 * genFuncN (mixIndex r) z + c1 * genFuncN (mixIndex r + 1) z) := by
          ring
  · intro hz0
    rw [mixGenFunc_ratio_identity hr0 hr1 hz.le]
    have hA0 := polyA_pos_of_one_le (Nat.one_le_cast.mpr hN) hz.le
    have hA1 := polyA_pos_of_one_le hN1_real hz.le
    have hB := polyB_pos hr0 hr1 hz.le
    have hfactor : ((z - r) / z) *
        (-((1 - r) / (1 + r)) *
          (z * (z - r) *
            (polyA ((mixIndex r : ℝ) + 1 - mixTheta r) z -
              mixTheta r * (1 - mixTheta r) * (1 + z) ^ 2)) /
          (polyA (mixIndex r) z * polyA ((mixIndex r : ℝ) + 1) z)) =
        -(((1 - r) / (1 + r)) *
          ((z - r) ^ 2 *
            (polyA ((mixIndex r : ℝ) + 1 - mixTheta r) z -
              mixTheta r * (1 - mixTheta r) * (1 + z) ^ 2)) /
          (polyA (mixIndex r) z * polyA ((mixIndex r : ℝ) + 1) z)) := by
      field_simp [hz0]
    rw [hfactor, neg_nonpos]
    have h1mr : 0 ≤ (1 - r) / (1 + r) := div_nonneg (by linarith) (by linarith)
    exact div_nonneg (mul_nonneg h1mr (mul_nonneg (sq_nonneg _) hB.le)) (mul_pos hA0 hA1).le
  · have h0 := mixGenFunc_ratio_identity hr0 hr1 (by simp : |(0 : ℝ)| ≤ 1)
    simp only [mul_zero, sub_zero, zero_mul, zero_div] at h0
    have hg0 : mixGenFunc r 0 = 1 := by linarith
    rw [hg0, mul_one]
    exact hr1.le

/-- First-lag ratio bound `1 + r^2 - 2 r R_1^* ≤ 1` needed for the `z = 0` endpoint of
`\eqref{eq:binary-ratio}`. -/
theorem mixCorr_one_ratio_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 + r ^ 2 - 2 * r * mixCorr r 1 ≤ 1 := by
  have hN := one_le_mixIndex hr0 hr1
  have hNpos : (0 : ℝ) < (mixIndex r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℝ) < (mixIndex r : ℝ) + 1 := by linarith
  have hd0 : dupCorr (mixIndex r) 1 = (1 + (-(1 / (mixIndex r : ℝ)))) / 2 := by
    rw [dupCorr_def]
    simp [one_div]
  have hd1 : dupCorr (mixIndex r + 1) 1 = (1 + (-(1 / ((mixIndex r : ℝ) + 1)))) / 2 := by
    rw [dupCorr_def]
    simp [one_div]
  have hB0 : 0 < polyA ((mixIndex r : ℝ) + 1 - mixTheta r) 0 -
      mixTheta r * (1 - mixTheta r) * (1 + 0) ^ 2 :=
    polyB_pos hr0 hr1 (by simp)
  have hdiff : 1 - (1 + r ^ 2 - 2 * r * mixCorr r 1) =
      ((1 - r) / (1 + r)) * r ^ 2 *
        (polyA ((mixIndex r : ℝ) + 1 - mixTheta r) 0 -
          mixTheta r * (1 - mixTheta r) * (1 + 0) ^ 2) /
        ((mixIndex r : ℝ) * ((mixIndex r : ℝ) + 1)) := by
    rw [mixCorr_def, hd0, hd1]
    simp only [polyA_def]
    have hrp_pos : 0 < 1 + r := by linarith
    have h1mr_pos : 0 < 1 - r ^ 2 := by nlinarith
    field_simp
    rw [mixIndex_cast_eq]
    field_simp
    ring
  have hnonneg : 0 ≤ 1 - (1 + r ^ 2 - 2 * r * mixCorr r 1) := by
    rw [hdiff]
    have h1mr_pos : 0 ≤ (1 - r) / (1 + r) := div_nonneg (by linarith) (by linarith)
    exact div_nonneg (mul_nonneg (mul_nonneg h1mr_pos (sq_nonneg r)) hB0.le)
      (mul_pos hNpos hN1pos).le
  linarith

/-! ### Finite Random-Flip Walk & Duplicated Word Distribution (`\label{sec:appendix}`) -/

/-- Real sign encoding `true ↦ 1`, `false ↦ -1`. -/
def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

theorem signVal_def (b : Bool) : signVal b = if b then 1 else -1 := by
  unfold signVal; rfl

@[simp]
theorem signVal_true : signVal true = 1 := by
  simp [signVal]

@[simp]
theorem signVal_false : signVal false = -1 := by
  simp [signVal]

theorem signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> norm_num

theorem signVal_sq (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num

theorem abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num

theorem signVal_eq_one_or_neg_one (b : Bool) : signVal b = 1 ∨ signVal b = -1 := by
  cases b <;> simp

private def walkStep {N : ℕ} (σ : Fin N → Bool) (i : Fin N) : Fin N → Bool :=
  Function.update σ i (!σ i)

private def walkAt {N T : ℕ} (σ : Fin N → Bool) (c : Fin T → Fin N) : ℕ → (Fin N → Bool)
  | 0 => σ
  | s + 1 => if h : s < T then walkStep (walkAt σ c s) (c ⟨s, h⟩) else walkAt σ c s

private theorem walkAt_not {N T : ℕ} (σ : Fin N → Bool) (c : Fin T → Fin N) (s : ℕ) :
    walkAt (fun j ↦ !σ j) c s = fun j ↦ !(walkAt σ c s j) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [walkAt, ih]
    split_ifs with h
    · ext j
      simp only [walkStep, Function.update_apply]
      split_ifs <;> rfl
    · rfl

private theorem signVal_walkAt {N T : ℕ} (σ : Fin N → Bool) (c : Fin T → Fin N)
    (s : ℕ) (j : Fin N) :
    signVal (walkAt σ c s j) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun u : Fin T ↦ u.1 < s ∧ c u = j)).card *
        signVal (σ j) := by
  induction s with
  | zero =>
    simp [walkAt]
  | succ s ih =>
    simp only [walkAt]
    split_ifs with h
    · by_cases hcj : c ⟨s, h⟩ = j
      · have hfilt :
            (Finset.univ.filter (fun u : Fin T ↦ u.1 < s + 1 ∧ c u = j)) =
            insert ⟨s, h⟩ (Finset.univ.filter (fun u : Fin T ↦ u.1 < s ∧ c u = j)) := by
          ext u
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          constructor
          · rintro ⟨hu1, hcu⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu1 with hlt | heq
            · exact Or.inr ⟨hlt, hcu⟩
            · exact Or.inl heq
          · rintro (heq | ⟨hlt, hcu⟩)
            · have hu_eq : u = ⟨s, h⟩ := Fin.ext heq
              rw [hu_eq]
              exact ⟨Nat.lt_succ_self s, congrArg Fin.val hcj⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hcu⟩
        have hnotmem :
            (⟨s, h⟩ : Fin T) ∉
              Finset.univ.filter (fun u : Fin T ↦ u.1 < s ∧ c u = j) := by
          simp
        rw [hfilt, Finset.card_insert_of_notMem hnotmem]
        simp only [walkStep, Function.update_apply, hcj, ↓reduceIte, signVal_not, ih, pow_succ']
        ring
      · have hfilt :
            (Finset.univ.filter (fun u : Fin T ↦ u.1 < s + 1 ∧ c u = j)) =
            Finset.univ.filter (fun u : Fin T ↦ u.1 < s ∧ c u = j) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hu1, hcu⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu1 with hlt | heq
            · exact ⟨hlt, hcu⟩
            · exfalso
              apply hcj
              convert hcu using 2
              exact Fin.ext heq.symm
          · rintro ⟨hlt, hcu⟩
            exact ⟨Nat.lt_succ_of_lt hlt, hcu⟩
        have hcj' : j ≠ c ⟨s, h⟩ := Ne.symm hcj
        rw [hfilt]
        simp only [walkStep, Function.update_apply, hcj', ↓reduceIte, ih]
    · have hfilt :
          (Finset.univ.filter (fun u : Fin T ↦ u.1 < s + 1 ∧ c u = j)) =
          (Finset.univ.filter (fun u : Fin T ↦ u.1 < s ∧ c u = j)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hu : u.1 < s := by omega
        simp [hu, Nat.lt_succ_of_lt hu]
      rw [hfilt, ih]

private theorem sum_signVal_mul_signVal {N : ℕ} (i₀ i₁ : Fin N) :
    ∑ σ : Fin N → Bool, signVal (σ i₀) * signVal (σ i₁) =
      if i₀ = i₁ then (2 : ℝ) ^ N else 0 := by
  split_ifs with h
  · subst h
    simp [signVal_sq]
  · have hbij :
        ∑ σ : Fin N → Bool,
          signVal (Function.update σ i₀ (!σ i₀) i₀) *
            signVal (Function.update σ i₀ (!σ i₀) i₁) =
        ∑ σ : Fin N → Bool, signVal (σ i₀) * signVal (σ i₁) := by
      refine Finset.sum_bij (fun σ _ ↦ Function.update σ i₀ (!σ i₀))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
      · intro σ₁ _ σ₂ _ heq
        ext j
        have hj := congrFun heq j
        simp only [Function.update_apply] at hj
        split_ifs at hj with hji
        · subst hji
          have hj' := congrArg Bool.not hj
          simpa using hj'
        · exact hj
      · intro σ _
        refine ⟨Function.update σ i₀ (!σ i₀), Finset.mem_univ _, ?_⟩
        ext j
        simp only [Function.update_apply]
        split_ifs with hji
        · subst hji; simp
        · rfl
    have hneg :
        ∑ σ : Fin N → Bool,
          signVal (Function.update σ i₀ (!σ i₀) i₀) *
            signVal (Function.update σ i₀ (!σ i₀) i₁) =
        -(∑ σ : Fin N → Bool, signVal (σ i₀) * signVal (σ i₁)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Ne.symm h, signVal_not]
    linarith

private def stepSign {N T : ℕ} (σ : Fin N → Bool) (c : Fin T → Fin N)
    (s : ℕ) (hs : s < T) : ℝ :=
  signVal (walkAt σ c s (c ⟨s, hs⟩))

private theorem avg_stepSign_pair {N T : ℕ} (hN : 1 ≤ N) {s₁ s₂ : ℕ}
    (hs₁ : s₁ ≤ s₂) (hs₂ : s₂ < T) :
    (∑ σ : Fin N → Bool, ∑ c : Fin T → Fin N,
      stepSign σ c s₁ (Nat.lt_of_le_of_lt hs₁ hs₂) * stepSign σ c s₂ hs₂) /
        ((2 : ℝ) ^ N * (N : ℝ) ^ T) =
      signCorr N (s₂ - s₁) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hNTpos : (0 : ℝ) < (N : ℝ) ^ T := by positivity
  rcases eq_or_lt_of_le hs₁ with rfl | hlt
  · have hone : ∀ (σ : Fin N → Bool) (c : Fin T → Fin N),
        stepSign σ c s₁ hs₂ * stepSign σ c s₁ hs₂ = 1 :=
      fun σ c ↦ signVal_sq _
    simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, Nat.sub_self,
      signCorr_zero]
    exact div_self (mul_pos h2pos hNTpos).ne'
  · rw [Finset.sum_comm]
    have hinner : ∀ c : Fin T → Fin N,
        (∑ σ : Fin N → Bool,
          stepSign σ c s₁ (Nat.lt_of_lt_of_le hlt hs₂.le) * stepSign σ c s₂ hs₂) =
        if c ⟨s₁, Nat.lt_of_lt_of_le hlt hs₂.le⟩ = c ⟨s₂, hs₂⟩ then
          (2 : ℝ) ^ N *
            (-1 : ℝ) ^ (Finset.univ.filter (fun u : Fin T ↦
              s₁ ≤ u.1 ∧ u.1 < s₂ ∧ c u = c ⟨s₂, hs₂⟩)).card
        else 0 := by
      intro c
      have hterm : ∀ σ : Fin N → Bool,
          stepSign σ c s₁ (Nat.lt_of_lt_of_le hlt hs₂.le) * stepSign σ c s₂ hs₂ =
          ((-1 : ℝ) ^ (Finset.univ.filter (fun u : Fin T ↦
              u.1 < s₁ ∧ c u = c ⟨s₁, Nat.lt_of_lt_of_le hlt hs₂.le⟩)).card *
            (-1 : ℝ) ^ (Finset.univ.filter (fun u : Fin T ↦
              u.1 < s₂ ∧ c u = c ⟨s₂, hs₂⟩)).card) *
          (signVal (σ (c ⟨s₁, Nat.lt_of_lt_of_le hlt hs₂.le⟩)) *
            signVal (σ (c ⟨s₂, hs₂⟩))) := by
        intro σ
        simp only [stepSign, signVal_walkAt]
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_signVal_mul_signVal]
      split_ifs with hceq
      · rw [hceq, mul_comm]
        congr 1
        rw [← pow_add]
        have hdisj : Disjoint
            (Finset.univ.filter (fun u : Fin T ↦ u.1 < s₁ ∧ c u = c ⟨s₂, hs₂⟩))
            (Finset.univ.filter (fun u : Fin T ↦ s₁ ≤ u.1 ∧ u.1 < s₂ ∧ c u = c ⟨s₂, hs₂⟩)) := by
          rw [Finset.disjoint_filter]
          intro u _ hu1 hu2
          omega
        have hunion :
            (Finset.univ.filter (fun u : Fin T ↦ u.1 < s₁ ∧ c u = c ⟨s₂, hs₂⟩)) ∪
              (Finset.univ.filter (fun u : Fin T ↦ s₁ ≤ u.1 ∧ u.1 < s₂ ∧ c u = c ⟨s₂, hs₂⟩)) =
            Finset.univ.filter (fun u : Fin T ↦ u.1 < s₂ ∧ c u = c ⟨s₂, hs₂⟩) := by
          ext u
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [← hunion, Finset.card_union_of_disjoint hdisj, pow_add]
        have hsq : ((-1 : ℝ) ^
            (Finset.univ.filter (fun u : Fin T ↦ u.1 < s₁ ∧ c u = c ⟨s₂, hs₂⟩)).card) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        calc
          _ = ((-1 : ℝ) ^
                (Finset.univ.filter (fun u : Fin T ↦ u.1 < s₁ ∧ c u = c ⟨s₂, hs₂⟩)).card) ^ 2 *
              (-1 : ℝ) ^
                (Finset.univ.filter (fun u : Fin T ↦
                  s₁ ≤ u.1 ∧ u.1 < s₂ ∧ c u = c ⟨s₂, hs₂⟩)).card := by ring
          _ = (-1 : ℝ) ^
                (Finset.univ.filter (fun u : Fin T ↦
                  s₁ ≤ u.1 ∧ u.1 < s₂ ∧ c u = c ⟨s₂, hs₂⟩)).card := by rw [hsq, one_mul]
      · simp
    simp_rw [hinner]
    have hsum_i0 :
        (∑ c : Fin T → Fin N,
          if c ⟨s₁, Nat.lt_of_lt_of_le hlt hs₂.le⟩ = c ⟨s₂, hs₂⟩ then
            (2 : ℝ) ^ N *
              (-1 : ℝ) ^ (Finset.univ.filter (fun u : Fin T ↦
                s₁ ≤ u.1 ∧ u.1 < s₂ ∧ c u = c ⟨s₂, hs₂⟩)).card
          else 0) =
        (2 : ℝ) ^ N * ∑ i₀ : Fin N, ∑ c : Fin T → Fin N,
          ∏ u : Fin T,
            if u.1 = s₁ then (if c u = i₀ then (-1 : ℝ) else 0)
            else if u.1 = s₂ then (if c u = i₀ then (1 : ℝ) else 0)
            else if s₁ < u.1 ∧ u.1 < s₂ then (if c u = i₀ then (-1 : ℝ) else 1)
            else 1 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs with hceq
      · rw [Finset.sum_eq_single (c ⟨s₂, hs₂⟩)]
        · congr 1
          have hprod :
              (∏ u : Fin T,
                if u.1 = s₁ then (if c u = c ⟨s₂, hs₂⟩ then (-1 : ℝ) else 0)
                else if u.1 = s₂ then (if c u = c ⟨s₂, hs₂⟩ then (1 : ℝ) else 0)
                else if s₁ < u.1 ∧ u.1 < s₂ then (if c u = c ⟨s₂, hs₂⟩ then (-1 : ℝ) else 1)
                else 1) =
              ∏ u : Fin T,
                if s₁ ≤ u.1 ∧ u.1 < s₂ ∧ c u = c ⟨s₂, hs₂⟩ then (-1 : ℝ) else 1 := by
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            by_cases hu1 : u.1 = s₁
            · have hu_eq : u = ⟨s₁, Nat.lt_of_lt_of_le hlt hs₂.le⟩ := Fin.ext hu1
              subst hu_eq
              simp [hceq, hlt]
            · by_cases hu2 : u.1 = s₂
              · have hu_eq : u = ⟨s₂, hs₂⟩ := Fin.ext hu2
                subst hu_eq
                simp [hu1]
              · split_ifs with hmid hcu <;> simp_all <;> omega
          rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        · intro i₀ _ hi0
          have hzero :
              (∏ u : Fin T,
                if u.1 = s₁ then (if c u = i₀ then (-1 : ℝ) else 0)
                else if u.1 = s₂ then (if c u = i₀ then (1 : ℝ) else 0)
                else if s₁ < u.1 ∧ u.1 < s₂ then (if c u = i₀ then (-1 : ℝ) else 1)
                else 1) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ (⟨s₂, hs₂⟩ : Fin T)) ?_
            simp [Ne.symm hi0]
          rw [hzero, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · symm
        refine Finset.sum_eq_zero fun i₀ _ ↦ ?_
        have hzero :
            (∏ u : Fin T,
              if u.1 = s₁ then (if c u = i₀ then (-1 : ℝ) else 0)
              else if u.1 = s₂ then (if c u = i₀ then (1 : ℝ) else 0)
              else if s₁ < u.1 ∧ u.1 < s₂ then (if c u = i₀ then (-1 : ℝ) else 1)
              else 1) = 0 := by
          by_cases h1 : c ⟨s₁, Nat.lt_of_lt_of_le hlt hs₂.le⟩ = i₀
          · refine Finset.prod_eq_zero (Finset.mem_univ (⟨s₂, hs₂⟩ : Fin T)) ?_
            have h2 : c ⟨s₂, hs₂⟩ ≠ i₀ := by rw [← h1]; exact Ne.symm hceq
            simp [h2]
          · refine Finset.prod_eq_zero
              (Finset.mem_univ (⟨s₁, Nat.lt_of_lt_of_le hlt hs₂.le⟩ : Fin T)) ?_
            simp [h1]
        rw [hzero, mul_zero]
    rw [hsum_i0]
    have hprod_sum : ∀ i₀ : Fin N,
        (∑ c : Fin T → Fin N,
          ∏ u : Fin T,
            if u.1 = s₁ then (if c u = i₀ then (-1 : ℝ) else 0)
            else if u.1 = s₂ then (if c u = i₀ then (1 : ℝ) else 0)
            else if s₁ < u.1 ∧ u.1 < s₂ then (if c u = i₀ then (-1 : ℝ) else 1)
            else 1) =
        -((N : ℝ) - 2) ^ (s₂ - s₁ - 1) * (N : ℝ) ^ (T - 1 - (s₂ - s₁)) := by
      intro i₀
      let g : Fin T → Fin N → ℝ := fun u x ↦
        if u.1 = s₁ then (if x = i₀ then (-1 : ℝ) else 0)
        else if u.1 = s₂ then (if x = i₀ then (1 : ℝ) else 0)
        else if s₁ < u.1 ∧ u.1 < s₂ then (if x = i₀ then (-1 : ℝ) else 1)
        else 1
      change (∑ c : Fin T → Fin N, ∏ u : Fin T, g u (c u)) = _
      rw [← Fintype.prod_sum]
      have hfactor : ∀ u : Fin T,
          (∑ x : Fin N, g u x) =
          if u.1 = s₁ then (-1 : ℝ)
          else if u.1 = s₂ then (1 : ℝ)
          else if s₁ < u.1 ∧ u.1 < s₂ then ((N : ℝ) - 2)
          else (N : ℝ) := by
        intro u
        dsimp [g]
        by_cases hu1 : u.1 = s₁
        · simp [hu1]
        · by_cases hu2 : u.1 = s₂
          · simp [hu2]
          · by_cases hmid : s₁ < u.1 ∧ u.1 < s₂
            · simp only [hu1, hu2, hmid, and_self, ↓reduceIte]
              have hsplit : (∑ x : Fin N, if x = i₀ then (-1 : ℝ) else 1) =
                  (-1 : ℝ) + ∑ x ∈ Finset.univ.erase i₀, (1 : ℝ) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
                simp only [↓reduceIte, add_right_inj]
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                simp [Finset.ne_of_mem_erase hx]
              rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                Nat.cast_sub hN, Nat.cast_one]
              ring
            · simp [hu1, hu2, hmid]
      simp_rw [hfactor]
      let u₁ : Fin T := ⟨s₁, Nat.lt_of_lt_of_le hlt hs₂.le⟩
      let u₂ : Fin T := ⟨s₂, hs₂⟩
      have hs1_term : u₁ ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ hs1_term]
      have hs2_mem : u₂ ∈ Finset.univ.erase u₁ := by
        rw [Finset.mem_erase]
        exact ⟨by simp [u₁, u₂, Fin.ext_iff]; omega, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hs2_mem]
      have hu1_val : u₁.1 = s₁ := rfl
      have hu2_val : u₂.1 = s₂ := rfl
      have hu2_ne : s₂ ≠ s₁ := by omega
      simp only [hu1_val, hu2_val, hu2_ne, ↓reduceIte]
      set S_rest : Finset (Fin T) := (Finset.univ.erase u₁).erase u₂
      have hrest :
          (∏ u ∈ S_rest,
            if u.1 = s₁ then (-1 : ℝ)
            else if u.1 = s₂ then (1 : ℝ)
            else if s₁ < u.1 ∧ u.1 < s₂ then ((N : ℝ) - 2)
            else (N : ℝ)) =
          ∏ u ∈ S_rest, if s₁ < u.1 ∧ u.1 < s₂ then ((N : ℝ) - 2) else (N : ℝ) := by
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        simp only [S_rest, u₁, u₂, Finset.mem_erase] at hu
        have hne2 : u.1 ≠ s₂ := fun h ↦ hu.1 (Fin.ext h)
        have hne1 : u.1 ≠ s₁ := fun h ↦ hu.2.1 (Fin.ext h)
        simp [hne1, hne2]
      rw [hrest, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard_mid :
          (S_rest.filter (fun u : Fin T ↦ s₁ < u.1 ∧ u.1 < s₂)).card = s₂ - s₁ - 1 := by
        have heq : S_rest.filter (fun u : Fin T ↦ s₁ < u.1 ∧ u.1 < s₂) =
            (Finset.Ioo s₁ s₂).attach.map
              ⟨fun x ↦ ⟨x.1, Nat.lt_trans (Finset.mem_Ioo.mp x.2).2 hs₂⟩,
                fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
          ext u
          simp only [S_rest, u₁, u₂, Finset.mem_filter, Finset.mem_erase, Fin.ext_iff,
            Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ioo]
          constructor
          · rintro ⟨⟨_, _⟩, h1, h2⟩
            exact ⟨u.1, ⟨h1, h2⟩, rfl⟩
          · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
            refine ⟨⟨fun h ↦ by rw [h] at h2; exact Nat.lt_irrefl _ h2,
              fun h ↦ by rw [h] at h1; exact Nat.lt_irrefl _ h1, Finset.mem_univ _⟩, h1, h2⟩
        rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ioo]
      have hcard_other :
          (S_rest.filter (fun u : Fin T ↦ ¬(s₁ < u.1 ∧ u.1 < s₂))).card =
            T - 1 - (s₂ - s₁) := by
        have htot_card : S_rest.card = T - 2 := by
          simp only [S_rest, Finset.card_erase_of_mem hs2_mem,
            Finset.card_erase_of_mem hs1_term, Finset.card_univ, Fintype.card_fin]
          omega
        have hsdiff :
            S_rest.filter (fun u : Fin T ↦ ¬(s₁ < u.1 ∧ u.1 < s₂)) =
            S_rest \ S_rest.filter (fun u : Fin T ↦ s₁ < u.1 ∧ u.1 < s₂) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          tauto
        rw [hsdiff, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), htot_card, hcard_mid]
        omega
      rw [hcard_mid, hcard_other]
      ring
    simp_rw [hprod_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [signCorr_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), rhoParam_def]
    have hpow_split : (N : ℝ) ^ T = (N : ℝ) * (N : ℝ) * (N : ℝ) ^ (s₂ - s₁ - 1) *
        (N : ℝ) ^ (T - 1 - (s₂ - s₁)) := by
      have h1 : 1 ≤ s₂ - s₁ := by omega
      have h2 : s₂ - s₁ ≤ T - 1 := by omega
      have hexp : T = 1 + 1 + (s₂ - s₁ - 1) + (T - 1 - (s₂ - s₁)) := by omega
      conv_lhs => rw [hexp]
      rw [pow_add, pow_add, pow_add, pow_one]
    have hN_rho : (N : ℝ) * (1 - 2 / (N : ℝ)) = (N : ℝ) - 2 := by
      field_simp [hNpos.ne']
    rw [hpow_split, ← hN_rho, mul_pow]
    field_simp [h2pos.ne', hNpos.ne']

private def dupWord (N m : ℕ) (σ : Fin N → Bool) (c : Fin m → Fin N) (φ : Bool) :
    Fin m → Bool :=
  fun k ↦
    let idx := (k.1 + φ.toNat) / 2
    have hidx : idx < m := by
      cases φ <;> simp [idx] <;> omega
    walkAt σ c idx (c ⟨idx, hidx⟩)

private theorem dupWord_not (N m : ℕ) (σ : Fin N → Bool) (c : Fin m → Fin N) (φ : Bool) :
    dupWord N m (fun j ↦ !σ j) c φ = fun k ↦ !(dupWord N m σ c φ k) := by
  ext k
  simp only [dupWord, walkAt_not]

private noncomputable def wordProbN (N m : ℕ) (w : Fin m → Bool) : ℝ :=
  ((Finset.univ.filter (fun x : (Fin N → Bool) × (Fin m → Fin N) × Bool ↦
    dupWord N m x.1 x.2.1 x.2.2 = w)).card : ℝ) /
    ((2 : ℝ) ^ N * (N : ℝ) ^ m * 2)

private theorem wordProbN_nonneg (N m : ℕ) (w : Fin m → Bool) :
    0 ≤ wordProbN N m w := by
  unfold wordProbN
  positivity

private theorem sum_wordProbN_eq_one {N m : ℕ} (hN : 1 ≤ N) :
    ∑ w : Fin m → Bool, wordProbN N m w = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : (2 : ℝ) ^ N * (N : ℝ) ^ m * 2 ≠ 0 := by positivity
  simp only [wordProbN, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hden]
  have hcard :
      ∑ w : Fin m → Bool,
        (Finset.univ.filter (fun x : (Fin N → Bool) × (Fin m → Fin N) × Bool ↦
          dupWord N m x.1 x.2.1 x.2.2 = w)).card =
      (Finset.univ : Finset ((Fin N → Bool) × (Fin m → Fin N) × Bool)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Finset.disjoint_filter]
      intro x _ h1 h2
      exact hne (h1.symm.trans h2)
  have hcast := congrArg (Nat.cast (R := ℝ)) hcard
  rw [Nat.cast_sum] at hcast
  rw [hcast]
  simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

private theorem wordProbN_not (N m : ℕ) (w : Fin m → Bool) :
    wordProbN N m (fun k ↦ !w k) = wordProbN N m w := by
  simp only [wordProbN]
  congr 2
  refine Finset.card_bij (fun x _ ↦ ((fun j ↦ !x.1 j), x.2.1, x.2.2))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [dupWord_not, hx]
    ext k
    simp
  · simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨h1, h2, h3⟩
    ext1
    · ext j
      have hj := congrArg Bool.not (congrFun h1 j)
      simpa using hj
    · exact Prod.ext h2 h3
  · refine ⟨((fun j ↦ !y.1 j), y.2.1, y.2.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [dupWord_not, hy]
    · ext1
      · ext j; simp
      · rfl

private theorem sum_wordProbN_corr {N m : ℕ} (hN : 1 ≤ N) {r j : ℕ} (hrj : r + j < m) :
    ∑ w : Fin m → Bool,
      wordProbN N m w *
        signVal (w ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r j) hrj⟩) *
        signVal (w ⟨r + j, hrj⟩) =
      dupCorr N j := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : (2 : ℝ) ^ N * (N : ℝ) ^ m * 2 ≠ 0 := by positivity
  simp only [wordProbN, div_mul_eq_mul_div, ← Finset.sum_div]
  have hfib :
      (∑ w : Fin m → Bool,
        ((Finset.univ.filter (fun x : (Fin N → Bool) × (Fin m → Fin N) × Bool ↦
          dupWord N m x.1 x.2.1 x.2.2 = w)).card : ℝ) *
        signVal (w ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r j) hrj⟩) *
        signVal (w ⟨r + j, hrj⟩)) =
      ∑ x : (Fin N → Bool) × (Fin m → Fin N) × Bool,
        signVal (dupWord N m x.1 x.2.1 x.2.2 ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r j) hrj⟩) *
        signVal (dupWord N m x.1 x.2.1 x.2.2 ⟨r + j, hrj⟩) := by
    have hsplit : ∀ w : Fin m → Bool,
        ((Finset.univ.filter (fun x : (Fin N → Bool) × (Fin m → Fin N) × Bool ↦
          dupWord N m x.1 x.2.1 x.2.2 = w)).card : ℝ) *
        signVal (w ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r j) hrj⟩) *
        signVal (w ⟨r + j, hrj⟩) =
        ∑ x ∈ Finset.univ.filter (fun x : (Fin N → Bool) × (Fin m → Fin N) × Bool ↦
          dupWord N m x.1 x.2.1 x.2.2 = w),
          signVal (dupWord N m x.1 x.2.1 x.2.2 ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r j) hrj⟩) *
          signVal (dupWord N m x.1 x.2.1 x.2.2 ⟨r + j, hrj⟩) := by
      intro w
      have hconst :
          (∑ _x ∈ Finset.univ.filter (fun x : (Fin N → Bool) × (Fin m → Fin N) × Bool ↦
            dupWord N m x.1 x.2.1 x.2.2 = w),
            signVal (w ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r j) hrj⟩) *
            signVal (w ⟨r + j, hrj⟩)) =
          ((Finset.univ.filter (fun x : (Fin N → Bool) × (Fin m → Fin N) × Bool ↦
            dupWord N m x.1 x.2.1 x.2.2 = w)).card : ℝ) *
            (signVal (w ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r j) hrj⟩) *
              signVal (w ⟨r + j, hrj⟩)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [mul_assoc, ← hconst]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hx]
    simp_rw [hsplit]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Finset.disjoint_filter]
      intro x _ h1 h2
      exact hne (h1.symm.trans h2)
  rw [hfib]
  have hprod_sum :
      (∑ x : (Fin N → Bool) × (Fin m → Fin N) × Bool,
        signVal (dupWord N m x.1 x.2.1 x.2.2 ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r j) hrj⟩) *
        signVal (dupWord N m x.1 x.2.1 x.2.2 ⟨r + j, hrj⟩)) =
      (∑ σ : Fin N → Bool, ∑ c : Fin m → Fin N,
        stepSign σ c (r / 2) (by omega) * stepSign σ c ((r + j) / 2) (by omega)) +
      (∑ σ : Fin N → Bool, ∑ c : Fin m → Fin N,
        stepSign σ c ((r + 1) / 2) (by omega) * stepSign σ c ((r + j + 1) / 2) (by omega)) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, dupWord, stepSign, Bool.toNat_true,
      Bool.toNat_false, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hprod_sum, add_div]
  have hterm0 :
      (∑ σ : Fin N → Bool, ∑ c : Fin m → Fin N,
        stepSign σ c (r / 2) (by omega) * stepSign σ c ((r + j) / 2) (by omega)) /
        ((2 : ℝ) ^ N * (N : ℝ) ^ m * 2) =
      signCorr N ((r + j) / 2 - r / 2) / 2 := by
    rw [div_mul_eq_div_div, avg_stepSign_pair hN (by omega) (by omega)]
  have hterm1 :
      (∑ σ : Fin N → Bool, ∑ c : Fin m → Fin N,
        stepSign σ c ((r + 1) / 2) (by omega) * stepSign σ c ((r + j + 1) / 2) (by omega)) /
        ((2 : ℝ) ^ N * (N : ℝ) ^ m * 2) =
      signCorr N ((r + j + 1) / 2 - (r + 1) / 2) / 2 := by
    rw [div_mul_eq_div_div, avg_stepSign_pair hN (by omega) (by omega)]
  rw [hterm0, hterm1, dupCorr_def]
  split_ifs with hev
  · obtain ⟨k, rfl⟩ := hev
    have h1 : (r + (k + k)) / 2 - r / 2 = k := by omega
    have h2 : (r + (k + k) + 1) / 2 - (r + 1) / 2 = k := by omega
    have h3 : (k + k) / 2 = k := by omega
    rw [h1, h2, h3]
    ring
  · obtain ⟨b, rfl⟩ := Nat.not_even_iff_odd.mp hev
    rcases Nat.even_or_odd r with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have h1 : (a + a + (2 * b + 1)) / 2 - (a + a) / 2 = (2 * b + 1) / 2 := by
        have ha : (a + a) / 2 = a := by omega
        have hab : (a + a + (2 * b + 1)) / 2 = a + b := by omega
        have hb : (2 * b + 1) / 2 = b := by omega
        rw [ha, hab, hb]; omega
      have h2 : (a + a + (2 * b + 1) + 1) / 2 - (a + a + 1) / 2 = (2 * b + 1) / 2 + 1 := by
        have ha : (a + a + 1) / 2 = a := by omega
        have hab : (a + a + (2 * b + 1) + 1) / 2 = a + b + 1 := by omega
        have hb : (2 * b + 1) / 2 = b := by omega
        rw [ha, hab, hb]; omega
      rw [h1, h2]; ring
    · have h1 : (2 * a + 1 + (2 * b + 1)) / 2 - (2 * a + 1) / 2 = (2 * b + 1) / 2 + 1 := by
        have ha : (2 * a + 1) / 2 = a := by omega
        have hab : (2 * a + 1 + (2 * b + 1)) / 2 = a + b + 1 := by omega
        have hb : (2 * b + 1) / 2 = b := by omega
        rw [ha, hab, hb]; omega
      have h2 : (2 * a + 1 + (2 * b + 1) + 1) / 2 - (2 * a + 1 + 1) / 2 = (2 * b + 1) / 2 := by
        have ha : (2 * a + 1 + 1) / 2 = a + 1 := by omega
        have hab : (2 * a + 1 + (2 * b + 1) + 1) / 2 = a + b + 1 := by omega
        have hb : (2 * b + 1) / 2 = b := by omega
        rw [ha, hab, hb]; omega
      rw [h1, h2]; ring

/-! ### Stationary Mixture `m`-Word Distribution -/

/-- Stationary `m`-word probability distribution of the critical two-component mixture
`\eqref{eq:binary-mixture}`. -/
noncomputable def mixWordProb (r : ℝ) (m : ℕ) (w : Fin m → Bool) : ℝ :=
  let N := mixIndex r
  let theta := mixTheta r
  ((1 - theta) * polyA N r * wordProbN N m w +
    theta * polyA (N + 1) r * wordProbN (N + 1) m w) / (1 + r) ^ 2

private theorem mixWordProb_def (r : ℝ) (m : ℕ) (w : Fin m → Bool) :
    mixWordProb r m w =
      ((1 - mixTheta r) * polyA (mixIndex r) r * wordProbN (mixIndex r) m w +
        mixTheta r * polyA ((mixIndex r : ℝ) + 1) r * wordProbN (mixIndex r + 1) m w) /
        (1 + r) ^ 2 := by
  unfold mixWordProb; norm_num

/-- Nonnegativity of `mixWordProb r m w` for `0 ≤ r < 1`. -/
theorem mixWordProb_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) (w : Fin m → Bool) :
    0 ≤ mixWordProb r m w := by
  have hN := one_le_mixIndex hr0 hr1
  have hN0_real : (1 : ℝ) ≤ (mixIndex r : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hN
  have hN1_real : (1 : ℝ) ≤ (mixIndex r : ℝ) + 1 := by linarith
  have hth0 := mixTheta_nonneg hr0 hr1
  have hth1 : mixTheta r ≤ 1 := mixTheta_lt_one.le
  have hr_abs : |r| ≤ 1 := by rw [abs_of_nonneg hr0]; exact hr1.le
  have hA0 := (polyA_pos_of_one_le hN0_real hr_abs).le
  have hA1 := (polyA_pos_of_one_le hN1_real hr_abs).le
  rw [mixWordProb_def]
  exact div_nonneg
    (add_nonneg
      (mul_nonneg (mul_nonneg (by linarith) hA0) (wordProbN_nonneg _ _ _))
      (mul_nonneg (mul_nonneg hth0 hA1) (wordProbN_nonneg _ _ _)))
    (sq_nonneg _)

/-- Total probability mass of `mixWordProb r m` equals `1` for `0 ≤ r < 1`. -/
theorem sum_mixWordProb_eq_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ w : Fin m → Bool, mixWordProb r m w = 1 := by
  have hN := one_le_mixIndex hr0 hr1
  simp only [mixWordProb_def, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_wordProbN_eq_one hN, sum_wordProbN_eq_one (by omega : 1 ≤ mixIndex r + 1), mul_one]
  exact mixWeights_sum_one hr0 hr1

/-- Global sign-flip invariance `mixWordProb r m (fun k ↦ !w k) = mixWordProb r m w`. -/
theorem mixWordProb_not (r : ℝ) (m : ℕ) (w : Fin m → Bool) :
    mixWordProb r m (fun k ↦ !w k) = mixWordProb r m w := by
  simp only [mixWordProb_def, wordProbN_not]

/-- Exact lag-`j` correlation `mixCorr r j` of `mixWordProb r m` for `r₀ + j < m`. -/
theorem sum_mixWordProb_corr {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {m r₀ j : ℕ}
    (hrj : r₀ + j < m) :
    ∑ w : Fin m → Bool,
      mixWordProb r m w *
        signVal (w ⟨r₀, Nat.lt_of_le_of_lt (Nat.le_add_right r₀ j) hrj⟩) *
        signVal (w ⟨r₀ + j, hrj⟩) =
      mixCorr r j := by
  have hN := one_le_mixIndex hr0 hr1
  have hterm : ∀ w : Fin m → Bool,
      mixWordProb r m w *
        signVal (w ⟨r₀, Nat.lt_of_le_of_lt (Nat.le_add_right r₀ j) hrj⟩) *
        signVal (w ⟨r₀ + j, hrj⟩) =
      (((1 - mixTheta r) * polyA (mixIndex r) r) *
        (wordProbN (mixIndex r) m w *
          signVal (w ⟨r₀, Nat.lt_of_le_of_lt (Nat.le_add_right r₀ j) hrj⟩) *
          signVal (w ⟨r₀ + j, hrj⟩)) +
       (mixTheta r * polyA ((mixIndex r : ℝ) + 1) r) *
        (wordProbN (mixIndex r + 1) m w *
          signVal (w ⟨r₀, Nat.lt_of_le_of_lt (Nat.le_add_right r₀ j) hrj⟩) *
          signVal (w ⟨r₀ + j, hrj⟩))) / (1 + r) ^ 2 := by
    intro w
    rw [mixWordProb_def]
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_wordProbN_corr hN hrj, sum_wordProbN_corr (by omega : 1 ≤ mixIndex r + 1) hrj,
    mixCorr_def]

end Papers.arxiv_2609_39895
