module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Cacchiò, "Local Bifurcations from
   Single-Mode Traveling Waves in the Filamentation Equation", arXiv:2609.23145 (v1),
   https://arxiv.org/abs/2609.23145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Papers.arxiv_2609_23145.NullStructure
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# Linearized Operator, Invariant Block Decomposition, and Fredholm Property

This module formalizes Section 3 of *"Local Bifurcations from
Single-Mode Traveling Waves in the Filamentation Equation"* (`arXiv:2609.23145`):
the Fréchet derivative $L(\lambda) := D_\Phi \mathcal{F}(\Phi_0(\lambda), \lambda)$ along the
trivial branch, the local formula for $D\mathcal{C}_\sigma(\Phi_0(\lambda))$, the Fourier block
decomposition into $2 \times 2$ symmetric blocks $M^{(q)}(\lambda)$, carrier scalar
$-2\lambda(k - \sigma)$, and high-frequency tail $\mathcal{D}_r(\lambda)$, symmetry with respect
to the real $L^2(\mathbb{T})$ pairing, the Fredholm index-zero and Lyapunov–Schmidt invertibility
results (`prop:fredholm` and its tail-mode analogue), and the non-closed-range remark at
$\mathcal{D}_\infty(\lambda_c) = 0$ (`rmk:pointwise-gap`).

## Main declarations and source correspondence
(`arXiv:2609.23145`, `filamentation.tex`, Section , inside
`Papers.arxiv_2609_23145`)

- `\eqref{eq:Llambda}`–`\eqref{eq:DC}`: `linCubicUnit`, `linCubic`, `linOp`, `linOpDeriv`,
  `hasFDerivAt_cubicOpXs_trivialWave`, `hasFDerivAt_travelingWaveMap_trivialWave`,
  `hasFDerivAt_shiftedMap_spatial`, `hasDerivAt_linOp`, `linOp_continuousLinear_deriv`,
  `inclusion_linCubic_eq_local`.
- , `\eqref{eq:DC-Fourier}`–`\eqref{eq:block-matrix}`:
  `coeff_linCubicUnit_apply`, `coeff_linCubic_apply`, `coeff_linOp_apply`,
  `coeff_linOp_block_low`, `coeff_linOp_block_high`, `coeff_linOp_carrier`, `coeff_linOp_tail`,
  `linOp_modeXs_block_low`, `linOp_modeXs_block_high`, `linOp_modeXs_carrier`,
  `linOp_modeXs_tail`, `realL2InnerXs_linOp_symm`.
-  & tail analogue: `realL2DualXs`, `fredholm_of_blockSingular`,
  `fredholm_of_tailSingular`.
- : `not_isClosed_range_of_tailLimitSymbol_eq_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology TauCeti

namespace Papers.arxiv_2609_23145

noncomputable section

local instance instFactTwoPiPosLin : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Linearized Operator along the Trivial Branch -/

/-- Unit-amplitude linearized cubic operator $D\mathcal{C}_\sigma(e^{ikx}) : X^s \to X^s$
for $s > 3/2$ and $k \ge 1$. -/
def linCubicUnit {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (k : ℕ) (hk : 1 ≤ k) : Xs s →L[ℝ] Xs s :=
  let ek := modeXs s k (by exact_mod_cast hk)
  cubicTrilinearXs hs σ ek ek +
    ((cubicTrilinearXs hs σ ek).flip ek + ((cubicTrilinearXs hs σ).flip ek).flip ek)

theorem linCubicUnit_def {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    linCubicUnit hs σ k hk =
      let ek := modeXs s k (by exact_mod_cast hk)
      cubicTrilinearXs hs σ ek ek +
        ((cubicTrilinearXs hs σ ek).flip ek + ((cubicTrilinearXs hs σ).flip ek).flip ek) := (rfl)

@[simp]
theorem linCubicUnit_apply {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (k : ℕ) (hk : 1 ≤ k) (h : Xs s) :
    linCubicUnit hs σ k hk h =
      let ek := modeXs s k (by exact_mod_cast hk)
      cubicTrilinearXs hs σ ek ek h +
        cubicTrilinearXs hs σ ek h ek + cubicTrilinearXs hs σ h ek ek := by
  rw [linCubicUnit_def]; simp [add_assoc]

/-- Linearized cubic operator $D\mathcal{C}_\sigma(\Phi_0(\lambda)) = \lambda\,
D\mathcal{C}_\sigma(e^{ikx})$ for $\lambda \ge 0$. -/
def linCubic {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) :
    Xs s →L[ℝ] Xs s := lam • linCubicUnit hs σ k hk

theorem linCubic_def {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) :
    linCubic hs σ k hk lam = lam • linCubicUnit hs σ k hk := (rfl)

@[simp]
theorem linCubic_apply {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ)
    (h : Xs s) : linCubic hs σ k hk lam h = lam • linCubicUnit hs σ k hk h := (rfl)

/-- Fréchet derivative of $\mathcal{C}_\sigma$ along the trivial wave $\Phi_0(\lambda)$ for
$\lambda \ge 0$. -/
theorem hasFDerivAt_cubicOpXs_trivialWave {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    HasFDerivAt (cubicOpXs hs σ) (linCubic hs σ k hk lam) (trivialWave s k hk lam) := by
  convert hasFDerivAt_cubicOpXs hs σ (trivialWave s k hk lam) using 1
  ext h; rw [linCubic_apply, linCubicUnit_apply, trivialWave_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, map_smul, smul_smul,
    Real.mul_self_sqrt hlam, smul_add, add_assoc]

/-- The linearized traveling-wave operator
$L(\lambda) := -c(\lambda)I + \omega \Lambda^{-1} - D\mathcal{C}_\sigma(\Phi_0(\lambda))$
on $X^s$ for $s > 3/2$. -/
def linOp {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) :
    Xs s →L[ℝ] Xs s :=
  (-waveSpeed ω σ k lam) • ContinuousLinearMap.id ℝ (Xs s) +
    ω • lambdaInvXs s - linCubic hs σ k hk lam

theorem linOp_def {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) :
    linOp hs ω σ k hk lam = (-waveSpeed ω σ k lam) • ContinuousLinearMap.id ℝ (Xs s) +
      ω • lambdaInvXs s - linCubic hs σ k hk lam := (rfl)

@[simp]
theorem linOp_apply {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ)
    (h : Xs s) : linOp hs ω σ k hk lam h =
      (-waveSpeed ω σ k lam) • h + ω • lambdaInvXs s h - linCubic hs σ k hk lam h := (rfl)

/-- The $\lambda$-derivative $L'(\lambda) = (k - \sigma)I - D\mathcal{C}_\sigma(e^{ikx})$
of the linearized operator along the trivial branch. -/
def linOpDeriv {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (k : ℕ) (hk : 1 ≤ k) : Xs s →L[ℝ] Xs s :=
  ((k : ℝ) - σ) • ContinuousLinearMap.id ℝ (Xs s) - linCubicUnit hs σ k hk

theorem linOpDeriv_def {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    linOpDeriv hs σ k hk =
      ((k : ℝ) - σ) • ContinuousLinearMap.id ℝ (Xs s) - linCubicUnit hs σ k hk := (rfl)

@[simp]
theorem linOpDeriv_apply {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) (k : ℕ) (hk : 1 ≤ k) (h : Xs s) :
    linOpDeriv hs σ k hk h = ((k : ℝ) - σ) • h - linCubicUnit hs σ k hk h := (rfl)

theorem linOpDeriv_eq_linOp_zero_one {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    linOpDeriv hs σ k hk = linOp hs 0 σ k hk 1 := by
  ext h; simp [linOpDeriv_apply, linOp_apply, waveSpeed_def, linCubic_apply]

/-- Fréchet derivative of $v \mapsto \mathcal{F}(v, \lambda)$ at the trivial wave
$\Phi_0(\lambda)$ for $\lambda \ge 0$. -/
theorem hasFDerivAt_travelingWaveMap_trivialWave {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasFDerivAt (fun v : Xs s ↦ travelingWaveMap hs ω σ k v lam)
      (linOp hs ω σ k hk lam) (trivialWave s k hk lam) := by
  convert ((-waveSpeed ω σ k lam) • ContinuousLinearMap.id ℝ (Xs s) +
      ω • lambdaInvXs s).hasFDerivAt.fun_sub (hasFDerivAt_cubicOpXs_trivialWave hs σ hk hlam)
    using 1
  · funext v; exact travelingWaveMap_def hs ω σ k v lam
  · exact linOp_def hs ω σ k hk lam

/-- Spatial Fréchet derivative of the shifted map $v \mapsto \mathcal{F}(\Phi_0(\lambda) + v,
\lambda)$ at $v = 0$ for $\lambda \ge 0$. -/
theorem hasFDerivAt_shiftedMap_spatial {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasFDerivAt (fun v : Xs s ↦ travelingWaveMap hs ω σ k (trivialWave s k hk lam + v) lam)
      (linOp hs ω σ k hk lam) 0 := by
  have hf : HasFDerivAt (fun v : Xs s ↦ travelingWaveMap hs ω σ k v lam)
      (linOp hs ω σ k hk lam) (trivialWave s k hk lam + 0) := by
    rw [add_zero]; exact hasFDerivAt_travelingWaveMap_trivialWave hs ω σ hk hlam
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
    hf.comp 0 ((hasFDerivAt_id (0 : Xs s)).const_add (trivialWave s k hk lam))

theorem fderiv_shiftedMap_spatial {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    fderiv ℝ (fun v : Xs s ↦ travelingWaveMap hs ω σ k (trivialWave s k hk lam + v) lam) 0 =
      linOp hs ω σ k hk lam :=
  (hasFDerivAt_shiftedMap_spatial hs ω σ hk hlam).fderiv

/-- Derivative of $\lambda \mapsto L(\lambda)$ in the operator norm topology. -/
theorem hasDerivAt_linOp {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    HasDerivAt (linOp hs ω σ k hk) (linOpDeriv hs σ k hk) lam := by
  have heq : linOp hs ω σ k hk = fun t : ℝ ↦
      ((-(ω / (k : ℝ))) • ContinuousLinearMap.id ℝ (Xs s) + ω • lambdaInvXs s) +
        t • linOpDeriv hs σ k hk := by
    funext t; refine ContinuousLinearMap.ext fun h ↦ ?_
    simp only [linOp_apply, waveSpeed_def, linCubic_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, linOpDeriv_apply]; module
  rw [heq]; refine HasFDerivAtFilter.of_isLittleOTVS <|
    (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun p ↦ ?_
  simp only [ContinuousLinearMap.toSpanSingleton_apply, add_sub_add_left_eq_sub, sub_smul,
    sub_self, Pi.zero_apply]

theorem linOp_continuousLinear_deriv {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) : deriv (linOp hs ω σ k hk) lam = linOpDeriv hs σ k hk :=
  (congr_arg (fun L : ℝ →L[ℝ] (Xs s →L[ℝ] Xs s) ↦ L 1)
    (hasDerivAt_linOp hs ω σ hk lam).hasFDerivAt.fderiv).trans (by simp)

theorem hasDerivAt_linOp_apply {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) :
    HasDerivAt (fun t ↦ linOp hs ω σ k hk t h) (linOpDeriv hs σ k hk h) lam := by
  have heq : (fun t ↦ linOp hs ω σ k hk t h) = fun t ↦
      ((-(ω / (k : ℝ))) • h + ω • lambdaInvXs s h) + t • linOpDeriv hs σ k hk h := by
    funext t; simp only [linOp_apply, waveSpeed_def, linCubic_apply, linOpDeriv_apply]; module
  rw [heq]; refine HasFDerivAtFilter.of_isLittleOTVS <|
    (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun p ↦ ?_
  simp only [ContinuousLinearMap.toSpanSingleton_apply, add_sub_add_left_eq_sub, sub_smul,
    sub_self, Pi.zero_apply]

theorem deriv_linOp_apply {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) :
    deriv (fun t ↦ linOp hs ω σ k hk t h) lam = linOpDeriv hs σ k hk h :=
  (congr_arg (fun L : ℝ →L[ℝ] Xs s ↦ L 1)
    (hasDerivAt_linOp_apply hs ω σ hk lam h).hasFDerivAt.fderiv).trans (by simp)

/-! ### 2. Fourier Representation (`lem:fourier-linear`), Local Formula, and Block Action -/

private lemma star_coeff_of_mem_Xs {s : ℝ} {h : CircleSobolev s ℂ} (hh : h ∈ Xs s) (n : ℤ) :
    star (h.coeff n) = h.coeff n := by
  rw [Complex.star_def, coeff_eq_ofReal_re_of_mem_Xs hh n, Complex.conj_ofReal]

private lemma two_mul_min_real_eq (k r : ℤ) :
    ((min k r : ℤ) : ℝ) + ((min k r : ℤ) : ℝ) = (r : ℝ) + k - |(r : ℝ) - k| := by
  rcases le_total r k with hrk | hkr
  · rw [min_eq_right hrk, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hrk))]; ring
  · rw [min_eq_left hkr, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hkr))]; ring

private lemma nullSymbol_refl_eq (k r : ℤ) : nullSymbol k (2 * k - r) k r = k - |r - k| := by
  rw [nullSymbol_def]
  rcases le_total r k with hrk | hkr
  · rw [abs_of_nonpos (sub_nonpos.mpr hrk), min_eq_left (by omega : k ≤ 2 * k - r),
      min_eq_right hrk, min_eq_right hrk]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hkr), min_eq_right (by omega : 2 * k - r ≤ k),
      min_eq_left hkr, min_eq_left (by omega : 2 * k - r ≤ k)]; ring

theorem coeff_linCubicUnit_nonpos {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (h : Xs s) {r : ℤ} (hr : r ≤ 0) :
    ((linCubicUnit hs σ k hk h : Xs s) : CircleSobolev s ℂ).coeff r = 0 :=
  (linCubicUnit hs σ k hk h).2.1 r hr

/-- Fourier coefficients of $D\mathcal{C}_\sigma(e^{ikx})[h]$ at frequencies $r \ge 1$
(`lem:fourier-linear`). -/
theorem coeff_linCubicUnit_apply {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (h : Xs s) {r : ℤ} (hr : 1 ≤ r) :
    ((linCubicUnit hs σ k hk h : Xs s) : CircleSobolev s ℂ).coeff r =
      (((r : ℝ) + k - 2 * σ - |(r : ℝ) - k| : ℝ) : ℂ) * (h : CircleSobolev s ℂ).coeff r +
        if r ≤ 2 * (k : ℤ) - 1 then
          (((k : ℝ) - σ - |(r : ℝ) - k| : ℝ) : ℂ) *
            (h : CircleSobolev s ℂ).coeff (2 * (k : ℤ) - r)
        else 0 := by
  let ek := modeVec s (k : ℤ); have hk' : 1 ≤ (k : ℤ) := by exact_mod_cast hk
  have hek : ek ∈ HPlus s := mem_HPlus_of_mem_Xs (modeVec_mem_Xs hk')
  have hh : (h : CircleSobolev s ℂ) ∈ HPlus s := mem_HPlus_of_mem_Xs h.2
  rw [linCubicUnit_apply, Submodule.coe_add, Submodule.coe_add, CircleSobolev.coeff_add,
    CircleSobolev.coeff_add, Pi.add_apply, Pi.add_apply, coe_cubicTrilinearXs,
    coe_cubicTrilinearXs, coe_cubicTrilinearXs, coe_modeXs]
  have h1 : (cubicTrilinearOp hs σ ek ek (h : CircleSobolev s ℂ)).coeff r =
      ((((min (k : ℤ) r : ℤ) : ℝ) - σ : ℝ) : ℂ) * (h : CircleSobolev s ℂ).coeff r := by
    rw [coeff_cubicTrilinearOp_apply hs σ hek hek hh hr,
      tsum_eq_single ((⟨k, hk'⟩, ⟨k, hk'⟩) : {i : ℤ // 1 ≤ i} × {j : ℤ // 1 ≤ j})]
    · simp only [sub_add_cancel, hr, ↓reduceIte, ek, coeff_modeVec, star_one, mul_one,
        nullSymbol_def, min_self]
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hne; split_ifs with hl
      · by_cases hik : i = (k : ℤ)
        · subst hik; simp [ek, show j ≠ (k : ℤ) from fun hjk ↦
            hne (Prod.ext (Subtype.ext rfl) (Subtype.ext hjk))]
        · simp [ek, hik]
      · rfl
  have h2 : (cubicTrilinearOp hs σ ek (h : CircleSobolev s ℂ) ek).coeff r =
      if r ≤ 2 * (k : ℤ) - 1 then
        (((k : ℝ) - σ - |(r : ℝ) - k| : ℝ) : ℂ) *
          (h : CircleSobolev s ℂ).coeff (2 * (k : ℤ) - r)
      else 0 := by
    rw [coeff_cubicTrilinearOp_apply hs σ hek hh hek hr]; by_cases hr2 : r ≤ 2 * (k : ℤ) - 1
    · rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd hr2 h_abs,
        tsum_eq_single ((⟨k, hk'⟩, ⟨2 * (k : ℤ) - r, by omega⟩) :
          {i : ℤ // 1 ≤ i} × {j : ℤ // 1 ≤ j})]
      · simp only [show r - (k : ℤ) + (2 * (k : ℤ) - r) = (k : ℤ) by ring, hk', ↓reduceIte,
          ek, coeff_modeVec, mul_one]
        rw [star_coeff_of_mem_Xs h.2 (2 * (k : ℤ) - r), nullSymbol_refl_eq]; push_cast; ring
      · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hne; split_ifs with hl
        · by_cases hik : i = (k : ℤ)
          · subst hik; simp [ek, show r - (k : ℤ) + j ≠ (k : ℤ) from fun heq ↦
              hne (Prod.ext (Subtype.ext rfl) (Subtype.ext (by dsimp only; omega)))]
          · simp [ek, hik]
        · rfl
    · rw [ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs hr2]
      refine (tsum_congr fun p ↦ ?_).trans tsum_zero; split_ifs with hl
      · rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; by_cases hik : i = (k : ℤ)
        · subst hik; simp [ek, show r - (k : ℤ) + j ≠ (k : ℤ) by omega]
        · simp [ek, hik]
      · rfl
  have h3 : (cubicTrilinearOp hs σ (h : CircleSobolev s ℂ) ek ek).coeff r =
      ((((min (k : ℤ) r : ℤ) : ℝ) - σ : ℝ) : ℂ) * (h : CircleSobolev s ℂ).coeff r := by
    rw [coeff_cubicTrilinearOp_apply hs σ hh hek hek hr,
      tsum_eq_single ((⟨r, hr⟩, ⟨k, hk'⟩) : {i : ℤ // 1 ≤ i} × {j : ℤ // 1 ≤ j})]
    · simp only [sub_self, zero_add, hk', ↓reduceIte, ek, coeff_modeVec, star_one, mul_one,
        nullSymbol_def]; rw [min_comm r (k : ℤ), min_self]
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hne; split_ifs with hl
      · by_cases hjk : j = (k : ℤ)
        · subst hjk; simp [ek, show r - i + (k : ℤ) ≠ (k : ℤ) from fun heq ↦
            hne (Prod.ext (Subtype.ext (by dsimp only; omega)) (Subtype.ext rfl))]
        · simp [ek, hjk]
      · rfl
  rw [h1, h2, h3]
  have hmin2 := two_mul_min_real_eq (k : ℤ) r; simp only [Int.cast_natCast] at hmin2
  have hcmplx := congr_arg Complex.ofReal (show (((min (k : ℤ) r : ℤ) : ℝ) - σ) +
      (((min (k : ℤ) r : ℤ) : ℝ) - σ) = (r : ℝ) + k - 2 * σ - |(r : ℝ) - k| by linarith [hmin2])
  rw [Complex.ofReal_add] at hcmplx
  linear_combination (h : CircleSobolev s ℂ).coeff r * hcmplx

theorem coeff_linCubic_nonpos {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) {r : ℤ} (hr : r ≤ 0) :
    ((linCubic hs σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff r = 0 :=
  (linCubic hs σ k hk lam h).2.1 r hr

/-- Fourier representation \eqref{eq:DC-Fourier} of $D\mathcal{C}_\sigma(\Phi_0(\lambda))[h]$
at frequencies $r \ge 1$. -/
theorem coeff_linCubic_apply {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) {r : ℤ} (hr : 1 ≤ r) :
    ((linCubic hs σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff r =
      ((lam * ((r : ℝ) + k - 2 * σ - |(r : ℝ) - k|) : ℝ) : ℂ) *
          (h : CircleSobolev s ℂ).coeff r +
        if r ≤ 2 * (k : ℤ) - 1 then
          ((lam * ((k : ℝ) - σ - |(r : ℝ) - k|) : ℝ) : ℂ) *
            (h : CircleSobolev s ℂ).coeff (2 * (k : ℤ) - r)
        else 0 := by
  rw [linCubic_apply, Submodule.coe_smul, CircleSobolev.coeff_real_smul, Pi.smul_apply,
    Complex.real_smul, coeff_linCubicUnit_apply hs σ hk h hr]
  split_ifs <;> push_cast <;> ring

private lemma coeff_modeVec_mul {s : ℝ} [Fact (1 / 2 < s)] (m : ℤ) (b : CircleSobolev s ℂ)
    (n : ℤ) : (modeVec s m * b).coeff n = b.coeff (n - m) := by
  rw [CircleSobolev.coeff_mul, tsum_eq_single (n - m)]
  · simp [show n - (n - m) = m by ring]
  · intro j hj; simp [show n - j ≠ m by omega]

/-- Local formula \eqref{eq:DC} for $D\mathcal{C}_\sigma(\Phi_0(\lambda))[h]$ in
$H^{s-1}(\mathbb{T})$. -/
theorem inclusion_linCubic_eq_local {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) :
    have : Fact (1 / 2 < s) := ⟨by linarith⟩
    have : Fact (1 / 2 < s - 1) := ⟨by linarith⟩
    let h0 : CircleSobolev s ℂ := (h : CircleSobolev s ℂ)
    let h' : CircleSobolev (s - 1) ℂ := CircleSobolev.inclusion (by linarith) h0
    let hb : CircleSobolev s ℂ := TauCeti.PDE.circleConj h0
    let hb' : CircleSobolev (s - 1) ℂ := TauCeti.PDE.circleConj h'
    CircleSobolev.inclusion (by linarith : s - 1 ≤ s)
      (linCubic hs σ k hk lam h : CircleSobolev s ℂ) =
      projPlus (s - 1)
        ((lam : ℂ) • lambdaOp (s := s - 1) (t := s) (by linarith) h0 +
          (lam * (k : ℝ) : ℂ) • (h' + modeVec (s - 1) (2 * (k : ℤ)) * hb') -
          (lam : ℂ) • (modeVec (s - 1) (k : ℤ) * lambdaOp (s := s - 1) (t := s) (by linarith)
            (modeVec s (k : ℤ) * hb + modeVec s (-(k : ℤ)) * h0)) -
          (σ * lam : ℂ) • ((2 : ℂ) • h' + modeVec (s - 1) (2 * (k : ℤ)) * hb')) := by
  have : Fact (1 / 2 < s) := ⟨by linarith⟩; have : Fact (1 / 2 < s - 1) := ⟨by linarith⟩
  ext r; rw [CircleSobolev.coeff_inclusion, coeff_projPlus]
  by_cases hr : 1 ≤ r
  · rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd hr h_abs, coeff_linCubic_apply hs σ hk lam h hr]
    simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_add, CircleSobolev.coeff_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff_lambdaOp,
      CircleSobolev.coeff_inclusion, coeff_modeVec_mul, TauCeti.PDE.coeff_circleConj]
    rw [show |(r : ℝ)| = (r : ℝ) from abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ r)),
      show -(r - 2 * (k : ℤ)) = 2 * (k : ℤ) - r by ring,
      show -((r - (k : ℤ)) - (k : ℤ)) = 2 * (k : ℤ) - r by ring,
      star_coeff_of_mem_Xs h.2 (2 * (k : ℤ) - r),
      show r - (k : ℤ) - (-(k : ℤ)) = r by ring]; push_cast
    by_cases hr2 : r ≤ 2 * (k : ℤ) - 1
    · rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd hr2 h_abs]; ring
    · rw [ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs hr2,
        h.2.1 (2 * (k : ℤ) - r) (by omega)]; ring
  · rw [ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs hr,
      coeff_linCubic_nonpos hs σ hk lam h (by omega)]

theorem coeff_linOp_nonpos {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) {r : ℤ} (hr : r ≤ 0) :
    ((linOp hs ω σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff r = 0 :=
  (linOp hs ω σ k hk lam h).2.1 r hr

/-- Fourier representation of $L(\lambda)[h]$ at frequencies $r \ge 1$. -/
theorem coeff_linOp_apply {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) {r : ℤ} (hr : 1 ≤ r) :
    ((linOp hs ω σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff r =
      ((kinematicSymbol ω σ k r lam -
          lam * ((r : ℝ) + k - 2 * σ - |(r : ℝ) - k|) : ℝ) : ℂ) *
          (h : CircleSobolev s ℂ).coeff r -
        if r ≤ 2 * (k : ℤ) - 1 then
          ((lam * ((k : ℝ) - σ - |(r : ℝ) - k|) : ℝ) : ℂ) *
            (h : CircleSobolev s ℂ).coeff (2 * (k : ℤ) - r)
        else 0 := by
  have hr0 : r ≠ 0 := by omega
  have habs : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ r))
  rw [linOp_apply, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
    CircleSobolev.coeff_sub, CircleSobolev.coeff_add, CircleSobolev.coeff_real_smul,
    CircleSobolev.coeff_real_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Complex.real_smul, Complex.real_smul, coe_lambdaInvXs, coeff_lambdaInvOp,
    ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs hr0, habs,
    coeff_linCubic_apply hs σ hk lam h hr, waveSpeed_def, kinematicSymbol_def,
    OmegaSymbol_apply hr0]
  push_cast; ring

theorem coeff_linOp_block_low {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) (lam : ℝ) (h : Xs s) :
    ((linOp hs ω σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff (q : ℤ) =
      (blockMatrix ω σ k q lam 0 0 : ℂ) * (h : CircleSobolev s ℂ).coeff (q : ℤ) +
        (blockMatrix ω σ k q lam 0 1 : ℂ) *
          (h : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ) := by
  have habs : |((q : ℤ) : ℝ) - ((k : ℕ) : ℝ)| = (k : ℝ) - q := by
    simp only [Int.cast_natCast]
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hqk.le))]; ring
  rw [coeff_linOp_apply hs ω σ hk lam h (by exact_mod_cast hq),
    ite_eq_left_iff.mpr fun h_abs ↦ absurd (by omega : (q : ℤ) ≤ 2 * (k : ℤ) - 1) h_abs, habs,
    show 2 * (k : ℤ) - (q : ℤ) = ((2 * k - q : ℕ) : ℤ) by omega, blockMatrix_00, blockMatrix_01,
    kinematicSymbol_def]; push_cast; ring

theorem coeff_linOp_block_high {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) (lam : ℝ) (h : Xs s) :
    ((linOp hs ω σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ) =
      (blockMatrix ω σ k q lam 1 0 : ℂ) * (h : CircleSobolev s ℂ).coeff (q : ℤ) +
        (blockMatrix ω σ k q lam 1 1 : ℂ) *
          (h : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ) := by
  have hcast_p : (((2 * k - q : ℕ) : ℤ) : ℝ) = 2 * (k : ℝ) - q := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega : q ≤ 2 * k)]; push_cast; ring
  have habs : |(((2 * k - q : ℕ) : ℤ) : ℝ) - ((k : ℕ) : ℝ)| = (k : ℝ) - q := by
    have hqk' : (q : ℝ) ≤ k := by exact_mod_cast hqk.le
    rw [hcast_p, abs_of_nonneg (by linarith)]; ring
  rw [coeff_linOp_apply hs ω σ hk lam h (by omega : 1 ≤ ((2 * k - q : ℕ) : ℤ)),
    ite_eq_left_iff.mpr fun h_abs ↦
      absurd (by omega : ((2 * k - q : ℕ) : ℤ) ≤ 2 * (k : ℤ) - 1) h_abs,
    habs, show 2 * (k : ℤ) - ((2 * k - q : ℕ) : ℤ) = (q : ℤ) by omega, hcast_p,
    blockMatrix_10, blockMatrix_11, kinematicSymbol_def]; push_cast; ring

theorem coeff_linOp_carrier {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) :
    ((linOp hs ω σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff (k : ℤ) =
      ((-2 * lam * ((k : ℝ) - σ) : ℝ) : ℂ) * (h : CircleSobolev s ℂ).coeff (k : ℤ) := by
  rw [coeff_linOp_apply hs ω σ hk lam h (by exact_mod_cast hk),
    ite_eq_left_iff.mpr fun h_abs ↦ absurd (by omega : (k : ℤ) ≤ 2 * (k : ℤ) - 1) h_abs,
    show |((k : ℤ) : ℝ) - k| = 0 by simp, show 2 * (k : ℤ) - k = k by ring,
    kinematicSymbol_def, OmegaSymbol_apply (by omega : (k : ℤ) ≠ 0)]
  push_cast; simp only [sub_self, mul_zero, zero_add]; ring

theorem coeff_linOp_tail {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) {r : ℤ} (hr : (2 * k : ℤ) ≤ r) :
    ((linOp hs ω σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff r =
      (tailSymbol ω σ k r lam : ℂ) * (h : CircleSobolev s ℂ).coeff r := by
  have habs : |(r : ℝ) - k| = (r : ℝ) - k :=
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : (k : ℤ) ≤ r)))
  rw [coeff_linOp_apply hs ω σ hk lam h (by omega : 1 ≤ r),
    ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs (by omega : ¬ (r ≤ 2 * (k : ℤ) - 1)),
    sub_zero, habs, kinematicSymbol_def, tailSymbol_def]; push_cast; ring

theorem re_coeff_linOp_block_low {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) (lam : ℝ) (h : Xs s) :
    (((linOp hs ω σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff (q : ℤ)).re =
      blockMatrix ω σ k q lam 0 0 * ((h : CircleSobolev s ℂ).coeff (q : ℤ)).re +
        blockMatrix ω σ k q lam 0 1 *
          ((h : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re := by
  simpa [Complex.re_ofReal_mul] using
    congr_arg Complex.re (coeff_linOp_block_low hs ω σ hk hq hqk lam h)

theorem re_coeff_linOp_block_high {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) (lam : ℝ) (h : Xs s) :
    (((linOp hs ω σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re =
      blockMatrix ω σ k q lam 1 0 * ((h : CircleSobolev s ℂ).coeff (q : ℤ)).re +
        blockMatrix ω σ k q lam 1 1 *
          ((h : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re := by
  simpa [Complex.re_ofReal_mul] using
    congr_arg Complex.re (coeff_linOp_block_high hs ω σ hk hq hqk lam h)

theorem re_coeff_linOp_carrier {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) :
    (((linOp hs ω σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff (k : ℤ)).re =
      (-2 * lam * ((k : ℝ) - σ)) * ((h : CircleSobolev s ℂ).coeff (k : ℤ)).re := by
  simpa [Complex.re_ofReal_mul] using congr_arg Complex.re (coeff_linOp_carrier hs ω σ hk lam h)

theorem re_coeff_linOp_tail {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (h : Xs s) {r : ℤ} (hr : (2 * k : ℤ) ≤ r) :
    (((linOp hs ω σ k hk lam h : Xs s) : CircleSobolev s ℂ).coeff r).re =
      tailSymbol ω σ k r lam * ((h : CircleSobolev s ℂ).coeff r).re := by
  simpa [Complex.re_ofReal_mul] using congr_arg Complex.re (coeff_linOp_tail hs ω σ hk lam h hr)

private lemma coeff_linOp_modeXs_ne {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) {m : ℤ} (hm : 1 ≤ m) {r : ℤ} (hrm : r ≠ m)
    (hrm' : 1 ≤ r → r ≠ 2 * (k : ℤ) - m) :
    ((linOp hs ω σ k hk lam (modeXs s m hm) : Xs s) : CircleSobolev s ℂ).coeff r = 0 := by
  by_cases hr1 : 1 ≤ r
  · rw [coeff_linOp_apply hs ω σ hk lam _ hr1, coe_modeXs, coeff_modeVec, coeff_modeVec,
      ite_eq_right_iff.mpr fun h ↦ absurd h hrm, mul_zero, zero_sub]
    by_cases hle : r ≤ 2 * (k : ℤ) - 1
    · simp [hle, show 2 * (k : ℤ) - r ≠ m from fun h ↦ hrm' hr1 (by omega)]
    · simp [hle]
  · exact coeff_linOp_nonpos hs ω σ hk lam _ (by omega)

theorem linOp_modeXs_block_low {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) (lam : ℝ) :
    linOp hs ω σ k hk lam (modeXs s q (by exact_mod_cast hq)) =
      blockMatrix ω σ k q lam 0 0 • modeXs s q (by exact_mod_cast hq) +
        blockMatrix ω σ k q lam 1 0 •
          modeXs s ((2 * k - q : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - q)) := by
  apply Subtype.ext; ext r
  simp only [Submodule.coe_add, Submodule.coe_smul, CircleSobolev.coeff_add,
    CircleSobolev.coeff_real_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul, coe_modeXs,
    coeff_modeVec]
  by_cases hrq : r = (q : ℤ)
  · subst hrq; have hnp : q ≠ 2 * k - q := by omega
    rw [coeff_linOp_block_low hs ω σ hk hq hqk lam]; simp [hnp, hnp.symm]
  · by_cases hrp : r = ((2 * k - q : ℕ) : ℤ)
    · subst hrp; rw [coeff_linOp_block_high hs ω σ hk hq hqk lam]
      simp [show 2 * k - q ≠ q by omega]
    · rw [coeff_linOp_modeXs_ne hs ω σ hk lam (by exact_mod_cast hq) hrq (fun _ ↦ by omega)]
      simp [hrq, hrp]

theorem linOp_modeXs_block_high {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) (lam : ℝ) :
    linOp hs ω σ k hk lam
        (modeXs s ((2 * k - q : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - q))) =
      blockMatrix ω σ k q lam 0 1 • modeXs s q (by exact_mod_cast hq) +
        blockMatrix ω σ k q lam 1 1 •
          modeXs s ((2 * k - q : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - q)) := by
  apply Subtype.ext; ext r
  simp only [Submodule.coe_add, Submodule.coe_smul, CircleSobolev.coeff_add,
    CircleSobolev.coeff_real_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul, coe_modeXs,
    coeff_modeVec]
  by_cases hrq : r = (q : ℤ)
  · subst hrq; rw [coeff_linOp_block_low hs ω σ hk hq hqk lam]; simp [show q ≠ 2 * k - q by omega]
  · by_cases hrp : r = ((2 * k - q : ℕ) : ℤ)
    · subst hrp; have hnp : q ≠ 2 * k - q := by omega
      rw [coeff_linOp_block_high hs ω σ hk hq hqk lam]; simp [hnp, hnp.symm]
    · rw [coeff_linOp_modeXs_ne hs ω σ hk lam
        (by exact_mod_cast (by omega : 1 ≤ 2 * k - q)) hrp (fun _ ↦ by omega)]
      simp [hrq, hrp]

theorem linOp_blockVec {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) (lam : ℝ) (v : Fin 2 → ℝ) :
    linOp hs ω σ k hk lam
        (v 0 • modeXs s q (by exact_mod_cast hq) +
          v 1 • modeXs s ((2 * k - q : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - q))) =
      ((blockMatrix ω σ k q lam).mulVec v 0) • modeXs s q (by exact_mod_cast hq) +
        ((blockMatrix ω σ k q lam).mulVec v 1) •
          modeXs s ((2 * k - q : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - q)) := by
  rw [map_add, map_smul, map_smul, linOp_modeXs_block_low hs ω σ hk hq hqk lam,
    linOp_modeXs_block_high hs ω σ hk hq hqk lam]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, smul_add, smul_smul,
    add_smul]; module

theorem linOp_modeXs_carrier {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) :
    linOp hs ω σ k hk lam (modeXs s k (by exact_mod_cast hk)) =
      (-2 * lam * ((k : ℝ) - σ)) • modeXs s k (by exact_mod_cast hk) := by
  apply Subtype.ext; ext r
  simp only [Submodule.coe_smul, CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul,
    coe_modeXs, coeff_modeVec]
  by_cases hrk : r = (k : ℤ)
  · subst hrk; rw [coeff_linOp_carrier hs ω σ hk lam]; simp
  · rw [coeff_linOp_modeXs_ne hs ω σ hk lam (by exact_mod_cast hk) hrk (fun _ ↦ by omega)]
    simp [hrk]

theorem linOp_modeXs_tail {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) {r : ℤ} (hr : (2 * k : ℤ) ≤ r) :
    linOp hs ω σ k hk lam (modeXs s r (by omega)) =
      tailSymbol ω σ k r lam • modeXs s r (by omega) := by
  apply Subtype.ext; ext m
  simp only [Submodule.coe_smul, CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul,
    coe_modeXs, coeff_modeVec]
  by_cases hmr : m = r
  · subst hmr; rw [coeff_linOp_tail hs ω σ hk lam _ hr]; simp
  · rw [coeff_linOp_modeXs_ne hs ω σ hk lam (by omega) hmr (fun _ ↦ by omega)]; simp [hmr]

theorem linOpDeriv_modeXs_block_low {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) :
    linOpDeriv hs σ k hk (modeXs s q (by exact_mod_cast hq)) =
      ((k : ℝ) - 2 * q + σ) • modeXs s q (by exact_mod_cast hq) + (-((q : ℝ) - σ)) •
        modeXs s ((2 * k - q : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - q)) := by
  rw [linOpDeriv_eq_linOp_zero_one hs σ hk, linOp_modeXs_block_low hs 0 σ hk hq hqk 1]
  simp [OmegaSymbol_def]

theorem linOpDeriv_modeXs_block_high {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hqk : q < k) :
    linOpDeriv hs σ k hk
        (modeXs s ((2 * k - q : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - q))) =
      (-((q : ℝ) - σ)) • modeXs s q (by exact_mod_cast hq) + (-((k : ℝ) - σ)) •
        modeXs s ((2 * k - q : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - q)) := by
  rw [linOpDeriv_eq_linOp_zero_one hs σ hk, linOp_modeXs_block_high hs 0 σ hk hq hqk 1]
  simp [OmegaSymbol_def]

theorem linOpDeriv_modeXs_carrier {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    linOpDeriv hs σ k hk (modeXs s k (by exact_mod_cast hk)) =
      (-2 * ((k : ℝ) - σ)) • modeXs s k (by exact_mod_cast hk) := by
  rw [linOpDeriv_eq_linOp_zero_one hs σ hk, linOp_modeXs_carrier hs 0 σ hk 1]; ring_nf

theorem linOpDeriv_modeXs_tail {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {r : ℤ} (hr : (2 * k : ℤ) ≤ r) :
    linOpDeriv hs σ k hk (modeXs s r (by omega)) =
      (-((k : ℝ) - σ)) • modeXs s r (by omega) := by
  rw [linOpDeriv_eq_linOp_zero_one hs σ hk, linOp_modeXs_tail hs 0 σ hk 1 hr]
  simp [tailSymbol_def, OmegaSymbol_def]

private lemma summable_re_mul_re_of_mem_Xs {s : ℝ} (hs0 : 0 ≤ s) {u v : CircleSobolev s ℂ}
    (hu : u ∈ Xs s) (hv : v ∈ Xs s) :
    Summable fun r : ℤ ↦ (u.coeff r).re * (v.coeff r).re := by
  have hsum := (CircleSobolev.hasSum_inner (CircleSobolev.inclusion hs0 u)
    (CircleSobolev.inclusion hs0 v)).mapL Complex.reCLM
  refine hsum.summable.congr fun r ↦ ?_
  simp only [Complex.reCLM_apply, RCLike.inner_apply', CircleSobolev.weight_zero_left, mul_zero,
    Complex.ofReal_one, one_mul, CircleSobolev.coeff_inclusion]
  rw [coeff_eq_ofReal_re_of_mem_Xs hu r, coeff_eq_ofReal_re_of_mem_Xs hv r]; simp

private lemma re_coeff_linOp_diag_off {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (u : Xs s) (r : ℤ) :
    (((linOp hs ω σ k hk lam u : Xs s) : CircleSobolev s ℂ).coeff r).re =
      (if 1 ≤ r then kinematicSymbol ω σ k r lam -
          lam * ((r : ℝ) + k - 2 * σ - |(r : ℝ) - k|) else 0) *
          ((u : CircleSobolev s ℂ).coeff r).re +
        (if 1 ≤ r ∧ r ≤ 2 * (k : ℤ) - 1 then -lam * ((k : ℝ) - σ - |(r : ℝ) - k|) else 0) *
          ((u : CircleSobolev s ℂ).coeff (2 * (k : ℤ) - r)).re := by
  by_cases hr : 1 ≤ r
  · have hc := congr_arg Complex.re (coeff_linOp_apply hs ω σ hk lam u hr)
    rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd hr h_abs]
    by_cases hr2 : r ≤ 2 * (k : ℤ) - 1
    · rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd ⟨hr, hr2⟩ h_abs]
      simp only [hr2, ↓reduceIte, Complex.sub_re, Complex.re_ofReal_mul] at hc; linarith
    · have hnr : ¬ (1 ≤ r ∧ r ≤ 2 * (k : ℤ) - 1) := fun h ↦ hr2 h.2
      rw [ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs hnr]
      simp only [hr2, ↓reduceIte, sub_zero, Complex.re_ofReal_mul] at hc; linarith
  · have hnr : ¬ (1 ≤ r ∧ r ≤ 2 * (k : ℤ) - 1) := fun h ↦ hr h.1
    rw [coeff_linOp_nonpos hs ω σ hk lam u (by omega), Complex.zero_re,
      ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs hr,
      ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs hnr]; ring

/-- Symmetry of $L(\lambda)$ with respect to the real $L^2(\mathbb{T})$ pairing on $X^s$. -/
theorem realL2InnerXs_linOp_symm {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (f g : Xs s) :
    realL2InnerXs (by linarith) (linOp hs ω σ k hk lam f) g =
      realL2InnerXs (by linarith) f (linOp hs ω σ k hk lam g) := by
  have hs0 : 0 ≤ s := by linarith
  simp only [realL2InnerXs_apply]
  rw [realL2Inner_eq_tsum_Xs hs0 (linOp hs ω σ k hk lam f).2 g.2,
    realL2Inner_eq_tsum_Xs hs0 f.2 (linOp hs ω σ k hk lam g).2]
  let a (r : ℤ) := ((f : CircleSobolev s ℂ).coeff r).re
  let b (r : ℤ) := ((g : CircleSobolev s ℂ).coeff r).re
  let d (r : ℤ) := if 1 ≤ r then
    kinematicSymbol ω σ k r lam - lam * ((r : ℝ) + k - 2 * σ - |(r : ℝ) - k|) else 0
  let o (r : ℤ) :=
    if 1 ≤ r ∧ r ≤ 2 * (k : ℤ) - 1 then -lam * ((k : ℝ) - σ - |(r : ℝ) - k|) else 0
  have ho_refl (r : ℤ) : o (2 * (k : ℤ) - r) = o r := by
    dsimp only [o]; by_cases hr : 1 ≤ r ∧ r ≤ 2 * (k : ℤ) - 1
    · have hr' : 1 ≤ 2 * (k : ℤ) - r ∧ 2 * (k : ℤ) - r ≤ 2 * (k : ℤ) - 1 := by omega
      have habs : |((2 * (k : ℤ) - r : ℤ) : ℝ) - k| = |(r : ℝ) - k| := by
        push_cast; rw [show 2 * (k : ℝ) - r - k = -((r : ℝ) - k) by ring, abs_neg]
      rw [ite_eq_left_iff.mpr (fun h_abs ↦ absurd hr' h_abs),
        ite_eq_left_iff.mpr (fun h_abs ↦ absurd hr h_abs), habs]
    · have hr' : ¬ (1 ≤ 2 * (k : ℤ) - r ∧ 2 * (k : ℤ) - r ≤ 2 * (k : ℤ) - 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hr'),
        ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hr)]
  have hLf (r : ℤ) := re_coeff_linOp_diag_off hs ω σ hk lam f r
  have hLg (r : ℤ) := re_coeff_linOp_diag_off hs ω σ hk lam g r
  have hsum_Lf : Summable fun r : ℤ ↦ d r * a r * b r + o r * a (2 * (k : ℤ) - r) * b r :=
    (summable_re_mul_re_of_mem_Xs hs0 (linOp hs ω σ k hk lam f).2 g.2).congr fun r ↦ by
      dsimp only [a, b, d, o]; rw [hLf r]; ring
  have hsum_Lg : Summable fun r : ℤ ↦ a r * (d r * b r) + a r * (o r * b (2 * (k : ℤ) - r)) :=
    (summable_re_mul_re_of_mem_Xs hs0 f.2 (linOp hs ω σ k hk lam g).2).congr fun r ↦ by
      dsimp only [a, b, d, o]; rw [hLg r]; ring
  have ho_zero (r : ℤ) (hr : r ∉ Finset.Icc (1 : ℤ) (2 * (k : ℤ) - 1)) : o r = 0 := by
    dsimp only [o]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr h) hr]
  have hsum_oL : Summable fun r : ℤ ↦ o r * a (2 * (k : ℤ) - r) * b r :=
    summable_of_ne_finset_zero (s := Finset.Icc (1 : ℤ) (2 * (k : ℤ) - 1)) fun r hr ↦ by
      simp [ho_zero r hr]
  have hsum_oR : Summable fun r : ℤ ↦ a r * (o r * b (2 * (k : ℤ) - r)) :=
    summable_of_ne_finset_zero (s := Finset.Icc (1 : ℤ) (2 * (k : ℤ) - 1)) fun r hr ↦ by
      simp [ho_zero r hr]
  have hsum_dL : Summable fun r : ℤ ↦ d r * a r * b r := by simpa using hsum_Lf.sub hsum_oL
  have hsum_dR : Summable fun r : ℤ ↦ a r * (d r * b r) := by simpa using hsum_Lg.sub hsum_oR
  simp_rw [show ∀ r, (((linOp hs ω σ k hk lam f : Xs s) : CircleSobolev s ℂ).coeff r).re =
      d r * a r + o r * a (2 * (k : ℤ) - r) from hLf,
    show ∀ r, (((linOp hs ω σ k hk lam g : Xs s) : CircleSobolev s ℂ).coeff r).re =
      d r * b r + o r * b (2 * (k : ℤ) - r) from hLg, add_mul, mul_add]
  rw [hsum_dL.tsum_add hsum_oL, hsum_dR.tsum_add hsum_oR]
  let τ : ℤ ≃ ℤ := Equiv.mk (fun r ↦ 2 * (k : ℤ) - r) (fun r ↦ 2 * (k : ℤ) - r)
    (fun r ↦ by dsimp; ring) (fun r ↦ by dsimp; ring)
  have ho_eq : (∑' r : ℤ, o r * a (2 * (k : ℤ) - r) * b r) =
      ∑' r : ℤ, a r * (o r * b (2 * (k : ℤ) - r)) := by
    rw [← τ.tsum_eq]; refine tsum_congr fun r ↦ ?_; dsimp only [τ, Equiv.coe_fn_mk]
    rw [ho_refl r, show 2 * (k : ℤ) - (2 * (k : ℤ) - r) = r by ring]; ring
  rw [tsum_congr (fun r ↦ show d r * a r * b r = a r * (d r * b r) by ring), ho_eq]

theorem realL2InnerXs_linOpDeriv_symm {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (f g : Xs s) :
    realL2InnerXs (by linarith) (linOpDeriv hs σ k hk f) g =
      realL2InnerXs (by linarith) f (linOpDeriv hs σ k hk g) := by
  rw [linOpDeriv_eq_linOp_zero_one hs σ hk]; exact realL2InnerXs_linOp_symm hs 0 σ hk 1 f g

/-! ### 3. Fredholm Property and Lyapunov–Schmidt Decomposition (`prop:fredholm`) -/

/-- The continuous real linear functional $u \mapsto \langle u, v \rangle_{\mathbb{R}}$ on $X^s$
for $s \ge 0$. -/
def realL2DualXs {s : ℝ} (hs : 0 ≤ s) (v : Xs s) : Xs s →L[ℝ] ℝ := (realL2InnerXs hs).flip v

theorem realL2DualXs_def {s : ℝ} (hs : 0 ≤ s) (v : Xs s) :
    realL2DualXs hs v = (realL2InnerXs hs).flip v := (rfl)

@[simp]
theorem realL2DualXs_apply {s : ℝ} (hs : 0 ≤ s) (v u : Xs s) :
    realL2DualXs hs v u = realL2InnerXs hs u v := (rfl)

theorem realL2InnerXs_self_pos {s : ℝ} (hs : 0 ≤ s) {v : Xs s} (hv : v ≠ 0) :
    0 < realL2InnerXs hs v v := by
  rw [realL2InnerXs_apply]
  refine lt_of_le_of_ne (realL2Inner_self_nonneg hs v.1) fun h0 ↦ ?_
  rw [eq_comm, realL2Inner_self_eq_zero_iff] at h0; exact hv (Subtype.ext h0)

theorem realL2DualXs_self_pos {s : ℝ} (hs : 0 ≤ s) {v : Xs s} (hv : v ≠ 0) :
    0 < realL2DualXs hs v v := realL2InnerXs_self_pos hs hv

/-- The real $L^2(\mathbb{T})$-orthogonal complement $K^{\perp_{\mathbb{R}}} \cap X^s$ inside
$X^s$ for $s \ge 0$. -/
def realL2OrthXs {s : ℝ} (hs : 0 ≤ s) (K : Submodule ℝ (Xs s)) : Submodule ℝ (Xs s) where
  carrier := {y : Xs s | ∀ v ∈ K, realL2InnerXs hs y v = 0}
  zero_mem' v _ := by simp
  add_mem' {y₁ y₂} h₁ h₂ v hv := by simp [map_add, h₁ v hv, h₂ v hv]
  smul_mem' c {y} hy v hv := by simp [map_smul, hy v hv]

theorem realL2OrthXs_def {s : ℝ} (hs : 0 ≤ s) (K : Submodule ℝ (Xs s)) :
    (realL2OrthXs hs K : Set (Xs s)) = {y : Xs s | ∀ v ∈ K, realL2InnerXs hs y v = 0} := (rfl)

@[simp]
theorem mem_realL2OrthXs_iff {s : ℝ} (hs : 0 ≤ s) (K : Submodule ℝ (Xs s)) (y : Xs s) :
    y ∈ realL2OrthXs hs K ↔ ∀ v ∈ K, realL2InnerXs hs y v = 0 := Iff.rfl

theorem realL2OrthXs_span_singleton {s : ℝ} (hs : 0 ≤ s) (v : Xs s) :
    realL2OrthXs hs (Submodule.span ℝ {v}) =
      LinearMap.ker (realL2DualXs hs v : Xs s →ₗ[ℝ] ℝ) := by
  ext y; rw [mem_realL2OrthXs_iff, LinearMap.mem_ker]; constructor
  · exact fun hy ↦ hy v (Submodule.subset_span (Set.mem_singleton v))
  · intro hy w hw; rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    change realL2InnerXs hs y (c • v) = 0
    simp only [map_smul, smul_eq_mul]; rw [show realL2InnerXs hs y v = 0 from hy, mul_zero]

private lemma realL2InnerXs_modeXs_right {s : ℝ} (hs0 : 0 ≤ s) (u : Xs s) {m : ℤ} (hm : 1 ≤ m) :
    realL2InnerXs hs0 u (modeXs s m hm) = ((u : CircleSobolev s ℂ).coeff m).re := by
  simp only [realL2InnerXs_apply]
  rw [realL2Inner_eq_tsum_Xs hs0 u.2 (modeXs s m hm).2, tsum_eq_single m]
  · simp
  · intro n hn; simp [hn]

private lemma fin2_ext {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y :=
  funext fun i ↦ by fin_cases i <;> [exact h0; exact h1]

private lemma fin2_mat_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> [exact h00; exact h01; exact h10; exact h11]

private lemma twoByTwo_perp_identity (u v : Fin 2 → ℝ) (huv : u ⬝ᵥ v = 0) :
    (v ⬝ᵥ v) • u = (u ⬝ᵥ ![-v 1, v 0]) • ![-v 1, v 0] := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue] at huv
  refine fin2_ext ?_ ?_ <;>
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination v 0 * huv
  · linear_combination v 1 * huv

/-- Any nonzero real symmetric $2 \times 2$ matrix with zero determinant has a $1$-dimensional
kernel. -/
theorem exists_ker_vec_of_isSymm_det_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm)
    (hdet : M.det = 0) (hne : M ≠ 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M.mulVec v = 0 ∧
      ∀ w : Fin 2 → ℝ, M.mulVec w = 0 → ∃ c : ℝ, w = c • v := by
  have h10 : M 1 0 = M 0 1 := by simpa using congr_fun (congr_fun hSymm 0) 1
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by simpa [Matrix.det_fin_two] using hdet
  by_cases hrow : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
  · refine ⟨![-M 0 1, M 0 0], ?_, ?_, ?_⟩
    · intro hv; rcases hrow with h0 | h1
      · exact h0 (by simpa using congr_fun hv 1)
      · exact h1 (neg_eq_zero.mp (by simpa using congr_fun hv 0))
    · refine fin2_ext ?_ ?_ <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
      · ring
      · linarith
    · intro w hw
      have hw0 : M 0 0 * w 0 + M 0 1 * w 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hw 0
      rcases hrow with h0 | h1
      · refine ⟨w 1 / M 0 0, fin2_ext ?_ (by simp [h0])⟩; simp; field_simp [h0]; linarith
      · refine ⟨-w 0 / M 0 1, fin2_ext (by simp [h1]) ?_⟩; simp; field_simp [h1]; linarith
  · push Not at hrow
    have h11 : M 1 1 ≠ 0 := fun h11 ↦
      hne (fin2_mat_ext (B := 0) hrow.1 hrow.2 (h10.trans hrow.2) h11)
    refine ⟨![1, 0], fun hv ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun hv 0), ?_, ?_⟩
    · refine fin2_ext ?_ ?_ <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow.1, hrow.2, h10]
    · intro w hw
      have hw1 : M 1 1 * w 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, hrow.2] using congr_fun hw 1
      refine ⟨w 0, fin2_ext ?_ ?_⟩ <;> simp [(mul_eq_zero.mp hw1).resolve_left h11]

/-- Every $2 \times 2$ block $M^{(n)}(\lambda)$ ($1 \le n < k$) is nonzero for $\lambda > 0$. -/
theorem blockMatrix_ne_zero_of_pos {ω σ : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) {lam : ℝ}
    (hlam : 0 < lam) : blockMatrix ω σ k n lam ≠ 0 := by
  intro hM
  have h01 : blockMatrix ω σ k n lam 0 1 = 0 := congr_fun (congr_fun hM 0) 1
  have h00 : blockMatrix ω σ k n lam 0 0 = 0 := congr_fun (congr_fun hM 0) 0
  have h11 : blockMatrix ω σ k n lam 1 1 = 0 := congr_fun (congr_fun hM 1) 1
  rw [blockMatrix_01, neg_mul, neg_eq_zero, mul_eq_zero,
    or_iff_right hlam.ne', sub_eq_zero] at h01
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk_lt : (n : ℝ) < k := by exact_mod_cast hnk
  have hsum : blockMatrix ω σ k n lam 0 0 + blockMatrix ω σ k n lam 1 1 =
      2 * ω * ((k : ℝ) - n) ^ 2 / ((k : ℝ) * n * (2 * k - n)) := by
    rw [blockMatrix_00, blockMatrix_11, OmegaSymbol_apply (by omega : (n : ℤ) ≠ 0),
      OmegaSymbol_apply (by omega : ((2 * k - n : ℕ) : ℤ) ≠ 0), Int.cast_natCast,
      Int.cast_natCast, Nat.cast_sub (by omega : n ≤ 2 * k), h01]
    have hpr : 2 * (k : ℝ) - σ ≠ 0 ∧ (k : ℝ) * 2 - σ ≠ 0 := ⟨by linarith, by linarith⟩
    push_cast; field_simp [hkr, show σ ≠ 0 from h01 ▸ hnr, hpr.1, hpr.2]; ring
  rw [h00, h11, zero_add, eq_comm, div_eq_zero_iff] at hsum
  have hω : ω = 0 := by
    rcases hsum with hnum | hden
    · have hsq : 2 * ((k : ℝ) - n) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero
        (pow_ne_zero 2 (sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ n))))
      exact (mul_eq_zero.mp (by linear_combination hnum :
        ω * (2 * ((k : ℝ) - n) ^ 2) = 0)).resolve_right hsq
    · exact absurd hden (mul_ne_zero (mul_ne_zero hkr hnr) (by linarith : 2 * (k : ℝ) - n ≠ 0))
  rw [blockMatrix_00, OmegaSymbol_apply (by omega : (n : ℤ) ≠ 0), hω, zero_mul, zero_add,
    ← h01] at h00
  nlinarith [show 0 < lam * ((k : ℝ) - 2 * n + n) by nlinarith]

theorem exists_ker_vec_blockMatrix {ω σ : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) {lam : ℝ}
    (hlam : 0 < lam) (hdet : (blockMatrix ω σ k n lam).det = 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (blockMatrix ω σ k n lam).mulVec v = 0 ∧
      ∀ w : Fin 2 → ℝ, (blockMatrix ω σ k n lam).mulVec w = 0 → ∃ c : ℝ, w = c • v :=
  exists_ker_vec_of_isSymm_det_eq_zero (isSymm_blockMatrix ω σ k n lam) hdet
    (blockMatrix_ne_zero_of_pos hn hnk hlam)

private lemma exists_preimage_of_isSymm_twoByTwo {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm)
    {v : Fin 2 → ℝ} (hv_ne : v ≠ 0) (hv_ker : M.mulVec v = 0)
    (hv_span : ∀ w : Fin 2 → ℝ, M.mulVec w = 0 → ∃ c : ℝ, w = c • v)
    {y : Fin 2 → ℝ} (hy : y ⬝ᵥ v = 0) :
    ∃ x : Fin 2 → ℝ, M.mulVec x = y := by
  let vPerp : Fin 2 → ℝ := ![-v 1, v 0]
  have hv_pos : 0 < v ⬝ᵥ v := by
    by_contra hle; push Not at hle; simp only [dotProduct, Fin.sum_univ_two] at hle
    exact hv_ne (fin2_ext (by change v 0 = 0; nlinarith) (by change v 1 = 0; nlinarith))
  have hvPerp_orth : vPerp ⬝ᵥ v = 0 := by simp [vPerp, dotProduct, Fin.sum_univ_two]; ring
  let z : Fin 2 → ℝ := M.mulVec vPerp
  have hz_orth : z ⬝ᵥ v = 0 := by
    rw [show z = M.mulVec vPerp from rfl, dotProduct_comm, Matrix.dotProduct_mulVec, ← hSymm.eq,
      Matrix.vecMul_transpose, hv_ker, zero_dotProduct]
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    rcases hv_span vPerp hz0 with ⟨c, hc⟩
    have hdot : vPerp ⬝ᵥ v = c * (v ⬝ᵥ v) := by rw [hc, smul_dotProduct, smul_eq_mul]
    rw [hvPerp_orth, zero_eq_mul] at hdot
    rcases hdot with rfl | hv0
    · rw [zero_smul] at hc
      exact hv_ne (fin2_ext (by simpa [vPerp] using congr_fun hc 1)
        (neg_eq_zero.mp (by simpa [vPerp] using congr_fun hc 0)))
    · exact hv_pos.ne' hv0
  have hdz : z ⬝ᵥ vPerp ≠ 0 := fun h0 ↦ by
    have hid := twoByTwo_perp_identity z v hz_orth
    rw [h0, zero_smul, smul_eq_zero] at hid; exact hz_ne (hid.resolve_left hv_pos.ne')
  refine ⟨((y ⬝ᵥ vPerp) / (z ⬝ᵥ vPerp)) • vPerp, ?_⟩; rw [Matrix.mulVec_smul]
  have hidy := twoByTwo_perp_identity y v hy; have hidz := twoByTwo_perp_identity z v hz_orth
  have hscaled : (v ⬝ᵥ v) • ((y ⬝ᵥ vPerp) • z) = (v ⬝ᵥ v) • ((z ⬝ᵥ vPerp) • y) := by
    rw [smul_comm (v ⬝ᵥ v), hidz, smul_comm (y ⬝ᵥ vPerp), ← hidy, smul_comm]
  rw [div_eq_inv_mul, mul_smul, smul_right_injective _ hv_pos.ne' hscaled, smul_smul,
    inv_mul_cancel₀ hdz, one_smul]

private lemma freq_trichotomy_pos (k : ℕ) {r : ℤ} (hr : 1 ≤ r) :
    (∃ q : ℕ, 1 ≤ q ∧ q < k ∧ (q : ℤ) = r) ∨ r = (k : ℤ) ∨
      (∃ q : ℕ, 1 ≤ q ∧ q < k ∧ ((2 * k - q : ℕ) : ℤ) = r) ∨ (2 * k : ℤ) ≤ r := by
  by_cases hlt : r < (k : ℤ)
  · exact Or.inl ⟨r.toNat, by omega, by omega, by omega⟩
  · by_cases heq : r = (k : ℤ)
    · exact Or.inr (Or.inl heq)
    · by_cases htail : (2 * k : ℤ) ≤ r
      · exact Or.inr (Or.inr (Or.inr htail))
      · exact Or.inr (Or.inr (Or.inl ⟨(2 * (k : ℤ) - r).toNat, by omega, by omega, by omega⟩))

private lemma blockMatrix_mulVec_re_eq_zero_of_ker {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) {u : Xs s} (hu : linOp hs ω σ k hk lam u = 0)
    {q : ℕ} (hq : 1 ≤ q) (hqk : q < k) :
    (blockMatrix ω σ k q lam).mulVec
      ![((u : CircleSobolev s ℂ).coeff (q : ℤ)).re,
        ((u : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re] = 0 := by
  have h1 : (((linOp hs ω σ k hk lam u : Xs s) : CircleSobolev s ℂ).coeff (q : ℤ)).re = 0 :=
    congr_arg (fun z : Xs s ↦ ((z : CircleSobolev s ℂ).coeff (q : ℤ)).re) hu
  have h2 : (((linOp hs ω σ k hk lam u : Xs s) : CircleSobolev s ℂ).coeff
      ((2 * k - q : ℕ) : ℤ)).re = 0 :=
    congr_arg (fun z : Xs s ↦ ((z : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re) hu
  rw [re_coeff_linOp_block_low hs ω σ hk hq hqk lam u] at h1
  rw [re_coeff_linOp_block_high hs ω σ hk hq hqk lam u] at h2
  ext i; fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2

private lemma coeff_block_eq_zero_of_ker {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) {u : Xs s} (hu : linOp hs ω σ k hk lam u = 0)
    {q : ℕ} (hq : 1 ≤ q) (hqk : q < k) (hdet : (blockMatrix ω σ k q lam).det ≠ 0) :
    (u : CircleSobolev s ℂ).coeff (q : ℤ) = 0 ∧
      (u : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ) = 0 := by
  have hw0 : ![((u : CircleSobolev s ℂ).coeff (q : ℤ)).re,
      ((u : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re] = 0 := by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using
      congr_arg ((blockMatrix ω σ k q lam)⁻¹.mulVec ·)
        (blockMatrix_mulVec_re_eq_zero_of_ker hs ω σ hk lam hu hq hqk)
  exact ⟨by rw [coeff_eq_ofReal_re_of_mem_Xs u.2 (q : ℤ),
      show ((u : CircleSobolev s ℂ).coeff (q : ℤ)).re = 0 by simpa using congr_fun hw0 0]; simp,
    by rw [coeff_eq_ofReal_re_of_mem_Xs u.2 ((2 * k - q : ℕ) : ℤ),
      show ((u : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re = 0 by
        simpa using congr_fun hw0 1]; simp⟩

private lemma coeff_carrier_eq_zero_of_ker {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ≠ 0) (hkσ : (k : ℝ) ≠ σ) {u : Xs s}
    (hu : linOp hs ω σ k hk lam u = 0) : (u : CircleSobolev s ℂ).coeff (k : ℤ) = 0 := by
  have hk_eq : (((linOp hs ω σ k hk lam u : Xs s) : CircleSobolev s ℂ).coeff (k : ℤ)).re = 0 :=
    congr_arg (fun z : Xs s ↦ ((z : CircleSobolev s ℂ).coeff (k : ℤ)).re) hu
  rw [re_coeff_linOp_carrier hs ω σ hk lam u] at hk_eq
  rw [coeff_eq_ofReal_re_of_mem_Xs u.2 (k : ℤ), (mul_eq_zero.mp hk_eq).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hlam) (sub_ne_zero.mpr hkσ)), Complex.ofReal_zero]

private lemma coeff_tail_eq_zero_of_ker {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) {u : Xs s} (hu : linOp hs ω σ k hk lam u = 0)
    {r : ℤ} (htail : (2 * k : ℤ) ≤ r) (hsym : tailSymbol ω σ k r lam ≠ 0) :
    (u : CircleSobolev s ℂ).coeff r = 0 := by
  have ht_eq : (((linOp hs ω σ k hk lam u : Xs s) : CircleSobolev s ℂ).coeff r).re = 0 :=
    congr_arg (fun z : Xs s ↦ ((z : CircleSobolev s ℂ).coeff r).re) hu
  rw [re_coeff_linOp_tail hs ω σ hk lam u htail] at ht_eq
  rw [coeff_eq_ofReal_re_of_mem_Xs u.2 r, (mul_eq_zero.mp ht_eq).resolve_left hsym,
    Complex.ofReal_zero]

private def mkTailXs {s : ℝ} (y : Xs s) (c : ℤ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hc_le : ∀ r : ℤ, |c r| ≤ B) : Xs s :=
  ⟨⟨fun r ↦ if 1 ≤ r then ((c r * ((y : CircleSobolev s ℂ).coeff r).re : ℝ) : ℂ) else 0,
    CircleSobolev.memℓp_of_forall_le (a := (y : CircleSobolev s ℂ)) (C := B) fun r ↦ by
      have hw := CircleSobolev.weight_nonneg s r; by_cases hr : 1 ≤ r
      · simp only [hr, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : CircleSobolev.weight s r * (|c r| * |((y : CircleSobolev s ℂ).coeff r).re|) ≤
            CircleSobolev.weight s r * (B * ‖(y : CircleSobolev s ℂ).coeff r‖) := by
          gcongr <;> [exact hc_le r; exact Complex.abs_re_le_norm _]
        linarith [show CircleSobolev.weight s r * (B * ‖(y : CircleSobolev s ℂ).coeff r‖) =
          B * (CircleSobolev.weight s r * ‖(y : CircleSobolev s ℂ).coeff r‖) by ring]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), norm_zero, mul_zero]
        exact mul_nonneg hB (mul_nonneg hw (norm_nonneg _))⟩,
   ⟨fun r hr ↦ by simp [show ¬ (1 ≤ r) by omega], fun r hr ↦ by simp [hr]⟩⟩

private lemma coeff_mkTailXs {s : ℝ} (y : Xs s) (c : ℤ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hc_le : ∀ r : ℤ, |c r| ≤ B) (r : ℤ) :
    ((mkTailXs y c B hB hc_le : Xs s) : CircleSobolev s ℂ).coeff r =
      if 1 ≤ r then ((c r * ((y : CircleSobolev s ℂ).coeff r).re : ℝ) : ℂ) else 0 := (rfl)

private lemma coeff_linOp_mkTailXs {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (y : Xs s) (c : ℤ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hc_le : ∀ r : ℤ, |c r| ≤ B)
    (hc_vanish : ∀ r : ℤ, r < (2 * k : ℤ) → c r = 0) (r : ℤ) :
    ((linOp hs ω σ k hk lam (mkTailXs y c B hB hc_le) : Xs s) : CircleSobolev s ℂ).coeff r =
      if (2 * k : ℤ) ≤ r then
        ((tailSymbol ω σ k r lam * (c r * ((y : CircleSobolev s ℂ).coeff r).re) : ℝ) : ℂ)
      else 0 := by
  by_cases htail : (2 * k : ℤ) ≤ r
  · rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd htail h_abs,
      coeff_linOp_tail hs ω σ hk lam _ htail, coeff_mkTailXs,
      ite_eq_left_iff.mpr fun h_abs ↦ absurd (by omega : 1 ≤ r) h_abs]
    push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs htail]
    by_cases hr1 : 1 ≤ r
    · rw [coeff_linOp_apply hs ω σ hk lam _ hr1, coeff_mkTailXs, coeff_mkTailXs,
        hc_vanish r (by omega)]
      by_cases hr2 : 1 ≤ 2 * (k : ℤ) - r
      · have hc2 : c (2 * (k : ℤ) - r) = 0 := hc_vanish _ (by omega); simp [hr2, hc2]
      · simp [hr2]
    · exact coeff_linOp_nonpos hs ω σ hk lam _ (by omega)

private def modeNat (s : ℝ) (m : ℕ) : Xs s :=
  if hm : 1 ≤ m then modeXs s m (by exact_mod_cast hm) else 0

private lemma modeNat_eq {s : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    modeNat s m = modeXs s m (by exact_mod_cast hm) := by simp [modeNat, hm]

private lemma linOp_mkFinXs {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (hkσ : (k : ℝ) ≠ σ) (hlam : lam ≠ 0) (y : Xs s) (sol : ℕ → Fin 2 → ℝ)
    (hsol : ∀ q ∈ Finset.Ico 1 k, (blockMatrix ω σ k q lam).mulVec (sol q) =
      ![((y : CircleSobolev s ℂ).coeff (q : ℤ)).re,
        ((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re]) :
    let xFin : Xs s :=
      (∑ q ∈ Finset.Ico 1 k, (sol q 0 • modeNat s q + sol q 1 • modeNat s (2 * k - q))) +
        ((-2 * lam * ((k : ℝ) - σ))⁻¹ * ((y : CircleSobolev s ℂ).coeff (k : ℤ)).re) •
          modeXs s k (by exact_mod_cast hk)
    linOp hs ω σ k hk lam xFin =
      (∑ q ∈ Finset.Ico 1 k,
          (((y : CircleSobolev s ℂ).coeff (q : ℤ)).re • modeNat s q +
            ((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re • modeNat s (2 * k - q))) +
        ((y : CircleSobolev s ℂ).coeff (k : ℤ)).re • modeXs s k (by exact_mod_cast hk) := by
  intro xFin
  have hck : -2 * lam * ((k : ℝ) - σ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hlam) (sub_ne_zero.mpr hkσ)
  rw [map_add, map_sum, map_smul, linOp_modeXs_carrier, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hck, one_mul]
  congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq1 := (Finset.mem_Ico.mp hq).1; have hqk := (Finset.mem_Ico.mp hq).2
  rw [modeNat_eq hq1, modeNat_eq (by omega : 1 ≤ 2 * k - q),
    linOp_blockVec hs ω σ hk hq1 hqk lam (sol q), hsol q hq]; simp

private lemma coeff_sum_Ico_pair_re {s : ℝ} (k : ℕ) (y : Xs s) (r : ℤ) :
    ((∑ q ∈ Finset.Ico 1 k,
        (((y : CircleSobolev s ℂ).coeff (q : ℤ)).re • modeNat s q +
          ((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re •
            modeNat s (2 * k - q)) : Xs s) : CircleSobolev s ℂ).coeff r =
      if 1 ≤ r ∧ r < (2 * k : ℤ) ∧ r ≠ (k : ℤ) then (y : CircleSobolev s ℂ).coeff r else 0 := by
  let f (q : ℕ) : ℂ :=
    (((y : CircleSobolev s ℂ).coeff (q : ℤ)).re : ℂ) * (if r = (q : ℤ) then 1 else 0) +
      (((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re : ℂ) *
        (if r = ((2 * k - q : ℕ) : ℤ) then 1 else 0)
  have hsum :
      ((∑ q ∈ Finset.Ico 1 k,
          (((y : CircleSobolev s ℂ).coeff (q : ℤ)).re • modeNat s q +
            ((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re •
              modeNat s (2 * k - q)) : Xs s) : CircleSobolev s ℂ).coeff r =
        ∑ q ∈ Finset.Ico 1 k, f q := by
    rw [show ((∑ q ∈ Finset.Ico 1 k, _ : Xs s) : CircleSobolev s ℂ) = ∑ q ∈ Finset.Ico 1 k, _
        from map_sum (Xs s).subtype _ _, ← CircleSobolev.coeffCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq1 := (Finset.mem_Ico.mp hq).1; have hqk := (Finset.mem_Ico.mp hq).2
    simp [f, CircleSobolev.coeffCLM_apply, modeNat_eq hq1, modeNat_eq (by omega : 1 ≤ 2 * k - q),
      Complex.real_smul]
  have hterm : ∀ q : ℕ, r ≠ (q : ℤ) → r ≠ ((2 * k - q : ℕ) : ℤ) → f q = 0 := fun q h1 h2 ↦ by
    simp [f, h1, h2]
  rw [hsum]; by_cases hr : 1 ≤ r ∧ r < (2 * k : ℤ) ∧ r ≠ (k : ℤ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]; rcases lt_or_gt_of_ne hr.2.2 with hlt | hgt
    · rw [Finset.sum_eq_single r.toNat]
      · simp [f, show (r.toNat : ℤ) = r by omega, show r ≠ ((2 * k - r.toNat : ℕ) : ℤ) by omega,
          ← coeff_eq_ofReal_re_of_mem_Xs y.2 r]
      · intro q hq _; have hq' := Finset.mem_Ico.mp hq; exact hterm q (by omega) (by omega)
      · exact fun hn ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hn
    · rw [Finset.sum_eq_single (2 * k - r.toNat)]
      · simp [f, show ((2 * k - (2 * k - r.toNat) : ℕ) : ℤ) = r by omega,
          show r ≠ ((2 * k - r.toNat : ℕ) : ℤ) by omega, ← coeff_eq_ofReal_re_of_mem_Xs y.2 r]
      · intro q hq _; have hq' := Finset.mem_Ico.mp hq; exact hterm q (by omega) (by omega)
      · exact fun hn ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]; refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq' := Finset.mem_Ico.mp hq; exact hterm q (by omega) (by omega)

private lemma coeff_linOp_mkFinXs {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam : ℝ) (hkσ : (k : ℝ) ≠ σ) (hlam : lam ≠ 0) (y : Xs s) (sol : ℕ → Fin 2 → ℝ)
    (hsol : ∀ q ∈ Finset.Ico 1 k, (blockMatrix ω σ k q lam).mulVec (sol q) =
      ![((y : CircleSobolev s ℂ).coeff (q : ℤ)).re,
        ((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re]) (r : ℤ) :
    let xFin : Xs s :=
      (∑ q ∈ Finset.Ico 1 k, (sol q 0 • modeNat s q + sol q 1 • modeNat s (2 * k - q))) +
        ((-2 * lam * ((k : ℝ) - σ))⁻¹ * ((y : CircleSobolev s ℂ).coeff (k : ℤ)).re) •
          modeXs s k (by exact_mod_cast hk)
    ((linOp hs ω σ k hk lam xFin : Xs s) : CircleSobolev s ℂ).coeff r =
      if 1 ≤ r ∧ r < (2 * k : ℤ) then (y : CircleSobolev s ℂ).coeff r else 0 := by
  intro xFin
  rw [linOp_mkFinXs hs ω σ hk lam hkσ hlam y sol hsol, Submodule.coe_add, CircleSobolev.coeff_add,
    Pi.add_apply, Submodule.coe_smul, CircleSobolev.coeff_real_smul, Pi.smul_apply,
    Complex.real_smul, coe_modeXs, coeff_modeVec, coeff_sum_Ico_pair_re]
  by_cases hrk : r = (k : ℤ)
  · subst hrk; simp [show 1 ≤ (k : ℤ) ∧ (k : ℤ) < (2 * k : ℤ) by omega,
      ← coeff_eq_ofReal_re_of_mem_Xs y.2 (k : ℤ)]
  · simp [hrk]

private lemma mem_range_linOp_of_tail_gap {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (lam : ℝ) (hlam : lam ≠ 0) (hkσ : (k : ℝ) ≠ σ) (y : Xs s)
    (sol : ℕ → Fin 2 → ℝ)
    (hsol : ∀ q ∈ Finset.Ico 1 k, (blockMatrix ω σ k q lam).mulVec (sol q) =
      ![((y : CircleSobolev s ℂ).coeff (q : ℤ)).re,
        ((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re])
    (P : ℤ → Prop) (γ : ℝ) (hγ : 0 < γ)
    (hgap : ∀ r : ℤ, (2 * k : ℤ) ≤ r → P r → γ ≤ |tailSymbol ω σ k r lam|)
    (hy_zero : ∀ r : ℤ, (2 * k : ℤ) ≤ r → ¬ P r → (y : CircleSobolev s ℂ).coeff r = 0) :
    y ∈ LinearMap.range (linOp hs ω σ k hk lam : Xs s →ₗ[ℝ] Xs s) := by
  classical
  let cTail (r : ℤ) : ℝ := if (2 * k : ℤ) ≤ r ∧ P r then (tailSymbol ω σ k r lam)⁻¹ else 0
  have hc_le (r : ℤ) : |cTail r| ≤ γ⁻¹ := by
    dsimp only [cTail]; split_ifs with ht
    · rw [abs_inv]; exact inv_anti₀ hγ (hgap r ht.1 ht.2)
    · rw [abs_zero]; exact inv_nonneg.mpr hγ.le
  have hc_vanish (r : ℤ) (hr : r < (2 * k : ℤ)) : cTail r = 0 := by
    simp [cTail, show ¬ ((2 * k : ℤ) ≤ r ∧ P r) by omega]
  let xTail : Xs s := mkTailXs y cTail γ⁻¹ (inv_nonneg.mpr hγ.le) hc_le
  let xFin : Xs s :=
    (∑ q ∈ Finset.Ico 1 k, (sol q 0 • modeNat s q + sol q 1 • modeNat s (2 * k - q))) +
      ((-2 * lam * ((k : ℝ) - σ))⁻¹ * ((y : CircleSobolev s ℂ).coeff (k : ℤ)).re) •
        modeXs s k (by exact_mod_cast hk)
  refine ⟨xFin + xTail, Subtype.ext (CircleSobolev.ext (funext fun r ↦ ?_))⟩
  change ((linOp hs ω σ k hk lam (xFin + xTail) : Xs s) : CircleSobolev s ℂ).coeff r =
    (y : CircleSobolev s ℂ).coeff r
  rw [map_add, Submodule.coe_add, CircleSobolev.coeff_add, Pi.add_apply,
    coeff_linOp_mkFinXs hs ω σ hk lam hkσ hlam y sol hsol r,
    coeff_linOp_mkTailXs hs ω σ hk lam y cTail γ⁻¹ (inv_nonneg.mpr hγ.le) hc_le hc_vanish r]
  by_cases hr1 : 1 ≤ r
  · by_cases hr2 : r < (2 * k : ℤ)
    · simp [hr1, hr2, show ¬ ((2 * k : ℤ) ≤ r) by omega]
    · have htail : (2 * k : ℤ) ≤ r := by omega
      simp only [hr1, hr2, and_false, ↓reduceIte, htail, zero_add]
      by_cases hPr : P r
      · have hsym_ne : tailSymbol ω σ k r lam ≠ 0 := fun h0 ↦ by
          have hle := hgap r htail hPr; rw [h0, abs_zero] at hle; linarith
        simp only [cTail, htail, hPr, and_self, ↓reduceIte]
        rw [mul_inv_cancel_left₀ hsym_ne, ← coeff_eq_ofReal_re_of_mem_Xs y.2 r]
      · simp [cTail, hPr, hy_zero r htail hPr]
  · simp [hr1, show ¬ ((2 * k : ℤ) ≤ r) by omega, y.2.1 r (by omega)]

private lemma range_linOp_le_ker_dual {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (lam_c : ℝ) {vStar : Xs s} (hL : linOp hs ω σ k hk lam_c vStar = 0) :
    LinearMap.range (linOp hs ω σ k hk lam_c : Xs s →ₗ[ℝ] Xs s) ≤
      LinearMap.ker (realL2DualXs (by linarith) vStar : Xs s →ₗ[ℝ] ℝ) := by
  rintro y ⟨x, rfl⟩
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, realL2DualXs_apply]
  rw [realL2InnerXs_linOp_symm hs ω σ hk lam_c x vStar, hL, map_zero]

private lemma fredholm_of_ker_range_fredholm {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (lam_c : ℝ) (vStar : Xs s) (hv_ne : vStar ≠ 0)
    (hker : LinearMap.ker (linOp hs ω σ k hk lam_c : Xs s →ₗ[ℝ] Xs s) =
      Submodule.span ℝ {vStar})
    (hrange : LinearMap.range (linOp hs ω σ k hk lam_c : Xs s →ₗ[ℝ] Xs s) =
      LinearMap.ker (realL2DualXs (by linarith) vStar : Xs s →ₗ[ℝ] ℝ)) :
    let Lc := linOp hs ω σ k hk lam_c
    Module.finrank ℝ (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s)) = 1 ∧
      IsClosed (LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) ∧
      Module.rank ℝ (Xs s ⧸ LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s)) = 1 ∧
      Lc.IsFredholm ∧ Lc.index = 0 := by
  have hs0 : 0 ≤ s := by linarith
  let Lc := linOp hs ω σ k hk lam_c; let φ : Xs s →L[ℝ] ℝ := realL2DualXs hs0 vStar
  have hfin_ker_val : Module.finrank ℝ (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s)) = 1 :=
    hker ▸ finrank_span_singleton hv_ne
  have hfin_ker : FiniteDimensional ℝ (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s)) :=
    by rw [hker]; exact inferInstance
  have hφ_pos : 0 < φ vStar := realL2DualXs_self_pos hs0 hv_ne
  let eQuot : (Xs s ⧸ LinearMap.ker (φ : Xs s →ₗ[ℝ] ℝ)) ≃ₗ[ℝ] ℝ :=
    (φ : Xs s →ₗ[ℝ] ℝ).quotKerEquivOfSurjective fun t ↦
      ⟨(t / φ vStar) • vStar, by simp [map_smul, div_mul_cancel₀ _ hφ_pos.ne']⟩
  have hfin_coker : FiniteDimensional ℝ (Xs s ⧸ LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s)) :=
    hrange ▸ eQuot.symm.finiteDimensional
  have hfinrank_coker : Module.finrank ℝ (Xs s ⧸ LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s)) = 1 :=
    hrange ▸ eQuot.finrank_eq.trans (Module.finrank_self ℝ)
  exact ⟨hfin_ker_val, hrange ▸ isClosed_eq φ.continuous continuous_const,
    hrange ▸ eQuot.rank_eq.trans (Module.rank_self ℝ),
    ContinuousLinearMap.IsFredholm.of_finite_ker_coker Lc hfin_ker hfin_coker,
    by rw [ContinuousLinearMap.index_eq_finrank_sub, hfin_ker_val, hfinrank_coker, sub_self]⟩

private lemma fredholm_of_ker_range_orth_inv {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (lam_c : ℝ) (vStar : Xs s) (hv_ne : vStar ≠ 0)
    (hker : LinearMap.ker (linOp hs ω σ k hk lam_c : Xs s →ₗ[ℝ] Xs s) =
      Submodule.span ℝ {vStar})
    (hrange : LinearMap.range (linOp hs ω σ k hk lam_c : Xs s →ₗ[ℝ] Xs s) =
      LinearMap.ker (realL2DualXs (by linarith) vStar : Xs s →ₗ[ℝ] ℝ)) :
    let Lc := linOp hs ω σ k hk lam_c
    let Yc := realL2OrthXs (by linarith) (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s))
    LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) = Yc ∧
      Yc = LinearMap.ker (realL2DualXs (by linarith) vStar : Xs s →ₗ[ℝ] ℝ) ∧
      ∃ hMap : Set.MapsTo Lc Yc Yc, (Lc.restrict hMap).IsInvertible := by
  have hs0 : 0 ≤ s := by linarith
  let Lc := linOp hs ω σ k hk lam_c; let φ : Xs s →L[ℝ] ℝ := realL2DualXs hs0 vStar
  let Kφ := LinearMap.ker (φ : Xs s →ₗ[ℝ] ℝ)
  let Yc := realL2OrthXs hs0 (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s))
  have hφ_pos : 0 < φ vStar := realL2DualXs_self_pos hs0 hv_ne
  have hYc_eq : Yc = Kφ := by
    dsimp only [Yc, Kφ]; rw [hker, realL2OrthXs_span_singleton hs0 vStar]
  have hrange_Yc : LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) = Yc := hrange.trans hYc_eq.symm
  have : CompleteSpace Yc := (hYc_eq ▸ isClosed_eq φ.continuous continuous_const :
    IsClosed (Yc : Set (Xs s))).completeSpace_coe
  have hMap : Set.MapsTo Lc Yc Yc := fun x _ ↦ by
    rw [SetLike.mem_coe, ← hrange_Yc]; exact LinearMap.mem_range_self _ x
  let T : Yc →L[ℝ] Yc := Lc.restrict hMap
  have hT_inj : LinearMap.ker (T : Yc →ₗ[ℝ] Yc) = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro x₁ x₂ hx; apply Subtype.ext
    have hx' : Lc (x₁.1 - x₂.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val hx
    rcases (hker ▸ Submodule.mem_span_singleton).mp (LinearMap.mem_ker.mpr hx') with ⟨c, hc⟩
    have horth : φ (x₁.1 - x₂.1) = 0 := LinearMap.mem_ker.mp (show x₁.1 - x₂.1 ∈ Kφ from by
      rw [← hYc_eq]; exact Yc.sub_mem x₁.2 x₂.2)
    rw [← hc, map_smul, smul_eq_mul, mul_eq_zero] at horth
    rw [horth.resolve_right hφ_pos.ne', zero_smul, eq_comm, sub_eq_zero] at hc; exact hc
  have hT_surj : LinearMap.range (T : Yc →ₗ[ℝ] Yc) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro y
    rcases (hrange_Yc.symm ▸ y.2 : y.1 ∈ LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s)) with ⟨x, hx⟩
    have hx'Y : x - (φ x / φ vStar) • vStar ∈ Yc := by
      rw [hYc_eq]; change φ (x - (φ x / φ vStar) • vStar) = 0
      simp [map_sub, map_smul, div_mul_cancel₀ _ hφ_pos.ne']
    have hv_ker : Lc vStar = 0 :=
      LinearMap.mem_ker.mp (hker ▸ Submodule.subset_span (Set.mem_singleton vStar))
    refine ⟨⟨_, hx'Y⟩, Subtype.ext ?_⟩
    change Lc (x - (φ x / φ vStar) • vStar) = y.1
    rw [map_sub, map_smul, hv_ker, smul_zero, sub_zero]; exact hx
  exact ⟨hrange_Yc, hYc_eq, hMap, ContinuousLinearEquiv.ofBijective T hT_inj hT_surj,
    ContinuousLinearEquiv.coe_ofBijective T hT_inj hT_surj⟩

private lemma coeff_eq_zero_of_ker_mode {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (lam_c : ℝ) {u : Xs s} (hu : linOp hs ω σ k hk lam_c u = 0) {r : ℤ} (hr1 : 1 ≤ r)
    (hrk : r ≠ (k : ℤ))
    (hq_det : ∀ q : ℕ, 1 ≤ q → q < k → r = (q : ℤ) ∨ r = ((2 * k - q : ℕ) : ℤ) →
      (blockMatrix ω σ k q lam_c).det ≠ 0)
    (htail_ne : (2 * k : ℤ) ≤ r → tailSymbol ω σ k r lam_c ≠ 0) :
    (u : CircleSobolev s ℂ).coeff r = 0 := by
  rcases freq_trichotomy_pos k hr1 with ⟨q, hq1, hqk, hqr⟩ | hrk' |
      ⟨q, hq1, hqk, hqr⟩ | htail
  · subst hqr; exact (coeff_block_eq_zero_of_ker hs ω σ hk lam_c hu hq1 hqk
      (hq_det q hq1 hqk (Or.inl rfl))).1
  · exact absurd hrk' hrk
  · subst hqr; exact (coeff_block_eq_zero_of_ker hs ω σ hk lam_c hu hq1 hqk
      (hq_det q hq1 hqk (Or.inr rfl))).2
  · exact coeff_tail_eq_zero_of_ker hs ω σ hk lam_c hu htail (htail_ne htail)

/-- Fredholm index-zero and Lyapunov–Schmidt invertibility for $L(\lambda_c)$ when a single
$2 \times 2$ block $M^{(n)}(\lambda_c)$ ($1 \le n < k$) has a $1$-dimensional kernel
(`prop:fredholm`). -/
theorem fredholm_of_blockSingular {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k n : ℕ} (hk : 1 ≤ k)
    {lam_c : ℝ} (hlam : 0 < lam_c) (hkσ : (k : ℝ) ≠ σ) (hn : 1 ≤ n) (hnk : n < k)
    (vVec : Fin 2 → ℝ) (hv_ne : vVec ≠ 0)
    (hv_ker : (blockMatrix ω σ k n lam_c).mulVec vVec = 0)
    (hv_span : ∀ w : Fin 2 → ℝ, (blockMatrix ω σ k n lam_c).mulVec w = 0 → ∃ c : ℝ, w = c • vVec)
    (hq_det : ∀ q : ℕ, 1 ≤ q → q < k → q ≠ n → (blockMatrix ω σ k q lam_c).det ≠ 0)
    (hgap : ∃ γ > 0, ∀ r : ℤ, (2 * k : ℤ) ≤ r → γ ≤ |tailSymbol ω σ k r lam_c|) :
    let Lc := linOp hs ω σ k hk lam_c
    let vStar : Xs s :=
      vVec 0 • modeXs s n (by exact_mod_cast hn) +
        vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - n))
    let Yc := realL2OrthXs (by linarith) (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s))
    vStar ≠ 0 ∧ LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} ∧
      Module.finrank ℝ (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s)) = 1 ∧
      LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) = Yc ∧
      Yc = LinearMap.ker (realL2DualXs (by linarith) vStar : Xs s →ₗ[ℝ] ℝ) ∧
      IsClosed (LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) ∧
      Module.rank ℝ (Xs s ⧸ LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s)) = 1 ∧
      Lc.IsFredholm ∧ Lc.index = 0 ∧
      ∃ hMap : Set.MapsTo Lc Yc Yc, (Lc.restrict hMap).IsInvertible := by
  rcases hgap with ⟨γ, hγ, htail_bd⟩; have hs0 : 0 ≤ s := by linarith
  let Lc := linOp hs ω σ k hk lam_c
  let vStar : Xs s := vVec 0 • modeXs s n (by exact_mod_cast hn) +
    vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - n))
  have hv_ne_xs : vStar ≠ 0 := fun h0 ↦ hv_ne (fin2_ext
    (by simpa [vStar, show (n : ℤ) ≠ ((2 * k - n : ℕ) : ℤ) by omega] using
      congr_arg (fun u : Xs s ↦ ((u : CircleSobolev s ℂ).coeff (n : ℤ)).re) h0)
    (by simpa [vStar, show ((2 * k - n : ℕ) : ℤ) ≠ (n : ℤ) by omega] using
      congr_arg (fun u : Xs s ↦ ((u : CircleSobolev s ℂ).coeff ((2 * k - n : ℕ) : ℤ)).re) h0))
  have hL_vStar : Lc vStar = 0 := by
    dsimp only [Lc, vStar]; rw [linOp_blockVec hs ω σ hk hn hnk lam_c vVec, hv_ker]; simp
  have hker : LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} := by
    apply le_antisymm
    · intro u hu; rw [LinearMap.mem_ker] at hu
      rcases hv_span _ (blockMatrix_mulVec_re_eq_zero_of_ker hs ω σ hk lam_c hu hn hnk) with
        ⟨c, hc⟩
      refine Submodule.mem_span_singleton.mpr
        ⟨c, Subtype.ext (CircleSobolev.ext (funext fun r ↦ ?_))⟩
      change ((c • vStar : Xs s) : CircleSobolev s ℂ).coeff r = (u : CircleSobolev s ℂ).coeff r
      rw [Submodule.coe_smul, CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul]
      by_cases hr1 : 1 ≤ r
      · by_cases hrn : r = (n : ℤ)
        · subst hrn; rw [coeff_eq_ofReal_re_of_mem_Xs u.2 (n : ℤ), show
            ((u : CircleSobolev s ℂ).coeff (n : ℤ)).re = c * vVec 0 by simpa using congr_fun hc 0]
          simp [vStar, show (n : ℤ) ≠ ((2 * k - n : ℕ) : ℤ) by omega]
        · by_cases hrp : r = ((2 * k - n : ℕ) : ℤ)
          · subst hrp; rw [coeff_eq_ofReal_re_of_mem_Xs u.2 ((2 * k - n : ℕ) : ℤ), show
              ((u : CircleSobolev s ℂ).coeff ((2 * k - n : ℕ) : ℤ)).re = c * vVec 1 by
                simpa using congr_fun hc 1]
            simp [vStar, show ((2 * k - n : ℕ) : ℤ) ≠ (n : ℤ) by omega]
          · by_cases hrk : r = (k : ℤ)
            · subst hrk; simp [vStar, coeff_carrier_eq_zero_of_ker hs ω σ hk hlam.ne' hkσ hu,
                hrn, hrp]
            · have h0 := coeff_eq_zero_of_ker_mode hs ω σ hk lam_c hu hr1 hrk
                (fun q hq1 hqk hq_eq ↦ hq_det q hq1 hqk (by rcases hq_eq with h | h <;> omega))
                fun ht h0 ↦ by have hle := htail_bd r ht; rw [h0, abs_zero] at hle; linarith
              simp [vStar, h0, hrn, hrp]
      · rw [u.2.1 r (by omega), vStar.2.1 r (by omega), mul_zero]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; exact hL_vStar
  have hrange : LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) =
      LinearMap.ker (realL2DualXs hs0 vStar : Xs s →ₗ[ℝ] ℝ) := by
    refine le_antisymm (range_linOp_le_ker_dual hs ω σ hk lam_c hL_vStar) fun y hy ↦ ?_
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, realL2DualXs_apply] at hy
    have hy_orth : ![((y : CircleSobolev s ℂ).coeff (n : ℤ)).re,
        ((y : CircleSobolev s ℂ).coeff ((2 * k - n : ℕ) : ℤ)).re] ⬝ᵥ vVec = 0 := by
      dsimp only [vStar] at hy
      rw [map_add, map_smul, map_smul, realL2InnerXs_modeXs_right hs0 y (by exact_mod_cast hn),
        realL2InnerXs_modeXs_right hs0 y (by exact_mod_cast (by omega : 1 ≤ 2 * k - n))] at hy
      simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hy
    have hpre_n := exists_preimage_of_isSymm_twoByTwo (isSymm_blockMatrix ω σ k n lam_c)
      hv_ne hv_ker hv_span hy_orth
    classical
    let sol (q : ℕ) : Fin 2 → ℝ := if q = n then Classical.choose hpre_n else
      (blockMatrix ω σ k q lam_c)⁻¹.mulVec
        ![((y : CircleSobolev s ℂ).coeff (q : ℤ)).re,
          ((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re]
    have hsol : ∀ q ∈ Finset.Ico 1 k, (blockMatrix ω σ k q lam_c).mulVec (sol q) =
        ![((y : CircleSobolev s ℂ).coeff (q : ℤ)).re,
          ((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re] := fun q hq ↦ by
      have hq1 := (Finset.mem_Ico.mp hq).1; have hqk := (Finset.mem_Ico.mp hq).2
      by_cases hqn : q = n
      · subst hqn; simpa [sol] using Classical.choose_spec hpre_n
      · simp only [sol, hqn, ↓reduceIte]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          (isUnit_iff_ne_zero.mpr (hq_det q hq1 hqk hqn)), Matrix.one_mulVec]
    exact mem_range_linOp_of_tail_gap hs ω σ hk lam_c hlam.ne' hkσ y sol hsol
      (fun _ ↦ True) γ hγ (fun r hr _ ↦ htail_bd r hr) (fun _ _ h ↦ (h trivial).elim)
  have ⟨hfin, hclosed, hrank, hfred, hidx⟩ :=
    fredholm_of_ker_range_fredholm hs ω σ hk lam_c vStar hv_ne_xs hker hrange
  have ⟨hrange_Yc, hYc_eq, hInv⟩ :=
    fredholm_of_ker_range_orth_inv hs ω σ hk lam_c vStar hv_ne_xs hker hrange
  exact ⟨hv_ne_xs, hker, hfin, hrange_Yc, hYc_eq, hclosed, hrank, hfred, hidx, hInv⟩

/-- Tail-mode analogue of `prop:fredholm` when $\mathcal{D}_{r_0}(\lambda_c) = 0$ for a single
tail frequency $r_0 \ge 2k$. -/
theorem fredholm_of_tailSingular {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k r0 : ℕ} (hk : 1 ≤ k)
    {lam_c : ℝ} (hlam : 0 < lam_c) (hkσ : (k : ℝ) ≠ σ) (hr0 : 2 * k ≤ r0)
    (htail0 : tailSymbol ω σ k (r0 : ℤ) lam_c = 0)
    (hq_det : ∀ q : ℕ, 1 ≤ q → q < k → (blockMatrix ω σ k q lam_c).det ≠ 0)
    (hgap : ∃ γ > 0, ∀ r : ℤ, (2 * k : ℤ) ≤ r → r ≠ (r0 : ℤ) → γ ≤ |tailSymbol ω σ k r lam_c|) :
    let Lc := linOp hs ω σ k hk lam_c
    let vStar : Xs s := modeXs s (r0 : ℤ) (by exact_mod_cast (by omega : 1 ≤ r0))
    let Yc := realL2OrthXs (by linarith) (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s))
    vStar ≠ 0 ∧ LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} ∧
      Module.finrank ℝ (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s)) = 1 ∧
      LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) = Yc ∧
      Yc = LinearMap.ker (realL2DualXs (by linarith) vStar : Xs s →ₗ[ℝ] ℝ) ∧
      IsClosed (LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) ∧
      Module.rank ℝ (Xs s ⧸ LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s)) = 1 ∧
      Lc.IsFredholm ∧ Lc.index = 0 ∧
      ∃ hMap : Set.MapsTo Lc Yc Yc, (Lc.restrict hMap).IsInvertible := by
  rcases hgap with ⟨γ, hγ, htail_bd⟩; have hs0 : 0 ≤ s := by linarith
  let Lc := linOp hs ω σ k hk lam_c
  have hr0_1 : 1 ≤ (r0 : ℤ) := by exact_mod_cast (by omega : 1 ≤ r0)
  let vStar : Xs s := modeXs s (r0 : ℤ) hr0_1
  have hv_ne_xs : vStar ≠ 0 := modeXs_ne_zero s (r0 : ℤ) hr0_1
  have hL_vStar : Lc vStar = 0 := by
    dsimp only [Lc, vStar]
    rw [linOp_modeXs_tail hs ω σ hk lam_c (by exact_mod_cast hr0), htail0, zero_smul]
  have hker : LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} := by
    apply le_antisymm
    · intro u hu; rw [LinearMap.mem_ker] at hu
      refine Submodule.mem_span_singleton.mpr ⟨((u : CircleSobolev s ℂ).coeff (r0 : ℤ)).re,
        Subtype.ext (CircleSobolev.ext (funext fun r ↦ ?_))⟩
      change ((((u : CircleSobolev s ℂ).coeff (r0 : ℤ)).re • vStar : Xs s) :
          CircleSobolev s ℂ).coeff r = (u : CircleSobolev s ℂ).coeff r
      rw [Submodule.coe_smul, CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul]
      by_cases hr1 : 1 ≤ r
      · by_cases hrr0 : r = (r0 : ℤ)
        · subst hrr0; rw [coeff_eq_ofReal_re_of_mem_Xs u.2 (r0 : ℤ)]; simp [vStar]
        · by_cases hrk : r = (k : ℤ)
          · subst hrk; simp [vStar, coeff_carrier_eq_zero_of_ker hs ω σ hk hlam.ne' hkσ hu, hrr0]
          · have h0 := coeff_eq_zero_of_ker_mode hs ω σ hk lam_c hu hr1 hrk
              (fun q hq1 hqk _ ↦ hq_det q hq1 hqk)
              fun ht h0 ↦ by have hle := htail_bd r ht hrr0; rw [h0, abs_zero] at hle; linarith
            simp [vStar, h0, hrr0]
      · rw [u.2.1 r (by omega), vStar.2.1 r (by omega), mul_zero]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; exact hL_vStar
  have hrange : LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) =
      LinearMap.ker (realL2DualXs hs0 vStar : Xs s →ₗ[ℝ] ℝ) := by
    refine le_antisymm (range_linOp_le_ker_dual hs ω σ hk lam_c hL_vStar) fun y hy ↦ ?_
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, realL2DualXs_apply] at hy
    have hy0 : (y : CircleSobolev s ℂ).coeff (r0 : ℤ) = 0 := by
      rw [coeff_eq_ofReal_re_of_mem_Xs y.2 (r0 : ℤ), show ((y : CircleSobolev s ℂ).coeff
        (r0 : ℤ)).re = 0 by simpa [vStar, realL2InnerXs_modeXs_right hs0 y hr0_1] using hy]; simp
    let sol (q : ℕ) : Fin 2 → ℝ := (blockMatrix ω σ k q lam_c)⁻¹.mulVec
      ![((y : CircleSobolev s ℂ).coeff (q : ℤ)).re,
        ((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re]
    have hsol : ∀ q ∈ Finset.Ico 1 k, (blockMatrix ω σ k q lam_c).mulVec (sol q) =
        ![((y : CircleSobolev s ℂ).coeff (q : ℤ)).re,
          ((y : CircleSobolev s ℂ).coeff ((2 * k - q : ℕ) : ℤ)).re] := fun q hq ↦ by
      have hq1 := (Finset.mem_Ico.mp hq).1; have hqk := (Finset.mem_Ico.mp hq).2
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (hq_det q hq1 hqk)), Matrix.one_mulVec]
    exact mem_range_linOp_of_tail_gap hs ω σ hk lam_c hlam.ne' hkσ y sol hsol
      (fun r ↦ r ≠ (r0 : ℤ)) γ hγ htail_bd fun r _ hr ↦ by
        simp only [not_ne_iff] at hr; subst hr; exact hy0
  have ⟨hfin, hclosed, hrank, hfred, hidx⟩ :=
    fredholm_of_ker_range_fredholm hs ω σ hk lam_c vStar hv_ne_xs hker hrange
  have ⟨hrange_Yc, hYc_eq, hInv⟩ :=
    fredholm_of_ker_range_orth_inv hs ω σ hk lam_c vStar hv_ne_xs hker hrange
  exact ⟨hv_ne_xs, hker, hfin, hrange_Yc, hYc_eq, hclosed, hrank, hfred, hidx, hInv⟩

/-! ### 4. Failure of Closed Range at $\mathcal{D}_\infty(\lambda_c) = 0$ (`rmk:pointwise-gap`) -/

/-- If $\mathcal{D}_\infty(\lambda_c) = 0$ and $\omega \neq 0$, then every tail symbol
$\mathcal{D}_r(\lambda_c) = \omega / r$ ($r \ge 2k$) is nonzero, yet $\mathcal{D}_r(\lambda_c) \to
0$, $\inf_{r \ge 2k} |\mathcal{D}_r(\lambda_c)| = 0$, the range of $L(\lambda_c)$ is not closed,
and $L(\lambda_c)$ is not Fredholm (`rmk:pointwise-gap`). -/
theorem not_isClosed_range_of_tailLimitSymbol_eq_zero {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hω : ω ≠ 0) (lam_c : ℝ) (hlim : tailLimitSymbol ω σ k lam_c = 0) :
    let Lc := linOp hs ω σ k hk lam_c
    (∀ r : ℤ, (2 * k : ℤ) ≤ r →
      tailSymbol ω σ k r lam_c = ω / (r : ℝ) ∧ tailSymbol ω σ k r lam_c ≠ 0) ∧
      Tendsto (fun r : ℤ ↦ tailSymbol ω σ k r lam_c) atTop (𝓝 0) ∧
      (⨅ r : {r : ℤ // (2 * k : ℤ) ≤ r}, |tailSymbol ω σ k r.1 lam_c|) = 0 ∧
      ¬ IsClosed (LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) ∧ ¬ Lc.IsFredholm := by
  let Lc := linOp hs ω σ k hk lam_c
  have htail_eq (r : ℤ) (hr : (2 * k : ℤ) ≤ r) : tailSymbol ω σ k r lam_c = ω / (r : ℝ) := by
    rw [tailSymbol_def, OmegaSymbol_apply (by omega : r ≠ 0)]; rw [tailLimitSymbol_def] at hlim
    simp only [div_eq_mul_inv] at hlim ⊢; linarith
  have htail_ne (r : ℤ) (hr : (2 * k : ℤ) ≤ r) : tailSymbol ω σ k r lam_c ≠ 0 := by
    rw [htail_eq r hr]; exact div_ne_zero hω (Int.cast_ne_zero.mpr (by omega))
  have htend : Tendsto (fun r : ℤ ↦ tailSymbol ω σ k r lam_c) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℤ ↦ ω * (r : ℝ)⁻¹) atTop (𝓝 (ω * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop).const_mul ω
    rw [mul_zero] at h0; refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * (k : ℤ))] with r hr
    rw [htail_eq r hr, div_eq_mul_inv]
  have hiInf : (⨅ r : {r : ℤ // (2 * k : ℤ) ≤ r}, |tailSymbol ω σ k r.1 lam_c|) = 0 := by
    refine le_antisymm ?_ (le_ciInf fun r ↦ abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    have hbdd : BddBelow (Set.range fun r : {r : ℤ // (2 * k : ℤ) ≤ r} ↦
        |tailSymbol ω σ k r.1 lam_c|) := ⟨0, fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _⟩
    exact (ciInf_le hbdd ⟨max (2 * (k : ℤ)) N, le_max_left _ _⟩).trans
      (le_of_lt (by simpa [Real.dist_eq] using hN (max (2 * (k : ℤ)) N) (le_max_right _ _)))
  have hnot_closed : ¬ IsClosed (LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) := by
    intro hclosed
    let Z : Submodule ℝ (Xs s) :=
      { carrier := {u : Xs s | ∀ r : ℤ, r < (2 * k : ℤ) → (u : CircleSobolev s ℂ).coeff r = 0}
        zero_mem' := fun r _ ↦ by simp
        add_mem' := fun {u v} hu hv r hr ↦ by simp [hu r hr, hv r hr]
        smul_mem' := fun c {u} hu r hr ↦ by simp [hu r hr] }
    have hZ_closed : IsClosed (Z : Set (Xs s)) := by
      rw [show (Z : Set (Xs s)) = ⋂ r : ℤ, ⋂ (_ : r < (2 * k : ℤ)),
          {u : Xs s | CircleSobolev.coeffCLM r (u : CircleSobolev s ℂ) = 0} by ext u; simp [Z]]
      exact isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦ isClosed_eq
        ((CircleSobolev.coeffCLM r).continuous.comp continuous_subtype_val) continuous_const
    have : CompleteSpace Z := hZ_closed.completeSpace_coe
    have hMapsZ : ∀ u ∈ Z, Lc u ∈ Z := fun u hu r hr ↦ by
      by_cases hr1 : 1 ≤ r
      · rw [coeff_linOp_apply hs ω σ hk lam_c u hr1, hu r hr, mul_zero, zero_sub]
        by_cases hr2 : r ≤ 2 * (k : ℤ) - 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr2 h, hu _ (by omega), mul_zero, neg_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr2, neg_zero]
      · exact coeff_linOp_nonpos hs ω σ hk lam_c u (by omega)
    let Lz : Z →L[ℝ] Z := Lc.restrict hMapsZ
    have hLz_inj : Function.Injective Lz := fun u₁ u₂ hu ↦ by
      apply Subtype.ext; apply Subtype.ext; apply CircleSobolev.ext; funext r
      have hdiff : Lc (u₁.1 - u₂.1) = 0 := by
        have := congr_arg Subtype.val hu; simpa [Lz, map_sub, sub_eq_zero] using this
      by_cases htail : (2 * k : ℤ) ≤ r
      · have hc : ((Lc (u₁.1 - u₂.1) : Xs s) : CircleSobolev s ℂ).coeff r = 0 :=
          congr_arg (fun z : Xs s ↦ (z : CircleSobolev s ℂ).coeff r) hdiff
        rw [coeff_linOp_tail hs ω σ hk lam_c _ htail, mul_eq_zero, Complex.ofReal_eq_zero] at hc
        simpa [sub_eq_zero] using hc.resolve_left (htail_ne r htail)
      · simpa [sub_eq_zero] using Z.sub_mem u₁.2 u₂.2 r (by omega)
    have hLz_range : Set.range Lz =
        ((↑) : Z → Xs s) ⁻¹' (LinearMap.range (Lc : Xs s →ₗ[ℝ] Xs s) : Set (Xs s)) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
      · rintro ⟨x, hx⟩
        let cProj (r : ℤ) : ℝ := if (2 * k : ℤ) ≤ r then 1 else 0
        have hcProj_le (r : ℤ) : |cProj r| ≤ 1 := by dsimp only [cProj]; split_ifs <;> norm_num
        let xTail : Xs s := mkTailXs x cProj 1 zero_le_one hcProj_le
        have hxTail_mem : xTail ∈ Z := fun r hr ↦ by
          by_cases hr1 : 1 ≤ r
          · simp [xTail, coeff_mkTailXs, hr1, cProj, show ¬ ((2 * k : ℤ) ≤ r) by omega]
          · exact xTail.2.1 r (by omega)
        refine ⟨⟨xTail, hxTail_mem⟩,
          Subtype.ext (Subtype.ext (CircleSobolev.ext (funext fun r ↦ ?_)))⟩
        change ((Lc xTail : Xs s) : CircleSobolev s ℂ).coeff r = (y.1 : CircleSobolev s ℂ).coeff r
        rw [coeff_linOp_mkTailXs hs ω σ hk lam_c x cProj 1 zero_le_one hcProj_le
          (fun m hm ↦ by simp [cProj, show ¬ ((2 * k : ℤ) ≤ m) by omega]) r]
        by_cases htail : (2 * k : ℤ) ≤ r
        · have hx' : ((Lc x : Xs s) : CircleSobolev s ℂ).coeff r =
              (y.1 : CircleSobolev s ℂ).coeff r :=
            congr_arg (fun z : Xs s ↦ (z : CircleSobolev s ℂ).coeff r) hx
          rw [coeff_linOp_tail hs ω σ hk lam_c x htail] at hx'
          simpa [cProj, htail, ← coeff_eq_ofReal_re_of_mem_Xs x.2] using hx'
        · simp [htail, y.2 r (by omega)]
    obtain ⟨K, hK⟩ := Lz.antilipschitz_of_injective_of_isClosed_range hLz_inj
      (by rw [hLz_range]; exact hclosed.preimage continuous_subtype_val)
    let m : ℕ := max (2 * k) (Nat.ceil ((K : ℝ) * |ω|) + 1)
    have hm_tail : (2 * k : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_max_left (2 * k) _
    have hm_gt : (K : ℝ) * |ω| < (m : ℝ) := by
      have h2 : ((Nat.ceil ((K : ℝ) * |ω|) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_max_right (2 * k) _
      push_cast at h2; linarith [Nat.le_ceil ((K : ℝ) * |ω|)]
    let u0 : Xs s := modeXs s (m : ℤ) (by omega)
    have hu0_mem : u0 ∈ Z := fun r hr ↦ by simp [u0, show r ≠ (m : ℤ) by omega]
    have hanti := hK.le_mul_dist ⟨u0, hu0_mem⟩ 0
    rw [map_zero, dist_zero_right, dist_zero_right] at hanti
    have hLz_norm : ‖Lz ⟨u0, hu0_mem⟩‖ = |ω| / (m : ℝ) * ‖u0‖ := by
      change ‖Lc u0‖ = |ω| / (m : ℝ) * ‖u0‖; dsimp only [Lc, u0]
      rw [linOp_modeXs_tail hs ω σ hk lam_c hm_tail, htail_eq (m : ℤ) hm_tail, norm_smul,
        Real.norm_eq_abs, Int.cast_natCast, abs_div,
        abs_of_pos (by exact_mod_cast (by omega : 0 < m) : (0 : ℝ) < m)]
    change ‖u0‖ ≤ (K : ℝ) * ‖Lz ⟨u0, hu0_mem⟩‖ at hanti; rw [hLz_norm] at hanti
    have hlt_one : (K : ℝ) * (|ω| / (m : ℝ)) < 1 := by
      rw [← mul_div_assoc, div_lt_one (by exact_mod_cast (by omega : 0 < m) : (0 : ℝ) < m)]
      exact hm_gt
    linarith [mul_lt_mul_of_pos_right hlt_one
      (norm_pos_iff.mpr (modeXs_ne_zero s (m : ℤ) (by omega)))]
  exact ⟨fun r hr ↦ ⟨htail_eq r hr, htail_ne r hr⟩, htend, hiInf, hnot_closed,
    fun hfred ↦ hnot_closed hfred.isClosed_range⟩

end

end Papers.arxiv_2609_23145
end
