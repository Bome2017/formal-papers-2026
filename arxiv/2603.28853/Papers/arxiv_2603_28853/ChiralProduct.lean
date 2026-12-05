module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2603_28853.CoherentStates
public import Papers.arxiv_2603_28853.Defs

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Gaussian Minimal Wavepackets and Generalized Chiral Product Correlators

Formalizes the minimal Gaussian wavepacket model (Sec. 3.3.1, `main.tex:933-963`), the 2d Ising
energy density correlator and generalized chiral product correlators $\widehat{\mathcal{H}}_L$
(Sec. 4.2, `\label{chiralproduct}`), their two-sided trinomial sandwich bounds, genuine
`CrossingCorrelator ((L : ℝ) * Δφ)` realization, exact torus characteristic function, and 1D MGF
and Chernoff tail bounds for Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean
axioms.

## Main declarations

- `gaussianWavepacketVarianceEta`, `gaussianWavepacketVarianceXi`,
  `gaussianWavepacket_uncertainty`, `gaussianWavepacketMeasure`,
  `gaussianWavepacketMeasure_mean`, `gaussianWavepacketMeasure_variance`,
  `gaussianWavepacketMeasure_charFun`: Gaussian minimal wavepacket widths, uncertainty identity,
  and characteristic function.
- `isingEnergyFactor`, `isingEnergyCorrelator`, `isingEnergyCorrelator_crossing`, `zOfRho`:
  2d Ising energy correlator and real radial cross-ratio map $z(\rho) = 4\rho / (1 + \rho)^2$.
- `chiralFactor`, `chiralFactor_eq_trinomial`, `chiralFactor_crossing`,
  `chiralProductCorrelator`, `chiralProductCorrelator_crossing`, `chiralFactor_trinomial_bounds`,
  `chiralFactor_zOfX_bounds`: 1D chiral factor and 2D chiral product correlators, crossing
  symmetry, and two-sided trinomial Cauchy–Schwarz bounds.
- `chiral1DMeasure`, `chiralProductCrossingCorrelator`,
  `chiralProductCrossingCorrelator_evalRho`, `chiralProductCrossingCorrelator_evalX`,
  `chiral1DRescaledMeasure`, `chiralProductCrossingCorrelator_rescaledMeasure_eq_map_prod`,
  `chiralFactorTorus`, `chiralProductCrossingCorrelator_charFunRescaled`,
  `chiral1D_rescaled_mgf_eq`, `chiral1D_rescaled_mgf_le`, `chiral1D_tail_le_exp`: positive radial
  OPE measures, genuine `CrossingCorrelator ((L : ℝ) * Δφ)` realization, torus characteristic
  function, and 1D MGF/Chernoff bounds.

## Source correspondence

- `\label{nuhbarexact}`, `\label{gaussianapprox}`, `\label{nuhbarapprox}` (Sec. 3.3.1):
  `gaussianWavepacketVarianceEta`, `gaussianWavepacketVarianceXi`,
  `gaussianWavepacket_uncertainty`, `gaussianWavepacketMeasure`,
  `gaussianWavepacketMeasure_charFun`.
- `\label{chiralproduct}` (Sec. 4.2): `isingEnergyCorrelator`, `chiralFactor`,
  `chiralProductCorrelator`, `chiralProductCrossingCorrelator`,
  `chiralProductCrossingCorrelator_evalRho`, `chiralProductCrossingCorrelator_evalX`,
  `chiralProductCrossingCorrelator_charFunRescaled`, `chiral1D_tail_le_exp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_28853

open Complex Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Gaussian minimal wavepacket (Section 3.3.1) -/

/-- Spectral width $\sigma_\eta = \sqrt{\eta_0 \hbar / 2}$ of the Gaussian minimal wavepacket. -/
noncomputable def gaussianWavepacketVarianceEta (η₀ ħ : ℝ) : ℝ := Real.sqrt (η₀ * ħ / 2)
@[simp, grind =] theorem gaussianWavepacketVarianceEta_apply (η₀ ħ : ℝ) :
    gaussianWavepacketVarianceEta η₀ ħ = Real.sqrt (η₀ * ħ / 2) := by rfl

/-- Position-space characteristic-function width $\sigma_\xi = \sqrt{2 \hbar / \eta_0}$. -/
noncomputable def gaussianWavepacketVarianceXi (η₀ ħ : ℝ) : ℝ := Real.sqrt (2 * ħ / η₀)
@[simp, grind =] theorem gaussianWavepacketVarianceXi_apply (η₀ ħ : ℝ) :
    gaussianWavepacketVarianceXi η₀ ħ = Real.sqrt (2 * ħ / η₀) := by rfl

/-- Minimal uncertainty equality $\sigma_\eta \sigma_\xi = \hbar$ (`main.tex:961`). -/
theorem gaussianWavepacket_uncertainty {η₀ ħ : ℝ} (hη : 0 < η₀) (hħ : 0 ≤ ħ) :
    gaussianWavepacketVarianceEta η₀ ħ * gaussianWavepacketVarianceXi η₀ ħ = ħ := by
  rw [gaussianWavepacketVarianceEta_apply, gaussianWavepacketVarianceXi_apply,
    ← Real.sqrt_mul (by positivity),
    show (η₀ * ħ / 2) * (2 * ħ / η₀) = ħ ^ 2 by field_simp [hη.ne'], Real.sqrt_sq hħ]

/-- Gaussian minimal wavepacket measure $\mathcal{N}(\sqrt{2}\eta_0, \eta_0 \hbar / 2)$
approximating eq. (`\ref{nuhbarapprox}`). -/
noncomputable def gaussianWavepacketMeasure (η₀ ħ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨ProbabilityTheory.gaussianReal (Real.sqrt 2 * η₀) (Real.toNNReal (η₀ * ħ / 2)), inferInstance⟩

theorem gaussianWavepacketMeasure_toMeasure (η₀ ħ : ℝ) :
    (gaussianWavepacketMeasure η₀ ħ : Measure ℝ) =
      ProbabilityTheory.gaussianReal (Real.sqrt 2 * η₀) (Real.toNNReal (η₀ * ħ / 2)) := by rfl

theorem gaussianWavepacketMeasure_mean (η₀ ħ : ℝ) :
    ∫ η : ℝ, η ∂(gaussianWavepacketMeasure η₀ ħ : Measure ℝ) = Real.sqrt 2 * η₀ := by
  rw [gaussianWavepacketMeasure_toMeasure, ProbabilityTheory.integral_id_gaussianReal]

theorem gaussianWavepacketMeasure_variance {η₀ ħ : ℝ} (hη : 0 ≤ η₀) (hħ : 0 ≤ ħ) :
    Var[id; (gaussianWavepacketMeasure η₀ ħ : Measure ℝ)] = η₀ * ħ / 2 := by
  rw [gaussianWavepacketMeasure_toMeasure, ProbabilityTheory.variance_id_gaussianReal,
    Real.coe_toNNReal _ (by positivity)]

/-- Exact characteristic function of `gaussianWavepacketMeasure` at $\xi / \hbar$
(`main.tex:949`). -/
theorem gaussianWavepacketMeasure_charFun {η₀ ħ : ℝ} (hη : 0 ≤ η₀) (hħ : 0 < ħ) (ξ : ℝ) :
    MeasureTheory.charFun (gaussianWavepacketMeasure η₀ ħ : Measure ℝ) (ξ / ħ) =
      Complex.exp (Complex.I * Real.sqrt 2 * η₀ * ξ / ħ - η₀ * ξ ^ 2 / (4 * ħ)) := by
  rw [gaussianWavepacketMeasure_toMeasure, ProbabilityTheory.charFun_gaussianReal,
    Real.coe_toNNReal _ (by positivity)]
  congr 1; have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'; push_cast; field_simp; ring

/-! ### 2. 2d Ising energy and generalized chiral product correlators (Section 4.2) -/

/-- Chiral factor $1 - z + z / (1 - z)$ of the 2d Ising energy four-point correlator. -/
noncomputable def isingEnergyFactor (z : ℝ) : ℝ := 1 - z + z / (1 - z)
@[simp, grind =] theorem isingEnergyFactor_apply (z : ℝ) :
    isingEnergyFactor z = 1 - z + z / (1 - z) := by rfl
theorem isingEnergyFactor_selfDual : isingEnergyFactor (1 / 2) = 3 / 2 := by
  rw [isingEnergyFactor_apply]; norm_num
theorem isingEnergyFactor_pos {z : ℝ} (hz : z ∈ Set.Ioo 0 1) : 0 < isingEnergyFactor z := by
  have := div_pos hz.1 (sub_pos.mpr hz.2); rw [isingEnergyFactor_apply]; linarith [hz.2]
theorem isingEnergyFactor_crossing {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    isingEnergyFactor z = (z / (1 - z)) * isingEnergyFactor (1 - z) := by
  simp only [isingEnergyFactor_apply, sub_sub_cancel]
  field_simp [hz0, sub_ne_zero.mpr hz1.symm]; ring

/-- Normalized 2d Ising energy density correlator (`main.tex:1465-1466`). -/
noncomputable def isingEnergyCorrelator (z₁ z₂ : ℝ) : ℝ :=
  isingEnergyFactor z₁ * isingEnergyFactor z₂
@[simp, grind =] theorem isingEnergyCorrelator_apply (z₁ z₂ : ℝ) :
    isingEnergyCorrelator z₁ z₂ = isingEnergyFactor z₁ * isingEnergyFactor z₂ := by rfl
theorem isingEnergyCorrelator_selfDual :
    isingEnergyCorrelator (1 / 2) (1 / 2) = 9 / 4 := by
  rw [isingEnergyCorrelator_apply, isingEnergyFactor_selfDual]; norm_num
theorem isingEnergyCorrelator_crossing {z₁ z₂ : ℝ} (hz₁ : z₁ ≠ 0) (hz₁' : z₁ ≠ 1)
    (hz₂ : z₂ ≠ 0) (hz₂' : z₂ ≠ 1) :
    isingEnergyCorrelator z₁ z₂ =
      (z₁ / (1 - z₁)) * (z₂ / (1 - z₂)) * isingEnergyCorrelator (1 - z₁) (1 - z₂) := by
  rw [isingEnergyCorrelator_apply, isingEnergyFactor_crossing hz₁ hz₁',
    isingEnergyFactor_crossing hz₂ hz₂', isingEnergyCorrelator_apply]; ring

/-- Real cross-ratio coordinate $z(\rho) = 4\rho / (1 + \rho)^2$ mapping $(0, 1) \to (0, 1)$. -/
noncomputable def zOfRho (r : ℝ) : ℝ := 4 * r / (1 + r) ^ 2
@[simp, grind =] theorem zOfRho_apply (r : ℝ) : zOfRho r = 4 * r / (1 + r) ^ 2 := by rfl
theorem zOfRho_pos {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : 0 < zOfRho r :=
  div_pos (by linarith [hr.1]) (sq_pos_of_pos (by linarith [hr.1]))
theorem zOfRho_lt_one {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : zOfRho r < 1 := by
  rw [zOfRho_apply, div_lt_one (sq_pos_of_pos (by linarith [hr.1]))]; nlinarith [hr.1, hr.2]
theorem zOfRho_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : zOfRho r ∈ Set.Ioo 0 1 :=
  ⟨zOfRho_pos hr, zOfRho_lt_one hr⟩
theorem one_sub_zOfRho {r : ℝ} (hr : 1 + r ≠ 0) : 1 - zOfRho r = (1 - r) ^ 2 / (1 + r) ^ 2 := by
  rw [zOfRho_apply]; field_simp [pow_ne_zero 2 hr]; ring
theorem zOfRho_div_one_sub {r : ℝ} (hr₁ : 1 + r ≠ 0) (hr₂ : 1 - r ≠ 0) :
    zOfRho r / (1 - zOfRho r) = chiOfRho r := by
  rw [one_sub_zOfRho hr₁, zOfRho_apply, chiOfRho_apply]
  field_simp [pow_ne_zero 2 hr₁, pow_ne_zero 2 hr₂]
theorem zOfRho_mul_chiOfRho {r : ℝ} (hr₁ : 1 + r ≠ 0) (hr₂ : 1 - r ≠ 0) :
    zOfRho r * chiOfRho r = 4 * chiOfRho (r ^ 2) := by
  rw [zOfRho_apply, chiOfRho_apply, chiOfRho_apply, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
  field_simp [hr₁, hr₂]
theorem zOfRho_rhoHat {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : zOfRho (rhoHat r) = 1 - zOfRho r := by
  rw [zOfRho_apply, rhoHat_apply, one_sub_zOfRho (by linarith [hr.1])]; set u := Real.sqrt r
  have h1u : 1 + u ≠ 0 := by linarith [Real.sqrt_nonneg r]
  have hu_sq : u ^ 2 = r := Real.sq_sqrt hr.1.le
  rw [show 1 + ((1 - u) / (1 + u)) ^ 2 = 2 * (1 + r) / (1 + u) ^ 2 by
      rw [← hu_sq]; field_simp [h1u]; ring,
    show (1 - r) ^ 2 = (1 - u) ^ 2 * (1 + u) ^ 2 by rw [← hu_sq]; ring]
  field_simp [h1u, (by linarith [hr.1] : 1 + r ≠ 0)]; ring
theorem zOfRho_rhoStar : zOfRho rhoStar = 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1p : 1 + rhoStar ≠ 0 := by linarith [rhoStar_pos]
  rw [rhoStar_def] at h1p; rw [zOfRho_apply, rhoStar_def]; field_simp [h1p]; nlinarith
theorem zOfRho_rhoOfX (x : ℝ) : zOfRho (rhoOfX x) = zOfX x := by
  rw [zOfRho_apply, rhoOfX_eq_sqrt, zOfX_apply]; set s := Real.sqrt (1 + Real.exp x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [Real.exp_pos x])
  have hs1 : s + 1 ≠ 0 := by linarith
  have hs_sq : s ^ 2 = 1 + Real.exp x := Real.sq_sqrt (by linarith [Real.exp_pos x])
  rw [show 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) by field_simp [hs1]; ring]
  field_simp [hs1, hs_pos.ne', (by positivity : 1 + Real.exp x ≠ 0)]; nlinarith [hs_sq]

/-- One-dimensional chiral factor $\widehat{\mathcal{G}}_L(z, 1 - z)$ (`main.tex:1472-1473`). -/
noncomputable def chiralFactor (L : ℕ) (Δφ z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℝ) ^ 2) * (z / (1 - z)) ^ (Δφ * k) *
    ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) ^ 2) * (1 - z) ^ (Δφ * j)
@[simp, grind =] theorem chiralFactor_apply (L : ℕ) (Δφ z : ℝ) :
    chiralFactor L Δφ z =
      ∑ k ∈ Finset.range (L + 1), ((L.choose k : ℝ) ^ 2) * (z / (1 - z)) ^ (Δφ * k) *
        ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) ^ 2) * (1 - z) ^ (Δφ * j) := by rfl
theorem chiralFactor_zero_left (Δφ z : ℝ) : chiralFactor 0 Δφ z = 1 := by
  simp [chiralFactor_apply]

/-- Exact trinomial expansion of `chiralFactor` on $(0, 1)$. -/
theorem chiralFactor_eq_trinomial (L : ℕ) (Δφ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    chiralFactor L Δφ z =
      ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (k + 1),
        ((L.choose k * k.choose j : ℝ) ^ 2) * z ^ (Δφ * j) *
          (z / (1 - z)) ^ (Δφ * ((k - j : ℕ) : ℝ)) := by
  rw [chiralFactor_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hpow : (z / (1 - z)) ^ (Δφ * k) * (1 - z) ^ (Δφ * j) =
      z ^ (Δφ * j) * (z / (1 - z)) ^ (Δφ * ((k - j : ℕ) : ℝ)) := by
    rw [show (k : ℝ) = (j : ℝ) + ((k - j : ℕ) : ℝ) by rw [← Nat.cast_add, Nat.add_sub_of_le hjk],
      mul_add, Real.rpow_add (div_pos hz.1 h1z), Real.div_rpow hz.1.le h1z.le]
    field_simp [(Real.rpow_pos_of_pos h1z _).ne']
  rw [mul_assoc ((L.choose k : ℝ) ^ 2), mul_left_comm ((z / (1 - z)) ^ _), ← mul_assoc, hpow]; ring

theorem chiralFactor_ge_one (L : ℕ) (Δφ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    1 ≤ chiralFactor L Δφ z := by
  rw [chiralFactor_apply]
  have hnn : ∀ k ∈ Finset.range (L + 1), 0 ≤ ((L.choose k : ℝ) ^ 2) * (z / (1 - z)) ^ (Δφ * k) *
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) ^ 2) * (1 - z) ^ (Δφ * j) := fun k _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_pos hz.1 (sub_pos.mpr hz.2)).le _))
      (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (sub_pos.mpr hz.2).le _))
  exact (by simp : (1 : ℝ) = ((L.choose 0 : ℝ) ^ 2) * (z / (1 - z)) ^ (Δφ * (0 : ℕ)) *
    ∑ j ∈ Finset.range 1, ((Nat.choose 0 j : ℝ) ^ 2) * (1 - z) ^ (Δφ * j)).trans_le
    (Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.succ_pos L)))

theorem chiralFactor_pos (L : ℕ) (Δφ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    0 < chiralFactor L Δφ z := lt_of_lt_of_le zero_lt_one (chiralFactor_ge_one L Δφ hz)

private lemma sum_triangular_eq_filter (L : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (k + 1), f k j) =
      ∑ p ∈ (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter (fun p ↦ p.2 ≤ p.1),
        f p.1 p.2 := by
  rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega

/-- Exact $s$-$t$ crossing symmetry of `chiralFactor` on $(0, 1)$. -/
theorem chiralFactor_crossing (L : ℕ) (Δφ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    chiralFactor L Δφ z = (z / (1 - z)) ^ (Δφ * L) * chiralFactor L Δφ (1 - z) := by
  have hz' : 1 - z ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hz.2, sub_lt_self 1 hz.1⟩
  rw [chiralFactor_eq_trinomial L Δφ hz, chiralFactor_eq_trinomial L Δφ hz', Finset.mul_sum]
  simp_rw [Finset.mul_sum]; rw [sum_triangular_eq_filter L (fun k j ↦ _),
    sum_triangular_eq_filter L (fun k j ↦ (z / (1 - z)) ^ (Δφ * L) * _)]
  refine Finset.sum_bij (fun p _ ↦ (L - p.1 + p.2, p.2))
    (fun ⟨k, j⟩ hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
                        exact ⟨⟨by omega, hp.1.2⟩, by omega⟩)
    (fun ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ h ↦ by
      simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      exact Prod.ext (by omega) rfl)
    (fun ⟨k, j⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨(L - k + j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩,
        Prod.ext (by omega) rfl⟩)
    fun ⟨k, j⟩ hp ↦ ?_
  dsimp only; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  have hchoose : L.choose (L - k + j) * (L - k + j).choose j = L.choose k * k.choose j := by
    rw [Nat.choose_mul (Nat.le_add_left j _), Nat.choose_mul hp.2,
      show L - k + j - j = L - k by omega,
      ← Nat.choose_symm (show L - k ≤ L - j by omega), show L - j - (L - k) = k - j by omega]
  have hchoose_r : ((L.choose (L - k + j) : ℝ) * ((L - k + j).choose j : ℝ)) ^ 2 =
      ((L.choose k : ℝ) * (k.choose j : ℝ)) ^ 2 := by exact_mod_cast congrArg (· ^ 2) hchoose
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hkL : (L : ℝ) = (j : ℝ) + ((k - j : ℕ) : ℝ) + ((L - k : ℕ) : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_add]; congr 1; omega
  have hexp : (z / (1 - z)) ^ (Δφ * L) * ((1 - z) ^ (Δφ * j) *
        ((1 - z) / (1 - (1 - z))) ^ (Δφ * ((L - k + j - j : ℕ) : ℝ))) =
      z ^ (Δφ * j) * (z / (1 - z)) ^ (Δφ * ((k - j : ℕ) : ℝ)) := by
    rw [show L - k + j - j = L - k by omega, show 1 - (1 - z) = z by ring,
      Real.div_rpow hz.1.le h1z.le, Real.div_rpow hz.1.le h1z.le, Real.div_rpow h1z.le hz.1.le,
      hkL, mul_add, mul_add, Real.rpow_add hz.1, Real.rpow_add hz.1, Real.rpow_add h1z,
      Real.rpow_add h1z]
    field_simp [(Real.rpow_pos_of_pos hz.1 _).ne', (Real.rpow_pos_of_pos h1z _).ne']
  rw [← hchoose_r]; linear_combination ((L.choose (L - k + j) : ℝ) *
    ((L - k + j).choose j : ℝ)) ^ 2 * hexp.symm

/-- Generalized chiral product correlator $\widehat{\mathcal{H}}_L(z_1, z_2)$
(`main.tex:1472-1473`). -/
noncomputable def chiralProductCorrelator (L : ℕ) (Δφ z₁ z₂ : ℝ) : ℝ :=
  chiralFactor L Δφ z₁ * chiralFactor L Δφ z₂
@[simp, grind =] theorem chiralProductCorrelator_apply (L : ℕ) (Δφ z₁ z₂ : ℝ) :
    chiralProductCorrelator L Δφ z₁ z₂ = chiralFactor L Δφ z₁ * chiralFactor L Δφ z₂ := by rfl
theorem chiralProductCorrelator_chiral (L : ℕ) (Δφ z₁ z₂ : ℝ) :
    chiralProductCorrelator L Δφ z₂ z₁ = chiralProductCorrelator L Δφ z₁ z₂ := by
  rw [chiralProductCorrelator_apply, chiralProductCorrelator_apply, mul_comm]
theorem chiralProductCorrelator_pos (L : ℕ) (Δφ : ℝ) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Set.Ioo 0 1) (hz₂ : z₂ ∈ Set.Ioo 0 1) :
    0 < chiralProductCorrelator L Δφ z₁ z₂ :=
  mul_pos (chiralFactor_pos L Δφ hz₁) (chiralFactor_pos L Δφ hz₂)
theorem chiralProductCorrelator_crossing (L : ℕ) (Δφ : ℝ) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Set.Ioo 0 1) (hz₂ : z₂ ∈ Set.Ioo 0 1) :
    chiralProductCorrelator L Δφ z₁ z₂ =
      ((z₁ / (1 - z₁)) * (z₂ / (1 - z₂))) ^ (Δφ * L) *
        chiralProductCorrelator L Δφ (1 - z₁) (1 - z₂) := by
  rw [chiralProductCorrelator_apply, chiralFactor_crossing L Δφ hz₁,
    chiralFactor_crossing L Δφ hz₂, chiralProductCorrelator_apply,
    Real.mul_rpow (div_pos hz₁.1 (sub_pos.mpr hz₁.2)).le
      (div_pos hz₂.1 (sub_pos.mpr hz₂.2)).le]; ring

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    nlinarith [hf a (Finset.mem_insert_self a s),
      Finset.sum_nonneg (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Two-sided Cauchy–Schwarz / trinomial sandwich for `chiralFactor` on $z \in (0, 1)$. -/
theorem chiralFactor_trinomial_bounds (L : ℕ) (Δφ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    let B := 1 + z ^ (Δφ / 2) + (z / (1 - z)) ^ (Δφ / 2)
    ((L + 1 : ℝ) ^ 2)⁻¹ * B ^ (2 * L) ≤ chiralFactor L Δφ z ∧
      chiralFactor L Δφ z ≤ B ^ (2 * L) := by
  intro B; have hratio : 0 < z / (1 - z) := div_pos hz.1 (sub_pos.mpr hz.2)
  set A : ℝ := z ^ (Δφ / 2); set C : ℝ := (z / (1 - z)) ^ (Δφ / 2)
  let S := (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter (fun p ↦ p.2 ≤ p.1)
  let g : ℕ × ℕ → ℝ := fun p ↦ (L.choose p.1 * p.1.choose p.2 : ℝ) * A ^ p.2 * C ^ (p.1 - p.2)
  have hg_sum : ∑ p ∈ S, g p = B ^ L := by
    rw [← sum_triangular_eq_filter L (fun k j ↦ g (k, j))]
    have h1 : (∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (k + 1), g (k, j)) =
        ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) * (A + C) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [add_pow, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring
    rw [h1, show B = (A + C) + 1 by dsimp only [B, A, C]; ring, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [one_pow, mul_one]; ring
  have hg_sq : ∑ p ∈ S, g p ^ 2 = chiralFactor L Δφ z := by
    rw [chiralFactor_eq_trinomial L Δφ hz, sum_triangular_eq_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only [g]
    have hsq (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : (x ^ (Δφ / 2)) ^ (2 * m) = x ^ (Δφ * m) := by
      rw [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul hx]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm p.2 2, mul_comm (p.1 - p.2) 2,
      hsq z hz.1.le p.2, hsq (z / (1 - z)) hratio.le (p.1 - p.2)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hg_sum, hg_sq, ← pow_mul, mul_comm L 2] at hcs
  have hcard : (S.card : ℝ) ≤ (L + 1) ^ 2 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_product, Finset.card_range, sq])
  refine ⟨(inv_mul_le_iff₀ (by positivity)).mpr (hcs.trans (mul_le_mul_of_nonneg_right
    hcard (chiralFactor_pos L Δφ hz).le)), ?_⟩
  rw [← hg_sq, mul_comm 2 L, pow_mul, ← hg_sum]
  exact sum_sq_le_sq_sum_of_nonneg _ fun p _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Real.rpow_nonneg hz.1.le _) _))
    (pow_nonneg (Real.rpow_nonneg hratio.le _) _)

/-- Explicit trinomial bounds for `chiralFactor L Δφ (zOfX t)`. -/
theorem chiralFactor_zOfX_bounds (L : ℕ) (Δφ t : ℝ) :
    let B := 1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2)
    ((L + 1 : ℝ) ^ 2)⁻¹ * B ^ (2 * L) ≤ chiralFactor L Δφ (zOfX t) ∧
      chiralFactor L Δφ (zOfX t) ≤ B ^ (2 * L) := by
  have hpow : (zOfX t / (1 - zOfX t)) ^ (Δφ / 2) = Real.exp (Δφ * t / 2) := by
    rw [show zOfX t / (1 - zOfX t) = Real.exp t by
        rw [one_sub_zOfX, zOfX_apply]; field_simp [(by positivity : 1 + Real.exp t ≠ 0)],
      Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]; congr 1; ring
  have h := chiralFactor_trinomial_bounds L Δφ (zOfX_mem_Ioo t); dsimp only at h; rwa [hpow] at h

/-! ### 3. Positive radial monomial expansion, 1D/2D `CrossingCorrelator`, and torus cover -/

private lemma hasSum_one_sub_cpow_neg (a : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) * w ^ n)
      ((1 - w) ^ (-(a : ℂ))) := by
  set p : ℂ := (a : ℂ)
  have hmem : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 - u ∈ Complex.slitPlane := fun u hu ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      have h1 : ‖u‖ < 1 := by simpa using hu
      have h2 : u.re ≤ ‖u‖ := (le_abs_self u.re).trans (Complex.abs_re_le_norm u)
      simp only [Complex.sub_re, Complex.one_re]; linarith))
  have hdiff : DifferentiableOn ℂ (fun u ↦ (1 - u) ^ (-p)) (Metric.ball (0 : ℂ) 1) := fun u hu ↦
    (((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id' u)).cpow_const
      (hmem u hu)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ (j : ℕ) {u : ℂ}, u ∈ Metric.ball (0 : ℂ) 1 →
      iteratedDeriv j (fun v ↦ (1 - v) ^ (-p)) u =
        (ascPochhammer ℂ j).eval p * (1 - u) ^ (-(p + (j : ℂ))) := by
    intro j; induction j with
    | zero => intro u _; simp [ascPochhammer_zero]
    | succ j ih =>
      intro u hu; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (fun v ↦ (1 - v) ^ (-p)) =ᶠ[𝓝 u] fun v ↦
          (ascPochhammer ℂ j).eval p * (1 - v) ^ (-(p + (j : ℂ))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv; exact ih hv
      have hd_sub : HasDerivAt (fun v : ℂ ↦ 1 - v) (-1 : ℂ) u :=
        ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      have hd_pow := (hd_sub.cpow_const (hmem u hu) (c := -(p + (j : ℂ)))).const_mul
        ((ascPochhammer ℂ j).eval p)
      rw [hev.deriv_eq, hd_pow.deriv, ascPochhammer_succ_eval, Nat.cast_succ,
        show -(p + (j : ℂ)) - 1 = -(p + ((j : ℂ) + 1)) by ring]; ring
  have hpoch (x : ℝ) (j : ℕ) :
      (ascPochhammer ℂ j).eval (x : ℂ) = (((ascPochhammer ℝ j).eval x : ℝ) : ℂ) := by
    induction j with
    | zero => simp [ascPochhammer_zero]
    | succ j ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; rfl
  refine (Complex.hasSum_taylorSeries_on_ball hdiff
    (by simpa [Metric.mem_ball, dist_zero_right] using hw)).congr_fun fun n ↦ ?_
  rw [hderiv n (Metric.mem_ball_self one_pos), sub_zero, sub_zero, Complex.one_cpow, mul_one,
    hpoch, smul_eq_mul, smul_eq_mul]; push_cast; ring

private lemma ofReal_four_cpow (b : ℝ) : (((4 : ℝ) ^ b : ℝ) : ℂ) = (4 : ℂ) ^ (b : ℂ) := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4)]

private lemma hasSum_coherentRadialCoeff_pow_complex (b : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun n : ℕ ↦ (coherentRadialCoeff b n : ℂ) * ζ ^ n)
      ((4 : ℂ) ^ (b : ℂ) * (1 - ζ) ^ (-(2 * (b : ℂ)))) := by
  have hs := (hasSum_one_sub_cpow_neg (2 * b) hζ).mul_left ((4 : ℂ) ^ (b : ℂ))
  rw [show ((2 * b : ℝ) : ℂ) = 2 * (b : ℂ) by push_cast; rfl] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [coherentRadialCoeff_apply]; push_cast; rw [ofReal_four_cpow]; ring

private lemma hasSum_coherentRadialCoeff_even_complex (c : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun p : ℕ ↦ (coherentRadialCoeff c (2 * p) : ℂ) * ζ ^ (2 * p))
      ((4 : ℂ) ^ (c : ℂ) * (((1 - ζ) ^ (-(2 * (c : ℂ))) + (1 + ζ) ^ (-(2 * (c : ℂ)))) / 2)) := by
  have hadd := (hasSum_one_sub_cpow_neg (2 * c) hζ).add
    ((hasSum_one_sub_cpow_neg (2 * c) (by simpa using hζ : ‖-ζ‖ < 1)).congr_fun
      fun n ↦ by rw [neg_pow, mul_left_comm])
  rw [sub_neg_eq_add, show ((2 * c : ℝ) : ℂ) = 2 * (c : ℂ) by push_cast; rfl] at hadd
  have hzero : ∀ n ∉ Set.range (fun p : ℕ ↦ 2 * p),
      (((ascPochhammer ℝ n).eval (2 * c) / (n.factorial : ℝ) : ℝ) : ℂ) *
        (1 + (-1 : ℂ) ^ n) * ζ ^ n = 0 := fun n hn ↦ by
    have hodd : n % 2 = 1 := by by_contra h; exact hn ⟨n / 2, by dsimp; omega⟩
    rw [show n = 2 * (n / 2) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, pow_one, add_neg_cancel, mul_zero, zero_mul]
  have hs := ((mul_right_injective₀ two_ne_zero).hasSum_iff hzero).mpr
    (hadd.congr_fun fun n ↦ by ring)
  rw [show (4 : ℂ) ^ (c : ℂ) * (((1 - ζ) ^ (-(2 * (c : ℂ))) + (1 + ζ) ^ (-(2 * (c : ℂ)))) / 2) =
      ((4 : ℂ) ^ (c : ℂ) / 2) * ((1 - ζ) ^ (-(2 * (c : ℂ))) + (1 + ζ) ^ (-(2 * (c : ℂ)))) by ring]
  refine (hs.mul_left ((4 : ℂ) ^ (c : ℂ) / 2)).congr_fun fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show (-1 : ℂ) ^ (2 * p) = 1 by rw [pow_mul, neg_one_sq, one_pow],
    coherentRadialCoeff_apply]; push_cast; rw [ofReal_four_cpow]; ring

private lemma hasSum_coherentRadialCoeff_even_real (c : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasSum (fun p : ℕ ↦ coherentRadialCoeff c (2 * p) * r ^ (c + ((2 * p : ℕ) : ℝ)))
      ((chiOfRho r ^ c + zOfRho r ^ c) / 2) := by
  have hr1 := hr.1; have hr2 := hr.2; have h1mr : 0 < 1 - r := sub_pos.mpr hr2
  have hre := (Complex.reCLM.hasSum (hasSum_coherentRadialCoeff_even_complex c
    (by rw [Complex.norm_real, Real.norm_of_nonneg hr1.le]; exact hr2))).mul_left (r ^ c)
  have hm1 : (1 - (r : ℂ)) ^ (-(2 * (c : ℂ))) = (((1 - r) ^ (-(2 * c)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      show -(2 * (c : ℂ)) = ((-(2 * c) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow h1mr.le]
  have hp1 : (1 + (r : ℂ)) ^ (-(2 * (c : ℂ))) = (((1 + r) ^ (-(2 * c)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,
      show -(2 * (c : ℂ)) = ((-(2 * c) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith)]
  have hpow_side (a : ℝ) (ha : 0 < a) : r ^ c * (4 ^ c * a ^ (-(2 * c))) = (4 * r / a ^ 2) ^ c := by
    rw [Real.div_rpow (by positivity) (sq_nonneg a), Real.mul_rpow (by norm_num) hr1.le,
      ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le]
    push_cast; ring
  have hrhs : r ^ c * Complex.reCLM ((4 : ℂ) ^ (c : ℂ) * (((1 - (r : ℂ)) ^ (-(2 * (c : ℂ))) +
      (1 + (r : ℂ)) ^ (-(2 * (c : ℂ)))) / 2)) = (chiOfRho r ^ c + zOfRho r ^ c) / 2 := by
    rw [Complex.reCLM_apply, ← ofReal_four_cpow, hm1, hp1]
    simp only [← Complex.ofReal_add, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_ofNat, Complex.ofReal_re]
    rw [show r ^ c * (4 ^ c * (((1 - r) ^ (-(2 * c)) + (1 + r) ^ (-(2 * c))) / 2)) =
        (r ^ c * (4 ^ c * (1 - r) ^ (-(2 * c))) + r ^ c * (4 ^ c * (1 + r) ^ (-(2 * c)))) / 2 by
        ring, hpow_side (1 - r) h1mr, hpow_side (1 + r) (by linarith), chiOfRho_apply, zOfRho_apply]
  rw [hrhs] at hre; refine hre.congr_fun fun p ↦ ?_
  rw [Complex.reCLM_apply, show ((coherentRadialCoeff c (2 * p) : ℂ) * (r : ℂ) ^ (2 * p)).re =
      coherentRadialCoeff c (2 * p) * r ^ (2 * p) by norm_cast,
    ← Real.rpow_natCast r (2 * p), ← mul_assoc, mul_comm (r ^ c), mul_assoc, ← Real.rpow_add hr1]

private abbrev ChiralPairIdx (L : ℕ) : Type := (k : Fin (L + 1)) × Fin (k.1 + 1)
private noncomputable def chiralPairB {L : ℕ} (Δφ : ℝ) (kj : ChiralPairIdx L) : ℝ :=
  ((min kj.2.1 (kj.1.1 - kj.2.1) : ℕ) : ℝ) * Δφ
private noncomputable def chiralPairC {L : ℕ} (Δφ : ℝ) (kj : ChiralPairIdx L) : ℝ :=
  ((kj.1.1 - 2 * min kj.2.1 (kj.1.1 - kj.2.1) : ℕ) : ℝ) * Δφ
private lemma two_mul_chiralPairB_add_C {L : ℕ} (Δφ : ℝ) (kj : ChiralPairIdx L) :
    2 * chiralPairB Δφ kj + chiralPairC Δφ kj = (kj.1.1 : ℝ) * Δφ := by
  have hj := Nat.lt_succ_iff.mp kj.2.2
  dsimp only [chiralPairB, chiralPairC]; rw [← mul_assoc, ← add_mul]; congr 1; norm_cast; omega
private noncomputable def chiral1DPairWeight (L : ℕ) (Δφ : ℝ) (kj : ChiralPairIdx L)
    (np : ℕ × ℕ) : ℝ :=
  ((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2) *
    (4 ^ chiralPairB Δφ kj * coherentRadialCoeff (chiralPairB Δφ kj) np.1 *
      coherentRadialCoeff (chiralPairC Δφ kj) (2 * np.2) *
      rhoStar ^ ((kj.1.1 : ℝ) * Δφ + 2 * (np.1 : ℝ) + 2 * (np.2 : ℝ)))
private noncomputable def chiral1DPairPoint {L : ℕ} (Δφ : ℝ) (kj : ChiralPairIdx L)
    (np : ℕ × ℕ) : ℝ := (kj.1.1 : ℝ) * Δφ + 2 * (np.1 : ℝ) + 2 * (np.2 : ℝ)
private lemma chiral1DPairWeight_nonneg {L : ℕ} {Δφ : ℝ} (hΔφ : 0 ≤ Δφ)
    (kj : ChiralPairIdx L) (np : ℕ × ℕ) : 0 ≤ chiral1DPairWeight L Δφ kj np := by
  dsimp only [chiral1DPairWeight, chiralPairB, chiralPairC]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg
    (by norm_num) _) (coherentRadialCoeff_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔφ) np.1))
    (coherentRadialCoeff_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔφ) (2 * np.2)))
    (Real.rpow_nonneg rhoStar_pos.le _))
private lemma chiral1DPairPoint_nonneg {L : ℕ} {Δφ : ℝ} (hΔφ : 0 ≤ Δφ)
    (kj : ChiralPairIdx L) (np : ℕ × ℕ) : 0 ≤ chiral1DPairPoint Δφ kj np := by
  dsimp only [chiral1DPairPoint]; positivity
private noncomputable def chiral1DPairMeasure (L : ℕ) (Δφ : ℝ) (kj : ChiralPairIdx L) :
    Measure ℝ :=
  Measure.sum fun np : ℕ × ℕ ↦
    ENNReal.ofReal (chiral1DPairWeight L Δφ kj np) • Measure.dirac (chiral1DPairPoint Δφ kj np)
private noncomputable def chiral1DUnnormMeasure (L : ℕ) (Δφ : ℝ) : Measure ℝ :=
  Measure.sum fun kj : ChiralPairIdx L ↦ chiral1DPairMeasure L Δφ kj

private lemma hasSum_prod_nonneg {f g : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hg_nn : ∀ n, 0 ≤ g n)
    {sf sg : ℝ} (hf : HasSum f sf) (hg : HasSum g sg) :
    HasSum (fun p : ℕ × ℕ ↦ f p.1 * g p.2) (sf * sg) :=
  hf.mul hg ((summable_prod_of_nonneg fun p ↦ mul_nonneg (hf_nn p.1) (hg_nn p.2)).mpr
    ⟨fun a ↦ hg.summable.mul_left (f a),
      (hf.summable.mul_right _).congr fun _ ↦ (tsum_mul_left).symm⟩)

private lemma chiral1DPair_hasSum_radial (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ)
    (kj : ChiralPairIdx L) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasSum (fun np : ℕ × ℕ ↦
        chiral1DPairWeight L Δφ kj np * (r / rhoStar) ^ chiral1DPairPoint Δφ kj np)
      (((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2) *
        ((zOfRho r * chiOfRho r) ^ chiralPairB Δφ kj *
          ((chiOfRho r ^ chiralPairC Δφ kj + zOfRho r ^ chiralPairC Δφ kj) / 2))) := by
  set b := chiralPairB Δφ kj; set c := chiralPairC Δφ kj
  have hr2 : r ^ 2 ∈ Set.Ioo 0 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hs1 : HasSum (fun n : ℕ ↦ 4 ^ b * coherentRadialCoeff b n * r ^ (2 * b + 2 * (n : ℝ)))
      ((zOfRho r * chiOfRho r) ^ b) := by
    have h0 := (hasSum_coherentRadialCoeff b hr2).mul_left (4 ^ b)
    rw [← Real.mul_rpow (by norm_num) (chiOfRho_pos hr2).le,
      ← zOfRho_mul_chiOfRho (by linarith [hr.1]) (by linarith [hr.2])] at h0
    exact h0.congr_fun fun n ↦ by
      rw [← mul_assoc, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le]; congr 2; ring
  have hs_prod := hasSum_prod_nonneg
    (fun n ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (coherentRadialCoeff_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔφ) n))
      (Real.rpow_nonneg hr.1.le _))
    (fun p ↦ mul_nonneg (coherentRadialCoeff_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔφ) (2 * p))
      (Real.rpow_nonneg hr.1.le _))
    hs1 (hasSum_coherentRadialCoeff_even_real c hr)
  refine (hs_prod.mul_left ((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2)).congr_fun fun np ↦ ?_
  have hrad : rhoStar ^ ((kj.1.1 : ℝ) * Δφ + 2 * (np.1 : ℝ) + 2 * (np.2 : ℝ)) *
      (r / rhoStar) ^ ((kj.1.1 : ℝ) * Δφ + 2 * (np.1 : ℝ) + 2 * (np.2 : ℝ)) =
      r ^ (2 * b + 2 * (np.1 : ℝ)) * r ^ (c + ((2 * np.2 : ℕ) : ℝ)) := by
    rw [← Real.mul_rpow rhoStar_pos.le (div_pos hr.1 rhoStar_pos).le,
      mul_div_cancel₀ _ rhoStar_ne_zero, ← Real.rpow_add hr.1, ← two_mul_chiralPairB_add_C Δφ kj]
    congr 1; push_cast; ring
  dsimp only [chiral1DPairWeight, chiral1DPairPoint]
  change ((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2) *
      (4 ^ b * coherentRadialCoeff b np.1 * coherentRadialCoeff c (2 * np.2) *
        rhoStar ^ ((kj.1.1 : ℝ) * Δφ + 2 * (np.1 : ℝ) + 2 * (np.2 : ℝ))) *
      (r / rhoStar) ^ ((kj.1.1 : ℝ) * Δφ + 2 * (np.1 : ℝ) + 2 * (np.2 : ℝ)) =
    ((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2) *
      (4 ^ b * coherentRadialCoeff b np.1 * r ^ (2 * b + 2 * (np.1 : ℝ)) *
        (coherentRadialCoeff c (2 * np.2) * r ^ (c + ((2 * np.2 : ℕ) : ℝ))))
  rw [mul_assoc _ _ ((r / rhoStar) ^ _), mul_assoc _ (rhoStar ^ _) ((r / rhoStar) ^ _), hrad]; ring

private lemma chiralPair_symm_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Δφ : ℝ) {j k : ℕ}
    (hjk : j ≤ k) :
    (a * b) ^ (((min j (k - j) : ℕ) : ℝ) * Δφ) *
        (b ^ (((k - 2 * min j (k - j) : ℕ) : ℝ) * Δφ) +
          a ^ (((k - 2 * min j (k - j) : ℕ) : ℝ) * Δφ)) =
      a ^ (Δφ * j) * b ^ (Δφ * ((k - j : ℕ) : ℝ)) +
        a ^ (Δφ * ((k - j : ℕ) : ℝ)) * b ^ (Δφ * j) := by
  rw [Real.mul_rpow ha.le hb.le, mul_add]; rcases le_total j (k - j) with h | h
  · rw [min_eq_left h, show k - 2 * j = k - j - j by omega, show ((k - j : ℕ) : ℝ) =
        (j : ℝ) + ((k - j - j : ℕ) : ℝ) by rw [← Nat.cast_add, Nat.add_sub_of_le h],
      mul_add, mul_comm Δφ (j : ℝ), mul_comm Δφ ((k - j - j : ℕ) : ℝ),
      Real.rpow_add hb, Real.rpow_add ha]; ring
  · rw [min_eq_right h, show k - 2 * (k - j) = j - (k - j) by omega, show (j : ℝ) =
        ((k - j : ℕ) : ℝ) + ((j - (k - j) : ℕ) : ℝ) by rw [← Nat.cast_add, Nat.add_sub_of_le h],
      mul_add, mul_comm Δφ ((k - j : ℕ) : ℝ), mul_comm Δφ ((j - (k - j) : ℕ) : ℝ),
      Real.rpow_add ha, Real.rpow_add hb]; ring

private lemma chiral1D_sum_pair_eq (L : ℕ) (Δφ : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    (∑ kj : ChiralPairIdx L, ((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2) *
        ((zOfRho r * chiOfRho r) ^ chiralPairB Δφ kj *
          ((chiOfRho r ^ chiralPairC Δφ kj + zOfRho r ^ chiralPairC Δφ kj) / 2))) =
      chiralFactor L Δφ (zOfRho r) := by
  have hz_mem := zOfRho_mem_Ioo hr
  rw [chiralFactor_eq_trinomial L Δφ hz_mem,
    zOfRho_div_one_sub (by linarith [hr.1]) (by linarith [hr.2]),
    Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let g : ℕ → ℝ := fun j ↦ ((L.choose k.1 * k.1.choose j : ℝ) ^ 2) *
    zOfRho r ^ (Δφ * j) * chiOfRho r ^ (Δφ * ((k.1 - j : ℕ) : ℝ))
  have hpair (j : Fin (k.1 + 1)) :
      ((L.choose k.1 * k.1.choose j.1 : ℝ) ^ 2) *
        ((zOfRho r * chiOfRho r) ^ chiralPairB Δφ ⟨k, j⟩ *
          ((chiOfRho r ^ chiralPairC Δφ ⟨k, j⟩ + zOfRho r ^ chiralPairC Δφ ⟨k, j⟩) / 2)) =
      (g j.1 + g (k.1 - j.1)) / 2 := by
    have hjk := Nat.lt_succ_iff.mp j.2
    dsimp only [g, chiralPairB, chiralPairC]; rw [Nat.choose_symm hjk, Nat.sub_sub_self hjk]
    linear_combination ((L.choose k.1 * k.1.choose j.1 : ℝ) ^ 2 / 2) *
      chiralPair_symm_factor hz_mem.1 (chiOfRho_pos hr) Δφ hjk
  rw [Finset.sum_congr rfl fun j _ ↦ hpair j,
    Fin.sum_univ_eq_sum_range (fun x ↦ (g x + g (k.1 - x)) / 2), ← Finset.sum_div,
    Finset.sum_add_distrib, show (∑ j ∈ Finset.range (k.1 + 1), g (k.1 - j)) =
      ∑ j ∈ Finset.range (k.1 + 1), g j from (Finset.sum_congr rfl fun j _ ↦ by simp :
        (∑ j ∈ Finset.range (k.1 + 1), g (k.1 - j)) =
          ∑ j ∈ Finset.range (k.1 + 1), g (k.1 + 1 - 1 - j)).trans
        (Finset.sum_range_reflect g (k.1 + 1)), ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

private lemma chiral1DUnnormMeasure_univ (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ) :
    chiral1DUnnormMeasure L Δφ Set.univ = ENNReal.ofReal (chiralFactor L Δφ (1 / 2)) := by
  rw [chiral1DUnnormMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hpair (kj : ChiralPairIdx L) : chiral1DPairMeasure L Δφ kj Set.univ =
      ENNReal.ofReal (((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2) *
        ((zOfRho rhoStar * chiOfRho rhoStar) ^ chiralPairB Δφ kj *
          ((chiOfRho rhoStar ^ chiralPairC Δφ kj + zOfRho rhoStar ^ chiralPairC Δφ kj) / 2))) := by
    rw [chiral1DPairMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    have hs := chiral1DPair_hasSum_radial L hΔφ kj rhoStar_mem_Ioo
    simp only [div_self rhoStar_ne_zero, Real.one_rpow, mul_one] at hs
    rw [← ENNReal.ofReal_tsum_of_nonneg (chiral1DPairWeight_nonneg hΔφ kj) hs.summable, hs.tsum_eq]
  simp_rw [hpair]
  rw [← ENNReal.ofReal_sum_of_nonneg fun kj _ ↦ by
      have := zOfRho_pos rhoStar_mem_Ioo; have := chiOfRho_pos rhoStar_mem_Ioo; positivity,
    chiral1D_sum_pair_eq L Δφ rhoStar_mem_Ioo, zOfRho_rhoStar]

/-- Normalized 1D radial OPE probability measure on $[0, \infty)$ realizing `chiralFactor`. -/
noncomputable def chiral1DMeasure (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (chiralFactor L Δφ (1 / 2))⁻¹ • chiral1DUnnormMeasure L Δφ, ⟨by
    have hpos : 0 < chiralFactor L Δφ (1 / 2) := chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩
    rw [smul_apply, smul_eq_mul, chiral1DUnnormMeasure_univ L hΔφ,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]⟩⟩

private lemma chiral1DMeasure_toMeasure (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ) :
    (chiral1DMeasure L hΔφ : Measure ℝ) =
      ENNReal.ofReal (chiralFactor L Δφ (1 / 2))⁻¹ • chiral1DUnnormMeasure L Δφ := by rfl

theorem chiral1DMeasure_support_nonneg (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ) :
    (chiral1DMeasure L hΔφ : Measure ℝ) {h : ℝ | h < 0} = 0 := by
  have hm : MeasurableSet {h : ℝ | h < 0} := measurableSet_lt measurable_id measurable_const
  rw [chiral1DMeasure_toMeasure, smul_apply, smul_eq_mul]
  change ENNReal.ofReal (chiralFactor L Δφ (1 / 2))⁻¹ *
    (Measure.sum fun kj : ChiralPairIdx L ↦ chiral1DPairMeasure L Δφ kj) {h : ℝ | h < 0} = 0
  rw [Measure.sum_apply _ hm]
  have hp (kj : ChiralPairIdx L) : chiral1DPairMeasure L Δφ kj {h : ℝ | h < 0} = 0 := by
    rw [chiral1DPairMeasure, Measure.sum_apply _ hm]
    simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm, chiral1DPairPoint_nonneg hΔφ]
  simp [hp]

private lemma chiral1DUnnormMeasure_integrable_radial (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Integrable (fun h : ℝ ↦ (r / rhoStar) ^ h) (chiral1DUnnormMeasure L Δφ) := by
  rw [chiral1DUnnormMeasure]
  refine MeasureTheory.integrable_sum_measure (fun kj ↦ ?_) (hasSum_fintype _).summable
  rw [chiral1DPairMeasure]
  exact integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)
    ((chiral1DPair_hasSum_radial L hΔφ kj hr).summable.congr fun np ↦ by
      rw [ENNReal.toReal_ofReal (chiral1DPairWeight_nonneg hΔφ kj np),
        Real.norm_of_nonneg (Real.rpow_nonneg (div_pos hr.1 rhoStar_pos).le _)])

theorem chiral1DMeasure_integrable_radial (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Integrable (fun h : ℝ ↦ (r / rhoStar) ^ h) (chiral1DMeasure L hΔφ : Measure ℝ) :=
  (chiral1DUnnormMeasure_integrable_radial L hΔφ hr).smul_measure ENNReal.ofReal_ne_top

theorem chiral1DMeasure_integral_radial (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    (∫ h : ℝ, (r / rhoStar) ^ h ∂(chiral1DMeasure L hΔφ : Measure ℝ)) =
      chiralFactor L Δφ (zOfRho r) / chiralFactor L Δφ (1 / 2) := by
  have hpos : 0 < chiralFactor L Δφ (1 / 2) := chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩
  rw [chiral1DMeasure_toMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul,
    div_eq_inv_mul (chiralFactor L Δφ (zOfRho r))]; congr 1
  have hint_u := chiral1DUnnormMeasure_integrable_radial L hΔφ hr
  change Integrable _ (Measure.sum fun kj : ChiralPairIdx L ↦ chiral1DPairMeasure L Δφ kj) at hint_u
  change (∫ h : ℝ, _ ∂(Measure.sum fun kj : ChiralPairIdx L ↦ chiral1DPairMeasure L Δφ kj)) = _
  rw [integral_sum_measure hint_u, tsum_fintype]
  have hpair (kj : ChiralPairIdx L) :
      (∫ h : ℝ, (r / rhoStar) ^ h ∂(chiral1DPairMeasure L Δφ kj)) =
      ((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2) *
        ((zOfRho r * chiOfRho r) ^ chiralPairB Δφ kj *
          ((chiOfRho r ^ chiralPairC Δφ kj + zOfRho r ^ chiralPairC Δφ kj) / 2)) := by
    rw [chiral1DPairMeasure, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
    simpa [ENNReal.toReal_ofReal (chiral1DPairWeight_nonneg hΔφ kj _), smul_eq_mul] using
      (chiral1DPair_hasSum_radial L hΔφ kj hr).tsum_eq
  simp_rw [hpair]; exact chiral1D_sum_pair_eq L Δφ hr

private lemma measurable_vec2_mk : Measurable (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) :=
  (Continuous.vec2_mk continuous_fst continuous_snd).measurable

private noncomputable def chiral2DBaseMeasure (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ) :
    ProbabilityMeasure R2 :=
  ⟨((chiral1DMeasure L hΔφ : Measure ℝ).prod (chiral1DMeasure L hΔφ : Measure ℝ)).map
    (fun p : ℝ × ℝ ↦ vec2 p.1 p.2), ⟨by
      rw [Measure.map_apply measurable_vec2_mk MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩

private lemma chiral2DBaseMeasure_eval (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    (∫ h : R2, (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)
        ∂(chiral2DBaseMeasure L hΔφ : Measure R2)) =
      chiralProductCorrelator L Δφ (zOfRho r₁) (zOfRho r₂) /
        chiralProductCorrelator L Δφ (1 / 2) (1 / 2) := by
  have hf : Measurable (fun h : R2 ↦ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)) :=
    (measurable_const.pow (PiLp.continuous_apply 2 _ 0).measurable).mul
      (measurable_const.pow (PiLp.continuous_apply 2 _ 1).measurable)
  change (∫ h : R2, _ ∂((chiral1DMeasure L hΔφ : Measure ℝ).prod
    (chiral1DMeasure L hΔφ : Measure ℝ)).map (fun p : ℝ × ℝ ↦ vec2 p.1 p.2)) = _
  rw [integral_map measurable_vec2_mk.aemeasurable hf.aestronglyMeasurable]
  simp only [vec2_zero, vec2_one]
  rw [MeasureTheory.integral_prod_mul (fun a : ℝ ↦ (r₁ / rhoStar) ^ a)
      (fun b : ℝ ↦ (r₂ / rhoStar) ^ b),
    chiral1DMeasure_integral_radial L hΔφ hr₁, chiral1DMeasure_integral_radial L hΔφ hr₂,
    chiralProductCorrelator_apply, chiralProductCorrelator_apply]; ring

/-- Genuine `CrossingCorrelator ((L : ℝ) * Δφ)` realization of $\widehat{\mathcal{H}}_L$. -/
noncomputable def chiralProductCrossingCorrelator (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) :
    CrossingCorrelator ((L : ℝ) * Δφ) where
  dim_pos := mul_pos (Nat.cast_pos.mpr hL) hΔφ
  baseMeasure := chiral2DBaseMeasure L hΔφ.le
  support_nonneg := by
    change (((chiral1DMeasure L hΔφ.le : Measure ℝ).prod
      (chiral1DMeasure L hΔφ.le : Measure ℝ)).map (fun p : ℝ × ℝ ↦ vec2 p.1 p.2))
      NonnegQuadrantᶜ = 0
    rw [Measure.map_apply measurable_vec2_mk measurableSet_nonnegQuadrant.compl]
    have hpre : (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) ⁻¹' NonnegQuadrantᶜ ⊆
        ({h : ℝ | h < 0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {h : ℝ | h < 0}) := by
      intro ⟨a, b⟩ hp; simp only [Set.mem_preimage, Set.mem_compl_iff, mem_nonnegQuadrant_iff,
        vec2_zero, vec2_one, not_and, not_le] at hp
      by_cases ha : a < 0
      · exact Or.inl ⟨ha, Set.mem_univ _⟩
      · exact Or.inr ⟨Set.mem_univ _, hp (not_lt.mp ha)⟩
    exact measure_mono_null hpre (measure_union_null
      (by rw [Measure.prod_prod, chiral1DMeasure_support_nonneg L hΔφ.le, zero_mul])
      (by rw [Measure.prod_prod, chiral1DMeasure_support_nonneg L hΔφ.le, mul_zero]))
  unnormSelfDual := chiralProductCorrelator L Δφ (1 / 2) (1 / 2)
  unnormSelfDual_pos := chiralProductCorrelator_pos L Δφ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  identity_lower := by
    set c := chiralFactor L Δφ (1 / 2)
    have hc_pos : 0 < c := chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩
    have h0_ge : ENNReal.ofReal c⁻¹ ≤ (chiral1DMeasure L hΔφ.le : Measure ℝ) {0} := by
      rw [chiral1DMeasure_toMeasure, smul_apply, smul_eq_mul]
      refine (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left ?_ bot_le)
      rw [chiral1DUnnormMeasure, Measure.sum_apply _ (measurableSet_singleton 0)]
      refine le_trans ?_ (le_tsum _ (⟨0, 0⟩ : ChiralPairIdx L))
      rw [chiral1DPairMeasure, Measure.sum_apply _ (measurableSet_singleton 0)]
      refine le_trans ?_ (le_tsum _ ((0, 0) : ℕ × ℕ))
      simp [chiral1DPairPoint, chiral1DPairWeight, chiralPairB, chiralPairC,
        coherentRadialCoeff_apply, ascPochhammer_zero]
    have h2_ge : ENNReal.ofReal (c⁻¹ ^ 2) ≤ (chiral2DBaseMeasure L hΔφ.le : Measure R2) {0} := by
      change ENNReal.ofReal (c⁻¹ ^ 2) ≤ (((chiral1DMeasure L hΔφ.le : Measure ℝ).prod
        (chiral1DMeasure L hΔφ.le : Measure ℝ)).map (fun p : ℝ × ℝ ↦ vec2 p.1 p.2)) {0}
      rw [Measure.map_apply measurable_vec2_mk (measurableSet_singleton 0),
        show (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) ⁻¹' {(0 : R2)} = {(0 : ℝ)} ×ˢ {(0 : ℝ)} by
          ext ⟨a, b⟩; simp [r2_ext_iff],
        Measure.prod_prod, sq, ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
      exact mul_le_mul h0_ge h0_ge bot_le bot_le
    have hr : c⁻¹ ^ 2 ≤ (chiral2DBaseMeasure L hΔφ.le : Measure R2).real {0} := by
      rw [measureReal_def, ← ENNReal.toReal_ofReal (sq_nonneg c⁻¹)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) h2_ge
    change 1 ≤ c * c * (chiral2DBaseMeasure L hΔφ.le : Measure R2).real {0}
    rw [← sq]; calc (1 : ℝ) = c ^ 2 * c⁻¹ ^ 2 := by field_simp [hc_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (sq_nonneg c)
  chiral_symm := by
    change (((chiral1DMeasure L hΔφ.le : Measure ℝ).prod
      (chiral1DMeasure L hΔφ.le : Measure ℝ)).map (fun p : ℝ × ℝ ↦ vec2 p.1 p.2)).map chiralSwap =
      ((chiral1DMeasure L hΔφ.le : Measure ℝ).prod
        (chiral1DMeasure L hΔφ.le : Measure ℝ)).map (fun p : ℝ × ℝ ↦ vec2 p.1 p.2)
    rw [Measure.map_map measurable_chiralSwap measurable_vec2_mk,
      show chiralSwap ∘ (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) =
        (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) ∘ Prod.swap from funext fun ⟨a, b⟩ ↦ chiralSwap_vec2 a b,
      ← Measure.map_map measurable_vec2_mk measurable_swap, Measure.prod_swap]
  integrable_radial r₁ hr₁ r₂ hr₂ := by
    have hf : Measurable (fun h : R2 ↦ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)) :=
      (measurable_const.pow (PiLp.continuous_apply 2 _ 0).measurable).mul
        (measurable_const.pow (PiLp.continuous_apply 2 _ 1).measurable)
    change Integrable _ (((chiral1DMeasure L hΔφ.le : Measure ℝ).prod
      (chiral1DMeasure L hΔφ.le : Measure ℝ)).map (fun p : ℝ × ℝ ↦ vec2 p.1 p.2))
    rw [integrable_map_measure hf.aestronglyMeasurable measurable_vec2_mk.aemeasurable]
    exact ((chiral1DMeasure_integrable_radial L hΔφ.le hr₁).mul_prod
      (chiral1DMeasure_integrable_radial L hΔφ.le hr₂)).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [vec2_zero, vec2_one])
  crossing r₁ hr₁ r₂ hr₂ := by
    rw [chiral2DBaseMeasure_eval L hΔφ.le hr₁ hr₂,
      chiral2DBaseMeasure_eval L hΔφ.le (rhoHat_mem_Ioo hr₁) (rhoHat_mem_Ioo hr₂),
      zOfRho_rhoHat hr₁, zOfRho_rhoHat hr₂,
      ← zOfRho_div_one_sub (by linarith [hr₁.1]) (by linarith [hr₁.2]),
      ← zOfRho_div_one_sub (by linarith [hr₂.1]) (by linarith [hr₂.2]),
      chiralProductCorrelator_crossing L Δφ (zOfRho_mem_Ioo hr₁) (zOfRho_mem_Ioo hr₂),
      mul_comm Δφ (L : ℝ)]; ring

private lemma chiralProductCrossingCorrelator_baseMeasure
    (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) :
    (chiralProductCrossingCorrelator L hL hΔφ).baseMeasure = chiral2DBaseMeasure L hΔφ.le := by
  unfold chiralProductCrossingCorrelator; rfl

@[simp] theorem chiralProductCrossingCorrelator_unnormSelfDual
    (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) :
    (chiralProductCrossingCorrelator L hL hΔφ).unnormSelfDual =
      chiralProductCorrelator L Δφ (1 / 2) (1 / 2) := by
  unfold chiralProductCrossingCorrelator; rfl

theorem chiralProductCrossingCorrelator_evalRho (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    (chiralProductCrossingCorrelator L hL hΔφ).evalRho r₁ r₂ =
      chiralProductCorrelator L Δφ (zOfRho r₁) (zOfRho r₂) /
        chiralProductCorrelator L Δφ (1 / 2) (1 / 2) := by
  rw [CrossingCorrelator.evalRho_def, chiralProductCrossingCorrelator_baseMeasure]
  exact chiral2DBaseMeasure_eval L hΔφ.le hr₁ hr₂

theorem chiralProductCrossingCorrelator_evalX (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ)
    (x : R2) :
    (chiralProductCrossingCorrelator L hL hΔφ).evalX x =
      chiralProductCorrelator L Δφ (zOfX (x 0)) (zOfX (x 1)) /
        chiralProductCorrelator L Δφ (1 / 2) (1 / 2) := by
  rw [CrossingCorrelator.evalX_def,
    chiralProductCrossingCorrelator_evalRho L hL hΔφ (rhoOfX_mem_Ioo _) (rhoOfX_mem_Ioo _),
    zOfRho_rhoOfX, zOfRho_rhoOfX]

/-- Rescaled 1D OPE measure obtained by scaling `chiral1DMeasure` by $(L \Delta_\phi)^{-1}$. -/
noncomputable def chiral1DRescaledMeasure (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ) :
    ProbabilityMeasure ℝ :=
  (chiral1DMeasure L hΔφ).map (fun h : ℝ ↦ ((L : ℝ) * Δφ)⁻¹ * h)

theorem chiral1DRescaledMeasure_toMeasure (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ) :
    (chiral1DRescaledMeasure L hΔφ : Measure ℝ) =
      (chiral1DMeasure L hΔφ : Measure ℝ).map (fun h : ℝ ↦ ((L : ℝ) * Δφ)⁻¹ * h) :=
  ProbabilityMeasure.toMeasure_map (chiral1DMeasure L hΔφ)

theorem chiralProductCrossingCorrelator_rescaledMeasure_eq_map_prod
    (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) :
    ((chiralProductCrossingCorrelator L hL hΔφ).rescaledMeasure : Measure R2) =
      ((chiral1DRescaledMeasure L hΔφ.le : Measure ℝ).prod
        (chiral1DRescaledMeasure L hΔφ.le : Measure ℝ)).map (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  have hm2 : Measurable (fun h : R2 ↦ ((L : ℝ) * Δφ)⁻¹ • h) :=
    (continuous_const_smul (((L : ℝ) * Δφ)⁻¹)).measurable
  have hml : Measurable (fun h : ℝ ↦ ((L : ℝ) * Δφ)⁻¹ * h) :=
    (continuous_const.mul continuous_id).measurable
  rw [CrossingCorrelator.toMeasure_rescaledMeasure, chiralProductCrossingCorrelator_baseMeasure]
  change (((chiral1DMeasure L hΔφ.le : Measure ℝ).prod
    (chiral1DMeasure L hΔφ.le : Measure ℝ)).map (fun p : ℝ × ℝ ↦ vec2 p.1 p.2)).map
    (fun h : R2 ↦ ((L : ℝ) * Δφ)⁻¹ • h) = _
  rw [Measure.map_map hm2 measurable_vec2_mk, chiral1DRescaledMeasure_toMeasure,
    Measure.map_prod_map _ _ hml hml, Measure.map_map measurable_vec2_mk (hml.prodMap hml)]
  congr 1 with ⟨a, b⟩; simp [vec2_smul]

/-- Exact complex chiral factor $\widehat{\mathcal{G}}_L$ along $\zeta = \rho_* e^{i\theta}$. -/
noncomputable def chiralFactorTorus (L : ℕ) (Δφ θ : ℝ) : ℂ :=
  let ζ : ℂ := (rhoStar : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let ζ₂ : ℂ := ((rhoStar ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))
  ∑ kj : ChiralPairIdx L,
    (((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((θ * ((kj.1.1 : ℝ) * Δφ) : ℝ) : ℂ)) *
        ((16 * rhoStar ^ 2 : ℝ) : ℂ) ^ (chiralPairB Δφ kj : ℂ) *
        (1 - ζ₂) ^ (-(2 * (chiralPairB Δφ kj : ℂ))) *
        ((4 * rhoStar : ℝ) : ℂ) ^ (chiralPairC Δφ kj : ℂ) *
        (((1 - ζ) ^ (-(2 * (chiralPairC Δφ kj : ℂ))) +
          (1 + ζ) ^ (-(2 * (chiralPairC Δφ kj : ℂ)))) / 2))

private lemma ofReal_rpow_eq_cpow {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    ((x ^ y : ℝ) : ℂ) = (x : ℂ) ^ (y : ℂ) := Complex.ofReal_cpow hx y

private lemma chiral1DPair_charFun_eq (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ) (θ : ℝ)
    (kj : ChiralPairIdx L) :
    (∫ h : ℝ, Complex.exp (Complex.I * ((θ * h : ℝ) : ℂ)) ∂(chiral1DPairMeasure L Δφ kj)) =
      (((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((θ * ((kj.1.1 : ℝ) * Δφ) : ℝ) : ℂ)) *
          ((16 * rhoStar ^ 2 : ℝ) : ℂ) ^ (chiralPairB Δφ kj : ℂ) *
          (1 - ((rhoStar ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))) ^
            (-(2 * (chiralPairB Δφ kj : ℂ))) *
          ((4 * rhoStar : ℝ) : ℂ) ^ (chiralPairC Δφ kj : ℂ) *
          (((1 - (rhoStar : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^
              (-(2 * (chiralPairC Δφ kj : ℂ))) +
            (1 + (rhoStar : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^
              (-(2 * (chiralPairC Δφ kj : ℂ)))) / 2)) := by
  rw [chiral1DPairMeasure, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  set b := chiralPairB Δφ kj; set c := chiralPairC Δφ kj
  have hb_nn : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) hΔφ
  have hc_nn : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) hΔφ
  set ζ : ℂ := (rhoStar : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  set ζ₂ : ℂ := ((rhoStar ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))
  have hnorm_circle (r : ℝ) (hr : 0 ≤ r) (φ : ℝ) :
      ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hζ_norm : ‖ζ‖ < 1 := (hnorm_circle rhoStar rhoStar_pos.le θ).trans_lt rhoStar_lt_one
  have hr2 : rhoStar ^ 2 ∈ Set.Ioo 0 1 :=
    ⟨sq_pos_of_pos rhoStar_pos, by nlinarith [rhoStar_pos, rhoStar_lt_one]⟩
  have hζ₂_norm : ‖ζ₂‖ < 1 := (hnorm_circle (rhoStar ^ 2) (sq_nonneg _) (2 * θ)).trans_lt hr2.2
  have hs1 : Summable (fun n : ℕ ↦ ‖(coherentRadialCoeff b n : ℂ) * ζ₂ ^ n‖) := by
    refine ((hasSum_coherentRadialCoeff b hr2).summable.mul_left ((rhoStar ^ 2) ^ (-b))).congr
      fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coherentRadialCoeff_nonneg hb_nn n),
      norm_pow, hnorm_circle _ (sq_nonneg _) _, ← Real.rpow_natCast (rhoStar ^ 2),
      ← mul_assoc, mul_comm ((rhoStar ^ 2) ^ (-b)), mul_assoc, ← Real.rpow_add hr2.1,
      neg_add_cancel_left]
  have hs2 : Summable (fun p : ℕ ↦ ‖(coherentRadialCoeff c (2 * p) : ℂ) * ζ ^ (2 * p)‖) := by
    refine ((hasSum_coherentRadialCoeff_even_real c rhoStar_mem_Ioo).summable.mul_left
      (rhoStar ^ (-c))).congr fun p ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coherentRadialCoeff_nonneg hc_nn (2 * p)),
      norm_pow, hnorm_circle _ rhoStar_pos.le _, ← Real.rpow_natCast rhoStar,
      ← mul_assoc, mul_comm (rhoStar ^ (-c)), mul_assoc, ← Real.rpow_add rhoStar_pos,
      neg_add_cancel_left]
  have hprod := (hasSum_coherentRadialCoeff_pow_complex b hζ₂_norm).mul
    (hasSum_coherentRadialCoeff_even_complex c hζ_norm) (summable_mul_of_summable_norm hs1 hs2)
  have hreal_pre : 4 ^ b * rhoStar ^ ((kj.1.1 : ℝ) * Δφ) * 4 ^ b * 4 ^ c =
      (16 * rhoStar ^ 2) ^ b * (4 * rhoStar) ^ c := by
    rw [← two_mul_chiralPairB_add_C Δφ kj, Real.rpow_add rhoStar_pos,
      Real.mul_rpow (by norm_num) (sq_nonneg _), Real.mul_rpow (by norm_num) rhoStar_pos.le,
      ← Real.rpow_natCast rhoStar 2, ← Real.rpow_mul rhoStar_pos.le,
      show (16 : ℝ) = 4 * 4 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]; push_cast; ring
  have hmul := hprod.mul_left ((((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ * ((kj.1.1 : ℝ) * Δφ) : ℝ) : ℂ)) *
    ((4 ^ b * rhoStar ^ ((kj.1.1 : ℝ) * Δφ) : ℝ) : ℂ))
  have hc_pre : (((4 ^ b * rhoStar ^ ((kj.1.1 : ℝ) * Δφ) : ℝ) : ℂ) * (4 : ℂ) ^ (b : ℂ) *
      (4 : ℂ) ^ (c : ℂ)) =
      ((16 * rhoStar ^ 2 : ℝ) : ℂ) ^ (b : ℂ) * ((4 * rhoStar : ℝ) : ℂ) ^ (c : ℂ) := by
    rw [← ofReal_four_cpow b, ← ofReal_four_cpow c, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      hreal_pre, Complex.ofReal_mul, ofReal_rpow_eq_cpow (mul_nonneg (by norm_num) (sq_nonneg _)),
      ofReal_rpow_eq_cpow (mul_nonneg (by norm_num) rhoStar_pos.le)]
  refine (tsum_congr fun np ↦ ?_).trans (hmul.tsum_eq.trans ?_)
  · rw [ENNReal.toReal_ofReal (chiral1DPairWeight_nonneg hΔφ kj np), Algebra.smul_def,
      Complex.coe_algebraMap]
    dsimp only [chiral1DPairWeight, chiral1DPairPoint]
    have hr_split : rhoStar ^ ((kj.1.1 : ℝ) * Δφ + 2 * (np.1 : ℝ) + 2 * (np.2 : ℝ)) =
        rhoStar ^ ((kj.1.1 : ℝ) * Δφ) * ((rhoStar ^ 2) ^ np.1 * rhoStar ^ (2 * np.2)) := by
      rw [← pow_mul, ← Real.rpow_natCast rhoStar (2 * np.1), ← Real.rpow_natCast rhoStar (2 * np.2),
        ← Real.rpow_add rhoStar_pos, ← Real.rpow_add rhoStar_pos]; congr 1; push_cast; ring
    have he_split : Complex.exp (Complex.I * ((θ * ((kj.1.1 : ℝ) * Δφ + 2 * (np.1 : ℝ) +
        2 * (np.2 : ℝ)) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((θ * ((kj.1.1 : ℝ) * Δφ) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))) ^ np.1 *
          (Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * np.2) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hr_split, he_split]; dsimp only [ζ, ζ₂]; rw [mul_pow, mul_pow]; push_cast; ring
  · set pref : ℂ := (((L.choose kj.1.1 * kj.1.1.choose kj.2.1 : ℝ) ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ * ((kj.1.1 : ℝ) * Δφ) : ℝ) : ℂ))
    calc pref * ((4 ^ b * rhoStar ^ ((kj.1.1 : ℝ) * Δφ) : ℝ) : ℂ) *
          ((4 : ℂ) ^ (b : ℂ) * (1 - ζ₂) ^ (-(2 * (b : ℂ))) *
            ((4 : ℂ) ^ (c : ℂ) * (((1 - ζ) ^ (-(2 * (c : ℂ))) +
              (1 + ζ) ^ (-(2 * (c : ℂ)))) / 2)))
        = pref * (((4 ^ b * rhoStar ^ ((kj.1.1 : ℝ) * Δφ) : ℝ) : ℂ) * (4 : ℂ) ^ (b : ℂ) *
            (4 : ℂ) ^ (c : ℂ)) * (1 - ζ₂) ^ (-(2 * (b : ℂ))) *
            (((1 - ζ) ^ (-(2 * (c : ℂ))) + (1 + ζ) ^ (-(2 * (c : ℂ)))) / 2) := by ring
      _ = _ := by rw [hc_pre]; ring

private lemma chiral1DMeasure_charFun_eq (L : ℕ) {Δφ : ℝ} (hΔφ : 0 ≤ Δφ) (θ : ℝ) :
    (∫ h : ℝ, Complex.exp (Complex.I * ((θ * h : ℝ) : ℂ)) ∂(chiral1DMeasure L hΔφ : Measure ℝ)) =
      chiralFactorTorus L Δφ θ / (chiralFactor L Δφ (1 / 2) : ℂ) := by
  have hpos : 0 < chiralFactor L Δφ (1 / 2) := chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩
  have hint_u : Integrable (fun h : ℝ ↦ Complex.exp (Complex.I * ((θ * h : ℝ) : ℂ)))
      (chiral1DUnnormMeasure L Δφ) := by
    have hfin : IsFiniteMeasure (chiral1DUnnormMeasure L Δφ) :=
      ⟨by rw [chiral1DUnnormMeasure_univ L hΔφ]; exact ENNReal.ofReal_lt_top⟩
    have hc : Continuous (fun h : ℝ ↦ Complex.exp (Complex.I * ((θ * h : ℝ) : ℂ))) := by fun_prop
    exact (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun h ↦ by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  rw [chiral1DMeasure_toMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), Algebra.smul_def, Complex.coe_algebraMap,
    div_eq_inv_mul (chiralFactorTorus L Δφ θ), Complex.ofReal_inv]; congr 1
  change Integrable _ (Measure.sum fun kj : ChiralPairIdx L ↦ chiral1DPairMeasure L Δφ kj) at hint_u
  change (∫ h : ℝ, _ ∂(Measure.sum fun kj : ChiralPairIdx L ↦ chiral1DPairMeasure L Δφ kj)) = _
  rw [integral_sum_measure hint_u, tsum_fintype, chiralFactorTorus]
  exact Finset.sum_congr rfl fun kj _ ↦ chiral1DPair_charFun_eq L hΔφ θ kj

/-- Exact complex torus characteristic function of `chiralProductCrossingCorrelator` along the
self-dual torus fiber (`main.tex:334`). -/
theorem chiralProductCrossingCorrelator_charFunRescaled
    (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) (t : R2) :
    (chiralProductCrossingCorrelator L hL hΔφ).charFunRescaled t =
      (chiralFactorTorus L Δφ (2 * Real.pi * t 0 / ((L : ℝ) * Δφ)) *
        chiralFactorTorus L Δφ (2 * Real.pi * t 1 / ((L : ℝ) * Δφ))) /
        (chiralProductCorrelator L Δφ (1 / 2) (1 / 2) : ℂ) := by
  rw [CrossingCorrelator.charFunRescaled_eq_integral_baseMeasure,
    chiralProductCrossingCorrelator_baseMeasure]
  have hcont : Continuous (fun h : R2 ↦
      Complex.exp (Complex.I * (2 * Real.pi * ⟪t, h⟫_ℝ / ((L : ℝ) * Δφ : ℝ)))) := by fun_prop
  change (∫ h : R2, _ ∂((chiral1DMeasure L hΔφ.le : Measure ℝ).prod
    (chiral1DMeasure L hΔφ.le : Measure ℝ)).map (fun p : ℝ × ℝ ↦ vec2 p.1 p.2)) = _
  rw [integral_map measurable_vec2_mk.aemeasurable hcont.aestronglyMeasurable]
  have heq : (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (2 * Real.pi * ⟪t, vec2 p.1 p.2⟫_ℝ /
      ((L : ℝ) * Δφ : ℝ)))) =
      fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((2 * Real.pi * t 0 / ((L : ℝ) * Δφ) * p.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * t 1 / ((L : ℝ) * Δφ) * p.2 : ℝ) : ℂ)) := by
    ext ⟨a, b⟩; rw [r2_inner_eq, vec2_zero, vec2_one, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [heq, MeasureTheory.integral_prod_mul
      (fun a : ℝ ↦ Complex.exp (Complex.I * ((2 * Real.pi * t 0 / ((L : ℝ) * Δφ) * a : ℝ) : ℂ)))
      (fun b : ℝ ↦ Complex.exp (Complex.I * ((2 * Real.pi * t 1 / ((L : ℝ) * Δφ) * b : ℝ) : ℂ))),
    chiral1DMeasure_charFun_eq L hΔφ.le, chiral1DMeasure_charFun_eq L hΔφ.le,
    chiralProductCorrelator_apply]; push_cast; ring

private lemma chiral1D_rescaled_exp_aux (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ)
    {u : ℝ} (hu : |u| < (L : ℝ) * Δφ * sStar) :
    rhoStar * Real.exp (u / ((L : ℝ) * Δφ)) ∈ Set.Ioo 0 1 ∧
      (fun h : ℝ ↦ Real.exp (u * (((L : ℝ) * Δφ)⁻¹ * h))) =
        fun h : ℝ ↦ ((rhoStar * Real.exp (u / ((L : ℝ) * Δφ))) / rhoStar) ^ h := by
  have hLΔ : 0 < (L : ℝ) * Δφ := mul_pos (Nat.cast_pos.mpr hL) hΔφ
  have hτ : u / ((L : ℝ) * Δφ) ∈ Set.Ioo (-sStar) sStar := by
    rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos hLΔ, div_lt_iff₀ hLΔ]
    simpa [mul_comm sStar] using hu
  refine ⟨⟨mul_pos rhoStar_pos (Real.exp_pos _), by
    calc rhoStar * Real.exp (u / ((L : ℝ) * Δφ)) < rhoStar * Real.exp sStar :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hτ.2) rhoStar_pos
      _ = 1 := by rw [exp_sStar, mul_inv_cancel₀ rhoStar_ne_zero]⟩, ?_⟩
  ext h; rw [mul_div_cancel_left₀ _ rhoStar_ne_zero, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]; congr 1; field_simp [hLΔ.ne']

/-- Exact 1D moment generating function of `chiral1DRescaledMeasure` for $|u| < L \Delta_\phi s_*$.
-/
theorem chiral1D_rescaled_mgf_eq (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ)
    {u : ℝ} (hu : |u| < (L : ℝ) * Δφ * sStar) :
    (∫ η : ℝ, Real.exp (u * η) ∂(chiral1DRescaledMeasure L hΔφ.le : Measure ℝ)) =
      chiralFactor L Δφ (zOfRho (rhoStar * Real.exp (u / ((L : ℝ) * Δφ)))) /
        chiralFactor L Δφ (1 / 2) := by
  obtain ⟨hr, heq⟩ := chiral1D_rescaled_exp_aux L hL hΔφ hu
  rw [chiral1DRescaledMeasure_toMeasure, integral_map
      (by fun_prop : Continuous fun h : ℝ ↦ ((L : ℝ) * Δφ)⁻¹ * h).measurable.aemeasurable
      (by fun_prop : Continuous fun η : ℝ ↦ Real.exp (u * η)).aestronglyMeasurable,
    show (fun x : ℝ ↦ Real.exp (u * (((L : ℝ) * Δφ)⁻¹ * x))) =
      fun h : ℝ ↦ ((rhoStar * Real.exp (u / ((L : ℝ) * Δφ))) / rhoStar) ^ h from heq]
  exact chiral1DMeasure_integral_radial L hΔφ.le hr

/-- Upper bound on the 1D MGF of `chiral1DRescaledMeasure` via `chiralFactor_trinomial_bounds`. -/
theorem chiral1D_rescaled_mgf_le (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ)
    {u : ℝ} (hu : |u| < (L : ℝ) * Δφ * sStar) :
    let τ := u / ((L : ℝ) * Δφ)
    let r := rhoStar * Real.exp τ
    (∫ η : ℝ, Real.exp (u * η) ∂(chiral1DRescaledMeasure L hΔφ.le : Measure ℝ)) ≤
      (L + 1 : ℝ) ^ 2 * ((1 + zOfRho r ^ (Δφ / 2) + chiOfRho r ^ (Δφ / 2)) /
          (2 + (2 : ℝ) ^ (-(Δφ / 2)))) ^ (2 * L) := by
  intro τ r; obtain ⟨hr, _⟩ := chiral1D_rescaled_exp_aux L hL hΔφ hu
  have hz_r := zOfRho_mem_Ioo hr; have hnum := (chiralFactor_trinomial_bounds L Δφ hz_r).2
  rw [zOfRho_div_one_sub (by linarith [hr.1]) (by linarith [hr.2])] at hnum
  have hden := (chiralFactor_trinomial_bounds L Δφ
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)).1
  rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.one_rpow,
    show (1 / 2 : ℝ) ^ (Δφ / 2) = (2 : ℝ) ^ (-(Δφ / 2)) by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)],
    show 1 + (2 : ℝ) ^ (-(Δφ / 2)) + 1 = 2 + (2 : ℝ) ^ (-(Δφ / 2)) by ring] at hden
  have hB0 : 0 < 2 + (2 : ℝ) ^ (-(Δφ / 2)) := by positivity
  have hB_nn : 0 ≤ 1 + zOfRho r ^ (Δφ / 2) + chiOfRho r ^ (Δφ / 2) :=
    add_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hz_r.1.le _))
      (Real.rpow_nonneg (chiOfRho_pos hr).le _)
  rw [chiral1D_rescaled_mgf_eq L hL hΔφ hu]
  calc chiralFactor L Δφ (zOfRho r) / chiralFactor L Δφ (1 / 2)
      ≤ (1 + zOfRho r ^ (Δφ / 2) + chiOfRho r ^ (Δφ / 2)) ^ (2 * L) /
          (((L + 1 : ℝ) ^ 2)⁻¹ * (2 + (2 : ℝ) ^ (-(Δφ / 2))) ^ (2 * L)) :=
        div_le_div₀ (pow_nonneg hB_nn _) hnum (by positivity) hden
    _ = _ := by rw [div_pow]; field_simp [(by positivity : (L + 1 : ℝ) ^ 2 ≠ 0), hB0.ne']

private lemma chiral1D_chernoff_side (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ)
    {u : ℝ} (a : ℝ) (hu : |u| < (L : ℝ) * Δφ * sStar) (S : Set ℝ) (hS : MeasurableSet S)
    (hmono : ∀ η ∈ S, u * a ≤ u * η) :
    (chiral1DRescaledMeasure L hΔφ.le : Measure ℝ).real S ≤
      (L + 1 : ℝ) ^ 2 * Real.exp (-(u * a)) *
        ((1 + zOfRho (rhoStar * Real.exp (u / ((L : ℝ) * Δφ))) ^ (Δφ / 2) +
          chiOfRho (rhoStar * Real.exp (u / ((L : ℝ) * Δφ))) ^ (Δφ / 2)) /
          (2 + (2 : ℝ) ^ (-(Δφ / 2)))) ^ (2 * L) := by
  obtain ⟨hr, heq⟩ := chiral1D_rescaled_exp_aux L hL hΔφ hu
  have hint : Integrable (fun η : ℝ ↦ Real.exp (u * η))
      (chiral1DRescaledMeasure L hΔφ.le : Measure ℝ) := by
    rw [chiral1DRescaledMeasure_toMeasure, integrable_map_measure
      (by fun_prop : Continuous fun η : ℝ ↦ Real.exp (u * η)).aestronglyMeasurable
      (by fun_prop : Continuous fun h : ℝ ↦ ((L : ℝ) * Δφ)⁻¹ * h).measurable.aemeasurable]
    change Integrable (fun h : ℝ ↦ Real.exp (u * (((L : ℝ) * Δφ)⁻¹ * h))) _
    rw [heq]; exact chiral1DMeasure_integrable_radial L hΔφ.le hr
  have hset := setIntegral_mono_on (integrable_const (Real.exp (u * a))).integrableOn
    hint.integrableOn hS fun η hη ↦ Real.exp_le_exp.mpr (hmono η hη)
  have hle := setIntegral_le_integral (s := S) hint
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hconst : ∫ _ : ℝ in S, Real.exp (u * a) ∂(chiral1DRescaledMeasure L hΔφ.le : Measure ℝ) =
      Real.exp (u * a) * (chiral1DRescaledMeasure L hΔφ.le : Measure ℝ).real S := by
    simp [Measure.real, mul_comm]
  have hmarkov := (hconst ▸ hset.trans hle).trans (chiral1D_rescaled_mgf_le L hL hΔφ hu)
  calc (chiral1DRescaledMeasure L hΔφ.le : Measure ℝ).real S
      = Real.exp (-(u * a)) * (Real.exp (u * a) *
          (chiral1DRescaledMeasure L hΔφ.le : Measure ℝ).real S) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(u * a)) * _ := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le
    _ = _ := by ring

/-- Explicit 1D exponential Chernoff tail bound on $|\eta - 1/\sqrt{2}| \ge \delta$ for any tilt
$\tau \in (0, s_*)$. -/
theorem chiral1D_tail_le_exp (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ)
    {δ τ : ℝ} (hτ : τ ∈ Set.Ioo 0 sStar) :
    let B (t : ℝ) := 1 + zOfRho (rhoStar * Real.exp t) ^ (Δφ / 2) +
      chiOfRho (rhoStar * Real.exp t) ^ (Δφ / 2)
    let B₀ := 2 + (2 : ℝ) ^ (-(Δφ / 2))
    (chiral1DRescaledMeasure L hΔφ.le : Measure ℝ).real {η : ℝ | δ ≤ |η - 1 / Real.sqrt 2|} ≤
      (L + 1 : ℝ) ^ 2 * Real.exp (-((L : ℝ) * Δφ * τ * (1 / Real.sqrt 2 + δ))) *
          (B τ / B₀) ^ (2 * L) +
        (L + 1 : ℝ) ^ 2 * Real.exp ((L : ℝ) * Δφ * τ * (1 / Real.sqrt 2 - δ)) *
          (B (-τ) / B₀) ^ (2 * L) := by
  intro B B₀; have hLΔ : 0 < (L : ℝ) * Δφ := mul_pos (Nat.cast_pos.mpr hL) hΔφ
  have hu1 : |((L : ℝ) * Δφ * τ)| < (L : ℝ) * Δφ * sStar := by
    rw [abs_of_pos (mul_pos hLΔ hτ.1)]; exact mul_lt_mul_of_pos_left hτ.2 hLΔ
  have hu2 : |-((L : ℝ) * Δφ * τ)| < (L : ℝ) * Δφ * sStar := by rwa [abs_neg]
  have ht1 : (L : ℝ) * Δφ * τ / ((L : ℝ) * Δφ) = τ := by field_simp [hLΔ.ne']
  have ht2 : -((L : ℝ) * Δφ * τ) / ((L : ℝ) * Δφ) = -τ := by field_simp [hLΔ.ne']
  have h_right := chiral1D_chernoff_side L hL hΔφ (1 / Real.sqrt 2 + δ) hu1
    {η : ℝ | 1 / Real.sqrt 2 + δ ≤ η} (isClosed_le continuous_const continuous_id).measurableSet
    fun η hη ↦ mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hη) (mul_pos hLΔ hτ.1).le
  have h_left := chiral1D_chernoff_side L hL hΔφ (1 / Real.sqrt 2 - δ) hu2
    {η : ℝ | η ≤ 1 / Real.sqrt 2 - δ} (isClosed_le continuous_id continuous_const).measurableSet
    fun η hη ↦ by
      have hη' : η ≤ 1 / Real.sqrt 2 - δ := Set.mem_ofPred_eq.mp hη
      have hτ_nn : 0 ≤ (L : ℝ) * Δφ * τ := (mul_pos hLΔ hτ.1).le; nlinarith
  simp only [ht1, ht2, neg_mul, neg_neg] at h_right h_left
  have hsub : {η : ℝ | δ ≤ |η - 1 / Real.sqrt 2|} ⊆
      {η : ℝ | 1 / Real.sqrt 2 + δ ≤ η} ∪ {η : ℝ | η ≤ 1 / Real.sqrt 2 - δ} := fun η hη ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hη ⊢
    rcases le_abs.mp hη with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add h_right h_left)

end Papers.arxiv_2603_28853
