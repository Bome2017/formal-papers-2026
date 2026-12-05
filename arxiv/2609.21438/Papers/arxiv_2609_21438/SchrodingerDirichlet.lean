module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_21438.EnergyFunctional
public import Papers.arxiv_2609_21438.HarmonicAnalysis

import all Papers.arxiv_2609_21438.FockSpace
import all Papers.arxiv_2609_21438.GenBosonTransform
import all Papers.arxiv_2609_21438.HarmonicAnalysis

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Schrödinger--Dirichlet Equation, Fourier-Dual Identities, Lemma 3, and Corollary 1

This module formalizes the core pure-state theory of Sections 4.1 and 4.3 of J. Fransson and
A. P. Sowa: the Dirichlet convolution bridge, Fourier-dual multiplication and Wiener--Hopf--Toeplitz
identities, the bounded
fixed-particle cubic nonlinearity, **Lemma 3**, **Corollary 1**, and the
coordinate, operator, and Fourier-dual forms of the pure-state Schrödinger--Dirichlet equation.

## Main declarations

- `dirichletProd_eq_dirichletConvSeq`, `fourierCoeff_fockToL2_pnat`, `fourierCoeff_fockToL2_mul`,
  `fourierCoeff_star_fockToL2_mul`, `fourierCoeff_cubic_fockToL2`, `memLp_fockToL2_of_finsupp`:
  Dirichlet convolution bridge and Fourier-dual identities.
- `symMulCLM`, `cubicNonlinParticle`, `cubicNonlinFock`, `cubicNonlinFock_apply`,
  `inner_cubicNonlinFock`, `norm_cubicNonlinFock_le`: bounded fixed-particle cubic nonlinearity via
  Lemma 4 and Hilbert-space adjoints.
- `particleHardySubspace`, `lemma_part_num_mul`, `lemma_part_num_mul_fourier`,
  `lemma_part_num_adj_of_le`, `lemma_part_num_adj_of_lt`, `lemma_part_num_adj`,
  `lemma_part_num_adj_fourier`, `corollary_cubic_preserves_particleSubspace`,
  `corollary_cubic_preserves_particleHardySubspace`: **Lemma 3** and **Corollary 1**.
- `SatisfiesPureSDE`, `SatisfiesOperatorSDE`, `SatisfiesFourierSDE`,
  `satisfiesOperatorSDE_iff_pureSDE`, `satisfiesFourierSDE_iff_operatorSDE`: equivalence of
  coordinate, operator, and Fourier-dual SDE formulations.

## Source correspondence

Formalizes Sections 4.1 and 4.3 of J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum
Markov Processes*, `arXiv:2609.21438v1`.

## Formalization Notes

Fréchet derivatives, conservation laws, two-site ODE reductions, and **Erratum 4a**
(`\label{Energy}`, line 918) are formalized in `StationarySolutions.lean`.
-/

public section

namespace Papers.arxiv_2609_21438

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real Topology

/-! ### Section 1: Convolution Bridge, Fourier-Dual Identities, and Bundled Cubic Operator -/

/-- Exact agreement between `dirichletProd` and `dirichletConvSeq`. -/
theorem dirichletProd_eq_dirichletConvSeq (x y : ℕ+ → ℂ) :
    dirichletProd x y = dirichletConvSeq x y := by
  ext n; rw [dirichletProd_comm, dirichletProd_def, dirichletConvSeq_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs
  · exact mul_comm _ _
  · rfl

@[simp]
theorem fourierCoeff_fockToL2_pnat (x : FockSpace) (n : ℕ+) :
    PontryaginDual.fourierCoeff (fockToL2 x : InfiniteTorus → ℂ) (pnatChar n) = x n := by
  rw [← fockToHardy_apply_coe x, ← fockToHardy_symm_apply, LinearIsometryEquiv.symm_apply_apply]

theorem fourierCoeff_fockToL2_of_not_mem (x : FockSpace) {w : PosRat}
    (hw : w ∉ Set.range pnatToPosRat) :
    PontryaginDual.fourierCoeff (fockToL2 x : InfiniteTorus → ℂ) (ratChar w) = 0 :=
  (mem_hardySubspace_iff _).mp (fockToL2_mem_hardySubspace x) w hw

private noncomputable def starLp (F : MeasureTheory.Lp ℂ 2 haarTorus) :
    MeasureTheory.Lp ℂ 2 haarTorus :=
  ((Lp.memLp F).norm.mono'
    (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F))
    (Eventually.of_forall fun z ↦ by simp)).toLp (fun z ↦ star ((F : InfiniteTorus → ℂ) z))

private lemma coeFn_starLp (F : MeasureTheory.Lp ℂ 2 haarTorus) :
    (starLp F : InfiniteTorus → ℂ) =ᵐ[haarTorus] fun z ↦ star ((F : InfiniteTorus → ℂ) z) :=
  MemLp.coeFn_toLp _

private lemma fourierCoeff_starLp (F : MeasureTheory.Lp ℂ 2 haarTorus) (w : PosRat) :
    PontryaginDual.fourierCoeff (starLp F : InfiniteTorus → ℂ) (ratChar w) =
      star (PontryaginDual.fourierCoeff F (ratChar w⁻¹)) := by
  rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def, Complex.star_def,
    ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_starLp F] with z hz
  rw [hz, ratChar_inv, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, Complex.star_def,
    map_mul, starRingEnd_self_apply]

/-- **Fourier multiplication identity**: for any `y, x : FockSpace`, the
$\mathbb{N}^+$-Fourier coefficients of $\Phi \Psi = \mathcal{F}(y)\mathcal{F}(x)$ equal the
Dirichlet product $y \odot x = Y x$. -/
theorem fourierCoeff_fockToL2_mul (y x : FockSpace) (n : ℕ+) :
    PontryaginDual.fourierCoeff
        (fun z ↦ (fockToL2 y : InfiniteTorus → ℂ) z * (fockToL2 x : InfiniteTorus → ℂ) z)
        (pnatChar n) =
      dirichletProd y x n := by
  rw [fourierCoeff_mul_of_mem_hardySubspace (fockToL2_mem_hardySubspace y)
      (fockToL2_mem_hardySubspace x), ← dirichletProd_eq_dirichletConvSeq]
  congr 1 <;> ext m <;> exact fourierCoeff_fockToL2_pnat _ m

/-- Off-$\mathbb{N}^+$ Fourier coefficients of $\Phi \Psi$ vanish. -/
theorem fourierCoeff_fockToL2_mul_of_not_mem (y x : FockSpace) {w : PosRat}
    (hw : w ∉ Set.range pnatToPosRat) :
    PontryaginDual.fourierCoeff
        (fun z ↦ (fockToL2 y : InfiniteTorus → ℂ) z * (fockToL2 x : InfiniteTorus → ℂ) z)
        (ratChar w) = 0 :=
  fourierCoeff_mul_of_mem_hardySubspace_not_mem (fockToL2_mem_hardySubspace y)
    (fockToL2_mem_hardySubspace x) hw

/-- **Fourier adjoint-multiplication identity**: for any `y, x : FockSpace`,
the $\mathbb{N}^+$-Fourier coefficients of $\Phi^* \Psi$ equal $(\mathcal{B}_y x)_n =
(Y^\dagger x)_n$. -/
theorem fourierCoeff_star_fockToL2_mul (y x : FockSpace) (n : ℕ+) :
    PontryaginDual.fourierCoeff
        (fun z ↦ star ((fockToL2 y : InfiniteTorus → ℂ) z) * (fockToL2 x : InfiniteTorus → ℂ) z)
        (pnatChar n) =
      dirichletAdjMul y x n := by
  have hEq : PontryaginDual.fourierCoeff
      (fun z ↦ star ((fockToL2 y : InfiniteTorus → ℂ) z) * (fockToL2 x : InfiniteTorus → ℂ) z)
      (pnatChar n) =
      PontryaginDual.fourierCoeff
        (fun z ↦ (starLp (fockToL2 y) : InfiniteTorus → ℂ) z *
          (fockToL2 x : InfiniteTorus → ℂ) z) (ratChar (pnatToPosRat n)) := by
    rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def, pnatChar_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_starLp (fockToL2 y)] with z hz
    rw [hz]
  rw [hEq, fourierCoeff_mul_eq_tsum, dirichletAdjMul_def]
  let emb : ℕ+ → PosRat := fun r ↦ pnatToPosRat (r * n)
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    mul_right_cancel (pnatToPosRat_injective h)
  have htsum := hemb_inj.tsum_eq
    (f := fun u : PosRat ↦
      PontryaginDual.fourierCoeff (starLp (fockToL2 y)) (ratChar (pnatToPosRat n * u⁻¹)) *
        PontryaginDual.fourierCoeff (fockToL2 x) (ratChar u))
    (fun u hu ↦ by
      by_cases huN : u ∈ Set.range pnatToPosRat
      · rcases huN with ⟨m, rfl⟩
        by_cases hrN : pnatToPosRat m * (pnatToPosRat n)⁻¹ ∈ Set.range pnatToPosRat
        · rcases hrN with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          change pnatToPosRat (r * n) = pnatToPosRat m
          rw [map_mul, hr, inv_mul_cancel_right]
        · exfalso; apply hu; dsimp only
          rw [fourierCoeff_starLp, mul_inv_rev, inv_inv,
            fourierCoeff_fockToL2_of_not_mem y hrN, star_zero, zero_mul]
      · exfalso; apply hu; dsimp only
        rw [fourierCoeff_fockToL2_of_not_mem x huN, mul_zero])
  rw [← htsum]
  refine tsum_congr fun r ↦ ?_
  have hinv : (pnatToPosRat n * (emb r)⁻¹)⁻¹ = pnatToPosRat r := by
    change (pnatToPosRat n * (pnatToPosRat (r * n))⁻¹)⁻¹ = pnatToPosRat r
    rw [mul_inv_rev, inv_inv, map_mul, mul_inv_cancel_right]
  rw [fourierCoeff_starLp, hinv, show ratChar (pnatToPosRat r) = pnatChar r from rfl,
    fourierCoeff_fockToL2_pnat, show ratChar (emb r) = pnatChar (r * n) from rfl,
    fourierCoeff_fockToL2_pnat]

/-- **Wiener--Hopf--Toeplitz projection of $\Phi^* \Psi$**: whenever
$H \in L^2(\mathbb{T}^\omega)$ agrees a.e. with $\Phi^* \Psi$, the $\mathbb{N}^+$-Fourier
coefficients of $P_+(H)$ equal $Y^\dagger x$. -/
theorem fourierCoeff_hardyProj_star_fockToL2_mul (y x : FockSpace)
    (H : MeasureTheory.Lp ℂ 2 haarTorus)
    (hH : (H : InfiniteTorus → ℂ) =ᵐ[haarTorus]
      fun z ↦ star ((fockToL2 y : InfiniteTorus → ℂ) z) * (fockToL2 x : InfiniteTorus → ℂ) z)
    (n : ℕ+) :
    PontryaginDual.fourierCoeff (hardyProj H : InfiniteTorus → ℂ) (pnatChar n) =
      dirichletAdjMul y x n := by
  rw [fourierCoeff_hardyProj_pnat, ← fourierCoeff_star_fockToL2_mul y x n,
    PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [hH] with z hz
  rw [hz]

/-- Every finitely supported state has a continuous Fourier transform, hence belongs to
$L^p(\mathbb{T}^\omega)$ for all $p \in [0, \infty]$. -/
theorem memLp_fockToL2_of_finsupp (f : FinsuppState) (p : ℝ≥0∞) :
    MemLp (fockToL2 (finsuppToFock f) : InfiniteTorus → ℂ) p haarTorus := by
  have hsum : finsuppToFock f = ∑ n ∈ f.support, f n • ket n := by
    conv_lhs => rw [← Finsupp.sum_single f]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ finsuppToFock_single n (f n)
  have hl2 : fockToL2 (finsuppToFock f) =
      ∑ n ∈ f.support, f n • PontryaginDual.toLp (pnatChar n) := by
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [map_smul, ket_def, fockToL2_single]
  have hae_fin : ∀ s : Finset ℕ+,
      ((∑ n ∈ s, f n • PontryaginDual.toLp (pnatChar n) :
          MeasureTheory.Lp ℂ 2 haarTorus) : InfiniteTorus → ℂ) =ᵐ[haarTorus]
        ((∑ n ∈ s, f n • PontryaginDual.toContinuousMap (pnatChar n) :
          C(InfiniteTorus, ℂ)) : InfiniteTorus → ℂ) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 haarTorus] with z hz
      exact hz
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a • PontryaginDual.toLp (pnatChar a))
          (∑ n ∈ s, f n • PontryaginDual.toLp (pnatChar n)),
        Lp.coeFn_smul (f a) (PontryaginDual.toLp (pnatChar a)),
        PontryaginDual.coeFn_toLp (pnatChar a), ih] with z hadd hsmul hchar hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hchar, hih]
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
        PontryaginDual.toContinuousMap_apply]
  let g : C(InfiniteTorus, ℂ) :=
    ∑ n ∈ f.support, f n • PontryaginDual.toContinuousMap (pnatChar n)
  have hmem_g : MemLp (g : InfiniteTorus → ℂ) p haarTorus :=
    Continuous.memLp_of_hasCompactSupport g.continuous (HasCompactSupport.of_compactSpace _)
  rw [hl2]
  exact hmem_g.ae_eq (hae_fin f.support).symm

private lemma memLp_four_of_memLp_two_cubic {F : MeasureTheory.Lp ℂ 2 haarTorus}
    (hH : MemLp (fun z ↦ ((‖(F : InfiniteTorus → ℂ) z‖ ^ 2 : ℝ) : ℂ) *
      (F : InfiniteTorus → ℂ) z) 2 haarTorus) :
    MemLp (F : InfiniteTorus → ℂ) 4 haarTorus := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable F)]
  have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hH.aestronglyMeasurable).mp hH.eLpNorm_lt_top
  have hle : ∀ z : InfiniteTorus,
      ‖(F : InfiniteTorus → ℂ) z‖ₑ ^ (4 : ℝ) ≤
        1 + ‖((‖(F : InfiniteTorus → ℂ) z‖ ^ 2 : ℝ) : ℂ) *
          (F : InfiniteTorus → ℂ) z‖ₑ ^ (2 : ℝ) := fun z ↦ by
    have hnorm : ‖((‖(F : InfiniteTorus → ℂ) z‖ ^ 2 : ℝ) : ℂ) * (F : InfiniteTorus → ℂ) z‖ =
        ‖(F : InfiniteTorus → ℂ) z‖ ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; ring
    rw [← ofReal_norm, ← ofReal_norm, hnorm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hr : 0 ≤ ‖(F : InfiniteTorus → ℂ) z‖ := norm_nonneg _
    have h4 : ‖(F : InfiniteTorus → ℂ) z‖ ^ (4 : ℝ) = ‖(F : InfiniteTorus → ℂ) z‖ ^ 4 := by
      exact_mod_cast Real.rpow_natCast ‖(F : InfiniteTorus → ℂ) z‖ 4
    have h6 : (‖(F : InfiniteTorus → ℂ) z‖ ^ 3) ^ (2 : ℝ) = ‖(F : InfiniteTorus → ℂ) z‖ ^ 6 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [h4, h6]
    by_cases h1 : ‖(F : InfiniteTorus → ℂ) z‖ ≤ 1
    · have : ‖(F : InfiniteTorus → ℂ) z‖ ^ 4 ≤ 1 := pow_le_one₀ hr h1
      linarith [pow_nonneg hr 6]
    · push Not at h1
      have hsq : 1 ≤ ‖(F : InfiniteTorus → ℂ) z‖ ^ 2 := by nlinarith
      have : ‖(F : InfiniteTorus → ℂ) z‖ ^ 4 ≤ ‖(F : InfiniteTorus → ℂ) z‖ ^ 6 := by
        calc ‖(F : InfiniteTorus → ℂ) z‖ ^ 4 = ‖(F : InfiniteTorus → ℂ) z‖ ^ 4 * 1 := by ring
          _ ≤ ‖(F : InfiniteTorus → ℂ) z‖ ^ 4 * ‖(F : InfiniteTorus → ℂ) z‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (pow_nonneg hr 4)
          _ = ‖(F : InfiniteTorus → ℂ) z‖ ^ 6 := by ring
      linarith
  have hint : ∫⁻ z, ‖(F : InfiniteTorus → ℂ) z‖ₑ ^ (4 : ℝ) ∂haarTorus ≤
      ∫⁻ z, (1 + ‖((‖(F : InfiniteTorus → ℂ) z‖ ^ 2 : ℝ) : ℂ) *
        (F : InfiniteTorus → ℂ) z‖ₑ ^ (2 : ℝ)) ∂haarTorus := lintegral_mono hle
  refine lt_of_le_of_lt hint ?_
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul, haarTorus_univ]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, by simpa using h2⟩

/-- **Fourier-dual cubic identity**: if
$|\Psi|^2 \Psi \in L^2(\mathbb{T}^\omega)$ where $\Psi = \mathcal{F}(x)$, then the
$\mathbb{N}^+$-Fourier coefficients of $P_+(|\Psi|^2 \Psi)$ equal
$(X^\dagger X x)_n = (\mathcal{B}_x \mathcal{B}_x^\dagger x)_n$. -/
theorem fourierCoeff_cubic_fockToL2 (x : FockSpace) (H : MeasureTheory.Lp ℂ 2 haarTorus)
    (hH : (H : InfiniteTorus → ℂ) =ᵐ[haarTorus]
      fun z ↦ ((‖(fockToL2 x : InfiniteTorus → ℂ) z‖ ^ 2 : ℝ) : ℂ) *
        (fockToL2 x : InfiniteTorus → ℂ) z)
    (n : ℕ+) :
    PontryaginDual.fourierCoeff (hardyProj H : InfiniteTorus → ℂ) (pnatChar n) =
      cubicNonlinSeq x n := by
  have hmemH : MemLp (fun z ↦ ((‖(fockToL2 x : InfiniteTorus → ℂ) z‖ ^ 2 : ℝ) : ℂ) *
      (fockToL2 x : InfiniteTorus → ℂ) z) 2 haarTorus := (Lp.memLp H).ae_eq hH
  have h4 := memLp_four_of_memLp_two_cubic hmemH
  obtain ⟨Ψ2, hΨ2_ae, hΨ2_hardy, hΨ2_fc⟩ :=
    mem_hardySubspace_mul_of_memLp4 (fockToL2_mem_hardySubspace x) (fockToL2_mem_hardySubspace x)
      h4 h4
  let y : FockSpace := fockToHardy.symm ⟨Ψ2, hΨ2_hardy⟩
  have hy_l2 : fockToL2 y = Ψ2 := by
    rw [← fockToHardy_apply_coe y]
    exact congrArg Subtype.val (fockToHardy.apply_symm_apply ⟨Ψ2, hΨ2_hardy⟩)
  have hy_eq : ∀ m : ℕ+, y m = dirichletProd x x m := fun m ↦ by
    rw [fockToHardy_symm_apply, hΨ2_fc m, ← dirichletProd_eq_dirichletConvSeq]
    congr 1 <;> ext k <;> exact fourierCoeff_fockToL2_pnat x k
  have hH' : (H : InfiniteTorus → ℂ) =ᵐ[haarTorus]
      fun z ↦ star ((fockToL2 x : InfiniteTorus → ℂ) z) * (fockToL2 y : InfiniteTorus → ℂ) z := by
    rw [hy_l2]
    filter_upwards [hH, hΨ2_ae] with z hz1 hz2
    rw [hz1, hz2, ← mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [fourierCoeff_hardyProj_star_fockToL2_mul x y H hH' n, cubicNonlinSeq_def,
    dirichletAdjMul_def, dirichletAdjMul_def]
  exact tsum_congr fun r ↦ by rw [hy_eq]

private lemma symMulFock_smul_left {N : ℕ} (c : ℂ) {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    symMulFock ((particleSubspace N).smul_mem c hψ) hφ = c • symMulFock hψ hφ := by
  ext m
  simp only [symMulFock_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    dirichletProd_eq_tsum_fiber, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ mul_assoc c _ _

/-- For fixed $\psi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$, the bounded symmetric multiplication
operator $h \mapsto h \odot \psi$ from $\mathbb{H}_{\mathrm{SP}}^{\odot N}$ into `FockSpace`. -/
noncomputable def symMulCLM {N : ℕ} (ψ : particleSubspace N) :
    particleSubspace N →L[ℂ] FockSpace :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ symMulFock h.2 ψ.2
      map_add' := fun h₁ h₂ ↦ symMulFock_add_left h₁.2 h₂.2 ψ.2
      map_smul' := fun c h ↦ symMulFock_smul_left c h.2 ψ.2 }
    (Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖)
    (fun h ↦ by
      change ‖symMulFock h.2 ψ.2‖ ≤ Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ * ‖h‖
      have hsq := norm_symMulFock_sq_le h.2 ψ.2
      have hC : 0 ≤ (Nat.choose (2 * N) N : ℝ) := Nat.cast_nonneg _
      have hrhs : (Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ * ‖h‖) ^ 2 =
          (Nat.choose (2 * N) N : ℝ) * ‖h.1‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
        change (Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ.1‖ * ‖h.1‖) ^ 2 = _
        rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
      have hnn : 0 ≤ Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ * ‖h‖ := by positivity
      nlinarith [norm_nonneg (symMulFock h.2 ψ.2)])

@[simp]
theorem symMulCLM_apply {N : ℕ} (ψ h : particleSubspace N) :
    symMulCLM ψ h = symMulFock h.2 ψ.2 := by
  rfl

theorem norm_symMulCLM_le {N : ℕ} (ψ : particleSubspace N) :
    ‖symMulCLM ψ‖ ≤ Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Bundled fixed-particle cubic nonlinearity
$\mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$,
constructed as the Hilbert-space adjoint of `symMulCLM ψ` applied to $\psi \odot \psi$. -/
noncomputable def cubicNonlinParticle {N : ℕ} (ψ : particleSubspace N) : particleSubspace N :=
  let _ : CompleteSpace (particleSubspace N) := completeSpace_particleSubspace N
  (symMulCLM ψ).adjoint (symMulFock ψ.2 ψ.2)

/-- Bundled `FockSpace` cubic nonlinearity $\mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi$ for
$\psi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
noncomputable def cubicNonlinFock {N : ℕ} (ψ : particleSubspace N) : FockSpace :=
  (cubicNonlinParticle ψ).1

/-- Inner-product adjoint identity
$\langle h, \mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi \rangle =
\langle h \odot \psi, \psi \odot \psi \rangle$ for $h, \psi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$.
-/
theorem inner_cubicNonlinFock {N : ℕ} (ψ h : particleSubspace N) :
    ⟪h.1, cubicNonlinFock ψ⟫_ℂ = ⟪symMulFock h.2 ψ.2, symMulFock ψ.2 ψ.2⟫_ℂ := by
  let _ : CompleteSpace (particleSubspace N) := completeSpace_particleSubspace N
  change ⟪h, (symMulCLM ψ).adjoint (symMulFock ψ.2 ψ.2)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, symMulCLM_apply]

/-- Coordinate evaluation: `cubicNonlinFock ψ` agrees pointwise with `cubicNonlinSeq ψ.1`. -/
@[simp]
theorem cubicNonlinFock_apply {N : ℕ} (ψ : particleSubspace N) (n : ℕ+) :
    cubicNonlinFock ψ n = cubicNonlinSeq ψ.1 n := by
  by_cases hn : omegaTotal n = N
  · let kn : particleSubspace N := ⟨ket n, (ket_mem_particleSubspace_iff n N).mpr hn⟩
    have hmul : symMulFock kn.2 ψ.2 = genCreate n ψ.1 := by
      ext m
      rw [symMulFock_apply, dirichletProd_eq_tsum_genCreate_apply, tsum_eq_single n]
      · simp [kn]
      · intro a ha; simp [kn, ha]
    rw [← inner_ket_left n (cubicNonlinFock ψ), show ket n = kn.1 from rfl,
      inner_cubicNonlinFock ψ kn, hmul, ← genAnnih_adjoint n,
      ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, cubicNonlinSeq_def,
      dirichletAdjMul_def]
    refine tsum_congr fun r ↦ ?_
    rw [RCLike.inner_apply, mul_comm, genAnnih_apply, symMulFock_apply, mul_comm r n]
    rfl
  · change (cubicNonlinParticle ψ).1 n = cubicNonlinSeq ψ.1 n
    rw [(mem_particleSubspace_iff N _).mp (cubicNonlinParticle ψ).2 n hn,
      cubicNonlinSeq_mem_particleSubspace ψ.2 hn]

/-- Sharp cubic norm bound on $\mathbb{H}_{\mathrm{SP}}^{\odot N}$ from Lemma 4:
$\|\mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi\| \le \binom{2N}{N} \|\psi\|^3$. -/
theorem norm_cubicNonlinFock_le {N : ℕ} (ψ : particleSubspace N) :
    ‖cubicNonlinFock ψ‖ ≤ (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ ^ 3 := by
  let _ : CompleteSpace (particleSubspace N) := completeSpace_particleSubspace N
  have hadj : ‖(symMulCLM ψ).adjoint‖ = ‖symMulCLM ψ‖ :=
    LinearIsometryEquiv.norm_map _ (symMulCLM ψ)
  have h1 : ‖cubicNonlinFock ψ‖ ≤ ‖(symMulCLM ψ).adjoint‖ * ‖symMulFock ψ.2 ψ.2‖ := by
    change ‖(symMulCLM ψ).adjoint (symMulFock ψ.2 ψ.2)‖ ≤ _
    exact ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖symMulCLM ψ‖ ≤ Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ := norm_symMulCLM_le ψ
  have h3 : ‖symMulFock ψ.2 ψ.2‖ ≤ Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ ^ 2 := by
    have hsq := norm_symMulFock_sq_le ψ.2 ψ.2
    have hC : 0 ≤ (Nat.choose (2 * N) N : ℝ) := Nat.cast_nonneg _
    have hrhs : (Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ ^ 2) ^ 2 =
        (Nat.choose (2 * N) N : ℝ) * ‖ψ.1‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
      change (Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ.1‖ ^ 2) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt hC]; ring
    have hnn : 0 ≤ Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ ^ 2 := by positivity
    nlinarith [norm_nonneg (symMulFock ψ.2 ψ.2)]
  calc ‖cubicNonlinFock ψ‖
      ≤ ‖symMulCLM ψ‖ * ‖symMulFock ψ.2 ψ.2‖ := by rwa [hadj] at h1
    _ ≤ (Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖) *
          (Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ ^ 2) :=
        mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
    _ = (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ ^ 3 := by
        have hsq : Real.sqrt (Nat.choose (2 * N) N : ℝ) *
            Real.sqrt (Nat.choose (2 * N) N : ℝ) = (Nat.choose (2 * N) N : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc (Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖) *
              (Real.sqrt (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ ^ 2)
            = (Real.sqrt (Nat.choose (2 * N) N : ℝ) *
                Real.sqrt (Nat.choose (2 * N) N : ℝ)) * ‖ψ‖ ^ 3 := by ring
          _ = (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ ^ 3 := by rw [hsq]

/-! ### Section 2: Lemma 3 and Corollary 1 -/

/-- The Fourier-dual $k$-particle subspace $\mathbb{H}^{\odot k} \subset H^2(\mathbb{T}^\omega)$. -/
noncomputable def particleHardySubspace (k : ℕ) : Submodule ℂ (MeasureTheory.Lp ℂ 2 haarTorus) :=
  (particleSubspace k).map fockToL2.toLinearMap

theorem mem_particleHardySubspace_iff (k : ℕ) (F : MeasureTheory.Lp ℂ 2 haarTorus) :
    F ∈ particleHardySubspace k ↔
      F ∈ hardySubspace ∧ ∀ n : ℕ+, omegaTotal n ≠ k →
        PontryaginDual.fourierCoeff (F : InfiniteTorus → ℂ) (pnatChar n) = 0 := by
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨fockToL2_mem_hardySubspace ψ, fun n hn ↦ ?_⟩
    change PontryaginDual.fourierCoeff (fockToL2 ψ : InfiniteTorus → ℂ) (pnatChar n) = 0
    rw [fourierCoeff_fockToL2_pnat, (mem_particleSubspace_iff k ψ).mp hψ n hn]
  · rintro ⟨hF, hcoeff⟩
    refine ⟨fockToHardy.symm ⟨F, hF⟩, (mem_particleSubspace_iff k _).mpr fun n hn ↦ ?_, ?_⟩
    · rw [fockToHardy_symm_apply]; exact hcoeff n hn
    · change fockToL2 (fockToHardy.symm ⟨F, hF⟩) = F
      rw [← fockToHardy_apply_coe]
      exact congrArg Subtype.val (fockToHardy.apply_symm_apply ⟨F, hF⟩)

/-- **Lemma 3 (Part 1, sequence form)**: if $y \in \mathbb{H}^{\odot k}$
and $x \in \mathbb{H}^{\odot l}$, then $y \odot x$ is supported on $\Omega(n) = k + l$. -/
theorem lemma_part_num_mul {k l : ℕ} {y x : FockSpace}
    (hy : y ∈ particleSubspace k) (hx : x ∈ particleSubspace l) {n : ℕ+}
    (hn : omegaTotal n ≠ k + l) : dirichletProd y x n = 0 := by
  rw [dirichletProd_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  split_ifs with hpos
  · let a : ℕ+ := ⟨d, hpos.1⟩
    let b : ℕ+ := ⟨(n : ℕ) / d, hpos.2⟩
    have hmul : a * b = n := PNat.eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
    have hom : omegaTotal a + omegaTotal b = omegaTotal n := by rw [← omegaTotal_mul, hmul]
    change y a * x b = 0
    by_cases ha : omegaTotal a = k
    · rw [(mem_particleSubspace_iff l x).mp hx b (by omega), mul_zero]
    · rw [(mem_particleSubspace_iff k y).mp hy a ha, zero_mul]
  · rfl

/-- **Lemma 3 (Part 1, Fourier form)**: if $\Phi = \mathcal{F}(y) \in
\mathbb{H}^{\odot k}$, $\Psi = \mathcal{F}(x) \in \mathbb{H}^{\odot l}$, and $M \in L^2$ agrees
a.e. with $\Phi \Psi$, then $M \in \mathbb{H}^{\odot (k+l)}$. -/
theorem lemma_part_num_mul_fourier {k l : ℕ} {y x : FockSpace}
    (hy : y ∈ particleSubspace k) (hx : x ∈ particleSubspace l)
    (M : MeasureTheory.Lp ℂ 2 haarTorus)
    (hM : (M : InfiniteTorus → ℂ) =ᵐ[haarTorus]
      fun z ↦ (fockToL2 y : InfiniteTorus → ℂ) z * (fockToL2 x : InfiniteTorus → ℂ) z) :
    M ∈ particleHardySubspace (k + l) := by
  have hfc : ∀ χ : PontryaginDual InfiniteTorus,
      PontryaginDual.fourierCoeff (M : InfiniteTorus → ℂ) χ =
        PontryaginDual.fourierCoeff
          (fun z ↦ (fockToL2 y : InfiniteTorus → ℂ) z * (fockToL2 x : InfiniteTorus → ℂ) z) χ :=
    fun χ ↦ by
      rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def]
      refine integral_congr_ae ?_; filter_upwards [hM] with z hz; rw [hz]
  rw [mem_particleHardySubspace_iff]
  refine ⟨(mem_hardySubspace_iff M).mpr fun w hw ↦
      (hfc _).trans (fourierCoeff_fockToL2_mul_of_not_mem y x hw), fun n hn ↦ ?_⟩
  rw [hfc, fourierCoeff_fockToL2_mul, lemma_part_num_mul hy hx hn]

/-- **Lemma 3 (Part 2, $k \le l$)**: if $y \in \mathbb{H}^{\odot k}$,
$x \in \mathbb{H}^{\odot l}$, and $k \le l$, then $\mathcal{B}_y x$ is supported on
$\Omega(n) = l - k$. -/
theorem lemma_part_num_adj_of_le {k l : ℕ} (hkl : k ≤ l) {y x : FockSpace}
    (hy : y ∈ particleSubspace k) (hx : x ∈ particleSubspace l) {n : ℕ+}
    (hn : omegaTotal n ≠ l - k) : dirichletAdjMul y x n = 0 := by
  rw [dirichletAdjMul_def]
  refine (tsum_congr fun r ↦ ?_).trans tsum_zero
  by_cases hr : omegaTotal r = k
  · have hne : omegaTotal (r * n) ≠ l := by rw [omegaTotal_mul, hr]; omega
    rw [(mem_particleSubspace_iff l x).mp hx (r * n) hne, mul_zero]
  · rw [(mem_particleSubspace_iff k y).mp hy r hr, star_zero, zero_mul]

/-- **Lemma 3 (Part 2, $l < k$)**: if $y \in \mathbb{H}^{\odot k}$,
$x \in \mathbb{H}^{\odot l}$, and $l < k$, then $\mathcal{B}_y x = 0$ identically. -/
theorem lemma_part_num_adj_of_lt {k l : ℕ} (hlk : l < k) {y x : FockSpace}
    (hy : y ∈ particleSubspace k) (hx : x ∈ particleSubspace l) (n : ℕ+) :
    dirichletAdjMul y x n = 0 := by
  rw [dirichletAdjMul_def]
  refine (tsum_congr fun r ↦ ?_).trans tsum_zero
  by_cases hr : omegaTotal r = k
  · have hne : omegaTotal (r * n) ≠ l := by rw [omegaTotal_mul, hr]; omega
    rw [(mem_particleSubspace_iff l x).mp hx (r * n) hne, mul_zero]
  · rw [(mem_particleSubspace_iff k y).mp hy r hr, star_zero, zero_mul]

/-- **Lemma 3 (Part 2, unified)**: for all $k, l \in \mathbb{N}$,
$\mathcal{B}_y x$ vanishes off $\Omega(n) = l - k$. -/
theorem lemma_part_num_adj {k l : ℕ} {y x : FockSpace}
    (hy : y ∈ particleSubspace k) (hx : x ∈ particleSubspace l) {n : ℕ+}
    (hn : omegaTotal n ≠ l - k) : dirichletAdjMul y x n = 0 := by
  by_cases hkl : k ≤ l
  · exact lemma_part_num_adj_of_le hkl hy hx hn
  · exact lemma_part_num_adj_of_lt (Nat.lt_of_not_ge hkl) hy hx n

/-- **Lemma 3 (Part 2, Fourier form)**: if $H \in L^2$ agrees a.e. with
$\Phi^* \Psi$ where $\Phi \in \mathbb{H}^{\odot k}$ and $\Psi \in \mathbb{H}^{\odot l}$, then
$P_+(H) \in \mathbb{H}^{\odot (l - k)}$ (and $P_+(H) = 0$ when $l < k$). -/
theorem lemma_part_num_adj_fourier {k l : ℕ} {y x : FockSpace}
    (hy : y ∈ particleSubspace k) (hx : x ∈ particleSubspace l)
    (H : MeasureTheory.Lp ℂ 2 haarTorus)
    (hH : (H : InfiniteTorus → ℂ) =ᵐ[haarTorus]
      fun z ↦ star ((fockToL2 y : InfiniteTorus → ℂ) z) * (fockToL2 x : InfiniteTorus → ℂ) z) :
    hardyProj H ∈ particleHardySubspace (l - k) ∧ (l < k → hardyProj H = 0) := by
  refine ⟨(mem_particleHardySubspace_iff (l - k) _).mpr ⟨hardyProj_mem H, fun n hn ↦ ?_⟩,
    fun hlk ↦ ?_⟩
  · rw [fourierCoeff_hardyProj_star_fockToL2_mul y x H hH n]
    exact lemma_part_num_adj hy hx hn
  · apply fourierTransform.symm.injective; ext w
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, fourierTransform_symm_apply]
    by_cases hw : w ∈ Set.range pnatToPosRat
    · rcases hw with ⟨n, rfl⟩
      rw [show ratChar (pnatToPosRat n) = pnatChar n from rfl]
      exact (fourierCoeff_hardyProj_star_fockToL2_mul y x H hH n).trans
        (lemma_part_num_adj_of_lt hlk hy hx n)
    · exact fourierCoeff_hardyProj_of_not_mem H hw

/-- **Corollary 1 (Fock-space form)**: if $\psi \in \mathbb{H}_{\mathrm{SP}}^{\odot k}$, then
$\mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi \in \mathbb{H}_{\mathrm{SP}}^{\odot k}$. -/
theorem corollary_cubic_preserves_particleSubspace {k : ℕ} (ψ : particleSubspace k) :
    cubicNonlinFock ψ ∈ particleSubspace k :=
  (cubicNonlinParticle ψ).2

/-- **Corollary 1 (Fourier/Hardy-space form)**: if $\psi \in \mathbb{H}_{\mathrm{SP}}^{\odot k}$
and $H \in L^2(\mathbb{T}^\omega)$ agrees a.e. with $|\Psi|^2 \Psi$ ($\Psi = \mathcal{F}(\psi)$),
then $P_+(H) = \mathcal{F}(\mathcal{B}_\psi \mathcal{B}_\psi^\dagger \psi) \in
\mathbb{H}^{\odot k}$. -/
theorem corollary_cubic_preserves_particleHardySubspace {k : ℕ} (ψ : particleSubspace k)
    (H : MeasureTheory.Lp ℂ 2 haarTorus)
    (hH : (H : InfiniteTorus → ℂ) =ᵐ[haarTorus]
      fun z ↦ ((‖(fockToL2 ψ.1 : InfiniteTorus → ℂ) z‖ ^ 2 : ℝ) : ℂ) *
        (fockToL2 ψ.1 : InfiniteTorus → ℂ) z) :
    hardyProj H = fockToL2 (cubicNonlinFock ψ) ∧ hardyProj H ∈ particleHardySubspace k := by
  have heq : hardyProj H = fockToL2 (cubicNonlinFock ψ) := by
    apply fourierTransform.symm.injective; ext w
    rw [fourierTransform_symm_apply, fourierTransform_symm_apply]
    by_cases hw : w ∈ Set.range pnatToPosRat
    · rcases hw with ⟨n, rfl⟩
      rw [show ratChar (pnatToPosRat n) = pnatChar n from rfl,
        fourierCoeff_cubic_fockToL2 ψ.1 H hH n, fourierCoeff_fockToL2_pnat, cubicNonlinFock_apply]
    · rw [fourierCoeff_hardyProj_of_not_mem H hw, fourierCoeff_fockToL2_of_not_mem _ hw]
  exact ⟨heq, heq ▸ ⟨cubicNonlinFock ψ, corollary_cubic_preserves_particleSubspace ψ, rfl⟩⟩

/-! ### Section 3: Pure-State SDE Coordinate, Operator, and Fourier-Dual Equivalences -/

/-- Coordinate (matrix) form of the pure-state Schrödinger--Dirichlet equation:
$i \hbar \dot{x}_n = (\mathcal{H}_o x)_n - t (X^\dagger X x)_n$. -/
@[expose] def SatisfiesPureSDE (hbar U μ t : ℝ) (ψ : ℝ → FockSpace) : Prop :=
  ∀ (τ : ℝ) (n : ℕ+), ∃ d : ℂ,
    HasDerivAt (fun s ↦ ψ s n) d τ ∧
    Complex.I * (hbar : ℂ) * d =
      (boseHubbardDiagCoeff U μ n : ℂ) * ψ τ n - (t : ℂ) * cubicNonlinSeq (ψ τ) n

/-- For $\hbar \ne 0$, `SatisfiesPureSDE` is equivalent to the explicit inverse-derivative form. -/
theorem satisfiesPureSDE_iff_of_ne_zero {hbar : ℝ} (hh : hbar ≠ 0) (U μ t : ℝ)
    (ψ : ℝ → FockSpace) :
    SatisfiesPureSDE hbar U μ t ψ ↔
      ∀ (τ : ℝ) (n : ℕ+),
        HasDerivAt (fun s ↦ ψ s n)
          ((Complex.I * (hbar : ℂ))⁻¹ *
            ((boseHubbardDiagCoeff U μ n : ℂ) * ψ τ n - (t : ℂ) * cubicNonlinSeq (ψ τ) n)) τ := by
  have hih : Complex.I * (hbar : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh)
  constructor
  · intro h τ n
    obtain ⟨d, hd, heq⟩ := h τ n
    have hd_eq : d = (Complex.I * (hbar : ℂ))⁻¹ *
        ((boseHubbardDiagCoeff U μ n : ℂ) * ψ τ n - (t : ℂ) * cubicNonlinSeq (ψ τ) n) := by
      rw [← heq, inv_mul_cancel_left₀ hih]
    exact hd_eq ▸ hd
  · intro h τ n
    exact ⟨_, h τ n, mul_inv_cancel_left₀ hih _⟩

/-- Operator form of the pure-state SDE on a fixed particle-number subspace
$\mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
@[expose] def SatisfiesOperatorSDE (hbar U μ t : ℝ) (N : ℕ) (ψ : ℝ → particleSubspace N) : Prop :=
  ∀ τ : ℝ, ∃ d : particleSubspace N,
    HasDerivAt ψ d τ ∧
    (Complex.I * (hbar : ℂ)) • d.1 =
      (boseHubbardOnParticle U μ N (ψ τ)).1 - (t : ℂ) • cubicNonlinFock (ψ τ)

/-- Fourier-dual form of the pure-state SDE on
$\mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
@[expose] def SatisfiesFourierSDE (hbar U μ t : ℝ) (N : ℕ) (ψ : ℝ → particleSubspace N)
    (H : ℝ → MeasureTheory.Lp ℂ 2 haarTorus) : Prop :=
  (∀ τ : ℝ, (H τ : InfiniteTorus → ℂ) =ᵐ[haarTorus]
    fun z ↦ ((‖(fockToL2 (ψ τ).1 : InfiniteTorus → ℂ) z‖ ^ 2 : ℝ) : ℂ) *
      (fockToL2 (ψ τ).1 : InfiniteTorus → ℂ) z) ∧
  ∀ τ : ℝ, ∃ D : MeasureTheory.Lp ℂ 2 haarTorus,
    HasDerivAt (fun s ↦ fockToL2 (ψ s).1) D τ ∧
    (Complex.I * (hbar : ℂ)) • D =
      fockToL2 (boseHubbardOnParticle U μ N (ψ τ)).1 - (t : ℂ) • hardyProj (H τ)

/-- Equivalence between the operator SDE and coordinate SDE for differentiable curves in
$\mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
theorem satisfiesOperatorSDE_iff_pureSDE (hbar U μ t : ℝ) (N : ℕ)
    (ψ : ℝ → particleSubspace N) (hdiff : ∀ τ : ℝ, DifferentiableAt ℝ ψ τ) :
    SatisfiesOperatorSDE hbar U μ t N ψ ↔ SatisfiesPureSDE hbar U μ t (fun τ ↦ (ψ τ).1) := by
  let ev (n : ℕ+) : particleSubspace N →L[ℝ] ℂ :=
    ((lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n).comp (particleSubspace N).subtypeL).restrictScalars ℝ
  constructor
  · intro h τ n
    obtain ⟨d, hd, heq⟩ := h τ
    refine ⟨d.1 n, (ev n).hasFDerivAt.comp_hasDerivAt τ hd, ?_⟩
    have hpt := congrArg (fun φ : FockSpace ↦ φ n) heq
    change Complex.I * (hbar : ℂ) * d.1 n =
      (boseHubbardOnParticle U μ N (ψ τ)).1 n - (t : ℂ) * cubicNonlinFock (ψ τ) n at hpt
    rwa [boseHubbardOnParticle_apply, cubicNonlinFock_apply] at hpt
  · intro h τ
    let d := deriv ψ τ
    have hd : HasDerivAt ψ d τ := (hdiff τ).hasDerivAt
    refine ⟨d, hd, ?_⟩
    ext n
    obtain ⟨dn, hdn, heq⟩ := h τ n
    have hdeq : d.1 n = dn := ((ev n).hasFDerivAt.comp_hasDerivAt τ hd).unique hdn
    change Complex.I * (hbar : ℂ) * d.1 n =
      (boseHubbardOnParticle U μ N (ψ τ)).1 n - (t : ℂ) * cubicNonlinFock (ψ τ) n
    rw [hdeq, boseHubbardOnParticle_apply, cubicNonlinFock_apply]; exact heq

/-- Equivalence between the Fourier-dual SDE and operator SDE whenever $|\Psi(\tau)|^2
\Psi(\tau) \in L^2(\mathbb{T}^\omega)$. -/
theorem satisfiesFourierSDE_iff_operatorSDE (hbar U μ t : ℝ) (N : ℕ)
    (ψ : ℝ → particleSubspace N) (H : ℝ → MeasureTheory.Lp ℂ 2 haarTorus)
    (hH : ∀ τ : ℝ, (H τ : InfiniteTorus → ℂ) =ᵐ[haarTorus]
      fun z ↦ ((‖(fockToL2 (ψ τ).1 : InfiniteTorus → ℂ) z‖ ^ 2 : ℝ) : ℂ) *
        (fockToL2 (ψ τ).1 : InfiniteTorus → ℂ) z) :
    SatisfiesFourierSDE hbar U μ t N ψ H ↔ SatisfiesOperatorSDE hbar U μ t N ψ := by
  let L : particleSubspace N →L[ℝ] MeasureTheory.Lp ℂ 2 haarTorus :=
    (fockToL2.toContinuousLinearMap.comp (particleSubspace N).subtypeL).restrictScalars ℝ
  let ftSymm : MeasureTheory.Lp ℂ 2 haarTorus →L[ℂ] lp (fun _ : PosRat ↦ ℂ) 2 :=
    fourierTransform.symm.toLinearIsometry.toContinuousLinearMap
  let P : MeasureTheory.Lp ℂ 2 haarTorus →L[ℝ] FockSpace :=
    (l2PosRatToFockProj.comp ftSymm).restrictScalars ℝ
  have hPL : ∀ x : FockSpace, P (fockToL2 x) = x := fun x ↦ by
    change l2PosRatToFockProj (fourierTransform.symm (fourierTransform (fockToL2PosRat x))) = x
    rw [LinearIsometryEquiv.symm_apply_apply, l2PosRatToFockProj_comp_fockToL2PosRat]
  constructor
  · rintro ⟨-, hF⟩ τ
    obtain ⟨D, hD, heq⟩ := hF τ
    have hP : HasDerivAt (fun s ↦ (ψ s).1) (P D) τ := by
      have hcomp : (P ∘ fun s ↦ fockToL2 (ψ s).1) = fun s ↦ (ψ s).1 :=
        funext fun s ↦ hPL (ψ s).1
      rw [← hcomp]
      exact P.hasFDerivAt.comp_hasDerivAt τ hD
    have hmem : P D ∈ particleSubspace N := (mem_particleSubspace_iff N _).mpr fun n hn ↦ by
      let ev : FockSpace →L[ℝ] ℂ := (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n).restrictScalars ℝ
      have h0 : HasDerivAt (fun s ↦ (ψ s).1 n) (P D n) τ := ev.hasFDerivAt.comp_hasDerivAt τ hP
      have hfun : (fun s ↦ (ψ s).1 n) = fun _ ↦ (0 : ℂ) :=
        funext fun s ↦ (mem_particleSubspace_iff N _).mp (ψ s).2 n hn
      rw [hfun] at h0; exact h0.unique (hasDerivAt_const τ (0 : ℂ))
    let d : particleSubspace N := ⟨P D, hmem⟩
    have hd : HasDerivAt ψ d τ := by
      rw [hasDerivAt_iff_isLittleO] at hP ⊢
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
        (Asymptotics.isLittleO_iff.mp hP hc).mono fun s hs ↦ ?_
      have hnorm : ‖ψ s - ψ τ - (s - τ) • d‖ = ‖(ψ s).1 - (ψ τ).1 - (s - τ) • d.1‖ := by
        change ‖(ψ s - ψ τ - (s - τ) • d).1‖ = _
        simp only [Submodule.coe_sub, SetLike.val_smul_of_tower]
      rwa [hnorm]
    have hD_hardy : D ∈ hardySubspace := (mem_hardySubspace_iff D).mpr fun w hw ↦ by
      let ev : MeasureTheory.Lp ℂ 2 haarTorus →L[ℝ] ℂ :=
        ((lp.evalCLM ℂ (fun _ : PosRat ↦ ℂ) 2 w).comp ftSymm).restrictScalars ℝ
      have h1 : HasDerivAt (fun s ↦ fourierTransform.symm (fockToL2 (ψ s).1) w)
          (fourierTransform.symm D w) τ := ev.hasFDerivAt.comp_hasDerivAt τ hD
      have hfun : (fun s ↦ fourierTransform.symm (fockToL2 (ψ s).1) w) = fun _ ↦ 0 :=
        funext fun s ↦ by
          rw [fourierTransform_symm_apply]; exact fourierCoeff_fockToL2_of_not_mem _ hw
      rw [hfun] at h1
      rw [← fourierTransform_symm_apply]; exact h1.unique (hasDerivAt_const τ (0 : ℂ))
    have hD_eq : D = fockToL2 d.1 := by
      have hsymm : d.1 = fockToHardy.symm ⟨D, hD_hardy⟩ := rfl
      rw [hsymm, ← fockToHardy_apply_coe]
      exact (congrArg Subtype.val (fockToHardy.apply_symm_apply ⟨D, hD_hardy⟩)).symm
    refine ⟨d, hd, fockToL2.injective ?_⟩
    rw [map_smul, map_sub, map_smul, ← hD_eq,
      ← (corollary_cubic_preserves_particleHardySubspace (ψ τ) (H τ) (hH τ)).1]
    exact heq
  · intro hO
    refine ⟨hH, fun τ ↦ ?_⟩
    obtain ⟨d, hd, heq⟩ := hO τ
    refine ⟨fockToL2 d.1, L.hasFDerivAt.comp_hasDerivAt τ hd, ?_⟩
    rw [← map_smul, heq, map_sub, map_smul,
      (corollary_cubic_preserves_particleHardySubspace (ψ τ) (H τ) (hH τ)).1]

end Papers.arxiv_2609_21438
