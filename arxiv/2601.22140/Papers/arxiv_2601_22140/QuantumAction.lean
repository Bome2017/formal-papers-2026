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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.Operators
public import Papers.arxiv_2601_22140.KMSOperators

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Quantum-Complete Schwinger–Keldysh Effective Action (Linear & Bilinear KMS Blocks)

Formalizes Sec. 3.1 and the KMS-invariant building blocks $\mathfrak{L}_1, \mathfrak{L}_2,
\mathfrak{L}_3$ of Sec. 3.2 in `arXiv:2601.22140v1` (`main.tex:621–965`), prior to the non-linear
$(r, a)$-jet calculus in `NonLinearAction`.

## Main declarations

* `secSeries`, `tanDivXSeries`, `sfSec`, `sfTDiv`: formal inverse of `sfC` and regularized
  $\frac{1}{\hbar}\frac{\mathsf{S}}{\mathsf{C}} = \frac{\beta\partial_t}{2}\frac{\tan}{\dots}$,
  with temporal-decay preservation (`isTimeVanishingFormal_sfSec`,
  `isAsymptoticallyStaticFormal_sfSec`, `isTimeVanishingFormal_sfTDiv`,
  `isAsymptoticallyStaticFormal_sfTDiv`, `sfTDiv_isDtTotalDeriv`).
* `evalDtSeries_even_ibp`, `sfC_ibp_isDtTotalDeriv`, `evalDtSeries_odd_ibp`,
  `sfS_ibp_isDtTotalDeriv`: formal integration-by-parts identities modulo `IsDtTotalDeriv` on
  asymptotically static fields.
* `FormalSKFields`, `liftSKFields`, `formalBt`, `formalBi`, `formalElectricField`,
  `formalU1Transform`, `formalDiagShiftTransform`, `formalNegNoiseSK`, `formalKMSSK`: formal
  $\hbar$-series SK fields and symmetries.
* `freeQuantumLagrangian`, `freeQuantumLagrangian_unitarity_zero`,
  `freeQuantumLagrangian_negNoise`, `freeQuantumLagrangian_imag_nonneg_coeff_zero`,
  `freeQuantumLagrangian_kms`, `freeQuantumLagrangian_kms_parity`,
  `freeQuantumLagrangian_kms_nonvacuous`: free quantum Schwinger–Keldysh effective action and full
  $T, PT, CT, CPT$ KMS invariance (`eq (640–790)`).
* `L1_op`, `L2_op`, `L3_op`, `L1_kms_invariant`, `L2_kms_invariant`, `L3_kms_invariant`: exact
  KMS invariance modulo $\partial_t(\dots)$ (`eq (857–884)` and `eq (930–934)`).
* `L1_free_chi`, `L2_free_sigma`: reduction of the free quantum action to $\mathfrak{L}_1$ and
  $\mathfrak{L}_2$ (`eq (870–882)`).
-/

namespace Papers.arxiv_2601_22140

open Complex PowerSeries
open scoped Nat

section SecAndTanDiv

@[expose] public section

/-- Formal power series $\sec(X) = \cos(X)^{-1} \in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def secSeries : PowerSeries ℂ :=
  cosSeries⁻¹

/-- Formal series $\frac{\tan(X)}{X} \in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def tanDivXSeries : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) tanSeries

/-- Inverse operator $\mathsf{C}^{-1} = \sec(\frac{\hbar\beta}{2}\partial_t)$. -/
noncomputable def sfSec {d : ℕ} (β : ℂ) : FormalField d →ₗ[ℂ] FormalField d :=
  evalDtSeries (PowerSeries.rescale (β / 2) secSeries)

/-- Operator $\frac{1}{\hbar}\frac{\mathsf{S}}{\mathsf{C}} =
\frac{\beta\partial_t}{2} \frac{\tan(\hbar\beta\partial_t/2)}{\hbar\beta\partial_t/2}$
without negative powers of $\hbar$, satisfying `hbar d * sfTDiv β f = sfT β f`. -/
noncomputable def sfTDiv {d : ℕ} (β : ℂ) : FormalField d →ₗ[ℂ] FormalField d :=
  ((β / 2) • evalDtSeries (PowerSeries.rescale (β / 2) tanDivXSeries)).comp dtFormal

end

public section

theorem secSeries_def : secSeries = cosSeries⁻¹ := rfl

theorem tanDivXSeries_def :
    tanDivXSeries = PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) tanSeries := rfl

theorem sfSec_def {d : ℕ} (β : ℂ) :
    (sfSec β : FormalField d →ₗ[ℂ] FormalField d) =
      evalDtSeries (PowerSeries.rescale (β / 2) secSeries) := rfl

theorem sfTDiv_def {d : ℕ} (β : ℂ) :
    (sfTDiv β : FormalField d →ₗ[ℂ] FormalField d) =
      ((β / 2) • evalDtSeries (PowerSeries.rescale (β / 2) tanDivXSeries)).comp dtFormal := rfl

theorem cosSeries_mul_secSeries : cosSeries * secSeries = 1 := by
  rw [secSeries_def]
  exact PowerSeries.mul_inv_cancel cosSeries (by simp [constantCoeff_cosSeries])

theorem X_mul_tanDivXSeries : PowerSeries.X * tanDivXSeries = tanSeries := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, tanSeries_def, PowerSeries.coeff_smul,
      PowerSeries.coeff_rescale, pow_zero, one_mul,
      show (0 : ℕ) = 2 * 0 from rfl, PowerSeries.coeff_rescaledBernoulli_two_mul ℂ 0, smul_zero]
  | succ m => simp [tanDivXSeries_def]

theorem cosSeries_mul_tanDivXSeries : cosSeries * tanDivXSeries = sinDivXSeries := by
  have h : PowerSeries.X * (cosSeries * tanDivXSeries) = PowerSeries.X * sinDivXSeries := by
    rw [mul_left_comm, X_mul_tanDivXSeries, cosSeries_mul_tanSeries, X_mul_sinDivXSeries]
  refine PowerSeries.ext fun n ↦ ?_
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using hn

theorem hbar_mul_injective {d : ℕ} {u v : FormalField d} (h : hbar d * u = hbar d * v) :
    u = v := PowerSeries.ext fun n ↦ by
  simpa [hbar_def, PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) h

theorem sfC_comp_sfSec {d : ℕ} (β : ℂ) (f : FormalField d) : sfC β (sfSec β f) = f := by
  rw [sfC_def, sfSec_def, ← evalDtSeries_mul, ← map_mul, cosSeries_mul_secSeries, map_one,
    evalDtSeries_one]

theorem sfSec_comp_sfC {d : ℕ} (β : ℂ) (f : FormalField d) : sfSec β (sfC β f) = f := by
  rw [sfC_def, sfSec_def, ← evalDtSeries_mul, mul_comm, ← map_mul, cosSeries_mul_secSeries,
    map_one, evalDtSeries_one]

theorem sfC_injective {d : ℕ} (β : ℂ) :
    Function.Injective (sfC β : FormalField d → FormalField d) := fun _ _ h ↦ by
  simpa [sfSec_comp_sfC] using congrArg (sfSec β) h

theorem hbar_mul_sfTDiv {d : ℕ} (β : ℂ) (f : FormalField d) :
    hbar d * sfTDiv β f = sfT β f := by
  rw [sfTDiv_def, LinearMap.comp_apply, LinearMap.smul_apply, mul_smul_comm,
    ← evalDtSeries_hbar_mul_comm, (evalDtSeries_X f).symm, ← evalDtSeries_mul,
    ← evalDtSeries_smul, ← smul_mul_assoc,
    show (β / 2) • PowerSeries.rescale (β / 2) tanDivXSeries * PowerSeries.X =
      PowerSeries.rescale (β / 2) (PowerSeries.X * tanDivXSeries) by
      rw [map_mul, PowerSeries.rescale_X, PowerSeries.smul_eq_C_mul]; ring,
    X_mul_tanDivXSeries, sfT_def]

theorem sfTDiv_hbar_mul {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfTDiv β (hbar d * f) = sfT β f := by
  rw [sfTDiv_def, LinearMap.comp_apply, LinearMap.smul_apply, dtFormal_hbar_mul,
    evalDtSeries_hbar_mul_comm, ← mul_smul_comm]
  exact hbar_mul_sfTDiv β f

theorem sfC_comp_sfTDiv {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfC β (sfTDiv β f) = sfSinDiv β f := hbar_mul_injective <| by
  rw [sfC_def, ← evalDtSeries_hbar_mul_comm, ← sfC_def, hbar_mul_sfTDiv, sfC_comp_sfT,
    hbar_mul_sfSinDiv]

theorem sfTDiv_comp_sfC {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfTDiv β (sfC β f) = sfSinDiv β f := by
  rw [show sfTDiv β (sfC β f) = sfC β (sfTDiv β f) by
    rw [sfTDiv_def, sfC_def]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, evalDtSeries_comm_dtFormal,
      ← evalDtSeries_mul]; rw [mul_comm], sfC_comp_sfTDiv]

theorem sfTDiv_comp_sfS {d : ℕ} (β : ℂ) (f : FormalField d) :
    hbar d * sfTDiv β (sfS β f) = sfT β (sfS β f) := hbar_mul_sfTDiv β (sfS β f)

theorem sfT_comp_sfS_comp_sfC {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfT β (sfS β (sfC β f)) = sfS β (sfS β f) := sfC_injective β <| by
  rw [sfC_comp_sfT, sfC_def, sfS_def, ← evalDtSeries_mul, ← evalDtSeries_mul, ← evalDtSeries_mul,
    ← evalDtSeries_mul, mul_comm _ (PowerSeries.rescale (β / 2) cosSeries), mul_assoc]

theorem sfTDiv_comp_sfS_comp_sfC {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfTDiv β (sfS β (sfC β f)) = sfSinDiv β (sfS β f) := hbar_mul_injective <| by
  rw [hbar_mul_sfTDiv, sfT_comp_sfS_comp_sfC, hbar_mul_sfSinDiv]

theorem isTimeVanishingFormal_sfSec {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (sfSec β f) :=
  isTimeVanishingFormal_evalDtSeries _ hf

theorem isAsymptoticallyStaticFormal_sfSec {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (sfSec β f) :=
  isAsymptoticallyStaticFormal_evalDtSeries _ hf

theorem isTimeVanishingFormal_sfTDiv {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (sfTDiv β f) :=
  isTimeVanishingFormal_smul _ (isTimeVanishingFormal_evalDtSeries _
    (isTimeVanishingFormal_dtFormal hf))

theorem isTimeVanishingFormal_sfTDiv_of_isAsymptoticallyStatic {d : ℕ} (β : ℂ)
    {f : FormalField d} (hf : IsAsymptoticallyStaticFormal f) :
    IsTimeVanishingFormal (sfTDiv β f) :=
  isTimeVanishingFormal_smul _ (isTimeVanishingFormal_evalDtSeries _
    (isTimeVanishingFormal_dtFormal_of_isAsymptoticallyStatic hf))

theorem isAsymptoticallyStaticFormal_sfTDiv {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (sfTDiv β f) :=
  isAsymptoticallyStaticFormal_of_isTimeVanishing
    (isTimeVanishingFormal_sfTDiv_of_isAsymptoticallyStatic β hf)

theorem sfTDiv_isDtTotalDeriv {d : ℕ} (β : ℂ) (f : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) : IsDtTotalDeriv (sfTDiv β f) := by
  rw [sfTDiv_def, LinearMap.comp_apply, LinearMap.smul_apply, evalDtSeries_comm_dtFormal,
    ← dtFormal.map_smul]
  exact isDtTotalDeriv_dtFormal_of_isAsymptoticallyStatic
    (isAsymptoticallyStaticFormal_smul _ (isAsymptoticallyStaticFormal_evalDtSeries _ hf))

private theorem ibp_dt_sum {d : ℕ} (N : ℕ) (u v : SmoothField d) :
    dt (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j • ((dt ^ j) u * (dt ^ (N - 1 - j)) v)) =
      u * (dt ^ N) v - (-1 : ℂ) ^ N • ((dt ^ N) u * v) := by
  have hpow : ∀ k (x : SmoothField d), dt ((dt ^ k) x) = (dt ^ (k + 1)) x :=
    fun k x ↦ by rw [pow_succ']; rfl
  rw [map_sum]; simp only [map_smul, dt_mul, hpow, smul_add, Finset.sum_add_distrib]
  have h1 : (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j • ((dt ^ (j + 1)) u * (dt ^ (N - 1 - j)) v)) =
      ∑ j ∈ Finset.range N,
        -((-1 : ℂ) ^ (j + 1) • ((dt ^ (j + 1)) u * (dt ^ (N - (j + 1))) v)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show N - 1 - j = N - (j + 1) by omega, pow_succ (-1 : ℂ) j, mul_neg, mul_one,
        neg_smul, neg_neg]
  have h2 : (∑ j ∈ Finset.range N, (-1 : ℂ) ^ j • ((dt ^ j) u * (dt ^ (N - 1 - j + 1)) v)) =
      ∑ j ∈ Finset.range N, (-1 : ℂ) ^ j • ((dt ^ j) u * (dt ^ (N - j)) v) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjlt : j < N := Finset.mem_range.mp hj; rw [show N - 1 - j + 1 = N - j by omega]
  rw [h1, h2, Finset.sum_neg_distrib, neg_add_eq_sub]
  let F : ℕ → SmoothField d := fun j ↦ (-1 : ℂ) ^ j • ((dt ^ j) u * (dt ^ (N - j)) v)
  have htel : (∑ j ∈ Finset.range N, (F j - F (j + 1))) = F 0 - F N := by
    simpa [← Finset.sum_neg_distrib, ← sub_eq_add_neg] using Finset.sum_range_sub' F N
  change (∑ j ∈ Finset.range N, F j) - ∑ j ∈ Finset.range N, F (j + 1) = _
  rw [Finset.sum_sub_distrib] at htel; rw [htel]
  simp only [F, pow_zero, one_smul, one_apply_eq_self, Nat.sub_zero, Nat.sub_self]

private theorem coeff_mul_evalDtSeries_swap {d : ℕ} (p : PowerSeries ℂ) (f g : FormalField d)
    (r : ℕ) :
    (∑ x ∈ Finset.range (r + 1), ∑ q ∈ Finset.range (r - x + 1), PowerSeries.coeff q p •
        (PowerSeries.coeff x g * (dt ^ q) (PowerSeries.coeff (r - x - q) f))) =
      ∑ q ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (r - q + 1), PowerSeries.coeff q p •
        ((dt ^ q) (PowerSeries.coeff k f) * PowerSeries.coeff (r - q - k) g) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun pk _ ↦ ⟨pk.2, r - pk.1 - pk.2⟩) (fun px _ ↦ ⟨r - px.1 - px.2, px.1⟩)
    (fun ⟨x, q⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
    (fun ⟨q, k⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
    (fun ⟨x, q⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl))
    (fun ⟨q, k⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega)))
    (fun ⟨x, q⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at h; dsimp only
      rw [show r - q - (r - x - q) = x by omega, mul_comm])

private theorem coeff_evalDtSeries_mul_swap {d : ℕ} (p : PowerSeries ℂ) (f g : FormalField d)
    (r : ℕ) :
    (∑ x ∈ Finset.range (r + 1), ∑ q ∈ Finset.range (r - x + 1), PowerSeries.coeff q p •
        (PowerSeries.coeff x f * (dt ^ q) (PowerSeries.coeff (r - x - q) g))) =
      ∑ q ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (r - q + 1), PowerSeries.coeff q p •
        (PowerSeries.coeff k f * (dt ^ q) (PowerSeries.coeff (r - q - k) g)) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun pk _ ↦ ⟨pk.2, pk.1⟩) (fun px _ ↦ ⟨px.2, px.1⟩)
    (fun ⟨x, q⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
    (fun ⟨q, k⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun ⟨x, q⟩ _ ↦ by dsimp only; rw [show r - q - x = r - x - q by omega])

theorem evalDtSeries_even_ibp {d : ℕ} {p : PowerSeries ℂ}
    (hp : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) p = 0) (f g : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsDtTotalDeriv (g * evalDtSeries p f - f * evalDtSeries p g) := by
  let antid : FormalField d := PowerSeries.mk fun r ↦
    ∑ m ∈ Finset.Icc 1 (r / 2), (-PowerSeries.coeff (2 * m) p) •
      ∑ k ∈ Finset.range (r - 2 * m + 1), ∑ j ∈ Finset.range (2 * m),
        (-1 : ℂ) ^ j • (((dt ^ j) (PowerSeries.coeff k f)) *
          ((dt ^ (2 * m - 1 - j)) (PowerSeries.coeff (r - 2 * m - k) g)))
  refine ⟨antid, PowerSeries.ext fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [coeff_dtFormal, PowerSeries.coeff_mk, map_sum]
    let term : ℕ → ℕ → SmoothField d := fun q k ↦ PowerSeries.coeff q p •
      ((dt ^ q) (PowerSeries.coeff k f) * PowerSeries.coeff (r - q - k) g -
        PowerSeries.coeff k f * (dt ^ q) (PowerSeries.coeff (r - q - k) g))
    have hLHS :
        (∑ m ∈ Finset.Icc 1 (r / 2), dt ((-PowerSeries.coeff (2 * m) p) •
            ∑ k ∈ Finset.range (r - 2 * m + 1), ∑ j ∈ Finset.range (2 * m),
              (-1 : ℂ) ^ j • (((dt ^ j) (PowerSeries.coeff k f)) *
                ((dt ^ (2 * m - 1 - j)) (PowerSeries.coeff (r - 2 * m - k) g))))) =
          ∑ m ∈ Finset.Icc 1 (r / 2), ∑ k ∈ Finset.range (r - 2 * m + 1), term (2 * m) k := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ibp_dt_sum (2 * m), (even_two_mul m).neg_one_pow, one_smul, neg_smul, ← smul_neg, neg_sub]
    have hLHS' :
        (∑ m ∈ Finset.Icc 1 (r / 2), ∑ k ∈ Finset.range (r - 2 * m + 1), term (2 * m) k) =
          ∑ q ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (r - q + 1), term q k := by
      have hzero_q : ∀ q ∈ Finset.range (r + 1), q ∉ (Finset.Icc 1 (r / 2)).image (2 * ·) →
          ∑ k ∈ Finset.range (r - q + 1), term q k = 0 := fun q hq hqnot ↦ by
        rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hm0 : m = 0 := by
            by_contra hmne
            exact hqnot (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega,
              by have hlt := Finset.mem_range.mp hq; omega⟩, by omega⟩)
          subst hm0; simp [term, one_apply_eq_self, sub_self]
        · simp only [term, hp m, zero_smul, Finset.sum_const_zero]
      rw [← Finset.sum_subset (s₁ := (Finset.Icc 1 (r / 2)).image (2 * ·)) ?_ hzero_q]
      · rw [Finset.sum_image]; intro a _ b _ hab; dsimp only at hab; omega
      · intro q hq; rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
        exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
    rw [hLHS, hLHS']; symm
    rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_evalDtSeries, Finset.mul_sum, mul_smul_comm]
    rw [coeff_mul_evalDtSeries_swap p f g r, coeff_evalDtSeries_mul_swap p f g r,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [term]; rw [smul_sub]
  · rw [PowerSeries.coeff_mk]
    refine isTimeVanishing_sum _ _ fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    refine isTimeVanishing_smul _ (isTimeVanishing_sum _ _ fun k _ ↦
      isTimeVanishing_sum _ _ fun j hj ↦ isTimeVanishing_smul _ ?_)
    have hjlt : j < 2 * m := Finset.mem_range.mp hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact isAsymptoticallyStatic_mul_isTimeVanishing (isAsymptoticallyStatic_dt_pow 0 (hf k))
        (isAsymptoticallyStatic_dt_pow_isTimeVanishing (by omega) (hg (r - 2 * m - k)))
    · exact isAsymptoticallyStatic_isTimeVanishing_mul
        (isAsymptoticallyStatic_dt_pow_isTimeVanishing hjpos (hf k))
        (isAsymptoticallyStatic_dt_pow (2 * m - 1 - j) (hg (r - 2 * m - k)))

theorem sfC_ibp_isDtTotalDeriv {d : ℕ} (β : ℂ) (f g : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsDtTotalDeriv (g * sfC β f - f * sfC β g) := by
  rw [sfC_def]
  exact evalDtSeries_even_ibp (fun k ↦ by rw [PowerSeries.coeff_rescale, coeff_cosSeries_odd,
    mul_zero]) f g hf hg

theorem D_op_comp_sfSinDiv {d : ℕ} (β : ℂ) (f : FormalField d) :
    D_op β (sfSinDiv β f) = (β / 2) • dtFormal (sfC β f) := by
  refine hbar_mul_injective ?_
  rw [D_op_def, ← evalDtSeries_hbar_mul_comm, ← D_op_def, hbar_mul_sfSinDiv, D_op_comp_sfS,
    mul_smul_comm]

theorem sfC_comp_D_op {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfC β (D_op β f) = D_op β (sfC β f) := by
  rw [sfC_def, D_op_def, ← evalDtSeries_mul, mul_comm, evalDtSeries_mul]

theorem sfSinDiv_comp_D_op {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfSinDiv β (D_op β f) = D_op β (sfSinDiv β f) := by
  rw [sfSinDiv_def, D_op_def]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, evalDtSeries_comm_dtFormal,
    ← evalDtSeries_mul]
  rw [mul_comm]

end

end SecAndTanDiv

section FormalSKAndFree

@[expose] public section

/-- Formal $\hbar$-power-series Schwinger–Keldysh fields $(\varphi_{r,a}, A_{r,a\mu})$. -/
@[ext]
structure FormalSKFields (d : ℕ) where
  /-- Formal phase field pair $(\varphi_r, \varphi_a)$. -/
  phi : RAFieldPair (FormalField d)
  /-- Formal temporal background gauge field pair $(A_{rt}, A_{at})$. -/
  gaugeT : RAFieldPair (FormalField d)
  /-- Formal spatial background gauge field pairs $(A_{ri}, A_{ai})$. -/
  gaugeX : Fin d → RAFieldPair (FormalField d)

/-- Lift classical smooth SK fields to constant ($\hbar^0$) formal SK fields. -/
noncomputable def liftSKFields {d : ℕ} (s : SKFields d) : FormalSKFields d where
  phi := ⟨liftField s.phi.r, liftField s.phi.a⟩
  gaugeT := ⟨liftField s.gaugeT.r, liftField s.gaugeT.a⟩
  gaugeX i := ⟨liftField (s.gaugeX i).r, liftField (s.gaugeX i).a⟩

/-- Formal temporal $U(1)$ invariant $B_{rt} = \partial_t \varphi_r + A_{rt}$,
$B_{at} = \partial_t \varphi_a + A_{at}$. -/
noncomputable def formalBt {d : ℕ} (s : FormalSKFields d) : RAFieldPair (FormalField d) where
  r := dtFormal s.phi.r + s.gaugeT.r
  a := dtFormal s.phi.a + s.gaugeT.a

/-- Formal spatial $U(1)$ invariant $B_{ri} = \partial_i \varphi_r + A_{ri}$,
$B_{ai} = \partial_i \varphi_a + A_{ai}$. -/
noncomputable def formalBi {d : ℕ} (s : FormalSKFields d) (i : Fin d) :
    RAFieldPair (FormalField d) where
  r := diFormal i s.phi.r + (s.gaugeX i).r
  a := diFormal i s.phi.a + (s.gaugeX i).a

/-- Formal background electric field $E_i = \partial_i A_{rt} - \partial_t A_{ri}$. -/
noncomputable def formalElectricField {d : ℕ} (s : FormalSKFields d) (i : Fin d) :
    FormalField d :=
  diFormal i s.gaugeT.r - dtFormal (s.gaugeX i).r

/-- Formal $U(1)$ gauge transformation. -/
noncomputable def formalU1Transform {d : ℕ} (lam : RAFieldPair (FormalField d))
    (s : FormalSKFields d) : FormalSKFields d where
  phi := ⟨s.phi.r - lam.r, s.phi.a - lam.a⟩
  gaugeT := ⟨s.gaugeT.r + dtFormal lam.r, s.gaugeT.a + dtFormal lam.a⟩
  gaugeX i := ⟨(s.gaugeX i).r + diFormal i lam.r, (s.gaugeX i).a + diFormal i lam.a⟩

/-- Formal diagonal shift transformation $\varphi_r \to \varphi_r + \lambda$. -/
noncomputable def formalDiagShiftTransform {d : ℕ} (lam : FormalField d) (s : FormalSKFields d) :
    FormalSKFields d where
  phi := ⟨s.phi.r + lam, s.phi.a⟩
  gaugeT := s.gaugeT
  gaugeX := s.gaugeX

/-- Negate all noise (`a`-type) components of `FormalSKFields d`. -/
def formalNegNoiseSK {d : ℕ} (s : FormalSKFields d) : FormalSKFields d where
  phi := ⟨s.phi.r, -s.phi.a⟩
  gaugeT := ⟨s.gaugeT.r, -s.gaugeT.a⟩
  gaugeX i := ⟨(s.gaugeX i).r, -(s.gaugeX i).a⟩

/-- Discrete `Θ` parity + dynamical KMS transformation on `FormalSKFields d` (`tab:CPT`,
`eq (509–533)`), covering all four discrete symmetries `T`, `PT`, `CT`, and `CPT`. -/
noncomputable def formalKMSSK {d : ℕ} (p : DiscreteParity) (β : ℂ)
    (s : FormalSKFields d) : FormalSKFields d :=
  let θ := timeReverseKMS d ((paritySigns p).2.1 : ℝ) (by cases p <;> simp)
  let εφ : ℂ := ((paritySigns p).2.2.1 : ℂ)
  let εμ : ℂ := ((paritySigns p).2.2.2 : ℂ)
  let εbi : ℂ := (((paritySigns p).2.1 * (paritySigns p).2.2.1) : ℂ)
  { phi := ⟨εφ • (kmsFormal θ β s.phi).r, εφ • (kmsFormal θ β s.phi).a⟩
    gaugeT := ⟨εμ • (kmsFormal θ β s.gaugeT).r, εμ • (kmsFormal θ β s.gaugeT).a⟩
    gaugeX := fun i ↦
      ⟨εbi • (kmsFormal θ β (s.gaugeX i)).r, εbi • (kmsFormal θ β (s.gaugeX i)).a⟩ }

/-- Free quantum-complete Schwinger–Keldysh Lagrangian (`eq (640–645)`):
$n_0 B_{at} + \chi_0 B_{rt} B_{at} - \sigma_0 B_a^i \partial_t B_{ri} +
\frac{i}{\beta} \sigma_0 B_a^i \mathfrak{D} B_{ai}$. -/
noncomputable def freeQuantumLagrangian {d : ℕ} (n₀ χ₀ σ₀ β : ℂ)
    (s : FormalSKFields d) : FormalField d :=
  let bt := formalBt s
  n₀ • bt.a + χ₀ • (bt.r * bt.a) -
    σ₀ • ∑ i : Fin d, (formalBi s i).a * dtFormal (formalBi s i).r +
    (Complex.I / β * σ₀) • ∑ i : Fin d, (formalBi s i).a * D_op β (formalBi s i).a

end

public section

private lemma lift_add {d : ℕ} (θ : KMSDiscreteOp d) (x y : FormalField d) :
    θ.lift x + θ.lift y = θ.lift (x + y) := (_root_.map_add θ.lift x y).symm
private lemma lift_sub {d : ℕ} (θ : KMSDiscreteOp d) (x y : FormalField d) :
    θ.lift x - θ.lift y = θ.lift (x - y) := (_root_.map_sub θ.lift x y).symm
private lemma lift_neg {d : ℕ} (θ : KMSDiscreteOp d) (x : FormalField d) :
    -θ.lift x = θ.lift (-x) := (_root_.map_neg θ.lift x).symm
private lemma lift_mul {d : ℕ} (θ : KMSDiscreteOp d) (x y : FormalField d) :
    θ.lift x * θ.lift y = θ.lift (x * y) := (_root_.map_mul θ.lift x y).symm
private lemma lift_smul {d : ℕ} (θ : KMSDiscreteOp d) (c : ℂ) (x : FormalField d) :
    c • θ.lift x = θ.lift (c • x) := (_root_.map_smul θ.lift c x).symm

theorem liftSKFields_def {d : ℕ} (s : SKFields d) :
    liftSKFields s = ⟨⟨liftField s.phi.r, liftField s.phi.a⟩,
      ⟨liftField s.gaugeT.r, liftField s.gaugeT.a⟩,
      fun i ↦ ⟨liftField (s.gaugeX i).r, liftField (s.gaugeX i).a⟩⟩ := rfl

@[simp] theorem liftSKFields_phi_r {d : ℕ} (s : SKFields d) :
    (liftSKFields s).phi.r = liftField s.phi.r := rfl
@[simp] theorem liftSKFields_phi_a {d : ℕ} (s : SKFields d) :
    (liftSKFields s).phi.a = liftField s.phi.a := rfl
@[simp] theorem liftSKFields_gaugeT_r {d : ℕ} (s : SKFields d) :
    (liftSKFields s).gaugeT.r = liftField s.gaugeT.r := rfl
@[simp] theorem liftSKFields_gaugeT_a {d : ℕ} (s : SKFields d) :
    (liftSKFields s).gaugeT.a = liftField s.gaugeT.a := rfl
@[simp] theorem liftSKFields_gaugeX_r {d : ℕ} (s : SKFields d) (i : Fin d) :
    ((liftSKFields s).gaugeX i).r = liftField (s.gaugeX i).r := rfl
@[simp] theorem liftSKFields_gaugeX_a {d : ℕ} (s : SKFields d) (i : Fin d) :
    ((liftSKFields s).gaugeX i).a = liftField (s.gaugeX i).a := rfl

theorem formalDiagShiftTransform_def {d : ℕ} (lam : FormalField d) (s : FormalSKFields d) :
    formalDiagShiftTransform lam s = ⟨⟨s.phi.r + lam, s.phi.a⟩, s.gaugeT, s.gaugeX⟩ := rfl

@[simp] theorem formalDiagShiftTransform_phi_r {d : ℕ} (lam : FormalField d)
    (s : FormalSKFields d) : (formalDiagShiftTransform lam s).phi.r = s.phi.r + lam := rfl
@[simp] theorem formalDiagShiftTransform_phi_a {d : ℕ} (lam : FormalField d)
    (s : FormalSKFields d) : (formalDiagShiftTransform lam s).phi.a = s.phi.a := rfl
@[simp] theorem formalDiagShiftTransform_gaugeT {d : ℕ} (lam : FormalField d)
    (s : FormalSKFields d) : (formalDiagShiftTransform lam s).gaugeT = s.gaugeT := rfl
@[simp] theorem formalDiagShiftTransform_gaugeX {d : ℕ} (lam : FormalField d)
    (s : FormalSKFields d) : (formalDiagShiftTransform lam s).gaugeX = s.gaugeX := rfl

theorem formalNegNoiseSK_def {d : ℕ} (s : FormalSKFields d) :
    formalNegNoiseSK s = ⟨⟨s.phi.r, -s.phi.a⟩, ⟨s.gaugeT.r, -s.gaugeT.a⟩,
      fun i ↦ ⟨(s.gaugeX i).r, -(s.gaugeX i).a⟩⟩ := rfl

@[simp] theorem formalBt_r {d : ℕ} (s : FormalSKFields d) :
    (formalBt s).r = dtFormal s.phi.r + s.gaugeT.r := rfl
@[simp] theorem formalBt_a {d : ℕ} (s : FormalSKFields d) :
    (formalBt s).a = dtFormal s.phi.a + s.gaugeT.a := rfl
@[simp] theorem formalBi_r {d : ℕ} (s : FormalSKFields d) (i : Fin d) :
    (formalBi s i).r = diFormal i s.phi.r + (s.gaugeX i).r := rfl
@[simp] theorem formalBi_a {d : ℕ} (s : FormalSKFields d) (i : Fin d) :
    (formalBi s i).a = diFormal i s.phi.a + (s.gaugeX i).a := rfl

@[simp] theorem formalBt_formalNegNoiseSK {d : ℕ} (s : FormalSKFields d) :
    formalBt (formalNegNoiseSK s) = ⟨(formalBt s).r, -(formalBt s).a⟩ :=
  RAFieldPair.ext (by simp [formalNegNoiseSK_def])
    (by simp only [formalBt_a, formalNegNoiseSK_def, map_neg]; abel)

@[simp] theorem formalBi_formalNegNoiseSK {d : ℕ} (s : FormalSKFields d) (i : Fin d) :
    formalBi (formalNegNoiseSK s) i = ⟨(formalBi s i).r, -(formalBi s i).a⟩ :=
  RAFieldPair.ext (by simp [formalNegNoiseSK_def])
    (by simp only [formalBi_a, formalNegNoiseSK_def, map_neg]; abel)

theorem formalKMSSK_def {d : ℕ} (p : DiscreteParity) (β : ℂ) (s : FormalSKFields d) :
    formalKMSSK p β s =
      let θ := timeReverseKMS d ((paritySigns p).2.1 : ℝ) (by cases p <;> simp)
      { phi := ⟨((paritySigns p).2.2.1 : ℂ) • (kmsFormal θ β s.phi).r,
          ((paritySigns p).2.2.1 : ℂ) • (kmsFormal θ β s.phi).a⟩
        gaugeT := ⟨((paritySigns p).2.2.2 : ℂ) • (kmsFormal θ β s.gaugeT).r,
          ((paritySigns p).2.2.2 : ℂ) • (kmsFormal θ β s.gaugeT).a⟩
        gaugeX := fun i ↦ ⟨(((paritySigns p).2.1 * (paritySigns p).2.2.1) : ℂ) •
            (kmsFormal θ β (s.gaugeX i)).r,
          (((paritySigns p).2.1 * (paritySigns p).2.2.1) : ℂ) •
            (kmsFormal θ β (s.gaugeX i)).a⟩ } := rfl

theorem formalElectricField_def {d : ℕ} (s : FormalSKFields d) (i : Fin d) :
    formalElectricField s i = diFormal i s.gaugeT.r - dtFormal (s.gaugeX i).r := rfl

theorem freeQuantumLagrangian_def {d : ℕ} (n₀ χ₀ σ₀ β : ℂ) (s : FormalSKFields d) :
    freeQuantumLagrangian n₀ χ₀ σ₀ β s =
      n₀ • (formalBt s).a + χ₀ • ((formalBt s).r * (formalBt s).a) -
        σ₀ • ∑ i : Fin d, (formalBi s i).a * dtFormal (formalBi s i).r +
        (Complex.I / β * σ₀) • ∑ i : Fin d, (formalBi s i).a * D_op β (formalBi s i).a := rfl

theorem formalBt_u1Transform {d : ℕ} (lam : RAFieldPair (FormalField d))
    (s : FormalSKFields d) : formalBt (formalU1Transform lam s) = formalBt s :=
  RAFieldPair.ext (by simp only [formalBt_r, formalU1Transform, map_sub]; abel)
    (by simp only [formalBt_a, formalU1Transform, map_sub]; abel)

theorem formalBi_u1Transform {d : ℕ} (lam : RAFieldPair (FormalField d))
    (s : FormalSKFields d) (i : Fin d) : formalBi (formalU1Transform lam s) i = formalBi s i :=
  RAFieldPair.ext (by simp only [formalBi_r, formalU1Transform, map_sub]; abel)
    (by simp only [formalBi_a, formalU1Transform, map_sub]; abel)

theorem formalBt_diagShift {d : ℕ} {lam : FormalField d} (hlam : dtFormal lam = 0)
    (s : FormalSKFields d) : formalBt (formalDiagShiftTransform lam s) = formalBt s :=
  RAFieldPair.ext (by simp only [formalBt_r, formalDiagShiftTransform, map_add, hlam, add_zero])
    rfl

theorem dtFormal_formalBi_diagShift {d : ℕ} {lam : FormalField d} (hlam : dtFormal lam = 0)
    (s : FormalSKFields d) (i : Fin d) :
    dtFormal (formalBi (formalDiagShiftTransform lam s) i).r = dtFormal (formalBi s i).r := by
  simp only [formalBi_r, formalDiagShiftTransform, map_add]
  rw [dtFormal_diFormal i lam, hlam, map_zero, add_zero]

theorem freeQuantumLagrangian_u1 {d : ℕ} (n₀ χ₀ σ₀ β : ℂ)
    (lam : RAFieldPair (FormalField d)) (s : FormalSKFields d) :
    freeQuantumLagrangian n₀ χ₀ σ₀ β (formalU1Transform lam s) =
      freeQuantumLagrangian n₀ χ₀ σ₀ β s := by
  simp only [freeQuantumLagrangian_def, formalBt_u1Transform, formalBi_u1Transform]

theorem freeQuantumLagrangian_diagShift {d : ℕ} (n₀ χ₀ σ₀ β : ℂ)
    {lam : FormalField d} (hlam : dtFormal lam = 0) (s : FormalSKFields d) :
    freeQuantumLagrangian n₀ χ₀ σ₀ β (formalDiagShiftTransform lam s) =
      freeQuantumLagrangian n₀ χ₀ σ₀ β s := by
  rw [freeQuantumLagrangian_def, freeQuantumLagrangian_def, formalBt_diagShift hlam]
  simp_rw [dtFormal_formalBi_diagShift hlam]; simp only [formalBi_a, formalDiagShiftTransform]

private lemma timeReverseKMS_lift_di {d : ℕ} (s : ℝ) (hs : s ^ 2 = 1) (i : Fin d)
    (f : FormalField d) :
    diFormal i ((timeReverseKMS d s hs).lift f) =
      (s : ℂ) • (timeReverseKMS d s hs).lift (diFormal i f) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_diFormal, KMSDiscreteOp.lift_apply_coeff, PowerSeries.coeff_smul,
    KMSDiscreteOp.lift_apply_coeff, coeff_diFormal]
  ext x
  let L : Spacetime d →L[ℝ] Spacetime d :=
    (-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).prod
      (s • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  let g : SmoothField d := PowerSeries.coeff n f
  have hdiff : DifferentiableAt ℝ (g : Spacetime d → ℂ) (L x) :=
    (g.contDiff.differentiable (by simp)).differentiableAt
  have hLi : L (0, EuclideanSpace.single i 1) =
      s • ((0, EuclideanSpace.single i 1) : Spacetime d) := by ext <;> simp [L]
  have hLf : ⇑((timeReverseKMS d s hs).toFun g) = (g : Spacetime d → ℂ) ∘ L := rfl
  rw [SmoothField.toFun_eq_coe, SmoothField.toFun_eq_coe, di_apply, hLf,
    fderiv_comp x hdiff L.differentiableAt, SmoothField.smul_apply, timeReverseKMS_apply, di_apply]
  simp only [ContinuousLinearMap.comp_apply, L.fderiv, hLi, map_smul, Complex.real_smul]; rfl

theorem formalBt_formalKMSSK {d : ℕ} (p : DiscreteParity) (β : ℂ) (s : FormalSKFields d) :
    formalBt (formalKMSSK p β s) =
      let θ := timeReverseKMS d ((paritySigns p).2.1 : ℝ) (by cases p <;> simp)
      let εμ : ℂ := ((paritySigns p).2.2.2 : ℂ)
      ⟨εμ • (kmsFormal θ β (formalBt s)).r, εμ • (kmsFormal θ β (formalBt s)).a⟩ := by
  let θ := timeReverseKMS d ((paritySigns p).2.1 : ℝ) (by cases p <;> simp)
  have hneg : ((paritySigns p).2.2.1 : ℂ) = -((paritySigns p).2.2.2 : ℂ) := by cases p <;> simp
  have hdt_sfSinDiv : ∀ u : FormalField d,
      dtFormal (sfSinDiv β u) = sfSinDiv β (dtFormal u) := fun u ↦ by
    rw [sfSinDiv_def, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      ← evalDtSeries_comm_dtFormal]; rfl
  have hdt_r : dtFormal (kmsFormal θ β s.phi).r =
      -(kmsFormal θ β ⟨dtFormal s.phi.r, dtFormal s.phi.a⟩).r := by
    conv_lhs => rw [kmsFormal_r, kmsFormalR_def, ← neg_neg (dtFormal _), ← θ.lift_dtFormal]
    rw [kmsFormal_r, kmsFormalR_def]; congr 2
    rw [map_add, map_smul, dtFormal_hbar_mul, sfC_def, sfS_def,
      ← evalDtSeries_comm_dtFormal, ← evalDtSeries_comm_dtFormal]
  have hdt_a : dtFormal (kmsFormal θ β s.phi).a =
      -(kmsFormal θ β ⟨dtFormal s.phi.r, dtFormal s.phi.a⟩).a := by
    conv_lhs => rw [kmsFormal_a, kmsFormalA_def, ← neg_neg (dtFormal _), ← θ.lift_dtFormal]
    rw [kmsFormal_a, kmsFormalA_def]; congr 2
    rw [map_add, map_smul, sfC_def, evalDtSeries_comm_dtFormal, ← sfC_def, hdt_sfSinDiv]
  refine RAFieldPair.ext ?_ ?_
  · rw [formalBt_r, formalKMSSK_def]; simp only [map_smul]; rw [hdt_r, hneg]
    simp only [kmsFormal_r, kmsFormalR_def, formalBt_r, formalBt_a, map_add, mul_add, smul_add,
      neg_smul, smul_neg]; abel
  · rw [formalBt_a, formalKMSSK_def]; simp only [map_smul]; rw [hdt_a, hneg]
    simp only [kmsFormal_a, kmsFormalA_def, formalBt_r, formalBt_a, map_add, smul_add,
      neg_smul, smul_neg]; abel

theorem formalBi_formalKMSSK {d : ℕ} (p : DiscreteParity) (β : ℂ) (s : FormalSKFields d)
    (i : Fin d) :
    formalBi (formalKMSSK p β s) i =
      let θ := timeReverseKMS d ((paritySigns p).2.1 : ℝ) (by cases p <;> simp)
      let εbi : ℂ := (((paritySigns p).2.1 * (paritySigns p).2.2.1) : ℂ)
      ⟨εbi • (kmsFormal θ β (formalBi s i)).r, εbi • (kmsFormal θ β (formalBi s i)).a⟩ := by
  let θ := timeReverseKMS d ((paritySigns p).2.1 : ℝ) (by cases p <;> simp)
  have hcomm : ∀ (k : ℕ) (u : SmoothField d), di i ((dt ^ k) u) = (dt ^ k) (di i u) := fun k ↦ by
    induction k with
    | zero => intro u; simp [one_apply_eq_self]
    | succ k ih => intro u; rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← dt_di, ih]
  have hdi_comm_eval : ∀ (q : PowerSeries ℂ) (f : FormalField d),
      diFormal i (evalDtSeries q f) = evalDtSeries q (diFormal i f) := fun q f ↦
    PowerSeries.ext fun n ↦ by
      simp only [coeff_diFormal, coeff_evalDtSeries, map_sum, map_smul]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (hcomm k _)
  have hdi_hbar : ∀ f : FormalField d, diFormal i (hbar d * f) = hbar d * diFormal i f := fun f ↦ by
    have hdi1 : di i (1 : SmoothField d) = 0 := by
      rw [← map_one (algebraMap ℂ (SmoothField d)), di_def, dvec_algebraMap]
    rw [diFormal_mul, show diFormal i (hbar d) = 0 from PowerSeries.ext fun n ↦ by
      rw [coeff_diFormal, hbar_def]; by_cases hn : n = 1
      · subst hn; simp [hdi1]
      · simp [PowerSeries.coeff_X, hn], zero_mul, zero_add]
  have hdi_sfSinDiv : ∀ f : FormalField d,
      diFormal i (sfSinDiv β f) = sfSinDiv β (diFormal i f) := fun f ↦ by
    rw [sfSinDiv_def, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hdi_comm_eval,
      ← dtFormal_diFormal]; rfl
  have hmul_sign : ((paritySigns p).2.2.1 : ℂ) * ((paritySigns p).2.1 : ℂ) =
      (((paritySigns p).2.1 * (paritySigns p).2.2.1) : ℂ) := by ring
  have hdi_lift : ∀ f : FormalField d,
      diFormal i (θ.lift f) = ((paritySigns p).2.1 : ℂ) • θ.lift (diFormal i f) :=
    timeReverseKMS_lift_di _ _ i
  have hdi_r : diFormal i (kmsFormal θ β s.phi).r =
      ((paritySigns p).2.1 : ℂ) • (kmsFormal θ β ⟨diFormal i s.phi.r, diFormal i s.phi.a⟩).r := by
    simp only [kmsFormal_r, kmsFormalR_def, hdi_lift]; congr 2
    rw [map_add, map_smul, hdi_hbar, sfC_def, sfS_def, hdi_comm_eval, hdi_comm_eval]
  have hdi_a : diFormal i (kmsFormal θ β s.phi).a =
      ((paritySigns p).2.1 : ℂ) • (kmsFormal θ β ⟨diFormal i s.phi.r, diFormal i s.phi.a⟩).a := by
    simp only [kmsFormal_a, kmsFormalA_def, hdi_lift]; congr 2
    rw [map_add, map_smul, sfC_def, hdi_comm_eval, ← sfC_def, hdi_sfSinDiv]
  refine RAFieldPair.ext ?_ ?_
  · rw [formalBi_r, formalKMSSK_def]; simp only [map_smul]; rw [hdi_r, smul_smul, hmul_sign]
    simp only [kmsFormal_r, kmsFormalR_def, formalBi_r, formalBi_a, map_add, mul_add, smul_add]
    abel
  · rw [formalBi_a, formalKMSSK_def]; simp only [map_smul]; rw [hdi_a, smul_smul, hmul_sign]
    simp only [kmsFormal_a, kmsFormalA_def, formalBi_r, formalBi_a, map_add, smul_add]; abel

/-- KMS transformation of the free $\chi_0$ term (`eq (674–700)`):
$\mathrm{K}(B_{rt} B_{at}) = \tilde\Theta(B_{rt} B_{at}) + \partial_t(\dots)$. -/
theorem kmsFormal_prod_invariant {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (b : RAFieldPair (FormalField d))
    (hr : IsAsymptoticallyStaticFormal b.r) (ha : IsAsymptoticallyStaticFormal b.a) :
    IsDtTotalDeriv ((kmsFormal θ β b).r * (kmsFormal θ β b).a - θ.lift (b.r * b.a)) := by
  have h1 : sfC β b.r * sfSinDiv β b.r = (1 / 2 : ℂ) • sfSinDiv β (b.r * b.r) := by
    refine hbar_mul_injective ?_
    rw [mul_left_comm (hbar d), hbar_mul_sfSinDiv, mul_smul_comm, hbar_mul_sfSinDiv, sfS_mul,
      mul_comm (sfS β b.r), ← two_smul ℂ (sfC β b.r * sfS β b.r), smul_smul]
    norm_num
  have h2 : sfS β b.a * sfC β b.a = (1 / 2 : ℂ) • sfS β (b.a * b.a) := by
    rw [sfS_mul, mul_comm (sfS β b.a), ← two_smul ℂ (sfC β b.a * sfS β b.a), smul_smul]; norm_num
  have hmul : (kmsFormal θ β b).r * (kmsFormal θ β b).a - θ.lift (b.r * b.a) =
      θ.lift ((sfC β (b.r * b.a) - b.r * b.a) + Complex.I • sfSinDiv β (b.r * b.r) +
        (Complex.I / 4) • (hbar d * sfS β (b.a * b.a))) := by
    simp only [kmsFormal_r, kmsFormal_a, kmsFormalR_def, kmsFormalA_def, lift_mul, lift_sub]
    congr 1
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sfC_mul, h1]
    rw [mul_assoc (hbar d) (sfS β b.a) (sfC β b.a), h2, mul_smul_comm, smul_smul,
      show (2 * Complex.I) * (1 / 2 : ℂ) = Complex.I by ring,
      show (Complex.I / 2) * (1 / 2 : ℂ) = Complex.I / 4 by ring,
      show hbar d * sfS β b.a * sfSinDiv β b.r = sfS β b.a * (hbar d * sfSinDiv β b.r) by ring,
      hbar_mul_sfSinDiv, show (2 * Complex.I) * (Complex.I / 2) = -1 by ring_nf; rw [Complex.I_sq],
      neg_one_smul, mul_comm (sfS β b.a) (sfS β b.r)]
    abel
  rw [hmul]
  refine θ.lift_isDtTotalDeriv (isDtTotalDeriv_add (isDtTotalDeriv_add
    (sfC_sub_isDtTotalDeriv β (b.r * b.a) (isAsymptoticallyStaticFormal_mul hr ha))
    (isDtTotalDeriv_smul _ (sfSinDiv_isDtTotalDeriv β (b.r * b.r)
      (isAsymptoticallyStaticFormal_mul hr hr)))) ?_)
  rcases sfS_isDtTotalDeriv β (b.a * b.a) (isAsymptoticallyStaticFormal_mul ha ha) with
    ⟨u, hu, hu_van⟩
  exact ⟨(Complex.I / 4) • (hbar d * u), by rw [map_smul, dtFormal_hbar_mul, ← hu],
    isTimeVanishingFormal_smul _ (isTimeVanishingFormal_hbar_mul hu_van)⟩

/-- KMS transformation of the free $\sigma_0$ dissipative pair (`eq (722–790)`):
$\mathrm{K}(-b_a \partial_t b_r + \frac{i}{\beta} b_a \mathfrak{D} b_a) =
\tilde\Theta(-b_a \partial_t b_r + \frac{i}{\beta} b_a \mathfrak{D} b_a) + \partial_t(\dots)$. -/
theorem kmsFormal_dissipative_pair_invariant {d : ℕ} (θ : KMSDiscreteOp d) {β : ℂ} (hβ : β ≠ 0)
    (b : RAFieldPair (FormalField d))
    (hr : IsAsymptoticallyStaticFormal b.r) (ha : IsAsymptoticallyStaticFormal b.a) :
    IsDtTotalDeriv
      ((-(kmsFormal θ β b).a * dtFormal (kmsFormal θ β b).r +
          (Complex.I / β) • ((kmsFormal θ β b).a * D_op β (kmsFormal θ β b).a)) -
        θ.lift (-b.a * dtFormal b.r + (Complex.I / β) • (b.a * D_op β b.a))) := by
  have hdtR : dtFormal (kmsFormal θ β b).r =
      -θ.lift (sfC β (dtFormal b.r) + (Complex.I / 2) • (hbar d * sfS β (dtFormal b.a))) := by
    rw [kmsFormal_r, kmsFormalR_def, ← neg_neg (dtFormal _), ← θ.lift_dtFormal]
    congr 1; rw [map_add, map_smul, dtFormal_hbar_mul, sfC_def, sfS_def,
      ← evalDtSeries_comm_dtFormal, ← evalDtSeries_comm_dtFormal]
  have hDK : D_op β (kmsFormal θ β b).a =
      θ.lift (D_op β (sfC β b.a) + (Complex.I * β) • dtFormal (sfC β b.r)) := by
    rw [kmsFormal_a, kmsFormalA_def, ← θ.lift_D_op, map_add, map_smul, D_op_comp_sfSinDiv,
      smul_smul, show (2 * Complex.I) * (β / 2) = Complex.I * β by ring]
  have hdiff :
      (-(kmsFormal θ β b).a * dtFormal (kmsFormal θ β b).r +
          (Complex.I / β) • ((kmsFormal θ β b).a * D_op β (kmsFormal θ β b).a)) -
        θ.lift (-b.a * dtFormal b.r + (Complex.I / β) • (b.a * D_op β b.a)) =
        θ.lift ((sfC β (b.r * dtFormal b.a) - b.r * dtFormal b.a) +
          (b.r * dtFormal b.a + b.a * dtFormal b.r) +
          (Complex.I / β) • (sfC β (b.a * D_op β b.a) - b.a * D_op β b.a) +
          (Complex.I / 2) • (hbar d * sfS β (b.a * dtFormal b.a)) -
          dtFormal (sfC β b.r * sfC β b.a) -
          (2 / β) • dtFormal (D2_op β (sfC β b.a) (sfSinDiv β b.r))) := by
    rw [hdtR, hDK, kmsFormal_a, kmsFormalA_def]
    simp only [neg_mul, mul_neg, neg_neg, lift_add, lift_sub, lift_neg, lift_mul, lift_smul]
    congr 1
    have hcomm_C : sfC β (dtFormal b.r) = dtFormal (sfC β b.r) := by
      rw [sfC_def, evalDtSeries_comm_dtFormal]
    have hcomm_Ca : sfC β (dtFormal b.a) = dtFormal (sfC β b.a) := by
      rw [sfC_def, evalDtSeries_comm_dtFormal]
    have hc1 : (Complex.I / β) * (Complex.I * β) = -1 := by field_simp; exact Complex.I_sq
    have hc2 : (Complex.I / β) * (2 * Complex.I) = -(2 / β) := by field_simp; exact Complex.I_sq
    have hc3 : (Complex.I / 2) * (2 * Complex.I) = -1 := by
      rw [show (Complex.I / 2) * (2 * Complex.I) = Complex.I ^ 2 by ring, Complex.I_sq]
    have hc4 : (Complex.I / β) * (β / 2) = Complex.I / 2 := by field_simp
    have hc5 : (Complex.I / β) * (Complex.I * β * (2 * Complex.I)) = -(2 * Complex.I) := by
      field_simp; exact Complex.I_sq
    have hc2b : -(2 / β) * (β / 2) = -1 := by field_simp
    have hSD_S : sfC β b.a * sfS β (dtFormal b.a) =
        sfS β (b.a * dtFormal b.a) - sfS β b.a * sfC β (dtFormal b.a) := by rw [sfS_mul]; abel
    have hCC_D : sfC β b.a * sfC β (D_op β b.a) =
        sfC β (b.a * D_op β b.a) + sfS β b.a * sfS β (D_op β b.a) := by rw [sfC_mul]; abel
    have hSS_r : -(sfS β b.r * sfS β (dtFormal b.a)) =
        sfC β (b.r * dtFormal b.a) - sfC β b.r * sfC β (dtFormal b.a) := by rw [sfC_mul]; abel
    have hD2_rel : sfSinDiv β b.r * D_op β (sfC β b.a) =
        (β / 2) • (sfC β b.a * dtFormal (sfC β b.r)) +
          dtFormal (D2_op β (sfC β b.a) (sfSinDiv β b.r)) := by
      rw [dtFormal_D2_op, D_op_comp_sfSinDiv, mul_smul_comm, add_sub_cancel]
    have hdt_CC : sfC β b.r * sfC β (dtFormal b.a) + sfC β b.a * dtFormal (sfC β b.r) =
        dtFormal (sfC β b.r * sfC β b.a) := by
      rw [dtFormal_mul, hcomm_Ca, add_comm, mul_comm (sfC β b.a)]
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show sfC β b.a * (hbar d * sfS β (dtFormal b.a)) =
        hbar d * (sfC β b.a * sfS β (dtFormal b.a)) by ring,
      show sfSinDiv β b.r * (hbar d * sfS β (dtFormal b.a)) =
        (hbar d * sfSinDiv β b.r) * sfS β (dtFormal b.a) by ring, hbar_mul_sfSinDiv]
    simp only [hc3, neg_one_smul]
    rw [hD2_rel, (sfC_comp_D_op β b.a).symm, hCC_D, hSD_S, hSS_r]
    simp only [smul_add, smul_sub, mul_sub, sfS_comp_D_op, mul_smul_comm, smul_smul, hc1, hc2,
      hc2b, hc4, hc5, one_smul, neg_smul]
    rw [← hdt_CC, ← hcomm_C, ← hcomm_Ca, show sfS β b.a * (hbar d * sfC β (dtFormal b.a)) =
      hbar d * (sfS β b.a * sfC β (dtFormal b.a)) by ring]
    abel
  rw [hdiff]; refine θ.lift_isDtTotalDeriv ?_
  have hdta := isAsymptoticallyStaticFormal_dtFormal ha
  refine isDtTotalDeriv_sub (isDtTotalDeriv_sub (isDtTotalDeriv_add (isDtTotalDeriv_add
    (isDtTotalDeriv_add (sfC_sub_isDtTotalDeriv β _ (isAsymptoticallyStaticFormal_mul hr hdta))
      (by rw [show b.r * dtFormal b.a + b.a * dtFormal b.r = dtFormal (b.r * b.a) by
            rw [dtFormal_mul, add_comm, mul_comm (dtFormal b.r) b.a]]
          exact isDtTotalDeriv_dtFormal_of_isAsymptoticallyStatic
            (isAsymptoticallyStaticFormal_mul hr ha)))
    (isDtTotalDeriv_smul _ (sfC_sub_isDtTotalDeriv β _
      (isAsymptoticallyStaticFormal_mul ha (isAsymptoticallyStaticFormal_D_op β ha))))) ?_)
    (isDtTotalDeriv_dtFormal_of_isAsymptoticallyStatic
      (isAsymptoticallyStaticFormal_mul (isAsymptoticallyStaticFormal_sfC β hr)
        (isAsymptoticallyStaticFormal_sfC β ha))))
    (isDtTotalDeriv_smul _ (isDtTotalDeriv_dtFormal_of_isTimeVanishing
      (isTimeVanishingFormal_D2_op β (isAsymptoticallyStaticFormal_sfC β ha)
        (isAsymptoticallyStaticFormal_sfSinDiv β hr))))
  rcases sfS_isDtTotalDeriv β (b.a * dtFormal b.a) (isAsymptoticallyStaticFormal_mul ha hdta) with
    ⟨u, hu, hu_van⟩
  exact ⟨(Complex.I / 2) • (hbar d * u), by rw [map_smul, dtFormal_hbar_mul, ← hu],
    isTimeVanishingFormal_smul _ (isTimeVanishingFormal_hbar_mul hu_van)⟩

/-- Leading SK unitarity constraints (`eq (425–430)` & `562–566`) for `freeQuantumLagrangian`:
vanishing at `B_a = 0`, anti-conjugate parity under `B_a ↦ -B_a`, and non-negative
imaginary part at order $\hbar^0$ when $\beta > 0, \sigma_0 \ge 0$. -/
theorem freeQuantumLagrangian_unitarity_zero {d : ℕ} (n₀ χ₀ σ₀ β : ℂ) (s : FormalSKFields d)
    (hbt : (formalBt s).a = 0) (hbi : ∀ i : Fin d, (formalBi s i).a = 0) :
    freeQuantumLagrangian n₀ χ₀ σ₀ β s = 0 := by
  rw [freeQuantumLagrangian_def, hbt]; simp_rw [hbi]; simp

private lemma sum_smoothField_apply {d : ℕ} {ι : Type*} (s0 : Finset ι) (g : ι → SmoothField d)
    (q : Spacetime d) : (∑ i ∈ s0, g i) q = ∑ i ∈ s0, g i q := by
  classical
  induction s0 using Finset.induction with
  | empty => simp
  | @insert i s0 hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, SmoothField.add_apply, ih]

private lemma isRealSmooth_dt {d : ℕ} {f : SmoothField d}
    (hf : ∀ x : Spacetime d, (f x).im = 0) (x : Spacetime d) : (dt f x).im = 0 := by
  have hfd : DifferentiableAt ℝ (f : Spacetime d → ℂ) x :=
    (f.contDiff.differentiable (by simp)).differentiableAt
  have hfd0 : HasFDerivAt (Complex.imCLM ∘ (f : Spacetime d → ℂ))
      (0 : Spacetime d →L[ℝ] ℝ) x := by
    rw [show Complex.imCLM ∘ (f : Spacetime d → ℂ) = fun _ ↦ (0 : ℝ) from funext hf]
    exact hasFDerivAt_const (0 : ℝ) x
  simpa [dt_apply] using congrArg (fun L : Spacetime d →L[ℝ] ℝ ↦ L (1, 0))
    ((Complex.imCLM.hasFDerivAt.comp x hfd.hasFDerivAt).unique hfd0)

private lemma isRealSmooth_dt_pow {d : ℕ} (k : ℕ) {f : SmoothField d}
    (hf : ∀ x : Spacetime d, (f x).im = 0) (x : Spacetime d) : ((dt ^ k) f x).im = 0 := by
  induction k generalizing x with
  | zero => simpa [one_apply_eq_self] using hf x
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact isRealSmooth_dt ih x

private lemma coeff_cotMulXSeries_im (k : ℕ) : (PowerSeries.coeff k cotMulXSeries).im = 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases eq_or_ne m 0 with rfl | _
    · simp
    · rw [← two_mul, cotMulXSeries_def, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X,
        ite_eq_right (by omega : 2 * m ≠ 1), smul_zero, zero_add, PowerSeries.coeff_rescale]
      simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, eq_ratCast]
      have hre : (2 * Complex.I) ^ (2 * m) = (((-4 : ℝ) ^ m : ℝ) : ℂ) := by
        rw [mul_pow, pow_mul, pow_mul, Complex.I_sq, ← mul_pow]; push_cast; norm_num
      rw [hre, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_im]
  · rw [coeff_cotMulXSeries_odd m, Complex.zero_im]

private lemma isRealFormal_D_op {d : ℕ} (β : ℝ) {f : FormalField d}
    (hf : ∀ n (x : Spacetime d), (PowerSeries.coeff n f x).im = 0)
    (n : ℕ) (x : Spacetime d) : (PowerSeries.coeff n (D_op (β : ℂ) f) x).im = 0 := by
  rw [D_op_def, coeff_evalDtSeries, sum_smoothField_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [SmoothField.smul_apply, PowerSeries.coeff_rescale, Complex.mul_im]
  have hp : (((β : ℂ) / 2) ^ k).im = 0 := by
    rw [show (β : ℂ) / 2 = ((β / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_pow,
      Complex.ofReal_im]
  have hc : (((β : ℂ) / 2) ^ k * PowerSeries.coeff k cotMulXSeries).im = 0 := by
    rw [Complex.mul_im, coeff_cotMulXSeries_im, hp, mul_zero, zero_mul, add_zero]
  rw [hc, zero_mul, add_zero, isRealSmooth_dt_pow k (hf (n - k)) x, mul_zero]

/-- SK unitarity constraint 2 (`eq (426–427)`): all-orders anti-conjugate parity
$S_{\mathrm{free}}[B_r, -B_a] = -S_{\mathrm{free}}^*[B_r, B_a]$ on real formal fields and real
nonzero $\beta$. -/
theorem freeQuantumLagrangian_negNoise {d : ℕ} {n₀ χ₀ σ₀ β : ℝ} (hβ : β ≠ 0)
    (s : FormalSKFields d)
    (hbtr : ∀ n (x : Spacetime d), (PowerSeries.coeff n (formalBt s).r x).im = 0)
    (hbta : ∀ n (x : Spacetime d), (PowerSeries.coeff n (formalBt s).a x).im = 0)
    (hbir : ∀ i n (x : Spacetime d), (PowerSeries.coeff n (formalBi s i).r x).im = 0)
    (hbia : ∀ i n (x : Spacetime d), (PowerSeries.coeff n (formalBi s i).a x).im = 0)
    (n : ℕ) (x : Spacetime d) :
    PowerSeries.coeff n
        (freeQuantumLagrangian (n₀ : ℂ) (χ₀ : ℂ) (σ₀ : ℂ) (β : ℂ) (formalNegNoiseSK s)) x =
      -star (PowerSeries.coeff n
        (freeQuantumLagrangian (n₀ : ℂ) (χ₀ : ℂ) (σ₀ : ℂ) (β : ℂ) s) x) := by
  have hmul_im : ∀ {u v : FormalField d}, (∀ m y, (PowerSeries.coeff m u y).im = 0) →
      (∀ m y, (PowerSeries.coeff m v y).im = 0) → ∀ m y, (PowerSeries.coeff m (u * v) y).im = 0 :=
    fun hu hv m y ↦ by
      rw [PowerSeries.coeff_mul, sum_smoothField_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun kl _ ↦ by
        rw [SmoothField.mul_apply, Complex.mul_im, hu kl.1 y, hv kl.2 y, zero_mul, mul_zero,
          add_zero]
  have hsm_im : ∀ (c : ℝ) {u : FormalField d}, (∀ m y, (PowerSeries.coeff m u y).im = 0) →
      (PowerSeries.coeff n ((c : ℂ) • u) x).im = 0 := fun c {u} hu ↦ by
    rw [PowerSeries.coeff_smul, SmoothField.smul_apply, Complex.mul_im, Complex.ofReal_im,
      zero_mul, add_zero, hu n x, mul_zero]
  let A : FormalField d := (n₀ : ℂ) • (formalBt s).a +
    (χ₀ : ℂ) • ((formalBt s).r * (formalBt s).a) -
    (σ₀ : ℂ) • ∑ i : Fin d, (formalBi s i).a * dtFormal (formalBi s i).r
  let B : FormalField d := ∑ i : Fin d, (formalBi s i).a * D_op (β : ℂ) (formalBi s i).a
  have hA_im : (PowerSeries.coeff n A x).im = 0 := by
    rw [map_sub, map_add, SmoothField.sub_apply, SmoothField.add_apply, Complex.sub_im,
      Complex.add_im, hsm_im n₀ hbta, hsm_im χ₀ (hmul_im hbtr hbta), hsm_im σ₀ fun m y ↦ by
        rw [map_sum, sum_smoothField_apply, Complex.im_sum]
        exact Finset.sum_eq_zero fun i _ ↦ hmul_im (hbia i) (fun k z ↦ by
          rw [coeff_dtFormal]; exact isRealSmooth_dt (hbir i k) z) m y]
    ring
  have hB_im : (PowerSeries.coeff n B x).im = 0 := by
    rw [map_sum, sum_smoothField_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hmul_im (hbia i) (isRealFormal_D_op β (hbia i)) n x
  have hL_neg : freeQuantumLagrangian (n₀ : ℂ) (χ₀ : ℂ) (σ₀ : ℂ) (β : ℂ)
      (formalNegNoiseSK s) = -A + (Complex.I / (β : ℂ) * (σ₀ : ℂ)) • B := by
    rw [freeQuantumLagrangian_def, formalBt_formalNegNoiseSK]; simp_rw [formalBi_formalNegNoiseSK]
    dsimp only [A, B]
    simp only [map_neg, mul_neg, neg_mul, smul_neg, neg_neg, Finset.sum_neg_distrib, neg_sub]
    abel
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hIβ0 : -(starRingEnd ℂ (Complex.I / (β : ℂ))) = Complex.I / (β : ℂ) := by
    rw [map_div₀, Complex.conj_I, Complex.conj_ofReal]
    apply mul_right_cancel₀ hβC
    rw [neg_mul, div_mul_cancel₀ _ hβC, div_mul_cancel₀ _ hβC, neg_neg]
  have hIβ : -(starRingEnd ℂ (Complex.I / (β : ℂ) * (σ₀ : ℂ))) =
      Complex.I / (β : ℂ) * (σ₀ : ℂ) := by
    rw [map_mul, Complex.conj_ofReal, ← neg_mul, hIβ0]
  rw [hL_neg, freeQuantumLagrangian_def]
  change PowerSeries.coeff n (-A + (Complex.I / (β : ℂ) * (σ₀ : ℂ)) • B) x =
    -star (PowerSeries.coeff n (A + (Complex.I / (β : ℂ) * (σ₀ : ℂ)) • B) x)
  have hstarA : starRingEnd ℂ (PowerSeries.coeff n A x) = PowerSeries.coeff n A x :=
    Complex.ext rfl (by simp [hA_im])
  have hstarB : starRingEnd ℂ (PowerSeries.coeff n B x) = PowerSeries.coeff n B x :=
    Complex.ext rfl (by simp [hB_im])
  simp only [map_add, map_neg, PowerSeries.coeff_smul, SmoothField.add_apply, SmoothField.neg_apply,
    SmoothField.smul_apply, Complex.star_def, hstarA]
  rw [map_mul (starRingEnd ℂ) _ (PowerSeries.coeff n B x), hstarB, neg_add, ← neg_mul, hIβ]

theorem freeQuantumLagrangian_imag_nonneg_coeff_zero {d : ℕ} {n₀ χ₀ σ₀ β : ℝ}
    (hσ : 0 ≤ σ₀) (hβ : 0 < β) (s : SKFields d)
    (hbr : ∀ p : Spacetime d, ((fieldBt s).r p).im = 0)
    (hba : ∀ p : Spacetime d, ((fieldBt s).a p).im = 0)
    (hbir : ∀ i p, (dt (fieldBi s i).r p).im = 0)
    (hbia : ∀ i p, ((fieldBi s i).a p).im = 0) (p : Spacetime d) :
    0 ≤ (PowerSeries.coeff 0 (freeQuantumLagrangian (n₀ : ℂ) (χ₀ : ℂ) (σ₀ : ℂ) (β : ℂ)
      (liftSKFields s)) p).im := by
  have hc_dt : ∀ f : FormalField d, PowerSeries.constantCoeff (dtFormal f) =
      dt (PowerSeries.constantCoeff f) := fun f ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_dtFormal,
      PowerSeries.coeff_zero_eq_constantCoeff]
  have hc_di : ∀ (i : Fin d) (f : FormalField d), PowerSeries.constantCoeff (diFormal i f) =
      di i (PowerSeries.constantCoeff f) := fun i f ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_diFormal,
      PowerSeries.coeff_zero_eq_constantCoeff]
  have hc_D : ∀ f : FormalField d, PowerSeries.constantCoeff (D_op (β : ℂ) f) =
      PowerSeries.constantCoeff f := fun f ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, D_op_coeff_zero,
      PowerSeries.coeff_zero_eq_constantCoeff]
  have him0 : ∀ (r : ℝ) (z : ℂ), z.im = 0 → ((r : ℂ) * z).im = 0 := fun r z hz ↦ by
    rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, hz, mul_zero]
  have him_mul : ∀ {z w : ℂ}, z.im = 0 → w.im = 0 → (z * w).im = 0 := fun hz hw ↦ by
    rw [Complex.mul_im, hz, hw, zero_mul, mul_zero, add_zero]
  rw [freeQuantumLagrangian_def, PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [liftSKFields, formalBt_r, formalBt_a, formalBi_r, formalBi_a, hc_dt, hc_di, hc_D,
    map_add, map_sub, map_mul, map_sum, PowerSeries.constantCoeff_smul, liftField_def,
    PowerSeries.constantCoeff_C, SmoothField.add_apply, SmoothField.sub_apply,
    SmoothField.mul_apply, SmoothField.smul_apply, sum_smoothField_apply, Complex.add_im,
    Complex.sub_im]
  have hbt_r0 : (dt s.phi.r p + s.gaugeT.r p).im = 0 := by
    rw [← SmoothField.add_apply, ← fieldBt_r]; exact hbr p
  have hbt_a0 : (dt s.phi.a p + s.gaugeT.a p).im = 0 := by
    rw [← SmoothField.add_apply, ← fieldBt_a]; exact hba p
  have hbi_a0 : ∀ i, (di i s.phi.a p + (s.gaugeX i).a p).im = 0 := fun i ↦ by
    rw [← SmoothField.add_apply, ← fieldBi_a]; exact hbia i p
  have hbi_r0 : ∀ i, (dt (di i s.phi.r) p + dt (s.gaugeX i).r p).im = 0 := fun i ↦ by
    rw [← SmoothField.add_apply, ← map_add dt, ← fieldBi_r]; exact hbir i p
  have h1 := him0 n₀ _ hbt_a0
  have h2 := him0 χ₀ _ (him_mul hbt_r0 hbt_a0)
  have h3 : ((σ₀ : ℂ) * ∑ i : Fin d, (di i s.phi.a p + (s.gaugeX i).a p) *
      (dt (di i s.phi.r) p + dt (s.gaugeX i).r p)).im = 0 := him0 σ₀ _ (by
    rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i _ ↦ him_mul (hbi_a0 i) (hbi_r0 i))
  have h4 : (Complex.I / (β : ℂ) * (σ₀ : ℂ) * ∑ i : Fin d, (di i s.phi.a p + (s.gaugeX i).a p) *
      (di i s.phi.a p + (s.gaugeX i).a p)).im =
      (1 / β * σ₀) * ∑ i : Fin d, ((fieldBi s i).a p).re ^ 2 := by
    have him : ∀ i, ((di i s.phi.a p + (s.gaugeX i).a p) *
        (di i s.phi.a p + (s.gaugeX i).a p)).im = 0 := fun i ↦ him_mul (hbi_a0 i) (hbi_a0 i)
    have hre : ∀ i, ((di i s.phi.a p + (s.gaugeX i).a p) *
        (di i s.phi.a p + (s.gaugeX i).a p)).re = ((fieldBi s i).a p).re ^ 2 := fun i ↦ by
      rw [Complex.mul_re, hbi_a0 i, mul_zero, sub_zero, sq, fieldBi_a, SmoothField.add_apply]
    rw [Complex.mul_im, Complex.im_sum, Complex.re_sum]
    simp_rw [hre, him, Finset.sum_const_zero, mul_zero, zero_add]
    rw [show (Complex.I / (β : ℂ) * (σ₀ : ℂ)).im = 1 / β * σ₀ by
      simp [Complex.div_ofReal_im, Complex.I_im, Complex.I_re]]
  rw [h1, h2, h3, h4]
  simpa using mul_nonneg (mul_nonneg (one_div_nonneg.mpr hβ.le) hσ)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- KMS invariance of `freeQuantumLagrangian` (`eq (672–791)`) for any `KMSDiscreteOp θ` and
arbitrary discrete parity signs `εT, εI ∈ {±1}` (`εT ^ 2 = 1`, `εI ^ 2 = 1`) on `B_t` and `B_i`,
covering all four discrete symmetries `T`, `PT`, `CT`, and `CPT` (`tab:CPT`): the `χ₀` and `σ₀`
terms are invariant for any choice of `(εT, εI)`, while the `n₀` charge-density term requires
`εT * n₀ = n₀` (automatically satisfied for `T/PT`, and forcing `n₀ = 0` for `C`-odd `CT/CPT`). -/
theorem freeQuantumLagrangian_kms {d : ℕ} (θ : KMSDiscreteOp d) {β : ℂ} (hβ : β ≠ 0)
    {εT εI : ℂ} (hεT : εT ^ 2 = 1) (hεI : εI ^ 2 = 1)
    (n₀ χ₀ σ₀ : ℂ) (hn₀ : εT * n₀ = n₀) (s sK : FormalSKFields d)
    (htK : formalBt sK =
      ⟨εT • (kmsFormal θ β (formalBt s)).r, εT • (kmsFormal θ β (formalBt s)).a⟩)
    (hiK : ∀ i : Fin d, formalBi sK i =
      ⟨εI • (kmsFormal θ β (formalBi s i)).r, εI • (kmsFormal θ β (formalBi s i)).a⟩)
    (hbt_r : IsAsymptoticallyStaticFormal (formalBt s).r)
    (hbt_a : IsAsymptoticallyStaticFormal (formalBt s).a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv
      (freeQuantumLagrangian n₀ χ₀ σ₀ β sK -
        θ.lift (freeQuantumLagrangian n₀ χ₀ σ₀ β s)) := by
  have hεT2 : εT * εT = 1 := by linear_combination hεT
  have hεI2 : εI * εI = 1 := by linear_combination hεI
  rw [freeQuantumLagrangian_def, freeQuantumLagrangian_def, htK]
  simp_rw [hiK]
  have hn : IsDtTotalDeriv
      (n₀ • (εT • (kmsFormal θ β (formalBt s)).a) - θ.lift (n₀ • (formalBt s).a)) := by
    rw [smul_smul, mul_comm n₀ εT, hn₀, kmsFormal_a, kmsFormalA_def, lift_smul, lift_sub,
      ← smul_sub, _root_.map_smul θ.lift]
    refine isDtTotalDeriv_smul n₀ (θ.lift_isDtTotalDeriv ?_)
    rw [add_sub_right_comm]
    exact isDtTotalDeriv_add (sfC_sub_isDtTotalDeriv β _ hbt_a)
      (isDtTotalDeriv_smul _ (sfSinDiv_isDtTotalDeriv β _ hbt_r))
  have hchi : IsDtTotalDeriv
      (χ₀ • ((εT • (kmsFormal θ β (formalBt s)).r) * (εT • (kmsFormal θ β (formalBt s)).a)) -
        θ.lift (χ₀ • ((formalBt s).r * (formalBt s).a))) := by
    rw [smul_mul_smul_comm, hεT2, one_smul, _root_.map_smul, ← smul_sub]
    exact isDtTotalDeriv_smul χ₀ (kmsFormal_prod_invariant θ β (formalBt s) hbt_r hbt_a)
  have hsig : IsDtTotalDeriv (σ₀ • ∑ i : Fin d,
      ((-(kmsFormal θ β (formalBi s i)).a * dtFormal (kmsFormal θ β (formalBi s i)).r +
          (Complex.I / β) • ((kmsFormal θ β (formalBi s i)).a *
            D_op β (kmsFormal θ β (formalBi s i)).a)) -
        θ.lift (-(formalBi s i).a * dtFormal (formalBi s i).r +
          (Complex.I / β) • ((formalBi s i).a * D_op β (formalBi s i).a)))) :=
    isDtTotalDeriv_smul σ₀ (isDtTotalDeriv_sum Finset.univ _ fun i _ ↦
      kmsFormal_dissipative_pair_invariant θ hβ (formalBi s i) (hbi_r i) (hbi_a i))
  convert isDtTotalDeriv_add (isDtTotalDeriv_add hn hchi) hsig using 1
  simp only [map_smul, smul_mul_smul_comm, hεT2, hεI2, one_smul, _root_.map_add, _root_.map_sub,
    _root_.map_neg, _root_.map_smul, _root_.map_sum, mul_comm (Complex.I / β) σ₀, ← smul_smul,
    Finset.smul_sum, smul_add, smul_sub, smul_neg, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_mul]
  abel

/-- KMS invariance of `freeQuantumLagrangian` under all four discrete symmetries
`p ∈ {T, PT, CT, CPT}` (`tab:CPT`, `eq (672–791)`). -/
theorem freeQuantumLagrangian_kms_parity {d : ℕ} (p : DiscreteParity) {β : ℂ} (hβ : β ≠ 0)
    (n₀ χ₀ σ₀ : ℂ) (hn₀ : p = .T ∨ p = .PT ∨ n₀ = 0) (s : FormalSKFields d)
    (hbt_r : IsAsymptoticallyStaticFormal (formalBt s).r)
    (hbt_a : IsAsymptoticallyStaticFormal (formalBt s).a)
    (hbi_r : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).r)
    (hbi_a : ∀ i : Fin d, IsAsymptoticallyStaticFormal (formalBi s i).a) :
    IsDtTotalDeriv
      (freeQuantumLagrangian n₀ χ₀ σ₀ β (formalKMSSK p β s) -
        (timeReverseKMS d ((paritySigns p).2.1 : ℝ) (by cases p <;> simp)).lift
          (freeQuantumLagrangian n₀ χ₀ σ₀ β s)) := by
  let θ := timeReverseKMS d ((paritySigns p).2.1 : ℝ) (by cases p <;> simp)
  have hεT : ((paritySigns p).2.2.2 : ℂ) ^ 2 = 1 := by cases p <;> simp
  have hεI : (((paritySigns p).2.1 * (paritySigns p).2.2.1) : ℂ) ^ 2 = 1 := by cases p <;> simp
  have hn : ((paritySigns p).2.2.2 : ℂ) * n₀ = n₀ := by
    rcases hn₀ with rfl | rfl | rfl <;> simp
  exact freeQuantumLagrangian_kms θ hβ hεT hεI n₀ χ₀ σ₀ hn s (formalKMSSK p β s)
    (formalBt_formalKMSSK p β s) (formalBi_formalKMSSK p β s) hbt_r hbt_a hbi_r hbi_a

/-- Joint non-vacuity witness for `freeQuantumLagrangian_kms_parity` across all four discrete
symmetries `T`, `PT`, `CT`, and `CPT` on a non-zero time-vanishing formal SK configuration. -/
theorem freeQuantumLagrangian_kms_nonvacuous (p : DiscreteParity) :
    ∃ (n₀ χ₀ σ₀ β : ℂ) (s : FormalSKFields 1),
      β ≠ 0 ∧ (p = .T ∨ p = .PT ∨ n₀ = 0) ∧
      IsAsymptoticallyStaticFormal (formalBt s).r ∧
      IsAsymptoticallyStaticFormal (formalBt s).a ∧
      (∀ i : Fin 1, IsAsymptoticallyStaticFormal (formalBi s i).r) ∧
      (∀ i : Fin 1, IsAsymptoticallyStaticFormal (formalBi s i).a) ∧
      freeQuantumLagrangian n₀ χ₀ σ₀ β s ≠ 0 ∧
      IsDtTotalDeriv
        (freeQuantumLagrangian n₀ χ₀ σ₀ β (formalKMSSK p β s) -
          (timeReverseKMS 1 ((paritySigns p).2.1 : ℝ) (by cases p <;> simp)).lift
            (freeQuantumLagrangian n₀ χ₀ σ₀ β s)) := by
  let g : FormalField 1 := liftField (gaussianTime 1)
  let s : FormalSKFields 1 := ⟨⟨0, 0⟩, ⟨g, g⟩, fun _ ↦ ⟨0, g⟩⟩
  let n₀ : ℂ := match p with | .T | .PT => 1 | .CT | .CPT => 0
  have hg_st : IsAsymptoticallyStaticFormal g :=
    isAsymptoticallyStaticFormal_of_isTimeVanishing
      (isTimeVanishingFormal_liftField gaussianTime_isTimeVanishing)
  have hbtr : IsAsymptoticallyStaticFormal (formalBt s).r := by simpa [formalBt_r, s] using hg_st
  have hbta : IsAsymptoticallyStaticFormal (formalBt s).a := by simpa [formalBt_a, s] using hg_st
  have hbir : ∀ i : Fin 1, IsAsymptoticallyStaticFormal (formalBi s i).r := fun _ ↦ by
    simpa [formalBi_r, s] using isAsymptoticallyStaticFormal_zero
  have hbia : ∀ i : Fin 1, IsAsymptoticallyStaticFormal (formalBi s i).a := fun _ ↦ by
    simpa [formalBi_a, s] using hg_st
  have hn₀ : p = .T ∨ p = .PT ∨ n₀ = 0 := by cases p <;> simp [n₀]
  have hne : freeQuantumLagrangian n₀ 1 1 1 s ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : FormalField 1 ↦ (PowerSeries.coeff 0 u 0).im) h0
    have hD0 : PowerSeries.constantCoeff (D_op 1 g) = gaussianTime 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, D_op_coeff_zero,
        PowerSeries.coeff_zero_eq_constantCoeff]
      simp [g, liftField_def]
    rw [freeQuantumLagrangian_def] at hc
    simp only [s, formalBt_r, formalBt_a, formalBi_r, formalBi_a, map_zero, zero_add, add_zero,
      mul_zero, Finset.sum_const_zero, smul_zero, sub_zero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, div_one, mul_one, one_smul, map_add, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hD0] at hc
    simp only [g, liftField_def, PowerSeries.constantCoeff_C, SmoothField.add_apply,
      SmoothField.smul_apply, SmoothField.mul_apply, SmoothField.zero_apply,
      gaussianTime_apply] at hc
    have hn_im : n₀.im = 0 := by cases p <;> simp [n₀]
    simp [hn_im] at hc
  exact ⟨n₀, 1, 1, 1, s, one_ne_zero, hn₀, hbtr, hbta, hbir, hbia, hne,
    freeQuantumLagrangian_kms_parity p one_ne_zero n₀ 1 1 hn₀ s hbtr hbta hbir hbia⟩

end

end FormalSKAndFree

section OddIBPAndInvariants

@[expose] public section

/-- KMS-invariant linear combination $\mathfrak{L}_1[F] = F_a$ (`eq (857)`). -/
def L1_op {d : ℕ} (p : RAFieldPair (FormalField d)) : FormalField d :=
  p.a

/-- KMS-invariant bilinear combination (`eq (860–864)`):
$\mathfrak{L}_2[F, G] = i F_a G_a - \frac{1}{\hbar}(F_a \frac{\mathsf{S}}{\mathsf{C}} G_r +
G_a \frac{\mathsf{S}}{\mathsf{C}} F_r)$. -/
noncomputable def L2_op {d : ℕ} (β : ℂ) (p q : RAFieldPair (FormalField d)) : FormalField d :=
  Complex.I • (p.a * q.a) - (p.a * sfTDiv β q.r + q.a * sfTDiv β p.r)

/-- KMS-invariant trilinear combination $\mathfrak{L}_3[F, G, H]$ (`eq (930–933)`). -/
noncomputable def L3_op {d : ℕ} (β : ℂ) (p q h : RAFieldPair (FormalField d)) : FormalField d :=
  (h.r * p.a - (Complex.I / 2) • (hbar d * h.a * sfT β p.a)) *
      (Complex.I • q.a - (2 : ℂ) • sfTDiv β q.r) +
    (h.r * q.a - (Complex.I / 2) • (hbar d * h.a * sfT β q.a)) *
      (Complex.I • p.a - (2 : ℂ) • sfTDiv β p.r)

end

public section

theorem L1_op_def {d : ℕ} (p : RAFieldPair (FormalField d)) : L1_op p = p.a := rfl

theorem L2_op_def {d : ℕ} (β : ℂ) (p q : RAFieldPair (FormalField d)) :
    L2_op β p q = Complex.I • (p.a * q.a) - (p.a * sfTDiv β q.r + q.a * sfTDiv β p.r) := rfl

theorem L3_op_def {d : ℕ} (β : ℂ) (p q h : RAFieldPair (FormalField d)) :
    L3_op β p q h =
      (h.r * p.a - (Complex.I / 2) • (hbar d * h.a * sfT β p.a)) *
          (Complex.I • q.a - (2 : ℂ) • sfTDiv β q.r) +
        (h.r * q.a - (Complex.I / 2) • (hbar d * h.a * sfT β q.a)) *
          (Complex.I • p.a - (2 : ℂ) • sfTDiv β p.r) := rfl

theorem KMSDiscreteOp.lift_sfTDiv {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (f : FormalField d) :
    θ.lift (sfTDiv β f) = -sfTDiv β (θ.lift f) := by
  rw [sfTDiv_def, LinearMap.comp_apply, LinearMap.smul_apply, _root_.map_smul,
    θ.lift_evalDtSeries_even (fun k ↦ ?_), θ.lift_dtFormal, _root_.map_neg, smul_neg]
  · rfl
  · rw [PowerSeries.coeff_rescale, tanDivXSeries_def, PowerSeries.coeff_mk,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega, coeff_tanSeries_even, mul_zero]

private theorem evalDtSeries_odd_ibp_of_isTimeVanishing {d : ℕ} {p : PowerSeries ℂ}
    (hp : ∀ k : ℕ, PowerSeries.coeff (2 * k) p = 0) (f g : FormalField d)
    (hf : IsTimeVanishingFormal f) (hg : IsTimeVanishingFormal g) :
    IsDtTotalDeriv (g * evalDtSeries p f + f * evalDtSeries p g) := by
  let antid : FormalField d := PowerSeries.mk fun r ↦
    ∑ m ∈ Finset.range ((r + 1) / 2), PowerSeries.coeff (2 * m + 1) p •
      ∑ k ∈ Finset.range (r - (2 * m + 1) + 1), ∑ j ∈ Finset.range (2 * m + 1),
        (-1 : ℂ) ^ j • (((dt ^ j) (PowerSeries.coeff k f)) *
          ((dt ^ (2 * m - j)) (PowerSeries.coeff (r - (2 * m + 1) - k) g)))
  refine ⟨antid, PowerSeries.ext fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [coeff_dtFormal, PowerSeries.coeff_mk, map_sum]
    let term : ℕ → ℕ → SmoothField d := fun q k ↦ PowerSeries.coeff q p •
      ((dt ^ q) (PowerSeries.coeff k f) * PowerSeries.coeff (r - q - k) g +
        PowerSeries.coeff k f * (dt ^ q) (PowerSeries.coeff (r - q - k) g))
    have hLHS :
        (∑ m ∈ Finset.range ((r + 1) / 2), dt (PowerSeries.coeff (2 * m + 1) p •
            ∑ k ∈ Finset.range (r - (2 * m + 1) + 1), ∑ j ∈ Finset.range (2 * m + 1),
              (-1 : ℂ) ^ j • (((dt ^ j) (PowerSeries.coeff k f)) *
                ((dt ^ (2 * m - j)) (PowerSeries.coeff (r - (2 * m + 1) - k) g))))) =
          ∑ m ∈ Finset.range ((r + 1) / 2), ∑ k ∈ Finset.range (r - (2 * m + 1) + 1),
            term (2 * m + 1) k := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hibp := ibp_dt_sum (2 * m + 1)
        (PowerSeries.coeff k f) (PowerSeries.coeff (r - (2 * m + 1) - k) g)
      simp only [Nat.add_sub_cancel, (odd_two_mul_add_one m).neg_one_pow, neg_one_smul,
        sub_neg_eq_add] at hibp
      rw [hibp, add_comm (PowerSeries.coeff k f * _)]
    have hLHS' :
        (∑ m ∈ Finset.range ((r + 1) / 2), ∑ k ∈ Finset.range (r - (2 * m + 1) + 1),
            term (2 * m + 1) k) =
          ∑ q ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (r - q + 1), term q k := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun q ↦ q % 2 = 1)]
      have heven0 : ∑ q ∈ (Finset.range (r + 1)).filter (fun q ↦ ¬ q % 2 = 1),
          ∑ k ∈ Finset.range (r - q + 1), term q k = 0 := Finset.sum_eq_zero fun q hq ↦ by
        have hmod : q % 2 = 0 := by have := (Finset.mem_filter.mp hq).2; omega
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod; simp [term, hp m]
      rw [heven0, add_zero]
      refine Finset.sum_bij' (fun m _ ↦ 2 * m + 1) (fun q _ ↦ q / 2)
        (fun m hm ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
        (fun q hq ↦ Finset.mem_range.mpr (by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
          have := (Finset.mem_filter.mp hq).2; omega))
        (fun _ _ ↦ by omega)
        (fun q hq ↦ by have := (Finset.mem_filter.mp hq).2; omega) (fun _ _ ↦ rfl)
    rw [hLHS, hLHS']; symm
    rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_evalDtSeries, Finset.mul_sum, mul_smul_comm]
    rw [coeff_mul_evalDtSeries_swap p f g r, coeff_evalDtSeries_mul_swap p f g r,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [term]; rw [smul_add]
  · rw [PowerSeries.coeff_mk]
    exact isTimeVanishing_sum _ _ fun m _ ↦ isTimeVanishing_smul _
      (isTimeVanishing_sum _ _ fun k _ ↦ isTimeVanishing_sum _ _ fun j _ ↦
        isTimeVanishing_smul _ (isTimeVanishing_mul (isTimeVanishing_dt_pow j (hf k))
          (isTimeVanishing_dt_pow (2 * m - j) (hg (r - (2 * m + 1) - k)))))

theorem evalDtSeries_odd_ibp {d : ℕ} {p : PowerSeries ℂ}
    (hp : ∀ k : ℕ, PowerSeries.coeff (2 * k) p = 0) (f g : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsDtTotalDeriv (g * evalDtSeries p f + f * evalDtSeries p g) := by
  let cf : FormalField d := PowerSeries.mk fun n ↦ Classical.choose (hf n)
  let cg : FormalField d := PowerSeries.mk fun n ↦ Classical.choose (hg n)
  have hdt_cf : dtFormal cf = 0 := PowerSeries.ext fun n ↦ by
    rw [coeff_dtFormal, PowerSeries.coeff_mk, map_zero]; exact (Classical.choose_spec (hf n)).1
  have hdt_cg : dtFormal cg = 0 := PowerSeries.ext fun n ↦ by
    rw [coeff_dtFormal, PowerSeries.coeff_mk, map_zero]; exact (Classical.choose_spec (hg n)).1
  have hf_van : IsTimeVanishingFormal (f - cf) := fun n ↦ by
    rw [map_sub, PowerSeries.coeff_mk]; exact (Classical.choose_spec (hf n)).2
  have hg_van : IsTimeVanishingFormal (g - cg) := fun n ↦ by
    rw [map_sub, PowerSeries.coeff_mk]; exact (Classical.choose_spec (hg n)).2
  have hp0 : PowerSeries.constantCoeff p = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hp 0
  have heval_dt0 : ∀ c : FormalField d, dtFormal c = 0 → evalDtSeries p c = 0 := fun c hc ↦
    PowerSeries.ext fun n ↦ by
      rw [coeff_evalDtSeries, map_zero]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      cases k with
      | zero => simp [hp 0]
      | succ m =>
        have hdc : dt (PowerSeries.coeff (n - (m + 1)) c) = 0 := by
          simpa [coeff_dtFormal] using congrArg (PowerSeries.coeff (n - (m + 1))) hc
        rw [pow_succ, mul_apply_eq_comp, hdc, map_zero, smul_zero]
  have hstatic_mul : ∀ {c u : FormalField d}, dtFormal c = 0 → IsTimeVanishingFormal u →
      IsDtTotalDeriv (c * evalDtSeries p u) := fun {c u} hc hu ↦ by
    rcases evalDtSeries_isDtTotalDeriv_of_constantCoeff_zero hp0 u
        (isAsymptoticallyStaticFormal_of_isTimeVanishing hu) with ⟨v, hv, hv_van⟩
    exact ⟨c * v, by rw [hv, dtFormal_mul, hc, zero_mul, zero_add],
      isAsymptoticallyStaticFormal_mul_isTimeVanishing
        (isAsymptoticallyStaticFormal_of_dtFormal_eq_zero hc) hv_van⟩
  rw [show g * evalDtSeries p f + f * evalDtSeries p g =
      cg * evalDtSeries p (f - cf) + cf * evalDtSeries p (g - cg) +
        ((g - cg) * evalDtSeries p (f - cf) + (f - cf) * evalDtSeries p (g - cg)) by
    rw [map_sub, heval_dt0 cf hdt_cf, sub_zero, map_sub, heval_dt0 cg hdt_cg, sub_zero]; ring]
  exact isDtTotalDeriv_add
    (isDtTotalDeriv_add (hstatic_mul hdt_cg hf_van) (hstatic_mul hdt_cf hg_van))
    (evalDtSeries_odd_ibp_of_isTimeVanishing hp (f - cf) (g - cg) hf_van hg_van)

theorem sfS_ibp_isDtTotalDeriv {d : ℕ} (β : ℂ) (f g : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsDtTotalDeriv (g * sfS β f + f * sfS β g) := by
  rw [sfS_def]
  exact evalDtSeries_odd_ibp
    (fun k ↦ by rw [PowerSeries.coeff_rescale, coeff_sinSeries_even, mul_zero]) f g hf hg

theorem sfC_sfTDiv_mul_comm {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfS β (sfTDiv β f) = sfT β (sfSinDiv β f) := hbar_mul_injective <| by
  rw [sfS_def, ← evalDtSeries_hbar_mul_comm, ← sfS_def, hbar_mul_sfTDiv, sfS_def, sfT_def,
    ← evalDtSeries_mul, mul_comm, evalDtSeries_mul, ← sfS_def, ← hbar_mul_sfSinDiv,
    evalDtSeries_hbar_mul_comm, ← sfT_def]

/-- KMS invariance of $\mathfrak{L}_1$ (`eq (857)`). -/
theorem L1_kms_invariant {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d))
    (hr : IsAsymptoticallyStaticFormal p.r) (ha : IsAsymptoticallyStaticFormal p.a) :
    IsDtTotalDeriv (L1_op (kmsFormal θ β p) - θ.lift (L1_op p)) := by
  rw [L1_op_def, L1_op_def, kmsFormal_a, kmsFormalA_def, lift_sub]
  refine θ.lift_isDtTotalDeriv ?_; rw [add_sub_right_comm]
  exact isDtTotalDeriv_add (sfC_sub_isDtTotalDeriv β p.a ha)
    (isDtTotalDeriv_smul _ (sfSinDiv_isDtTotalDeriv β p.r hr))

theorem sfTDiv_lift {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (f : FormalField d) :
    sfTDiv β (θ.lift f) = -θ.lift (sfTDiv β f) := by
  have h := congrArg θ.lift (θ.lift_sfTDiv β (θ.lift f))
  rwa [θ.lift_involutive, _root_.map_neg, θ.lift_involutive] at h

theorem sfT_lift {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (f : FormalField d) :
    sfT β (θ.lift f) = -θ.lift (sfT β f) := by
  have h := congrArg θ.lift (θ.lift_sfT β (θ.lift f))
  rwa [θ.lift_involutive, _root_.map_neg, θ.lift_involutive] at h

theorem sfT_comp_sfSinDiv {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfT β (sfSinDiv β f) = sfS β (sfTDiv β f) := (sfC_sfTDiv_mul_comm β f).symm

theorem sfS_hbar_mul {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfS β (hbar d * f) = hbar d * sfS β f := evalDtSeries_hbar_mul_comm _ f

theorem sfS_comp_sfSec {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfS β (sfSec β f) = sfT β f := by rw [← sfT_comp_sfC, sfC_comp_sfSec]

theorem cotMulXSeries_mul_tanSeries : cotMulXSeries * tanSeries = PowerSeries.X := by
  have h : (cotMulXSeries * tanSeries) * cosSeries = PowerSeries.X * cosSeries := by
    rw [mul_assoc, mul_comm tanSeries cosSeries, cosSeries_mul_tanSeries,
      cotMulXSeries_mul_sinSeries]
  have hU : IsUnit cosSeries := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_cosSeries]; exact isUnit_one
  exact hU.mul_right_cancel h

theorem sfTDiv_comp_D_op {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfTDiv β (D_op β f) = (β / 2) • dtFormal f := by
  refine hbar_mul_injective ?_
  rw [hbar_mul_sfTDiv, sfT_def, D_op_def, ← evalDtSeries_mul, mul_comm, ← map_mul,
    cotMulXSeries_mul_tanSeries, PowerSeries.rescale_X, ← PowerSeries.smul_eq_C_mul,
    evalDtSeries_smul, evalDtSeries_X, mul_smul_comm]

theorem D_op_comp_sfTDiv {d : ℕ} (β : ℂ) (f : FormalField d) :
    D_op β (sfTDiv β f) = (β / 2) • dtFormal f := by
  refine hbar_mul_injective ?_
  rw [D_op_def, ← evalDtSeries_hbar_mul_comm, ← D_op_def, hbar_mul_sfTDiv, D_op_def, sfT_def,
    ← evalDtSeries_mul, ← map_mul, cotMulXSeries_mul_tanSeries, PowerSeries.rescale_X,
    ← PowerSeries.smul_eq_C_mul, evalDtSeries_smul, evalDtSeries_X, mul_smul_comm]

private lemma formalField_two_smul_cancel {d : ℕ} {u v : FormalField d}
    (h : (2 : ℂ) • u = (2 : ℂ) • v) : u = v := by
  simpa [smul_smul] using congrArg ((1 / 2 : ℂ) • ·) h

private lemma smul_eq_re_im_algebraMap {d : ℕ} (c : ℂ) (x : FormalField d) :
    c • x = algebraMap ℂ (FormalField d) (c.re : ℂ) * x +
      algebraMap ℂ (FormalField d) (c.im : ℂ) *
        (algebraMap ℂ (FormalField d) Complex.I * x) := by
  rw [Algebra.smul_def]; nth_rw 1 [← Complex.re_add_im c]; rw [map_add, map_mul, add_mul, mul_assoc]

private lemma complex_two_re : (2 : ℂ).re = 2 := by simp
private lemma complex_two_im : (2 : ℂ).im = 0 := by simp
private lemma complex_halfI_re : (Complex.I / 2).re = 0 := by simp
private lemma complex_halfI_im : (Complex.I / 2).im = 1 / 2 := by simp

/-- KMS invariance of $\mathfrak{L}_2$ (`eq (860–867)`). -/
theorem L2_kms_invariant {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p q : RAFieldPair (FormalField d))
    (hpr : IsAsymptoticallyStaticFormal p.r) (hpa : IsAsymptoticallyStaticFormal p.a)
    (hqr : IsAsymptoticallyStaticFormal q.r) (hqa : IsAsymptoticallyStaticFormal q.a) :
    IsDtTotalDeriv (L2_op β (kmsFormal θ β p) (kmsFormal θ β q) - θ.lift (L2_op β p q)) := by
  set a : FormalField d := sfSec β p.a
  set b : FormalField d := sfSec β q.a
  have ha : p.a = sfC β a := (sfC_comp_sfSec β p.a).symm
  have hb : q.a = sfC β b := (sfC_comp_sfSec β q.a).symm
  have hSSa : sfT β (sfS β p.a) = a - sfC β p.a := by
    rw [eq_sub_iff_add_eq, add_comm, ha, sfT_comp_sfS_comp_sfC]; exact sfC_sq_add_sfS_sq β a
  have hSSb : sfT β (sfS β q.a) = b - sfC β q.a := by
    rw [eq_sub_iff_add_eq, add_comm, hb, sfT_comp_sfS_comp_sfC]; exact sfC_sq_add_sfS_sq β b
  have hdiff :
      L2_op β (kmsFormal θ β p) (kmsFormal θ β q) - θ.lift (L2_op β p q) =
        θ.lift ((Complex.I / 2) • ((b * sfC β p.a - p.a * sfC β b) +
            (a * sfC β q.a - q.a * sfC β a)) +
          (sfTDiv β q.r * sfC β a - a * sfC β (sfTDiv β q.r)) +
          (sfTDiv β p.r * sfC β b - b * sfC β (sfTDiv β p.r))) := by
    simp only [L2_op_def, kmsFormal_r, kmsFormal_a, kmsFormalR_def, kmsFormalA_def,
      sfTDiv_lift, mul_neg, lift_neg, lift_mul, lift_smul, lift_add, lift_sub]
    congr 1
    rw [map_add, map_smul, sfTDiv_comp_sfC, sfTDiv_hbar_mul, hSSb,
      map_add, map_smul, sfTDiv_comp_sfC, sfTDiv_hbar_mul, hSSa,
      ← ha, ← hb, sfC_comp_sfTDiv β p.r, sfC_comp_sfTDiv β q.r]
    refine formalField_two_smul_cancel ?_
    simp only [add_mul, mul_add, mul_sub, smul_add, smul_sub, smul_neg, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    simp only [smul_eq_re_im_algebraMap, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, complex_two_re, complex_two_im, complex_halfI_re, complex_halfI_im]
    norm_num; simp only [map_ofNat]; ring
  rw [hdiff]
  refine θ.lift_isDtTotalDeriv ?_
  have ha_st : IsAsymptoticallyStaticFormal a := isAsymptoticallyStaticFormal_sfSec β hpa
  have hb_st : IsAsymptoticallyStaticFormal b := isAsymptoticallyStaticFormal_sfSec β hqa
  have hibp_neg : ∀ u v : FormalField d, IsAsymptoticallyStaticFormal u →
      IsAsymptoticallyStaticFormal v → IsDtTotalDeriv (u * sfC β v - v * sfC β u) :=
    fun u v hu hv ↦ by
      rw [show u * sfC β v - v * sfC β u = -(v * sfC β u - u * sfC β v) by abel]
      exact isDtTotalDeriv_neg (sfC_ibp_isDtTotalDeriv β u v hu hv)
  exact isDtTotalDeriv_add (isDtTotalDeriv_add (isDtTotalDeriv_smul _ (isDtTotalDeriv_add
    (sfC_ibp_isDtTotalDeriv β p.a b hpa hb_st) (sfC_ibp_isDtTotalDeriv β q.a a hqa ha_st)))
    (hibp_neg (sfTDiv β q.r) a (isAsymptoticallyStaticFormal_sfTDiv β hqr) ha_st))
    (hibp_neg (sfTDiv β p.r) b (isAsymptoticallyStaticFormal_sfTDiv β hpr) hb_st)

/-- KMS invariance of $\mathfrak{L}_3$ (`eq (930–934)`). -/
theorem L3_kms_invariant {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p q h : RAFieldPair (FormalField d))
    (hpr : IsAsymptoticallyStaticFormal p.r) (hpa : IsAsymptoticallyStaticFormal p.a)
    (hqr : IsAsymptoticallyStaticFormal q.r) (hqa : IsAsymptoticallyStaticFormal q.a)
    (hhr : IsAsymptoticallyStaticFormal h.r) (hha : IsAsymptoticallyStaticFormal h.a) :
    IsDtTotalDeriv
      (L3_op β (kmsFormal θ β p) (kmsFormal θ β q) (kmsFormal θ β h) -
        θ.lift (L3_op β p q h)) := by
  let U : RAFieldPair (FormalField d) → FormalField d := fun x ↦
    h.r * x.a + (2 * Complex.I) • (h.r * sfTDiv β x.r)
  let V : RAFieldPair (FormalField d) → FormalField d := fun x ↦
    (Complex.I / 2) • (hbar d * h.a * x.a) - h.a * sfT β x.r
  have hFactorA : ∀ x : RAFieldPair (FormalField d),
      (kmsFormal θ β h).r * (kmsFormal θ β x).a -
          (Complex.I / 2) • (hbar d * (kmsFormal θ β h).a * sfT β (kmsFormal θ β x).a) =
        θ.lift (sfC β (U x) + sfS β (V x)) := fun x ↦ by
    simp only [kmsFormal_r, kmsFormal_a, kmsFormalR_def, kmsFormalA_def, sfT_lift, mul_neg]
    have hmul_hbar : ∀ u : FormalField d, hbar d * θ.lift u = θ.lift (hbar d * u) := fun u ↦ by
      nth_rw 1 [← θ.lift_hbar]; rw [lift_mul]
    simp only [hmul_hbar, lift_mul, lift_neg, lift_smul, lift_sub]
    congr 1; simp only [map_add, map_smul, sfT_comp_sfC, sfT_comp_sfSinDiv]
    have hUx : sfC β (U x) = sfC β h.r * sfC β x.a - sfS β h.r * sfS β x.a +
        (2 * Complex.I) • (sfC β h.r * sfC β (sfTDiv β x.r) -
          sfS β h.r * sfS β (sfTDiv β x.r)) := by simp only [U, map_add, map_smul, sfC_mul]
    have hVx : sfS β (V x) = (Complex.I / 2) • (hbar d * (sfC β h.a * sfS β x.a +
        sfS β h.a * sfC β x.a)) - hbar d * (sfC β h.a * sfS β (sfTDiv β x.r) +
          sfS β h.a * sfC β (sfTDiv β x.r)) := by
      simp only [V, map_sub, map_smul, ← hbar_mul_sfTDiv β x.r]
      rw [mul_assoc (hbar d) h.a x.a, mul_left_comm h.a (hbar d), sfS_hbar_mul, sfS_hbar_mul,
        sfS_mul, sfS_mul]
    rw [hUx, hVx, sfC_comp_sfTDiv, show hbar d * (sfC β h.a + (2 * Complex.I) • sfSinDiv β h.r) =
        hbar d * sfC β h.a + (2 * Complex.I) • sfS β h.r by
      rw [mul_add, mul_smul_comm, hbar_mul_sfSinDiv]]
    refine formalField_two_smul_cancel ?_
    simp only [add_mul, mul_add, smul_add, smul_sub, smul_neg, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    simp only [smul_eq_re_im_algebraMap, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, complex_two_re, complex_two_im, complex_halfI_re, complex_halfI_im]
    norm_num; ring
  have hFactorB : ∀ y : RAFieldPair (FormalField d),
      Complex.I • (kmsFormal θ β y).a - (2 : ℂ) • sfTDiv β (kmsFormal θ β y).r =
        θ.lift (Complex.I • sfSec β y.a) := fun y ↦ by
    have hSSy : sfT β (sfS β y.a) = sfSec β y.a - sfC β y.a := by
      have hy : sfC β (sfSec β y.a) = y.a := sfC_comp_sfSec β y.a
      nth_rw 1 [← hy]; rw [sfT_comp_sfS_comp_sfC, eq_sub_iff_add_eq, add_comm]
      nth_rw 1 [← hy]; exact sfC_sq_add_sfS_sq β (sfSec β y.a)
    simp only [kmsFormal_r, kmsFormal_a, kmsFormalR_def, kmsFormalA_def, sfTDiv_lift,
      lift_sub, lift_neg, lift_smul]
    congr 1; rw [map_add, map_smul, sfTDiv_comp_sfC, sfTDiv_hbar_mul, hSSy]
    refine formalField_two_smul_cancel ?_
    simp only [smul_add, smul_sub, smul_neg, smul_smul]
    rw [show (2 : ℂ) * (Complex.I * (2 * Complex.I)) = -4 by ring_nf; rw [Complex.I_sq]; ring,
      show (2 : ℂ) * ((2 : ℂ) * (Complex.I / 2)) = 2 * Complex.I by ring,
      show (2 : ℂ) * (2 : ℂ) = 4 by ring, show (2 : ℂ) * Complex.I = 2 * Complex.I by rfl]
    simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
  have hpair : ∀ x y : RAFieldPair (FormalField d),
      IsAsymptoticallyStaticFormal x.r ∧ IsAsymptoticallyStaticFormal x.a →
      IsAsymptoticallyStaticFormal y.a → IsDtTotalDeriv
        ((sfC β (U x) + sfS β (V x)) * (Complex.I • sfSec β y.a) -
          (Complex.I • (U x * y.a) - Complex.I • (V x * sfT β y.a))) := fun x y hx hy ↦ by
    have hU_st : IsAsymptoticallyStaticFormal (U x) := isAsymptoticallyStaticFormal_add
      (isAsymptoticallyStaticFormal_mul hhr hx.2) (isAsymptoticallyStaticFormal_smul _
        (isAsymptoticallyStaticFormal_mul hhr (isAsymptoticallyStaticFormal_sfTDiv β hx.1)))
    have hV_st : IsAsymptoticallyStaticFormal (V x) := isAsymptoticallyStaticFormal_sub
      (isAsymptoticallyStaticFormal_smul _ (isAsymptoticallyStaticFormal_mul
        (isAsymptoticallyStaticFormal_hbar_mul hha) hx.2))
      (isAsymptoticallyStaticFormal_mul hha (isAsymptoticallyStaticFormal_sfT β hx.1))
    have hy_st := isAsymptoticallyStaticFormal_sfSec β hy
    have hsum := isDtTotalDeriv_add
      (isDtTotalDeriv_smul Complex.I (sfC_ibp_isDtTotalDeriv β (U x) (sfSec β y.a) hU_st hy_st))
      (isDtTotalDeriv_smul Complex.I (sfS_ibp_isDtTotalDeriv β (V x) (sfSec β y.a) hV_st hy_st))
    rwa [sfC_comp_sfSec, sfS_comp_sfSec, show
      Complex.I • (sfSec β y.a * sfC β (U x) - U x * y.a) +
        Complex.I • (sfSec β y.a * sfS β (V x) + V x * sfT β y.a) =
      (sfC β (U x) + sfS β (V x)) * (Complex.I • sfSec β y.a) -
        (Complex.I • (U x * y.a) - Complex.I • (V x * sfT β y.a)) by
      simp only [smul_add, smul_sub, mul_smul_comm, add_mul, mul_comm (sfSec β y.a)]; abel] at hsum
  have hdiff :
      L3_op β (kmsFormal θ β p) (kmsFormal θ β q) (kmsFormal θ β h) -
          θ.lift (L3_op β p q h) =
        θ.lift (((sfC β (U p) + sfS β (V p)) * (Complex.I • sfSec β q.a) -
            (Complex.I • (U p * q.a) - Complex.I • (V p * sfT β q.a))) +
          ((sfC β (U q) + sfS β (V q)) * (Complex.I • sfSec β p.a) -
            (Complex.I • (U q * p.a) - Complex.I • (V q * sfT β p.a)))) := by
    rw [L3_op_def, hFactorA p, hFactorB q, hFactorA q, hFactorB p, L3_op_def]
    simp only [lift_add, lift_sub, lift_mul]; congr 1; dsimp only [U, V]
    simp only [add_mul, sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← hbar_mul_sfTDiv]
    have hcI2 : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by ring_nf; rw [Complex.I_sq]; ring
    have hcII2 : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by ring_nf; rw [Complex.I_sq]; ring
    have hc2 : (2 : ℂ) * (Complex.I / 2) = Complex.I := by ring
    simp only [hcI2, hcII2, hc2, Algebra.smul_def, map_neg, map_ofNat]; ring
  rw [hdiff]
  exact θ.lift_isDtTotalDeriv
    (isDtTotalDeriv_add (hpair p q ⟨hpr, hpa⟩ hqa) (hpair q p ⟨hqr, hqa⟩ hpa))

/-- $\mathfrak{L}_1[\tfrac{1}{2}\chi_0 B_t^2] = \chi_0 B_{at} B_{rt}$ (`eq (870–871)`). -/
theorem L1_free_chi {d : ℕ} (χ₀ : ℂ) (bt : RAFieldPair (FormalField d)) :
    L1_op ⟨((1 / 2 : ℂ) * χ₀) • (bt.r * bt.r + (1 / 4 : ℂ) • (hbar d * hbar d * (bt.a * bt.a))),
        χ₀ • (bt.r * bt.a)⟩ =
      χ₀ • (bt.r * bt.a) := rfl

/-- $\mathfrak{L}_2[\tfrac{\sigma_0}{\beta} B_i, \mathfrak{D} B_i]$ reproduces the
dissipative pair of `freeQuantumLagrangian` modulo $\partial_t(\dots)$ (`eq (873–882)`). -/
theorem L2_free_sigma {d : ℕ} {β : ℂ} (hβ : β ≠ 0) (σ₀ : ℂ)
    (bi : RAFieldPair (FormalField d))
    (hbir : IsAsymptoticallyStaticFormal bi.r) (hbia : IsAsymptoticallyStaticFormal bi.a) :
    IsDtTotalDeriv
      ((σ₀ / β) • L2_op β bi ⟨D_op β bi.r, D_op β bi.a⟩ -
        (-σ₀ • (bi.a * dtFormal bi.r) + (Complex.I / β * σ₀) • (bi.a * D_op β bi.a))) := by
  have hibp : IsDtTotalDeriv (sfTDiv β bi.r * D_op β bi.a - bi.a * D_op β (sfTDiv β bi.r)) :=
    sub_D_op_isDtTotalDeriv β bi.a (sfTDiv β bi.r) hbia (isAsymptoticallyStaticFormal_sfTDiv β hbir)
  have hrel :
      (σ₀ / β) • L2_op β bi ⟨D_op β bi.r, D_op β bi.a⟩ -
          (-σ₀ • (bi.a * dtFormal bi.r) + (Complex.I / β * σ₀) • (bi.a * D_op β bi.a)) =
        -(σ₀ / β) • (sfTDiv β bi.r * D_op β bi.a - bi.a * D_op β (sfTDiv β bi.r)) := by
    rw [L2_op_def, D_op_comp_sfTDiv, sfTDiv_comp_D_op]
    simp only [smul_add, smul_sub, mul_smul_comm, smul_smul, neg_smul]; simp only [Algebra.smul_def]
    have hmul : algebraMap ℂ (FormalField d) (σ₀ / β * (β / 2)) =
        algebraMap ℂ (FormalField d) (σ₀ / 2) := by congr 1; field_simp
    have hmul' : algebraMap ℂ (FormalField d) (-(σ₀ / β) * (β / 2)) =
        algebraMap ℂ (FormalField d) (-(σ₀ / 2)) := by congr 1; field_simp
    have hσ : algebraMap ℂ (FormalField d) σ₀ = 2 * algebraMap ℂ (FormalField d) (σ₀ / 2) := by
      rw [← map_ofNat (algebraMap ℂ (FormalField d)) 2, ← map_mul]; congr 1; ring
    rw [hmul, hmul', map_neg, show σ₀ / β * Complex.I = Complex.I / β * σ₀ by ring, hσ]; ring
  rw [hrel]; exact isDtTotalDeriv_smul _ hibp

end

end OddIBPAndInvariants

end Papers.arxiv_2601_22140
