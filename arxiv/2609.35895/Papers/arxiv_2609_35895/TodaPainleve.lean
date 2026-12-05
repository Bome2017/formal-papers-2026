module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahouton Norbert Hounkonnou, "Generalized
   Charlier Recurrence Coefficients: Hankel Formulas, Laguerre--Freud Dynamics, and Painlevé V
   Connections", arXiv:2609.35895 (v1), https://arxiv.org/abs/2609.35895. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2609_35895.WeightMoments
public import Papers.arxiv_2609_35895.HankelDeterminants
public import Papers.arxiv_2609_35895.LaguerreFreud

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Toda Deformation and Painlevé V Representations

Formalization of Section 7 (`\label{sec:toda-painleve}`) of Hounkonnou (`arXiv:2609.35895v1`):
differentiability of Hankel determinants and recurrence coefficients in `\mu > 0`, the Toda
differential system for `(\beta_n, \gamma_n)`, and the two Painlevé V representations of
`\beta_n` in `t = \mu` and `z^2 = \mu` together with their explicit rational Bäcklund
transformation.

## Main declarations

* `Papers.«arxiv-2609.35895».differentiableAt_hankelDet`,
  `Papers.«arxiv-2609.35895».differentiableAt_borderedHankelDet`,
  `Papers.«arxiv-2609.35895».differentiableAt_genCharlierNormSq`,
  `Papers.«arxiv-2609.35895».differentiableAt_gammaCoeff`,
  `Papers.«arxiv-2609.35895».differentiableAt_betaCoeff`:
  differentiability of Hankel determinants, squared norms, and recurrence coefficients.
* `Papers.«arxiv-2609.35895».eulerDeriv_genCharlierNormSq`,
  `Papers.«arxiv-2609.35895».toda_gamma`, `Papers.«arxiv-2609.35895».toda_beta`:
  Euler derivative of `h_n(\mu)` and the Toda differential system.
* `Papers.«arxiv-2609.35895».IsPainleveV`, `Papers.«arxiv-2609.35895».painleveFirstSol`,
  `Papers.«arxiv-2609.35895».betaCoeff_eq_painleveFirst`,
  `Papers.«arxiv-2609.35895».painleveFirstSol_isPainleveV`:
  Painlevé V representation of `\beta_n` in `t = \mu`.
* `Papers.«arxiv-2609.35895».betaFromPainleveSecond`,
  `Papers.«arxiv-2609.35895».painleveSecondToFirst`,
  `Papers.«arxiv-2609.35895».painleveSecond_toda_laguerreFreud`,
  `Papers.«arxiv-2609.35895».painleveSecond_equiv_painleveFirst`:
  equivalent Painlevé V parametrization in `z^2 = \mu` and Bäcklund equivalence.

## Source correspondence

`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`
(`arXiv:2609.35895v1`):
`\label{sec:toda-painleve}`, `\label{eq:toda-gamma}`, `\label{eq:toda-beta}`,
`\label{eq:gamma-from-toda-beta}`, `\label{eq:toda-gamma-from-beta}`,
`\label{eq:painleve-five-general}`, `\label{eq:painleve-first-variable}`,
`\label{eq:beta-from-painleve-first}`, `\label{eq:painleve-first-parameters}`,
`\label{eq:painleve-second-variable}`, `\label{eq:painleve-second-parameters}`,
`\label{eq:beta-from-painleve-second}`.
-/

public section

noncomputable section

open Finset Filter Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2609_35895

/-! ### Differentiability and Toda equations for the recurrence coefficients -/

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {x : ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun t ↦ ∏ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun t ↦ ∏ i ∈ insert a s, f i t) = fun t ↦ f a t * ∏ i ∈ s, f i t := by
      ext t
      exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Differentiability of the `j`-th moment `M_j(\mu)` for `\mu > 0`. -/
theorem differentiableAt_genCharlierMoment (j : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    DifferentiableAt ℝ (fun t ↦ genCharlierMoment t j) μ :=
  (hasDerivAt_genCharlierMoment j hμ).differentiableAt

/-- Differentiability of the Hankel determinant `\Delta_n(\mu)` for `\mu > 0`. -/
theorem differentiableAt_hankelDet {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ hankelDet t n) μ := by
  simp only [hankelDet_def, Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  refine DifferentiableAt.const_smul ?_ _
  refine differentiableAt_finset_prod Finset.univ fun i _ ↦ ?_
  simpa [hankelMatrix_apply] using differentiableAt_genCharlierMoment ((σ i).1 + i.1) hμ

/-- Differentiability of the bordered Hankel determinant `\Lambda_n(\mu)` for `\mu > 0`. -/
theorem differentiableAt_borderedHankelDet {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ borderedHankelDet t n) μ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [borderedHankelDet_zero]
  · have heq : (fun t ↦ borderedHankelDet t n) = fun t ↦ (borderedHankelMatrix t n).det := by
      ext t
      exact borderedHankelDet_eq_det t hn
    rw [heq]
    simp only [Matrix.det_apply]
    refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
    refine DifferentiableAt.const_smul ?_ _
    refine differentiableAt_finset_prod Finset.univ fun i _ ↦ ?_
    by_cases hi : i.1 + 1 = n
    · simpa [borderedHankelMatrix_apply, hi] using
        differentiableAt_genCharlierMoment ((σ i).1 + n) hμ
    · simpa [borderedHankelMatrix_apply, hi] using
        differentiableAt_genCharlierMoment ((σ i).1 + i.1) hμ

/-- Differentiability of the squared norm `h_n(\mu)` for `\mu > 0`. -/
theorem differentiableAt_genCharlierNormSq {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ genCharlierNormSq t n) μ := by
  have hev : (fun t ↦ genCharlierNormSq t n) =ᶠ[𝓝 μ]
      fun t ↦ hankelDet t (n + 1) / hankelDet t n := by
    filter_upwards [Ioi_mem_nhds hμ] with t ht using genCharlierNormSq_eq_hankelDet_div ht n
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact (differentiableAt_hankelDet hμ (n + 1)).div (differentiableAt_hankelDet hμ n)
    (hankelDet_pos hμ n).ne'

/-- Differentiability of `\gamma_n(\mu)` for `\mu > 0`. -/
theorem differentiableAt_gammaCoeff {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ gammaCoeff t n) μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gammaCoeff_zero]
  · have heq : (fun t ↦ gammaCoeff t n) =
        fun t ↦ genCharlierNormSq t n / genCharlierNormSq t (n - 1) := by
      ext t
      rw [gammaCoeff_def, ite_eq_right_iff.mpr (by omega)]
    rw [heq]
    exact (differentiableAt_genCharlierNormSq hμ n).div
      (differentiableAt_genCharlierNormSq hμ (n - 1))
      (genCharlierNormSq_pos hμ (n - 1)).ne'

/-- Differentiability of `\beta_n(\mu)` for `\mu > 0`. -/
theorem differentiableAt_betaCoeff {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ betaCoeff t n) μ := by
  have hev : (fun t ↦ betaCoeff t n) =ᶠ[𝓝 μ]
      fun t ↦ borderedHankelDet t (n + 1) / hankelDet t (n + 1) -
        borderedHankelDet t n / hankelDet t n := by
    filter_upwards [Ioi_mem_nhds hμ] with t ht using betaCoeff_eq_borderedHankelDet ht n
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact ((differentiableAt_borderedHankelDet hμ (n + 1)).div
    (differentiableAt_hankelDet hμ (n + 1)) (hankelDet_pos hμ (n + 1)).ne').sub
    ((differentiableAt_borderedHankelDet hμ n).div
      (differentiableAt_hankelDet hμ n) (hankelDet_pos hμ n).ne')

private lemma genCharlierInner_sum_left {ι : Type*} (s : Finset ι) (μ : ℝ)
    (f : ι → ℝ[X]) (g : ℝ[X]) :
    genCharlierInner μ (∑ i ∈ s, f i) g = ∑ i ∈ s, genCharlierInner μ (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, genCharlierInner_add_left, ih, Finset.sum_insert ha]

private lemma genCharlierInner_sum_right {ι : Type*} (s : Finset ι) (μ : ℝ)
    (f : ℝ[X]) (g : ι → ℝ[X]) :
    genCharlierInner μ f (∑ i ∈ s, g i) = ∑ i ∈ s, genCharlierInner μ f (g i) := by
  rw [genCharlierInner_comm, genCharlierInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ genCharlierInner_comm μ (g i) f

private lemma genCharlierInner_smul_right (μ c : ℝ) (f g : ℝ[X]) :
    genCharlierInner μ f (C c * g) = c * genCharlierInner μ f g := by
  rw [genCharlierInner_comm, genCharlierInner_smul_left, genCharlierInner_comm]

private lemma genCharlierInner_eq_sum_moments (μ : ℝ) {f g : ℝ[X]} {N : ℕ}
    (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) :
    genCharlierInner μ f g =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        f.coeff i * g.coeff j * genCharlierMoment μ (i + j) := by
  have hf_sum : f = ∑ i ∈ Finset.range (N + 1), C (f.coeff i) * X ^ i := by
    have h := f.as_sum_range' (N + 1) (Nat.lt_succ_of_le hf)
    simp_rw [← C_mul_X_pow_eq_monomial] at h
    exact h
  have hg_sum : g = ∑ j ∈ Finset.range (N + 1), C (g.coeff j) * X ^ j := by
    have h := g.as_sum_range' (N + 1) (Nat.lt_succ_of_le hg)
    simp_rw [← C_mul_X_pow_eq_monomial] at h
    exact h
  conv_lhs => rw [hf_sum, hg_sum]
  rw [genCharlierInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [genCharlierInner_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [genCharlierInner_smul_left, genCharlierInner_smul_right, genCharlierInner_X_pow]
  ring

private lemma differentiableAt_genCharlierPoly_coeff {μ : ℝ} (hμ : 0 < μ) :
    ∀ n i : ℕ, DifferentiableAt ℝ (fun t ↦ (genCharlierPoly t n).coeff i) μ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [genCharlierPoly_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hcoeff : (fun t ↦ (genCharlierPoly t (m + 1)).coeff i) =
          fun t ↦ (X ^ (m + 1) : ℝ[X]).coeff i -
            ∑ j ∈ Finset.range (m + 1),
              (genCharlierInner t (X ^ (m + 1)) (genCharlierPoly t j) /
                genCharlierNormSq t j) * (genCharlierPoly t j).coeff i := by
        ext t
        rw [genCharlierPoly_succ, coeff_sub]
        congr 1
        simp only [finsetSum_coeff, coeff_C_mul, genCharlierNormSq_def]
      rw [hcoeff]
      refine (differentiableAt_const _).sub (DifferentiableAt.fun_sum fun j hj ↦ ?_)
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      have hinner_diff :
          DifferentiableAt ℝ
            (fun t ↦ genCharlierInner t (X ^ (m + 1)) (genCharlierPoly t j)) μ := by
        have heq : (fun t ↦ genCharlierInner t (X ^ (m + 1)) (genCharlierPoly t j)) =
            fun t ↦ ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2),
              (X ^ (m + 1) : ℝ[X]).coeff a * (genCharlierPoly t j).coeff b *
                genCharlierMoment t (a + b) := by
          ext t
          exact genCharlierInner_eq_sum_moments t
            (by rw [natDegree_X_pow])
            (by rw [genCharlierPoly_natDegree]; omega)
        rw [heq]
        refine DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ ?_
        exact ((differentiableAt_const _).mul (ih j hjm b)).mul
          (differentiableAt_genCharlierMoment (a + b) hμ)
      exact (hinner_diff.div (differentiableAt_genCharlierNormSq hμ j)
        (genCharlierNormSq_pos hμ j).ne').mul (ih j hjm i)

/-- Euler derivative of the squared norm:
`\mu \frac{d}{d\mu} h_n(\mu) = \beta_n(\mu) h_n(\mu)` for `\mu > 0`. -/
theorem eulerDeriv_genCharlierNormSq {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    μ * deriv (fun t ↦ genCharlierNormSq t n) μ = betaCoeff μ n * genCharlierNormSq μ n := by
  let c : ℕ → ℝ → ℝ := fun i t ↦ (genCharlierPoly t n).coeff i
  have hc_diff : ∀ i : ℕ, DifferentiableAt ℝ (c i) μ :=
    fun i ↦ differentiableAt_genCharlierPoly_coeff hμ n i
  have hnorm_eq : (fun t ↦ genCharlierNormSq t n) =
      fun t ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        c i t * c j t * genCharlierMoment t (i + j) := by
    ext t
    rw [genCharlierNormSq_def]
    exact genCharlierInner_eq_sum_moments t
      (genCharlierPoly_natDegree t n).le (genCharlierPoly_natDegree t n).le
  have hterm_deriv : ∀ i j : ℕ,
      HasDerivAt (fun t ↦ c i t * c j t * genCharlierMoment t (i + j))
        ((deriv (c i) μ * c j μ + c i μ * deriv (c j) μ) * genCharlierMoment μ (i + j) +
          c i μ * c j μ * deriv (fun t ↦ genCharlierMoment t (i + j)) μ) μ := by
    intro i j
    have h1 := ((hc_diff i).hasDerivAt.mul (hc_diff j).hasDerivAt).mul
      (differentiableAt_genCharlierMoment (i + j) hμ).hasDerivAt
    convert h1 using 1
  have hsum_deriv :
      deriv (fun t ↦ genCharlierNormSq t n) μ =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((deriv (c i) μ * c j μ + c i μ * deriv (c j) μ) * genCharlierMoment μ (i + j) +
            c i μ * c j μ * deriv (fun t ↦ genCharlierMoment t (i + j)) μ) := by
    rw [hnorm_eq]
    have hd : HasDerivAt
        (fun t ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          c i t * c j t * genCharlierMoment t (i + j))
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((deriv (c i) μ * c j μ + c i μ * deriv (c j) μ) * genCharlierMoment μ (i + j) +
            c i μ * c j μ * deriv (fun t ↦ genCharlierMoment t (i + j)) μ)) μ :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm_deriv i j
    exact hd.deriv
  let Q : ℝ[X] := ∑ i ∈ Finset.range n, C (deriv (c i) μ) * X ^ i
  have hcn_zero : deriv (c n) μ = 0 := by
    have hcn_const : c n = fun _ ↦ (1 : ℝ) := by
      ext t
      have hm := (genCharlierPoly_monic t n).coeff_natDegree
      rwa [genCharlierPoly_natDegree] at hm
    rw [hcn_const]
    simp
  have hQ_coeff : ∀ i ∈ Finset.range (n + 1), Q.coeff i = deriv (c i) μ := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with hin | rfl
    · simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hki
      · intro hnot
        exact absurd (Finset.mem_range.mpr hin) hnot
    · rw [hcn_zero]
      simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_range.mp hk).ne
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hki
  have hQ_deg : Q = 0 ∨ Q.natDegree < n := by
    by_cases hQ0 : Q = 0
    · exact Or.inl hQ0
    · refine Or.inr ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Q] at hQ0
      · refine (natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨hn, fun i hi ↦ ?_⟩
        refine (natDegree_C_mul_le _ _).trans_lt ?_
        rw [natDegree_X_pow]
        exact Finset.mem_range.mp hi
  have hQ_orth : genCharlierInner μ Q (genCharlierPoly μ n) = 0 :=
    genCharlierInner_eq_zero_of_natDegree_lt hμ hQ_deg
  have hQ_sum :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        deriv (c i) μ * c j μ * genCharlierMoment μ (i + j) = 0 := by
    have h := genCharlierInner_eq_sum_moments μ
      (f := Q) (g := genCharlierPoly μ n) (N := n)
      (by
        rcases hQ_deg with hQ0 | hlt
        · rw [hQ0]
          simp
        · exact hlt.le)
      (genCharlierPoly_natDegree μ n).le
    rw [hQ_orth] at h
    rw [h]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hQ_coeff i hi]
  have hQ_sum_symm :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        c i μ * deriv (c j) μ * genCharlierMoment μ (i + j) = 0 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_).trans hQ_sum
    rw [add_comm]
    ring
  have hXP_sum :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        c i μ * c j μ * (μ * deriv (fun t ↦ genCharlierMoment t (i + j)) μ) =
      genCharlierInner μ (X * genCharlierPoly μ n) (genCharlierPoly μ n) := by
    have hP_sum : genCharlierPoly μ n =
        ∑ i ∈ Finset.range (n + 1), C (c i μ) * X ^ i := by
      have h := (genCharlierPoly μ n).as_sum_range' (n + 1)
        (Nat.lt_succ_of_le (genCharlierPoly_natDegree μ n).le)
      simp_rw [← C_mul_X_pow_eq_monomial] at h
      exact h
    conv_rhs => rw [hP_sum, Finset.mul_sum, genCharlierInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [genCharlierInner_sum_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eulerDeriv_genCharlierMoment (i + j) hμ]
    have hmul : X * (C (c i μ) * X ^ i) = C (c i μ) * X ^ (i + 1) := by ring
    rw [hmul, genCharlierInner_smul_left, genCharlierInner_smul_right, genCharlierInner_X_pow]
    have hidx : i + 1 + j = i + j + 1 := by omega
    rw [hidx]
    ring
  rw [hsum_deriv, Finset.mul_sum]
  have hsplit :
      ∑ i ∈ Finset.range (n + 1), μ * ∑ j ∈ Finset.range (n + 1),
        ((deriv (c i) μ * c j μ + c i μ * deriv (c j) μ) * genCharlierMoment μ (i + j) +
          c i μ * c j μ * deriv (fun t ↦ genCharlierMoment t (i + j)) μ) =
      μ * (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          deriv (c i) μ * c j μ * genCharlierMoment μ (i + j)) +
        μ * (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          c i μ * deriv (c j) μ * genCharlierMoment μ (i + j)) +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          c i μ * c j μ * (μ * deriv (fun t ↦ genCharlierMoment t (i + j)) μ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hQ_sum, hQ_sum_symm, hXP_sum, mul_zero, add_zero, zero_add, betaCoeff_def,
    div_mul_cancel₀ _ (genCharlierNormSq_pos hμ n).ne']

/-- First Toda equation (`\label{eq:toda-gamma}`):
`\mu \gamma_n'(\mu) = \gamma_n(\mu)(\beta_n(\mu) - \beta_{n-1}(\mu))` for `\mu > 0`, `n \ge 1`. -/
theorem toda_gamma {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    μ * deriv (fun t ↦ gammaCoeff t n) μ =
      gammaCoeff μ n * (betaCoeff μ n - betaCoeff μ (n - 1)) := by
  have heq : (fun t ↦ gammaCoeff t n) =
      fun t ↦ genCharlierNormSq t n / genCharlierNormSq t (n - 1) := by
    ext t
    rw [gammaCoeff_def, ite_eq_right_iff.mpr (by omega)]
  have hhd : HasDerivAt (fun t ↦ genCharlierNormSq t n / genCharlierNormSq t (n - 1))
      ((deriv (fun t ↦ genCharlierNormSq t n) μ * genCharlierNormSq μ (n - 1) -
        genCharlierNormSq μ n * deriv (fun t ↦ genCharlierNormSq t (n - 1)) μ) /
        genCharlierNormSq μ (n - 1) ^ 2) μ :=
    (differentiableAt_genCharlierNormSq hμ n).hasDerivAt.div
      (differentiableAt_genCharlierNormSq hμ (n - 1)).hasDerivAt
      (genCharlierNormSq_pos hμ (n - 1)).ne'
  rw [heq, hhd.deriv]
  have hhn_ne : genCharlierNormSq μ (n - 1) ≠ 0 := (genCharlierNormSq_pos hμ (n - 1)).ne'
  have hγ : gammaCoeff μ n = genCharlierNormSq μ n / genCharlierNormSq μ (n - 1) := by
    rw [gammaCoeff_def, ite_eq_right_iff.mpr (by omega)]
  have he1 := eulerDeriv_genCharlierNormSq hμ n
  have he2 := eulerDeriv_genCharlierNormSq hμ (n - 1)
  rw [hγ]
  field_simp [hhn_ne]
  linear_combination
    genCharlierNormSq μ (n - 1) * he1 - genCharlierNormSq μ n * he2

/-- Laguerre--Freud–Toda form of the Euler derivative of `\gamma_n`:
`\mu \gamma_n'(\mu) = (2 \beta_n(\mu) - n + 1)\gamma_n(\mu) - \mu n` for `\mu > 0` and all `n`. -/
theorem eulerDeriv_gammaCoeff_eq {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    μ * deriv (fun t ↦ gammaCoeff t n) μ =
      (2 * betaCoeff μ n - (n : ℝ) + 1) * gammaCoeff μ n - μ * (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gammaCoeff_zero]
  · have hlf := laguerre_freud_first hμ hn
    have hγ_ne : gammaCoeff μ n ≠ 0 := (gammaCoeff_pos hμ hn).ne'
    have hlf' : (betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1) * gammaCoeff μ n =
        μ * (n : ℝ) := by
      rw [hlf, div_mul_cancel₀ _ hγ_ne]
    rw [toda_gamma hμ hn]
    linear_combination -hlf'

/-- Second Toda equation (`\label{eq:toda-beta}`):
`\mu \beta_n'(\mu) = \gamma_{n+1}(\mu) - \gamma_n(\mu)` for `\mu > 0` and all `n \ge 0`. -/
theorem toda_beta {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    μ * deriv (fun t ↦ betaCoeff t n) μ = gammaCoeff μ (n + 1) - gammaCoeff μ n := by
  have hev : (fun t ↦ (gammaCoeff t (n + 1) - t) * (gammaCoeff t n - t)) =ᶠ[𝓝 μ]
      fun t ↦ t * (betaCoeff t n - (n : ℝ)) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hμ] with t ht using laguerre_freud_second ht n
  have hd_lhs : HasDerivAt (fun t ↦ (gammaCoeff t (n + 1) - t) * (gammaCoeff t n - t))
      ((deriv (fun t ↦ gammaCoeff t (n + 1)) μ - 1) * (gammaCoeff μ n - μ) +
        (gammaCoeff μ (n + 1) - μ) * (deriv (fun t ↦ gammaCoeff t n) μ - 1)) μ :=
    ((differentiableAt_gammaCoeff hμ (n + 1)).hasDerivAt.sub (hasDerivAt_id μ)).mul
      ((differentiableAt_gammaCoeff hμ n).hasDerivAt.sub (hasDerivAt_id μ))
  have hd_rhs : HasDerivAt (fun t ↦ t * (betaCoeff t n - (n : ℝ)) ^ 2)
      (1 * (betaCoeff μ n - (n : ℝ)) ^ 2 +
        μ * (2 * (betaCoeff μ n - (n : ℝ)) * deriv (fun t ↦ betaCoeff t n) μ)) μ := by
    have hp : HasDerivAt (fun t ↦ (betaCoeff t n - (n : ℝ)) ^ 2)
        (2 * (betaCoeff μ n - (n : ℝ)) * deriv (fun t ↦ betaCoeff t n) μ) μ := by
      have hp0 :=
        ((differentiableAt_betaCoeff hμ n).hasDerivAt.sub (hasDerivAt_const μ (n : ℝ))).pow 2
      convert hp0 using 1
      simp
    have hmul : HasDerivAt (fun t ↦ t * (betaCoeff t n - (n : ℝ)) ^ 2)
        (1 * (betaCoeff μ n - (n : ℝ)) ^ 2 +
          μ * (2 * (betaCoeff μ n - (n : ℝ)) * deriv (fun t ↦ betaCoeff t n) μ)) μ :=
      (hasDerivAt_id μ).mul hp
    exact hmul
  have hd_eq :
      (deriv (fun t ↦ gammaCoeff t (n + 1)) μ - 1) * (gammaCoeff μ n - μ) +
        (gammaCoeff μ (n + 1) - μ) * (deriv (fun t ↦ gammaCoeff t n) μ - 1) =
      (betaCoeff μ n - (n : ℝ)) ^ 2 +
        2 * μ * (betaCoeff μ n - (n : ℝ)) * deriv (fun t ↦ betaCoeff t n) μ := by
    have h := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    linarith
  have he1 := eulerDeriv_gammaCoeff_eq hμ (n + 1)
  simp only [Nat.cast_add, Nat.cast_one] at he1
  have he0 := eulerDeriv_gammaCoeff_eq hμ n
  have hlf1_succ :
      (betaCoeff μ (n + 1) + betaCoeff μ n - (n : ℝ)) * gammaCoeff μ (n + 1) =
        μ * ((n : ℝ) + 1) := by
    have h := laguerre_freud_first hμ (Nat.succ_pos n)
    have hγ_ne : gammaCoeff μ (n + 1) ≠ 0 := (gammaCoeff_pos hμ (Nat.succ_pos n)).ne'
    have hmul : (betaCoeff μ n.succ + betaCoeff μ (n.succ - 1) - (n.succ : ℝ) + 1) *
        gammaCoeff μ n.succ = μ * (n.succ : ℝ) := by
      rw [h, div_mul_cancel₀ _ hγ_ne]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmul
    linear_combination hmul
  have hlf2 := laguerre_freud_second hμ n
  have hmul_eq :
      2 * μ * (betaCoeff μ n - (n : ℝ)) *
        (μ * deriv (fun t ↦ betaCoeff t n) μ - (gammaCoeff μ (n + 1) - gammaCoeff μ n)) = 0 := by
    linear_combination
      -μ * hd_eq + (gammaCoeff μ n - μ) * he1 + (gammaCoeff μ (n + 1) - μ) * he0 +
        2 * (gammaCoeff μ n - μ) * hlf1_succ + hlf2
  have hshift_ne : betaCoeff μ n - (n : ℝ) ≠ 0 := shiftedBeta_ne_zero hμ n
  have hfac_ne : 2 * μ * (betaCoeff μ n - (n : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hμ.ne') hshift_ne
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left hfac_ne)

/-- Recovery of `\gamma_{n+1}` from the Toda `\beta`-equation
(`\label{eq:gamma-from-toda-beta}`). -/
theorem gammaCoeff_succ_eq_add_eulerDeriv_beta {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    gammaCoeff μ (n + 1) = gammaCoeff μ n + μ * deriv (fun t ↦ betaCoeff t n) μ := by
  linarith [toda_beta hμ n]

/-- Recovery of `\gamma_n` from the first Laguerre--Freud equation
(`\label{eq:toda-gamma-from-beta}`). -/
theorem gammaCoeff_eq_mu_mul_div_of_toda {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    gammaCoeff μ n = μ * (n : ℝ) / (betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1) :=
  gammaCoeff_eq_mu_mul_div hμ hn

/-- Consistency of `\eqref{eq:gamma-from-toda-beta}` and `\eqref{eq:toda-gamma-from-beta}` for
`\gamma_{n+1}(\mu)`. -/
theorem gammaCoeff_succ_toda_eq_laguerreFreud {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    gammaCoeff μ n + μ * deriv (fun t ↦ betaCoeff t n) μ =
      μ * ((n + 1 : ℕ) : ℝ) / (betaCoeff μ (n + 1) + betaCoeff μ n - (n : ℝ)) := by
  rw [← gammaCoeff_succ_eq_add_eulerDeriv_beta hμ n,
    gammaCoeff_eq_mu_mul_div_of_toda hμ (Nat.succ_pos n)]
  push_cast
  ring

/-- Differentiability of `\gamma_n'(\mu)` for `\mu > 0`. -/
theorem differentiableAt_deriv_gammaCoeff {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    DifferentiableAt ℝ (deriv (fun t ↦ gammaCoeff t n)) μ := by
  have hev : deriv (fun t ↦ gammaCoeff t n) =ᶠ[𝓝 μ]
      fun t ↦ ((2 * betaCoeff t n - (n : ℝ) + 1) * gammaCoeff t n - t * (n : ℝ)) / t := by
    filter_upwards [Ioi_mem_nhds hμ] with t ht
    have h := eulerDeriv_gammaCoeff_eq ht n
    rw [eq_div_iff ht.ne']
    linarith
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact (((((differentiableAt_const 2).mul (differentiableAt_betaCoeff hμ n)).sub
      (differentiableAt_const (n : ℝ))).add (differentiableAt_const 1)).mul
    (differentiableAt_gammaCoeff hμ n) |>.sub
    ((differentiableAt_id).mul (differentiableAt_const (n : ℝ)))).div
    differentiableAt_id hμ.ne'

/-- Differentiability of `\beta_n'(\mu)` for `\mu > 0`. -/
theorem differentiableAt_deriv_betaCoeff {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    DifferentiableAt ℝ (deriv (fun t ↦ betaCoeff t n)) μ := by
  have hev : deriv (fun t ↦ betaCoeff t n) =ᶠ[𝓝 μ]
      fun t ↦ (gammaCoeff t (n + 1) - gammaCoeff t n) / t := by
    filter_upwards [Ioi_mem_nhds hμ] with t ht
    have h := toda_beta ht n
    rw [eq_div_iff ht.ne']
    linarith
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact ((differentiableAt_gammaCoeff hμ (n + 1)).sub (differentiableAt_gammaCoeff hμ n)).div
    differentiableAt_id hμ.ne'

/-- Algebraic equivalence of the two Toda equations along any Laguerre--Freud trajectory
(Section 6.5). -/
theorem toda_gamma_iff_toda_beta_of_laguerreFreud {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (_hn : 1 ≤ n)
    {β β_pred γ γ_succ : ℝ → ℝ}
    (hβ_diff : DifferentiableAt ℝ β μ) (hγ_diff : DifferentiableAt ℝ γ μ)
    (hγ_succ_diff : DifferentiableAt ℝ γ_succ μ)
    (hβ_ne : β μ - (n : ℝ) ≠ 0)
    (hlf1 : ∀ᶠ t in 𝓝 μ, (β t + β_pred t - (n : ℝ) + 1) * γ t = t * (n : ℝ))
    (hlf2 : ∀ᶠ t in 𝓝 μ, (γ_succ t - t) * (γ t - t) = t * (β t - (n : ℝ)) ^ 2)
    (htoda_succ : μ * deriv γ_succ μ = (-2 * β μ + (n : ℝ)) * γ_succ μ + μ * ((n : ℝ) + 1)) :
    μ * deriv γ μ = γ μ * (β μ - β_pred μ) ↔ μ * deriv β μ = γ_succ μ - γ μ := by
  have hlf1_μ := hlf1.self_of_nhds
  have hlf2_μ := hlf2.self_of_nhds
  have hd_lhs : HasDerivAt (fun t ↦ (γ_succ t - t) * (γ t - t))
      ((deriv γ_succ μ - 1) * (γ μ - μ) + (γ_succ μ - μ) * (deriv γ μ - 1)) μ :=
    (hγ_succ_diff.hasDerivAt.sub (hasDerivAt_id μ)).mul (hγ_diff.hasDerivAt.sub (hasDerivAt_id μ))
  have hd_rhs : HasDerivAt (fun t ↦ t * (β t - (n : ℝ)) ^ 2)
      ((β μ - (n : ℝ)) ^ 2 + 2 * μ * (β μ - (n : ℝ)) * deriv β μ) μ := by
    have hp : HasDerivAt (fun t ↦ (β t - (n : ℝ)) ^ 2)
        (2 * (β μ - (n : ℝ)) * deriv β μ) μ := by
      have hp0 := (hβ_diff.hasDerivAt.sub (hasDerivAt_const μ (n : ℝ))).pow 2
      convert hp0 using 1
      simp
    have hmul : HasDerivAt (fun t ↦ t * (β t - (n : ℝ)) ^ 2)
        (1 * (β μ - (n : ℝ)) ^ 2 + μ * (2 * (β μ - (n : ℝ)) * deriv β μ)) μ :=
      (hasDerivAt_id μ).mul hp
    convert hmul using 1
    ring
  have hd_eq :
      (deriv γ_succ μ - 1) * (γ μ - μ) + (γ_succ μ - μ) * (deriv γ μ - 1) =
        (β μ - (n : ℝ)) ^ 2 + 2 * μ * (β μ - (n : ℝ)) * deriv β μ :=
    (hd_lhs.congr_of_eventuallyEq (hlf2.mono fun _ h ↦ h.symm)).unique hd_rhs
  have hid :
      (γ_succ μ - μ) * (μ * deriv γ μ - γ μ * (β μ - β_pred μ)) =
        2 * μ * (β μ - (n : ℝ)) * (μ * deriv β μ - (γ_succ μ - γ μ)) := by
    linear_combination
      μ * hd_eq - (γ μ - μ) * htoda_succ + (γ_succ μ - μ) * hlf1_μ - hlf2_μ
  have hfac1 : γ_succ μ - μ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlf2_μ
    exact mul_ne_zero hμ.ne' (pow_ne_zero 2 hβ_ne) hlf2_μ.symm
  have hfac2 : 2 * μ * (β μ - (n : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hμ.ne') hβ_ne
  constructor
  · intro h1
    rw [sub_eq_zero.mpr h1, mul_zero] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid.symm).resolve_left hfac2)
  · intro h2
    rw [sub_eq_zero.mpr h2, mul_zero] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hfac1)

/-! ### Painlevé V representation of `\beta_n` in `t = \mu` -/

/-- The fifth Painlevé differential equation `\mathrm{P_V}(A, B, C, D)`
(`\label{eq:painleve-five-general}`). -/
@[expose] def IsPainleveV (A B C D : ℝ) (y : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv y) t =
    (1 / (2 * y t) + 1 / (y t - 1)) * (deriv y t) ^ 2 - deriv y t / t +
      ((y t - 1) ^ 2 / t ^ 2) * (A * y t + B / y t) + C * y t / t +
      D * y t * (y t + 1) / (y t - 1)

theorem isPainleveV_def (A B C D : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    IsPainleveV A B C D y t ↔
      deriv (deriv y) t =
        (1 / (2 * y t) + 1 / (y t - 1)) * (deriv y t) ^ 2 - deriv y t / t +
          ((y t - 1) ^ 2 / t ^ 2) * (A * y t + B / y t) + C * y t / t +
          D * y t * (y t + 1) / (y t - 1) :=
  Iff.rfl

/-- First Painlevé V function `y_n(t) = \gamma_{n+1}(t) / (\gamma_{n+1}(t) - t)`. -/
@[expose] def painleveFirstSol (n : ℕ) (t : ℝ) : ℝ :=
  gammaCoeff t (n + 1) / (gammaCoeff t (n + 1) - t)

theorem painleveFirstSol_def (n : ℕ) (t : ℝ) :
    painleveFirstSol n t = gammaCoeff t (n + 1) / (gammaCoeff t (n + 1) - t) :=
  rfl

/-- Strict negativity `y_n(\mu) < 0` for `\mu > 0`. -/
theorem painleveFirstSol_neg {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    painleveFirstSol n μ < 0 := by
  rw [painleveFirstSol_def]
  exact div_neg_of_pos_of_neg (gammaCoeff_pos hμ (Nat.succ_pos n))
    (sub_neg.mpr (gammaCoeff_lt_mu hμ (Nat.succ_pos n)))

theorem painleveFirstSol_ne_zero {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    painleveFirstSol n μ ≠ 0 :=
  (painleveFirstSol_neg hμ n).ne

theorem painleveFirstSol_ne_one {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    painleveFirstSol n μ ≠ 1 := by
  linarith [painleveFirstSol_neg hμ n]

/-- First-order differentiability of `y_n` at `\mu > 0`. -/
theorem differentiableAt_painleveFirstSol {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    DifferentiableAt ℝ (painleveFirstSol n) μ := by
  have hden : gammaCoeff μ (n + 1) - μ ≠ 0 :=
    (sub_neg.mpr (gammaCoeff_lt_mu hμ (Nat.succ_pos n))).ne
  exact (differentiableAt_gammaCoeff hμ (n + 1)).div
    ((differentiableAt_gammaCoeff hμ (n + 1)).sub differentiableAt_id) hden

/-- Explicit rational formula for `y_n'(\mu)` in terms of
`(\mu, \gamma_{n+1}(\mu), \beta_n(\mu))`. -/
theorem deriv_painleveFirstSol_eq {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    deriv (painleveFirstSol n) μ =
      ((1 + 2 * betaCoeff μ n - (n : ℝ)) * gammaCoeff μ (n + 1) - μ * ((n : ℝ) + 1)) /
        (gammaCoeff μ (n + 1) - μ) ^ 2 := by
  have hden : gammaCoeff μ (n + 1) - μ ≠ 0 :=
    (sub_neg.mpr (gammaCoeff_lt_mu hμ (Nat.succ_pos n))).ne
  have hd : HasDerivAt (fun t ↦ gammaCoeff t (n + 1) / (gammaCoeff t (n + 1) - t))
      ((deriv (fun t ↦ gammaCoeff t (n + 1)) μ * (gammaCoeff μ (n + 1) - μ) -
        gammaCoeff μ (n + 1) * (deriv (fun t ↦ gammaCoeff t (n + 1)) μ - 1)) /
        (gammaCoeff μ (n + 1) - μ) ^ 2) μ :=
    (differentiableAt_gammaCoeff hμ (n + 1)).hasDerivAt.div
      ((differentiableAt_gammaCoeff hμ (n + 1)).hasDerivAt.sub (hasDerivAt_id μ)) hden
  have hfn : painleveFirstSol n =
      fun t ↦ gammaCoeff t (n + 1) / (gammaCoeff t (n + 1) - t) :=
    funext (painleveFirstSol_def n)
  rw [hfn, hd.deriv]
  have he := eulerDeriv_gammaCoeff_eq hμ (n + 1)
  simp only [Nat.cast_add, Nat.cast_one] at he
  have hlf1 := laguerre_freud_first hμ (Nat.succ_pos n)
  have hγ_ne : gammaCoeff μ (n + 1) ≠ 0 := (gammaCoeff_pos hμ (Nat.succ_pos n)).ne'
  have hmul : (betaCoeff μ n.succ + betaCoeff μ (n.succ - 1) - (n.succ : ℝ) + 1) *
      gammaCoeff μ n.succ = μ * (n.succ : ℝ) := by
    rw [hlf1, div_mul_cancel₀ _ hγ_ne]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmul
  congr 1
  linear_combination -he - 2 * hmul

/-- Second-order differentiability of `y_n` at `\mu > 0`. -/
theorem differentiableAt_deriv_painleveFirstSol {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    DifferentiableAt ℝ (deriv (painleveFirstSol n)) μ := by
  have hden : gammaCoeff μ (n + 1) - μ ≠ 0 :=
    (sub_neg.mpr (gammaCoeff_lt_mu hμ (Nat.succ_pos n))).ne
  have hev : deriv (painleveFirstSol n) =ᶠ[𝓝 μ]
      fun t ↦ ((1 + 2 * betaCoeff t n - (n : ℝ)) * gammaCoeff t (n + 1) - t * ((n : ℝ) + 1)) /
        (gammaCoeff t (n + 1) - t) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hμ] with t ht using deriv_painleveFirstSol_eq ht n
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hnum : DifferentiableAt ℝ
      (fun t ↦ (1 + 2 * betaCoeff t n - (n : ℝ)) * gammaCoeff t (n + 1) - t * ((n : ℝ) + 1)) μ :=
    (((((differentiableAt_const 1).add ((differentiableAt_const 2).mul
        (differentiableAt_betaCoeff hμ n))).sub (differentiableAt_const (n : ℝ))).mul
      (differentiableAt_gammaCoeff hμ (n + 1))).sub
      (differentiableAt_id.mul (differentiableAt_const ((n : ℝ) + 1))))
  have hden_diff : DifferentiableAt ℝ (fun t ↦ (gammaCoeff t (n + 1) - t) ^ 2) μ :=
    ((differentiableAt_gammaCoeff hμ (n + 1)).sub differentiableAt_id).pow 2
  exact hnum.div hden_diff (pow_ne_zero 2 hden)

/-- Recovery of `\beta_n(\mu)` from the first Painlevé V solution
(`\label{eq:beta-from-painleve-first}`). -/
theorem betaCoeff_eq_painleveFirst {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    betaCoeff μ n =
      ((n + 1 : ℝ) - (3 * (n : ℝ) + 1) * painleveFirstSol n μ +
          2 * (n : ℝ) * (painleveFirstSol n μ) ^ 2 +
          μ * deriv (painleveFirstSol n) μ) /
        (2 * painleveFirstSol n μ * (painleveFirstSol n μ - 1)) := by
  rw [deriv_painleveFirstSol_eq hμ n, painleveFirstSol_def]
  have hg_ne : gammaCoeff μ (n + 1) ≠ 0 := (gammaCoeff_pos hμ (Nat.succ_pos n)).ne'
  have hden : gammaCoeff μ (n + 1) - μ ≠ 0 :=
    (sub_neg.mpr (gammaCoeff_lt_mu hμ (Nat.succ_pos n))).ne
  field_simp [hμ.ne', hg_ne, hden]
  ring

private lemma isPainleveV_of_toda_system {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    {b g y : ℝ → ℝ}
    (hb_diff : DifferentiableAt ℝ b μ) (hg_diff : ∀ᶠ t in 𝓝 μ, DifferentiableAt ℝ g t)
    (hg_ne : g μ ≠ 0) (hden : g μ - μ ≠ 0)
    (hy_eq : ∀ᶠ t in 𝓝 μ, y t = g t / (g t - t))
    (hg'_eq : ∀ᶠ t in 𝓝 μ,
      t * deriv g t = (-2 * b t + (n : ℝ)) * g t + t * ((n : ℝ) + 1))
    (hb'_eq : ∀ᶠ t in 𝓝 μ,
      t * deriv b t = g t - t - t * (b t - (n : ℝ)) ^ 2 / (g t - t)) :
    IsPainleveV 0 (-((n + 1 : ℝ) ^ 2) / 2) 2 0 y μ := by
  have hg_diff_μ : DifferentiableAt ℝ g μ := hg_diff.self_of_nhds
  have hy_μ : y μ = g μ / (g μ - μ) := hy_eq.self_of_nhds
  have hg_cont : ContinuousAt g μ := hg_diff_μ.continuousAt
  have hden_ev : ∀ᶠ t in 𝓝 μ, t ≠ 0 ∧ g t - t ≠ 0 :=
    Filter.Eventually.and
      (Filter.Eventually.mono (Ioi_mem_nhds hμ) fun _ ht ↦ ne_of_gt ht)
      ((hg_cont.sub continuousAt_id).eventually_ne hden)
  have hy'_ev : ∀ᶠ t in 𝓝 μ,
      deriv y t = ((1 + 2 * b t - (n : ℝ)) * g t - t * ((n : ℝ) + 1)) / (g t - t) ^ 2 := by
    filter_upwards [hy_eq.eventually_nhds, hg'_eq, hden_ev, hg_diff] with t hy_t hg'_t hd_t hgd_t
    have hd : HasDerivAt (fun s ↦ g s / (g s - s))
        ((deriv g t * (g t - t) - g t * (deriv g t - 1)) / (g t - t) ^ 2) t :=
      hgd_t.hasDerivAt.div (hgd_t.hasDerivAt.sub (hasDerivAt_id t)) hd_t.2
    rw [Filter.EventuallyEq.deriv_eq hy_t, hd.deriv]
    congr 1
    linear_combination -hg'_t
  have hnum_hd : HasDerivAt
      (fun t ↦ (1 + 2 * b t - (n : ℝ)) * g t - t * ((n : ℝ) + 1))
      ((2 * deriv b μ) * g μ + (1 + 2 * b μ - (n : ℝ)) * deriv g μ - ((n : ℝ) + 1)) μ := by
    have hb1 : HasDerivAt (fun t ↦ 1 + 2 * b t - (n : ℝ)) (2 * deriv b μ) μ := by
      have h0 := ((hasDerivAt_const μ (1 : ℝ)).add
        ((hasDerivAt_const μ (2 : ℝ)).mul hb_diff.hasDerivAt)).sub
        (hasDerivAt_const μ (n : ℝ))
      convert h0 using 1
      ring
    have h1 : HasDerivAt (fun t ↦ (1 + 2 * b t - (n : ℝ)) * g t)
        ((2 * deriv b μ) * g μ + (1 + 2 * b μ - (n : ℝ)) * deriv g μ) μ :=
      hb1.mul hg_diff_μ.hasDerivAt
    have h2 : HasDerivAt (fun t ↦ t * ((n : ℝ) + 1)) ((n : ℝ) + 1) μ := by
      simpa [mul_one] using (hasDerivAt_id μ).mul_const ((n : ℝ) + 1)
    exact h1.sub h2
  have hden_hd : HasDerivAt (fun t ↦ (g t - t) ^ 2)
      (2 * (g μ - μ) * (deriv g μ - 1)) μ := by
    have h : HasDerivAt (fun t ↦ (g t - t) ^ 2)
        ((2 : ℕ) * (g μ - μ) ^ (2 - 1) * (deriv g μ - 1)) μ :=
      (hg_diff_μ.hasDerivAt.sub (hasDerivAt_id μ)).pow 2
    convert h using 2
    norm_num
  have hy2_eq :
      deriv (deriv y) μ =
        (((2 * deriv b μ) * g μ + (1 + 2 * b μ - (n : ℝ)) * deriv g μ - ((n : ℝ) + 1)) *
            (g μ - μ) ^ 2 -
          ((1 + 2 * b μ - (n : ℝ)) * g μ - μ * ((n : ℝ) + 1)) *
            (2 * (g μ - μ) * (deriv g μ - 1))) /
          (g μ - μ) ^ 4 := by
    have hdiv : deriv (fun x ↦ ((1 + 2 * b x - (n : ℝ)) * g x - x * ((n : ℝ) + 1)) /
        (g x - x) ^ 2) μ =
        (((2 * deriv b μ) * g μ + (1 + 2 * b μ - (n : ℝ)) * deriv g μ - ((n : ℝ) + 1)) *
            (g μ - μ) ^ 2 -
          ((1 + 2 * b μ - (n : ℝ)) * g μ - μ * ((n : ℝ) + 1)) *
            (2 * (g μ - μ) * (deriv g μ - 1))) /
          ((g μ - μ) ^ 2) ^ 2 :=
      (hnum_hd.div hden_hd (pow_ne_zero 2 hden)).deriv
    rw [Filter.EventuallyEq.deriv_eq hy'_ev, hdiv]
    ring
  have hb'_μ : deriv b μ = (g μ - μ - μ * (b μ - (n : ℝ)) ^ 2 / (g μ - μ)) / μ := by
    rw [eq_div_iff hμ.ne']
    linarith [hb'_eq.self_of_nhds]
  have hg'_μ : deriv g μ = ((-2 * b μ + (n : ℝ)) * g μ + μ * ((n : ℝ) + 1)) / μ := by
    rw [eq_div_iff hμ.ne']
    linarith [hg'_eq.self_of_nhds]
  rw [isPainleveV_def, hy2_eq, hy'_ev.self_of_nhds, hy_μ, hb'_μ, hg'_μ]
  field_simp [hμ.ne', hg_ne, hden]
  ring

/-- The function `y_n(t) = \gamma_{n+1}(t)/(\gamma_{n+1}(t) - t)` solves `\mathrm{P_V}` with
parameters `A = 0`, `B = -(n+1)^2/2`, `C = 2`, `D = 0`
(`\label{eq:painleve-first-parameters}`). -/
theorem painleveFirstSol_isPainleveV {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    IsPainleveV 0 (-((n + 1 : ℝ) ^ 2) / 2) 2 0 (painleveFirstSol n) μ := by
  refine isPainleveV_of_toda_system hμ n
    (differentiableAt_betaCoeff hμ n)
    (Filter.Eventually.mono (Ioi_mem_nhds hμ) fun t ht ↦ differentiableAt_gammaCoeff ht (n + 1))
    (gammaCoeff_pos hμ (Nat.succ_pos n)).ne'
    (sub_neg.mpr (gammaCoeff_lt_mu hμ (Nat.succ_pos n))).ne
    (Eventually.of_forall fun t ↦ painleveFirstSol_def n t) ?_ ?_
  · filter_upwards [Ioi_mem_nhds hμ] with t ht
    have he := eulerDeriv_gammaCoeff_eq ht (n + 1)
    simp only [Nat.cast_add, Nat.cast_one] at he
    have hlf1 := laguerre_freud_first ht (Nat.succ_pos n)
    have hγ_ne : gammaCoeff t (n + 1) ≠ 0 := (gammaCoeff_pos ht (Nat.succ_pos n)).ne'
    have hmul : (betaCoeff t n.succ + betaCoeff t (n.succ - 1) - (n.succ : ℝ) + 1) *
        gammaCoeff t n.succ = t * (n.succ : ℝ) := by
      rw [hlf1, div_mul_cancel₀ _ hγ_ne]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmul
    linear_combination he + 2 * hmul
  · filter_upwards [Ioi_mem_nhds hμ] with t ht
    have hden : gammaCoeff t (n + 1) - t ≠ 0 :=
      (sub_neg.mpr (gammaCoeff_lt_mu ht (Nat.succ_pos n))).ne
    have hlf2 := laguerre_freud_second ht n
    have hγn : gammaCoeff t n =
        t + t * (betaCoeff t n - (n : ℝ)) ^ 2 / (gammaCoeff t (n + 1) - t) := by
      have hsub : gammaCoeff t n - t =
          t * (betaCoeff t n - (n : ℝ)) ^ 2 / (gammaCoeff t (n + 1) - t) := by
        rw [eq_div_iff hden]
        linarith
      linarith
    rw [toda_beta ht n, hγn]
    ring

/-! ### Equivalent Painlevé V parametrization in `z^2 = \mu` and Bäcklund equivalence -/

/-- Recovery of `\beta_n(\mu)` in the second Painlevé V parametrization (`z^2 = \mu`,
`\label{eq:beta-from-painleve-second}`). -/
@[expose] def betaFromPainleveSecond (n : ℕ) (y : ℝ → ℝ) (z : ℝ) : ℝ :=
  ((n : ℝ) + 7 * (n : ℝ) * (y z) ^ 2 - (n : ℝ) * (y z) ^ 3 - 2 * z * deriv y z -
      y z * (7 * (n : ℝ) + 2 * z * deriv y z)) /
    (8 * y z * (y z - 1))

theorem betaFromPainleveSecond_def (n : ℕ) (y : ℝ → ℝ) (z : ℝ) :
    betaFromPainleveSecond n y z =
      ((n : ℝ) + 7 * (n : ℝ) * (y z) ^ 2 - (n : ℝ) * (y z) ^ 3 - 2 * z * deriv y z -
          y z * (7 * (n : ℝ) + 2 * z * deriv y z)) /
        (8 * y z * (y z - 1)) :=
  rfl

/-- Associated subdiagonal coefficient `\gamma_n(t) = -4 t y(\sqrt{t}) / (y(\sqrt{t}) - 1)^2`
in the second Painlevé V parametrization. -/
@[expose] def gammaFromPainleveSecond (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -4 * t * y (Real.sqrt t) / (y (Real.sqrt t) - 1) ^ 2

/-- Associated shifted subdiagonal coefficient `\gamma_{n+1}(t)` in the second Painlevé V
parametrization. -/
@[expose] def gammaSuccFromPainleveSecond (n : ℕ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  t - ((n : ℝ) * ((y (Real.sqrt t)) ^ 2 - 1) + 2 * Real.sqrt t * deriv y (Real.sqrt t)) ^ 2 /
    (64 * (y (Real.sqrt t)) ^ 2)

/-- Associated subdiagonal partner `\beta_{n-1}(t)` determined by
`\eqref{eq:toda-gamma-from-beta}`. -/
@[expose] def betaPredFromPainleveSecond (n : ℕ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * (n : ℝ) / gammaFromPainleveSecond y t - betaFromPainleveSecond n y (Real.sqrt t) + (n : ℝ) - 1

/-- Explicit rational Bäcklund / quadratic map sending a solution `y(z)` of
`\mathrm{P_V}(n^2/8, -n^2/8, 0, -8)` to a solution `y_1(t)` (`t = z^2`) of
`\mathrm{P_V}(0, -(n+1)^2/2, 2, 0)`. -/
@[expose] def painleveSecondToFirst (n : ℕ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - 64 * t * (y (Real.sqrt t)) ^ 2 /
    ((n : ℝ) * ((y (Real.sqrt t)) ^ 2 - 1) + 2 * Real.sqrt t * deriv y (Real.sqrt t)) ^ 2

theorem painleveSecondToFirst_def (n : ℕ) (y : ℝ → ℝ) (t : ℝ) :
    painleveSecondToFirst n y t =
      1 - 64 * t * (y (Real.sqrt t)) ^ 2 /
        ((n : ℝ) * ((y (Real.sqrt t)) ^ 2 - 1) + 2 * Real.sqrt t * deriv y (Real.sqrt t)) ^ 2 :=
  rfl

private lemma contDiffAt_two_deriv_diff {f : ℝ → ℝ} {z : ℝ} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ (deriv f) z := by
  have h1 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hd1 : ContDiffAt ℝ 1 (deriv f) z := by
    have h := hf.fderiv_right (m := 1) (by norm_num)
    exact h.clm_apply contDiffAt_const
  exact ⟨h1, hd1.differentiableAt (by norm_num)⟩

private lemma hasDerivAt_comp_sqrt {f : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t ↦ f (Real.sqrt t)) (deriv f z / (2 * z)) (z ^ 2) := by
  have ht0 : z ^ 2 ≠ 0 := (sq_pos_of_pos hz).ne'
  have hsq : Real.sqrt (z ^ 2) = z := Real.sqrt_sq hz.le
  have hf' : DifferentiableAt ℝ f (Real.sqrt (z ^ 2)) := by rwa [hsq]
  have hc : HasDerivAt (fun t ↦ f (Real.sqrt t)) (deriv f z * (2 * z)⁻¹) (z ^ 2) := by
    simpa [Function.comp_def, hsq] using hf'.hasDerivAt.comp (z ^ 2) (Real.hasDerivAt_sqrt ht0)
  rwa [div_eq_mul_inv]

private lemma differentiableAt_gammaSuccFromPainleveSecond {n : ℕ} {y : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hy : ContDiffAt ℝ 2 y (Real.sqrt t))
    (hy' : ContDiffAt ℝ 2 (deriv y) (Real.sqrt t)) (hy0 : y (Real.sqrt t) ≠ 0) :
    DifferentiableAt ℝ (gammaSuccFromPainleveSecond n y) t := by
  have hw : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  obtain ⟨hyd, _⟩ := contDiffAt_two_deriv_diff hy
  obtain ⟨hy'd, _⟩ := contDiffAt_two_deriv_diff hy'
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hysq : DifferentiableAt ℝ (fun s ↦ y (Real.sqrt s)) t := by
    have h := hasDerivAt_comp_sqrt hw hyd
    rw [hsq] at h
    exact h.differentiableAt
  have hy'sq : DifferentiableAt ℝ (fun s ↦ deriv y (Real.sqrt s)) t := by
    have h := hasDerivAt_comp_sqrt hw hy'd
    rw [hsq] at h
    exact h.differentiableAt
  have hsqrt_d : DifferentiableAt ℝ Real.sqrt t := (Real.hasDerivAt_sqrt ht.ne').differentiableAt
  have hW_sq : DifferentiableAt ℝ
      (fun s ↦ ((n : ℝ) * (y (Real.sqrt s) ^ 2 - 1) +
        2 * Real.sqrt s * deriv y (Real.sqrt s)) ^ 2) t :=
    (((differentiableAt_const (n : ℝ)).mul ((hysq.pow 2).sub (differentiableAt_const 1))).add
      (((differentiableAt_const 2).mul hsqrt_d).mul hy'sq)).pow 2
  exact differentiableAt_id.sub
    (hW_sq.div ((differentiableAt_const 64).mul (hysq.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)))

/-- Along any solution `y(z)` of `\mathrm{P_V}(n^2/8, -n^2/8, 0, -8)` (`z > 0`), the
associated coefficients `\beta(t) = \beta_n(\sqrt{t})`, `\gamma_n(t)`, and `\gamma_{n+1}(t)`
satisfy the full Toda–Laguerre–Freud differential system at `\mu = z^2`. -/
theorem painleveSecond_toda_laguerreFreud {n : ℕ} {y : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hy : ContDiffAt ℝ 2 y z)
    (hy0 : y z ≠ 0) (hy1 : y z ≠ 1)
    (hpv : IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) y z) :
    let μ := z ^ 2
    let β := fun t ↦ betaFromPainleveSecond n y (Real.sqrt t)
    let β_pred := betaPredFromPainleveSecond n y
    let γ := gammaFromPainleveSecond y
    let γ_succ := gammaSuccFromPainleveSecond n y
    (γ_succ μ - μ) * (γ μ - μ) = μ * (β μ - (n : ℝ)) ^ 2 ∧
    (1 ≤ n → γ μ = μ * (n : ℝ) / (β μ + β_pred μ - (n : ℝ) + 1)) ∧
    μ * deriv β μ = γ_succ μ - γ μ ∧
    μ * deriv γ μ = γ μ * (β μ - β_pred μ) ∧
    μ * deriv γ_succ μ = (-2 * β μ + (n : ℝ)) * γ_succ μ + μ * ((n : ℝ) + 1) := by
  intro μ β β_pred γ γ_succ
  obtain ⟨hyd, hy'd⟩ := contDiffAt_two_deriv_diff hy
  have hsq : Real.sqrt μ = z := Real.sqrt_sq hz.le
  have hμ : 0 < μ := sq_pos_of_pos hz
  have hy1_sub : y z - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hγ_ne : γ μ ≠ 0 := by
    simp only [γ, gammaFromPainleveSecond, hsq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hμ.ne') hy0)
      (pow_ne_zero 2 hy1_sub)
  have hlf2 : (γ_succ μ - μ) * (γ μ - μ) = μ * (β μ - (n : ℝ)) ^ 2 := by
    simp only [γ_succ, gammaSuccFromPainleveSecond, γ, gammaFromPainleveSecond,
      β, betaFromPainleveSecond, hsq]
    field_simp [hy0, hy1_sub]
    ring
  have hlf1 : 1 ≤ n → γ μ = μ * (n : ℝ) / (β μ + β_pred μ - (n : ℝ) + 1) := by
    intro hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : μ * (n : ℝ) / γ μ ≠ 0 := div_ne_zero (mul_ne_zero hμ.ne' hn_ne) hγ_ne
    have hsum : β μ + β_pred μ - (n : ℝ) + 1 = μ * (n : ℝ) / γ μ := by
      simp only [β, β_pred, betaPredFromPainleveSecond, hsq]
      ring
    rw [hsum]
    field_simp [hγ_ne, hn_ne, hμ.ne']
  let b_w : ℝ → ℝ := fun w ↦ betaFromPainleveSecond n y w
  have hb_w_hd : HasDerivAt b_w
      ((((14 * (n : ℝ) * y z - 3 * (n : ℝ) * y z ^ 2) * deriv y z -
          (2 * deriv y z + 2 * z * deriv (deriv y) z) -
          (deriv y z * (7 * (n : ℝ) + 2 * z * deriv y z) +
            y z * (2 * deriv y z + 2 * z * deriv (deriv y) z))) * (8 * y z * (y z - 1)) -
        ((n : ℝ) + 7 * (n : ℝ) * y z ^ 2 - (n : ℝ) * y z ^ 3 - 2 * z * deriv y z -
          y z * (7 * (n : ℝ) + 2 * z * deriv y z)) *
          (8 * deriv y z * (y z - 1) + 8 * y z * deriv y z)) /
        (8 * y z * (y z - 1)) ^ 2) z := by
    have hnum_hd : HasDerivAt
        (fun w ↦ (n : ℝ) + 7 * (n : ℝ) * y w ^ 2 - (n : ℝ) * y w ^ 3 - 2 * w * deriv y w -
          y w * (7 * (n : ℝ) + 2 * w * deriv y w))
        ((14 * (n : ℝ) * y z - 3 * (n : ℝ) * y z ^ 2) * deriv y z -
          (2 * deriv y z + 2 * z * deriv (deriv y) z) -
          (deriv y z * (7 * (n : ℝ) + 2 * z * deriv y z) +
            y z * (2 * deriv y z + 2 * z * deriv (deriv y) z))) z := by
      have hp2 := hyd.hasDerivAt.pow 2
      have hp3 := hyd.hasDerivAt.pow 3
      have h2w := ((hasDerivAt_const z (2 : ℝ)).mul (hasDerivAt_id z)).mul hy'd.hasDerivAt
      have hlin := (hasDerivAt_const z (7 * (n : ℝ))).add h2w
      have hprod := hyd.hasDerivAt.mul hlin
      have htot := ((((hasDerivAt_const z (n : ℝ)).add
        ((hasDerivAt_const z (7 * (n : ℝ))).mul hp2)).sub
        ((hasDerivAt_const z (n : ℝ)).mul hp3)).sub h2w).sub hprod
      convert htot using 1
      · ext w
        simp
      · norm_num
        ring
    have hden_hd : HasDerivAt (fun w ↦ 8 * y w * (y w - 1))
        (8 * deriv y z * (y z - 1) + 8 * y z * deriv y z) z := by
      have h : HasDerivAt (fun w ↦ 8 * y w * (y w - 1))
          ((0 * y z + 8 * deriv y z) * (y z - 1) + (8 * y z) * (deriv y z - 0)) z :=
        ((hasDerivAt_const z (8 : ℝ)).mul hyd.hasDerivAt).mul
          (hyd.hasDerivAt.sub (hasDerivAt_const z (1 : ℝ)))
      convert h using 2
      · simp
      · ring
    exact hnum_hd.div hden_hd (mul_ne_zero (mul_ne_zero (by norm_num) hy0) hy1_sub)
  have hβ_deriv : deriv β μ = deriv b_w z / (2 * z) :=
    (hasDerivAt_comp_sqrt hz hb_w_hd.differentiableAt).deriv
  have htoda_b : μ * deriv β μ = γ_succ μ - γ μ := by
    rw [hβ_deriv, hb_w_hd.deriv]
    simp only [μ, γ_succ, gammaSuccFromPainleveSecond, γ, gammaFromPainleveSecond, hsq]
    rw [isPainleveV_def] at hpv
    rw [hpv]
    field_simp [hz.ne', hy0, hy1_sub]
    ring
  have hγ_hd : HasDerivAt γ
      (((-4 * 1 * y z + -4 * μ * (deriv y z / (2 * z))) * (y z - 1) ^ 2 -
        (-4 * μ * y z) * (2 * (y z - 1) * (deriv y z / (2 * z)))) /
        (y z - 1) ^ 4) μ := by
    have hysq := hasDerivAt_comp_sqrt hz hyd
    have h4t : HasDerivAt (fun t ↦ -4 * t) (-4 * 1) μ :=
      (hasDerivAt_id μ).const_mul (-4 : ℝ)
    have hnum : HasDerivAt (fun t ↦ -4 * t * y (Real.sqrt t))
        ((-4 * 1) * y z + (-4 * μ) * (deriv y z / (2 * z))) μ := by
      have h0 := h4t.mul hysq
      convert h0 using 1
      simp [hsq]
    have hden : HasDerivAt (fun t ↦ (y (Real.sqrt t) - 1) ^ 2)
        (2 * (y z - 1) * (deriv y z / (2 * z))) μ := by
      refine ((hysq.sub_const (1 : ℝ)).pow 2).congr_deriv ?_
      rw [Real.sqrt_sq hz.le]
      norm_num
    have hd := hnum.div hden (by rw [hsq]; exact pow_ne_zero 2 hy1_sub)
    exact hd.congr_deriv (by rw [hsq]; ring)
  have htoda_g : μ * deriv γ μ = γ μ * (β μ - β_pred μ) := by
    rw [hγ_hd.deriv]
    simp only [μ, β_pred, betaPredFromPainleveSecond, γ, gammaFromPainleveSecond,
      β, betaFromPainleveSecond, hsq]
    field_simp [hz.ne', hy0, hy1_sub]
    ring
  let W : ℝ → ℝ := fun w ↦ (n : ℝ) * (y w ^ 2 - 1) + 2 * w * deriv y w
  have hW_hd : HasDerivAt W
      (2 * (n : ℝ) * y z * deriv y z + 2 * deriv y z + 2 * z * deriv (deriv y) z) z := by
    have h1 := ((hyd.hasDerivAt.pow 2).sub_const (1 : ℝ)).const_mul (n : ℝ)
    have h2 := ((hasDerivAt_id z).const_mul (2 : ℝ)).mul hy'd.hasDerivAt
    refine (h1.add h2).congr_deriv ?_
    norm_num
    ring
  have hW_sqrt := hasDerivAt_comp_sqrt hz hW_hd.differentiableAt
  rw [hW_hd.deriv] at hW_sqrt
  have hy_sqrt := hasDerivAt_comp_sqrt hz hyd
  have hγ_succ_hd : HasDerivAt γ_succ
      (1 - (2 * W z * ((2 * (n : ℝ) * y z * deriv y z + 2 * deriv y z +
          2 * z * deriv (deriv y) z) / (2 * z)) * (64 * y z ^ 2) -
        W z ^ 2 * (64 * (2 * y z * (deriv y z / (2 * z))))) / (64 * y z ^ 2) ^ 2) μ := by
    have hnum : HasDerivAt (fun t ↦ W (Real.sqrt t) ^ 2)
        (2 * W z * ((2 * (n : ℝ) * y z * deriv y z + 2 * deriv y z +
          2 * z * deriv (deriv y) z) / (2 * z))) μ := by
      have h0 := hW_sqrt.pow 2
      convert h0 using 1
      simp [Real.sqrt_sq hz.le]
    have hden : HasDerivAt (fun t ↦ 64 * y (Real.sqrt t) ^ 2)
        (64 * (2 * y z * (deriv y z / (2 * z)))) μ := by
      have h0 := (hasDerivAt_const μ (64 : ℝ)).mul (hy_sqrt.pow 2)
      convert h0 using 1
      simp [Real.sqrt_sq hz.le]
    have hq := hnum.div hden (by rw [hsq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0))
    exact ((hasDerivAt_id μ).sub hq).congr_deriv (by simp [W, hsq])
  have htoda_g_succ : μ * deriv γ_succ μ = (-2 * β μ + (n : ℝ)) * γ_succ μ + μ * ((n : ℝ) + 1) := by
    rw [hγ_succ_hd.deriv]
    simp only [μ, γ_succ, gammaSuccFromPainleveSecond, β, betaFromPainleveSecond, hsq, W]
    rw [isPainleveV_def] at hpv
    rw [hpv]
    field_simp [hz.ne', hy0, hy1_sub]
    ring
  exact ⟨hlf2, hlf1, htoda_b, htoda_g, htoda_g_succ⟩

/-- Equivalence of the two Painlevé V representations (Sections 6.3–6.4):
if `y(z)` solves `\mathrm{P_V}(n^2/8, -n^2/8, 0, -8)` near `z > 0`, then
`y_1(t) = 1 - 64 t y(\sqrt{t})^2 / (n (y(\sqrt{t})^2 - 1) + 2 \sqrt{t} y'(\sqrt{t}))^2`
solves `\mathrm{P_V}(0, -(n+1)^2/2, 2, 0)` at `\mu = z^2` and reproduces the exact same
`\beta_n(\mu)` via `\eqref{eq:beta-from-painleve-first}`. -/
theorem painleveSecond_equiv_painleveFirst {n : ℕ} {y : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hy : ContDiffAt ℝ 3 y z)
    (hy0 : y z ≠ 0) (hy1 : y z ≠ 1)
    (hW_ne : (n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z ≠ 0)
    (hW_nondeg : ((n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z) ^ 2 ≠ 64 * z ^ 2 * y z ^ 2)
    (hpv : ∀ᶠ w in 𝓝 z, IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) y w) :
    let μ := z ^ 2
    let y₁ := painleveSecondToFirst n y
    y₁ μ ≠ 0 ∧ y₁ μ ≠ 1 ∧
    DifferentiableAt ℝ y₁ μ ∧ DifferentiableAt ℝ (deriv y₁) μ ∧
    IsPainleveV 0 (-((n + 1 : ℝ) ^ 2) / 2) 2 0 y₁ μ ∧
    betaFromPainleveSecond n y z =
      ((n + 1 : ℝ) - (3 * (n : ℝ) + 1) * y₁ μ + 2 * (n : ℝ) * (y₁ μ) ^ 2 + μ * deriv y₁ μ) /
        (2 * y₁ μ * (y₁ μ - 1)) := by
  intro μ y₁
  have hsq : Real.sqrt μ = z := Real.sqrt_sq hz.le
  have hμ : 0 < μ := sq_pos_of_pos hz
  have hy1_sub : y z - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hy₁_ne_one : y₁ μ ≠ 1 := by
    simp only [y₁, painleveSecondToFirst, hsq, μ, ne_eq, sub_eq_self]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hμ.ne') (pow_ne_zero 2 hy0))
      (pow_ne_zero 2 hW_ne)
  have hy₁_ne_zero : y₁ μ ≠ 0 := by
    simp only [y₁, painleveSecondToFirst, hsq, μ]
    intro h0
    have heq : 64 * z ^ 2 * y z ^ 2 / ((n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z) ^ 2 = 1 :=
      (sub_eq_zero.mp h0).symm
    rw [div_eq_one_iff_eq (pow_ne_zero 2 hW_ne)] at heq
    exact hW_nondeg heq.symm
  have hy_c2_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 y w :=
    (hy.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by norm_num)
  have hd1_c2 : ContDiffAt ℝ 2 (deriv y) z :=
    (hy.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hy'_c2_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 (deriv y) w :=
    hd1_c2.eventually (by norm_num)
  have hy_cont : ContinuousAt y z := (hy.differentiableAt (by norm_num)).continuousAt
  have hy'_cont : ContinuousAt (deriv y) z := (hd1_c2.differentiableAt (by norm_num)).continuousAt
  let W : ℝ → ℝ := fun w ↦ (n : ℝ) * (y w ^ 2 - 1) + 2 * w * deriv y w
  have hW_cont : ContinuousAt W z :=
    ((continuousAt_const.mul ((hy_cont.pow 2).sub continuousAt_const)).add
      ((continuousAt_const.mul continuousAt_id).mul hy'_cont))
  have hW_ev : ∀ᶠ w in 𝓝 z,
      0 < w ∧ y w ≠ 0 ∧ y w ≠ 1 ∧ W w ≠ 0 ∧ W w ^ 2 ≠ 64 * w ^ 2 * y w ^ 2 := by
    refine Filter.Eventually.and (Ioi_mem_nhds hz) ((hy_cont.eventually_ne hy0).and
      ((hy_cont.eventually_ne hy1).and ((hW_cont.eventually_ne hW_ne).and ?_)))
    have hdiff_cont : ContinuousAt (fun w ↦ W w ^ 2 - 64 * w ^ 2 * y w ^ 2) z :=
      (hW_cont.pow 2).sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul (hy_cont.pow 2))
    exact Filter.Eventually.mono (hdiff_cont.eventually_ne (sub_ne_zero.mpr hW_nondeg))
      fun _ hw ↦ sub_ne_zero.mp hw
  have hsqrt_cont : ContinuousAt Real.sqrt μ := Real.continuous_sqrt.continuousAt
  have hsqrt_ev : ∀ᶠ t in 𝓝 μ,
      ContDiffAt ℝ 2 y (Real.sqrt t) ∧ ContDiffAt ℝ 2 (deriv y) (Real.sqrt t) ∧
      IsPainleveV ((n : ℝ) ^ 2 / 8) (-((n : ℝ) ^ 2) / 8) 0 (-8) y (Real.sqrt t) ∧
      0 < Real.sqrt t ∧ y (Real.sqrt t) ≠ 0 ∧ y (Real.sqrt t) ≠ 1 ∧
      W (Real.sqrt t) ≠ 0 ∧ W (Real.sqrt t) ^ 2 ≠ 64 * (Real.sqrt t) ^ 2 * y (Real.sqrt t) ^ 2 := by
    have h1 := hy_c2_ev.and (hy'_c2_ev.and (hpv.and hW_ev))
    rw [← hsq] at h1
    exact hsqrt_cont.eventually h1
  let b := fun t ↦ betaFromPainleveSecond n y (Real.sqrt t)
  let g := gammaSuccFromPainleveSecond n y
  have hy₁_ev : ∀ᶠ t in 𝓝 μ, y₁ t = g t / (g t - t) := by
    filter_upwards [hsqrt_ev] with t ht
    obtain ⟨_, _, _, hw, hy0_t, _, hW_t, _⟩ := ht
    have ht_pos : 0 < t := Real.sqrt_pos.mp hw
    simp only [y₁, painleveSecondToFirst, g, gammaSuccFromPainleveSecond]
    rw [sub_sub_cancel_left, div_neg]
    have h64 : 64 * (y (Real.sqrt t)) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0_t)
    have hW_t' : (n : ℝ) * (y (Real.sqrt t) ^ 2 - 1) +
        2 * Real.sqrt t * deriv y (Real.sqrt t) ≠ 0 := hW_t
    field_simp [h64, hW_t', ht_pos.ne']
    ring
  have hg_ne : g μ ≠ 0 := by
    simp only [g, gammaSuccFromPainleveSecond, hsq, μ]
    intro h0
    have heq : ((n : ℝ) * (y z ^ 2 - 1) + 2 * z * deriv y z) ^ 2 / (64 * y z ^ 2) = z ^ 2 :=
      (sub_eq_zero.mp h0).symm
    rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0))] at heq
    apply hW_nondeg
    linarith
  have hden_g : g μ - μ ≠ 0 := by
    simp only [g, gammaSuccFromPainleveSecond, hsq, μ]
    rw [sub_sub_cancel_left, neg_ne_zero]
    exact div_ne_zero (pow_ne_zero 2 hW_ne) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0))
  have hb_diff : DifferentiableAt ℝ b μ := by
    obtain ⟨hyd, hy'd⟩ := contDiffAt_two_deriv_diff (hy.of_le (by norm_num))
    obtain ⟨_, hy''d⟩ := contDiffAt_two_deriv_diff hd1_c2
    have hysq := (hasDerivAt_comp_sqrt hz hyd).differentiableAt
    have hy'sq := (hasDerivAt_comp_sqrt hz hy'd).differentiableAt
    have hsqrt_d : DifferentiableAt ℝ Real.sqrt μ := (Real.hasDerivAt_sqrt hμ.ne').differentiableAt
    have hnum : DifferentiableAt ℝ
        (fun t ↦ (n : ℝ) + 7 * (n : ℝ) * y (Real.sqrt t) ^ 2 - (n : ℝ) * y (Real.sqrt t) ^ 3 -
          2 * Real.sqrt t * deriv y (Real.sqrt t) -
          y (Real.sqrt t) * (7 * (n : ℝ) + 2 * Real.sqrt t * deriv y (Real.sqrt t))) μ :=
      (((((differentiableAt_const (n : ℝ)).add ((differentiableAt_const (7 * (n : ℝ))).mul
        (hysq.pow 2))).sub ((differentiableAt_const (n : ℝ)).mul (hysq.pow 3))).sub
        (((differentiableAt_const 2).mul hsqrt_d).mul hy'sq)).sub
        (hysq.mul ((differentiableAt_const (7 * (n : ℝ))).add
          (((differentiableAt_const 2).mul hsqrt_d).mul hy'sq))))
    have hden : DifferentiableAt ℝ (fun t ↦ 8 * y (Real.sqrt t) * (y (Real.sqrt t) - 1)) μ :=
      ((differentiableAt_const 8).mul hysq).mul (hysq.sub (differentiableAt_const 1))
    exact hnum.div hden (by rw [hsq]; exact mul_ne_zero (mul_ne_zero (by norm_num) hy0) hy1_sub)
  have hg_diff_ev : ∀ᶠ t in 𝓝 μ, DifferentiableAt ℝ g t := by
    filter_upwards [hsqrt_ev] with t ht
    obtain ⟨hy_t, hy'_t, _, hw, hy0_t, _, _, _⟩ := ht
    exact differentiableAt_gammaSuccFromPainleveSecond (Real.sqrt_pos.mp hw) hy_t hy'_t hy0_t
  have hg_diff : DifferentiableAt ℝ g μ := hg_diff_ev.self_of_nhds
  have hy₁_diff : DifferentiableAt ℝ y₁ μ :=
    DifferentiableAt.congr_of_eventuallyEq
      (hg_diff.div (hg_diff.sub differentiableAt_id) hden_g) hy₁_ev
  have hg'_ev : ∀ᶠ t in 𝓝 μ,
      t * deriv g t = (-2 * b t + (n : ℝ)) * g t + t * ((n : ℝ) + 1) := by
    filter_upwards [hsqrt_ev] with t ht
    obtain ⟨hy_t, _, hpv_t, hw, hy0_t, hy1_t, _, _⟩ := ht
    have ht_eq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (Real.sqrt_pos.mp hw).le
    have h := (painleveSecond_toda_laguerreFreud hw hy_t hy0_t hy1_t hpv_t).2.2.2.2
    rw [ht_eq] at h
    exact h
  have hb'_ev : ∀ᶠ t in 𝓝 μ,
      t * deriv b t = g t - t - t * (b t - (n : ℝ)) ^ 2 / (g t - t) := by
    filter_upwards [hsqrt_ev] with t ht
    obtain ⟨hy_t, _, hpv_t, hw, hy0_t, hy1_t, hW_t, _⟩ := ht
    have ht_eq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (Real.sqrt_pos.mp hw).le
    have h := painleveSecond_toda_laguerreFreud hw hy_t hy0_t hy1_t hpv_t
    have htb : t * deriv b t = g t - gammaFromPainleveSecond y t := by
      have h1 := h.2.2.1
      rw [ht_eq] at h1
      exact h1
    have hlf : (g t - t) * (gammaFromPainleveSecond y t - t) = t * (b t - (n : ℝ)) ^ 2 := by
      have h2 := h.1
      rw [ht_eq] at h2
      exact h2
    have hden_t : g t - t ≠ 0 := by
      simp only [g, gammaSuccFromPainleveSecond]
      rw [sub_sub_cancel_left, neg_ne_zero]
      exact div_ne_zero (pow_ne_zero 2 hW_t) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0_t))
    have hγ_t : gammaFromPainleveSecond y t = t + t * (b t - (n : ℝ)) ^ 2 / (g t - t) := by
      have hsub : gammaFromPainleveSecond y t - t = t * (b t - (n : ℝ)) ^ 2 / (g t - t) := by
        rw [eq_div_iff hden_t]
        linarith
      linarith
    rw [htb, hγ_t]
    ring
  have hy₁_pv : IsPainleveV 0 (-((n + 1 : ℝ) ^ 2) / 2) 2 0 y₁ μ :=
    isPainleveV_of_toda_system hμ n hb_diff hg_diff_ev hg_ne hden_g hy₁_ev hg'_ev hb'_ev
  have hy₁'_diff : DifferentiableAt ℝ (deriv y₁) μ := by
    have hev : deriv y₁ =ᶠ[𝓝 μ]
        fun t ↦ ((1 + 2 * b t - (n : ℝ)) * g t - t * ((n : ℝ) + 1)) / (g t - t) ^ 2 := by
      have hden_ev : ∀ᶠ t in 𝓝 μ, g t - t ≠ 0 :=
        (hg_diff.continuousAt.sub continuousAt_id).eventually_ne hden_g
      filter_upwards [hy₁_ev.eventually_nhds, hg'_ev, hden_ev, hg_diff_ev] with
          t hy_t hg'_t hd_t hgd_t
      have hd : HasDerivAt (fun s ↦ g s / (g s - s))
          ((deriv g t * (g t - t) - g t * (deriv g t - 1)) / (g t - t) ^ 2) t :=
        hgd_t.hasDerivAt.div (hgd_t.hasDerivAt.sub (hasDerivAt_id t)) hd_t
      rw [Filter.EventuallyEq.deriv_eq hy_t, hd.deriv]
      congr 1
      linear_combination -hg'_t
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (((((differentiableAt_const 1).add ((differentiableAt_const 2).mul hb_diff)).sub
      (differentiableAt_const (n : ℝ))).mul hg_diff).sub
      (differentiableAt_id.mul (differentiableAt_const ((n : ℝ) + 1)))).div
      ((hg_diff.sub differentiableAt_id).pow 2) (pow_ne_zero 2 hden_g)
  have hbeta_eq :
      betaFromPainleveSecond n y z =
        ((n + 1 : ℝ) - (3 * (n : ℝ) + 1) * y₁ μ + 2 * (n : ℝ) * (y₁ μ) ^ 2 + μ * deriv y₁ μ) /
          (2 * y₁ μ * (y₁ μ - 1)) := by
    have hd : HasDerivAt (fun s ↦ g s / (g s - s))
        ((deriv g μ * (g μ - μ) - g μ * (deriv g μ - 1)) / (g μ - μ) ^ 2) μ :=
      hg_diff.hasDerivAt.div (hg_diff.hasDerivAt.sub (hasDerivAt_id μ)) hden_g
    have hy₁'_μ : deriv y₁ μ =
        ((1 + 2 * b μ - (n : ℝ)) * g μ - μ * ((n : ℝ) + 1)) / (g μ - μ) ^ 2 := by
      rw [Filter.EventuallyEq.deriv_eq hy₁_ev, hd.deriv]
      congr 1
      linear_combination -hg'_ev.self_of_nhds
    have hb_z : b μ = betaFromPainleveSecond n y z := by
      simp only [b, hsq]
    rw [← hb_z, hy₁'_μ, hy₁_ev.self_of_nhds]
    field_simp [hμ.ne', hg_ne, hden_g]
    ring
  exact ⟨hy₁_ne_zero, hy₁_ne_one, hy₁_diff, hy₁'_diff, hy₁_pv, hbeta_eq⟩

end Papers.arxiv_2609_35895
