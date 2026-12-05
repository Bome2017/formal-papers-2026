/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.GreensHmm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green's Kernel Characterization and Resolvent Identity for $H_{m,M}$

Formalizes the Green's kernel characterization for `(tot1)` (Section 4.2, both the non-resonant
invertible-matrix regime and the small-period $m = 0, M \neq 0, T \in (0, 1]$ regime), `Ω²`
solvability for forcing terms in `Λ`, and the resolvent identity `\eqref{relacion}` in Section 5
of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`) under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval Matrix

namespace Papers.arxiv_2601_13291

/-! ### Section 3: Green's kernel characterization for `(tot1)` and `Ω²` solvability -/

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 (intervalIntegrable_finset_sum s h2), ih h2]

private lemma continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {t : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_kernel_comp_piecewiseArg {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ}
    (hK : ContinuousOn K (symInterval T)) (f : ℝ → ℝ) :
    (∫ r in (-T)..T, K r * f (piecewiseArg r)) =
      ∑ i : jumpIndices T, (∫ r in (-T)..T, K r * cellInd (i : ℤ) r) * f (i : ℝ) := by
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T →
      K r * f (piecewiseArg r) = ∑ i : jumpIndices T, (K r * cellInd (i : ℤ) r) * f (i : ℝ) := by
    have hne : ∀ᵐ r ∂volume, r ≠ T := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with r hrT hr
    rw [uIoc_of_le (by linarith)] at hr
    let k : jumpIndices T := ⟨piecewiseArgInt r, piecewiseArgInt_mem_jumpIndices
      (mem_symInterval_iff.mpr ⟨hr.1.le, hr.2⟩)⟩
    rw [Finset.sum_eq_single k]
    · rw [piecewiseArg_def, show (piecewiseArgInt r : ℝ) = (k : ℝ) from rfl]
      simp [cellInd_apply, k]
    · intro i _ hik
      have hne' : piecewiseArgInt r ≠ (i : ℤ) := fun h ↦ hik (Subtype.ext h.symm)
      simp [cellInd_apply, hne']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hint : ∀ i : jumpIndices T,
      IntervalIntegrable (fun r ↦ (K r * cellInd (i : ℤ) r) * f (i : ℝ)) volume (-T) T := by
    intro i
    have hi_int : IntervalIntegrable (cellInd (i : ℤ)) volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
      exact integrableOn_cellInd T (i : ℤ)
    have hK' : ContinuousOn K (uIcc (-T) T) := by
      rwa [uIcc_of_le (by linarith), ← symInterval_def]
    exact (hi_int.continuousOn_mul hK').mul_const (f (i : ℝ))
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral_finset_sum (Finset.univ : Finset (jumpIndices T)) fun i _ ↦ hint i]
  simp_rw [intervalIntegral.integral_mul_const]

private lemma integral_greensHmmExplicit_mul_eq {T m M : ℝ} (hT : 0 < T)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) (t : ℝ) :
    (∫ s in (-T)..T, greensHmmExplicit T m M t s * σ s) =
      (∫ s in (-T)..T, greensGm T m t s * σ s) -
        M * ∑ i : jumpIndices T,
          (∑ j : jumpIndices T,
            (∫ s in (-T)..T, greensGm T m (j : ℝ) s * σ s) * (greensMatrix T m M)⁻¹ i j) *
            cellGmInt T m (i : ℤ) t := by
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
  have hintG : ∀ x : ℝ, IntervalIntegrable (fun s ↦ greensGm T m x s * σ s) volume (-T) T :=
    fun x ↦ hσ_int.continuousOn_mul
      ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hsub : (fun s ↦ greensHmmExplicit T m M t s * σ s) = fun s ↦
      greensGm T m t s * σ s -
        M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
          (greensGm T m (j : ℝ) s * σ s) * ((greensMatrix T m M)⁻¹ i j *
            cellGmInt T m (i : ℤ) t) := by
    ext s
    rw [greensHmmExplicit_def, sub_mul]
    congr 1
    simp_rw [← cellGmInt_eq_ite]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcorr_int : IntervalIntegrable (fun s ↦
      M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        (greensGm T m (j : ℝ) s * σ s) * ((greensMatrix T m M)⁻¹ i j *
          cellGmInt T m (i : ℤ) t)) volume (-T) T :=
    (intervalIntegrable_finset_sum (Finset.univ : Finset (jumpIndices T)) fun j _ ↦
      intervalIntegrable_finset_sum (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
        (hintG (j : ℝ)).mul_const _).const_mul M
  rw [hsub, intervalIntegral.integral_sub (hintG t) hcorr_int,
    intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum (Finset.univ : Finset (jumpIndices T))
      (fun j _ ↦ intervalIntegrable_finset_sum (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
        (hintG (j : ℝ)).mul_const _)]
  have hinner : ∀ j : jumpIndices T,
      (∫ s in (-T)..T, ∑ i : jumpIndices T,
        (greensGm T m (j : ℝ) s * σ s) * ((greensMatrix T m M)⁻¹ i j * cellGmInt T m (i : ℤ) t)) =
      ∑ i : jumpIndices T,
        (∫ s in (-T)..T, greensGm T m (j : ℝ) s * σ s) *
          ((greensMatrix T m M)⁻¹ i j * cellGmInt T m (i : ℤ) t) := by
    intro j
    rw [intervalIntegral_finset_sum (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
      (hintG (j : ℝ)).mul_const _]
    simp_rw [intervalIntegral.integral_mul_const]
  simp_rw [hinner]
  congr 2; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma ac_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∑ i ∈ s, f i x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval (a := a) (b := b)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine (h1.add h2).congr fun x _ ↦ ?_
    simp [Finset.sum_insert hi]

/-- Green's kernel characterization for `H_{m,M}` in the non-resonant invertible-matrix regime. -/
theorem isGreensKernelTot1_greensHmm_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det) :
    IsGreensKernelTot1 T m M (greensHmm T m M) := by
  rw [isGreensKernelTot1_iff]
  refine ⟨hT, greensHmm_continuousOn_of_nonResonant hT hm hdet, ?_, ?_⟩
  · intro σ hσ
    rw [greensHmm_of_nonResonant hm hdet]
    let v₀ : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, greensGm T m t s * σ s
    let c : jumpIndices T → ℝ :=
      fun i ↦ ∑ j : jumpIndices T, v₀ (j : ℝ) * (greensMatrix T m M)⁻¹ i j
    have hv₀_sol := isLinearSolW21_integral_greensGm hT hm hσ
    have hcell_sol : ∀ i : jumpIndices T, IsLinearSolW21 T m 0 (cellInd (i : ℤ))
        (cellGmInt T m (i : ℤ)) := fun i ↦ by
      rw [show cellGmInt T m (i : ℤ) =
          fun t ↦ ∫ s in (-T)..T, greensGm T m t s * cellInd (i : ℤ) s from
        funext (cellGmInt_def T m (i : ℤ))]
      exact isLinearSolW21_integral_greensGm hT hm (integrableOn_cellInd T (i : ℤ))
    have hv_eq : (fun t ↦ ∫ s in (-T)..T, greensHmmExplicit T m M t s * σ s) =
        fun t ↦ v₀ t - M * ∑ i : jumpIndices T, c i * cellGmInt T m (i : ℤ) t :=
      funext fun t ↦ integral_greensHmmExplicit_mul_eq hT hσ t
    rw [hv_eq]
    let v : ℝ → ℝ := fun t ↦ v₀ t - M * ∑ i : jumpIndices T, c i * cellGmInt T m (i : ℤ) t
    have hv₀_p := isLinearSolW21_iff.mp hv₀_sol
    have hcell_p := fun i ↦ isLinearSolW21_iff.mp (hcell_sol i)
    have hsum_hd : ∀ t : ℝ, HasDerivAt (fun x ↦ ∑ i : jumpIndices T, c i * cellGmInt T m (i : ℤ) x)
        (∑ i : jumpIndices T, c i * deriv (cellGmInt T m (i : ℤ)) t) t := fun t ↦
      HasDerivAt.fun_sum fun i _ ↦ (differentiableAt_cellGmInt hT hm (i : ℤ) t).hasDerivAt.const_mul
        (c i)
    have hv_hd : ∀ t : ℝ, HasDerivAt v
        (deriv v₀ t - M * ∑ i : jumpIndices T, c i * deriv (cellGmInt T m (i : ℤ)) t) t := fun t ↦
      (differentiableAt_integral_greensGm_mul hT hm hσ t).hasDerivAt.fun_sub
        ((hsum_hd t).const_mul M)
    have hv_c1 : ContDiffOn ℝ 1 v (symInterval T) :=
      ((isW21On_iff.mp hv₀_p.1).1).sub (contDiffOn_const.mul
        (ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul ((isW21On_iff.mp (hcell_p i).1).1)))
    have hv_ac : AbsolutelyContinuousOnInterval (deriv v) (-T) T := by
      have hsum_ac : AbsolutelyContinuousOnInterval
          (fun t ↦ ∑ i : jumpIndices T, c i * deriv (cellGmInt T m (i : ℤ)) t) (-T) T :=
        ac_finset_sum_real Finset.univ fun i _ ↦
          AbsolutelyContinuousOnInterval.const_mul (c i) (isW21On_iff.mp (hcell_p i).1).2
      refine (((isW21On_iff.mp hv₀_p.1).2).sub
        (AbsolutelyContinuousOnInterval.const_mul M hsum_ac)).congr fun t _ ↦ ?_
      exact (hv_hd t).deriv.symm
    have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv v) (σ t - m * v (-t) - M * v (piecewiseArg t)) t := by
      have h_all := hv₀_p.2.1.and (eventually_all.mpr fun i ↦ (hcell_p i).2.1)
      have hmem : ∀ᵐ t ∂volume.restrict (symInterval T), t ∈ symInterval T :=
        ae_restrict_mem (by rw [symInterval_def]; exact measurableSet_Icc)
      filter_upwards [h_all, hmem] with t ⟨hd0, hdi⟩ ht_mem
      let k : jumpIndices T := ⟨piecewiseArgInt t, piecewiseArgInt_mem_jumpIndices ht_mem⟩
      have hvk : M * v (piecewiseArg t) = M * ∑ i : jumpIndices T, c i * cellInd (i : ℤ) t := by
        rw [piecewiseArg_def, show (piecewiseArgInt t : ℝ) = (k : ℝ) from rfl]
        have hsum_k : (∑ i : jumpIndices T, c i * cellInd (i : ℤ) t) = c k := by
          rw [Finset.sum_eq_single k]; · simp [cellInd_apply, k]
          · intro i _ hik
            have hne : piecewiseArgInt t ≠ (i : ℤ) := fun h ↦ hik (Subtype.ext h.symm)
            simp [cellInd_apply, hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hsum_k]; dsimp only [v, c]
        have hM_cell : ∀ i : jumpIndices T,
            M * cellGmInt T m (i : ℤ) (k : ℝ) =
              greensMatrix T m M k i - if k = i then 1 else 0 := by
          intro i; rw [greensMatrix_def, ← cellGmInt_eq_ite]; ring
        have hsum2 : (M * ∑ i : jumpIndices T,
            (∑ j : jumpIndices T, v₀ (j : ℝ) * (greensMatrix T m M)⁻¹ i j) *
              cellGmInt T m (i : ℤ) (k : ℝ)) =
            ∑ j : jumpIndices T, v₀ (j : ℝ) *
              ∑ i : jumpIndices T, (greensMatrix T m M k i - if k = i then 1 else 0) *
                (greensMatrix T m M)⁻¹ i j := by
          rw [Finset.mul_sum]
          calc
            ∑ i : jumpIndices T, M * ((∑ j : jumpIndices T,
                v₀ (j : ℝ) * (greensMatrix T m M)⁻¹ i j) * cellGmInt T m (i : ℤ) (k : ℝ))
              = ∑ i : jumpIndices T, ∑ j : jumpIndices T,
                  v₀ (j : ℝ) * ((M * cellGmInt T m (i : ℤ) (k : ℝ)) *
                    (greensMatrix T m M)⁻¹ i j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = ∑ j : jumpIndices T, ∑ i : jumpIndices T,
                  v₀ (j : ℝ) * ((M * cellGmInt T m (i : ℤ) (k : ℝ)) *
                    (greensMatrix T m M)⁻¹ i j) := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hM_cell i]
        have hinner2 : ∀ j : jumpIndices T,
            (∑ i : jumpIndices T, (greensMatrix T m M k i - if k = i then 1 else 0) *
              (greensMatrix T m M)⁻¹ i j) =
            (if k = j then 1 else 0) - (greensMatrix T m M)⁻¹ k j := by
          intro j; simp_rw [sub_mul, Finset.sum_sub_distrib]
          have h1 := congr_fun (congr_fun (Matrix.mul_nonsing_inv (greensMatrix T m M) hdet) k) j
          rw [Matrix.mul_apply, Matrix.one_apply] at h1; rw [h1]
          congr 1; rw [Finset.sum_eq_single k]; · simp
          · intro i _ hik; simp [Ne.symm hik]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [mul_sub, hsum2]; simp_rw [hinner2, mul_sub, Finset.sum_sub_distrib]
        have hv0_k : (∑ j : jumpIndices T, v₀ (j : ℝ) * if k = j then (1 : ℝ) else 0) =
            v₀ (k : ℝ) := by
          rw [Finset.sum_eq_single k]; · simp
          · intro j _ hjk; simp [Ne.symm hjk]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hv0_k]; ring
      have hsum_d : HasDerivAt
          (fun x ↦ ∑ i : jumpIndices T, c i * deriv (cellGmInt T m (i : ℤ)) x)
          (∑ i : jumpIndices T, c i * (cellInd (i : ℤ) t -
            m * cellGmInt T m (i : ℤ) (-t) - 0 * cellGmInt T m (i : ℤ) (piecewiseArg t))) t :=
        HasDerivAt.fun_sum fun i _ ↦ (hdi i).const_mul (c i)
      have htot := hd0.fun_sub (hsum_d.const_mul M)
      have hfun_eq : deriv v = fun x ↦
          deriv v₀ x - M * ∑ i : jumpIndices T, c i * deriv (cellGmInt T m (i : ℤ)) x :=
        funext fun x ↦ (hv_hd x).deriv
      rw [hfun_eq]
      refine htot.congr_deriv ?_
      dsimp only [v]
      have hpull : (∑ i : jumpIndices T, c i * (cellInd (i : ℤ) t -
          m * cellGmInt T m (i : ℤ) (-t) - 0 * cellGmInt T m (i : ℤ) (piecewiseArg t))) =
          (∑ i : jumpIndices T, c i * cellInd (i : ℤ) t) -
            m * ∑ i : jumpIndices T, c i * cellGmInt T m (i : ℤ) (-t) := by
        simp_rw [zero_mul, sub_zero, mul_sub, Finset.sum_sub_distrib]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hpull]
      linarith [hvk]
    refine (isLinearSolW21_iff).mpr ⟨(isW21On_iff).mpr ⟨hv_c1, hv_ac⟩, hae, ?_, ?_⟩
    · dsimp only [v₀]
      rw [hv₀_p.2.2.1]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hcell_p i).2.2.1]
    · rw [(hv_hd (-T)).deriv, (hv_hd T).deriv]
      dsimp only [v₀]
      rw [hv₀_p.2.2.2]; congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [(hcell_p i).2.2.2]
  · intro σ v hσ hv t ht
    rw [greensHmm_of_nonResonant hm hdet]
    let σ₁ : ℝ → ℝ := fun s ↦ σ s - M * v (piecewiseArg s)
    have hσ₁ : IntegrableOn σ₁ (symInterval T) :=
      hσ.sub ((integrableOn_comp_piecewiseArg T v).const_mul M)
    have hv_simp : IsSimpBVP1Sol T m σ₁ v := by
      rw [isSimpBVP1Sol_iff, isLinearSolW21_iff]
      obtain ⟨hw, hae, hbc1, hbc2⟩ := (isLinearSolW21_iff.mp hv)
      refine ⟨hw, ?_, hbc1, hbc2⟩
      filter_upwards [hae] with s hs
      convert hs using 1; dsimp only [σ₁]; ring
    have hrep := isSimpBVP1Sol_eq_integral_greensGm hT hm hσ₁ hv_simp
    let v₀ : ℝ → ℝ := fun x ↦ ∫ s in (-T)..T, greensGm T m x s * σ s
    have hσ_int : IntervalIntegrable σ volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
    have hpiece_int : IntervalIntegrable (fun s ↦ v (piecewiseArg s)) volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
      exact integrableOn_comp_piecewiseArg T v
    have hv_decomp : ∀ x ∈ symInterval T,
        v x = v₀ x - M * ∑ i : jumpIndices T, v (i : ℝ) * cellGmInt T m (i : ℤ) x := by
      intro x hx
      have hG_c : ContinuousOn (fun s ↦ greensGm T m x s) (symInterval T) :=
        ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)).continuousOn
      have hG_c' : ContinuousOn (fun s ↦ greensGm T m x s) (uIcc (-T) T) := by
        rwa [uIcc_of_le (by linarith), ← symInterval_def]
      have hx_rep := hrep x hx
      dsimp only [σ₁] at hx_rep; simp_rw [mul_sub] at hx_rep
      have hmul_eq : (fun s ↦ greensGm T m x s * (M * v (piecewiseArg s))) =
          fun s ↦ M * (greensGm T m x s * v (piecewiseArg s)) := by ext s; ring
      rw [intervalIntegral.integral_sub (hσ_int.continuousOn_mul hG_c')
        ((hpiece_int.const_mul M).continuousOn_mul hG_c'), hmul_eq,
        intervalIntegral.integral_const_mul,
        integral_kernel_comp_piecewiseArg hT hG_c v] at hx_rep
      rw [hx_rep]; dsimp only [v₀]; congr 2
      refine Finset.sum_congr rfl fun i _ ↦ by rw [cellGmInt_def]; ring
    have hsys : greensMatrix T m M *ᵥ (fun i : jumpIndices T ↦ v (i : ℝ)) =
        fun l : jumpIndices T ↦ v₀ (l : ℝ) := by
      ext l; rw [Matrix.mulVec, dotProduct]
      have hl := hv_decomp (l : ℝ) (jumpIndices_cast_mem_symInterval hT l)
      have hsum : (∑ i : jumpIndices T, greensMatrix T m M l i * v (i : ℝ)) =
          v (l : ℝ) + M * ∑ i : jumpIndices T, v (i : ℝ) * cellGmInt T m (i : ℤ) (l : ℝ) := by
        simp only [greensMatrix_def, ← cellGmInt_eq_ite, add_mul, Finset.sum_add_distrib, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hv_idx : ∀ i : jumpIndices T,
        v (i : ℝ) = ∑ j : jumpIndices T, (greensMatrix T m M)⁻¹ i j * v₀ (j : ℝ) := by
      intro i
      have hinv : (fun i : jumpIndices T ↦ v (i : ℝ)) =
          (greensMatrix T m M)⁻¹ *ᵥ (fun l : jumpIndices T ↦ v₀ (l : ℝ)) := by
        calc
          _ = (1 : Matrix (jumpIndices T) (jumpIndices T) ℝ) *ᵥ _ := (Matrix.one_mulVec _).symm
          _ = ((greensMatrix T m M)⁻¹ * greensMatrix T m M) *ᵥ _ := by
              rw [Matrix.nonsing_inv_mul _ hdet]
          _ = (greensMatrix T m M)⁻¹ *ᵥ (greensMatrix T m M *ᵥ _) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = _ := by rw [hsys]
      exact congr_fun hinv i
    rw [hv_decomp t ht, integral_greensHmmExplicit_mul_eq hT hσ t]
    simp_rw [hv_idx]; dsimp only [v₀]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma intervalIntegral_ite_lt_mul {a b c : ℝ} (hab : a ≤ b) (hca : a ≤ c) (hcb : c ≤ b)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
    (∫ s in a..b, (if s < c then g s else 0)) = ∫ s in a..c, g s := by
  have h1 : IntervalIntegrable (fun s ↦ if s < c then g s else 0) volume a c := by
    refine (hg.mono_set (by
      rw [uIcc_of_le hca, uIcc_of_le hab]; exact Icc_subset_Icc_right hcb)).congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ c := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with s hsc hs
    rw [uIoc_of_le hca] at hs
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hs.2 hsc) h).symm
  have h2 : IntervalIntegrable (fun s ↦ if s < c then g s else 0) volume c b := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hcb] at hs
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1.le)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have ha1 : (∫ s in a..c, if s < c then g s else 0) = ∫ s in a..c, g s := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ c := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with s hsc hs; rw [uIoc_of_le hca] at hs
    exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hs.2 hsc) h
  have ha2 : (∫ s in c..b, if s < c then g s else 0) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards with s hs; rw [uIoc_of_le hcb] at hs
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1.le)
  rw [ha1, ha2, add_zero]

private lemma intervalIntegral_primitive_eq_sub_mul {a t : ℝ} (hat : a ≤ t)
    {σ : ℝ → ℝ} (hσ : IntervalIntegrable σ volume a t) :
    (∫ r in a..t, ∫ s in a..r, σ s) = ∫ s in a..t, (t - s) * σ s := by
  let g : ℝ → ℝ → ℝ := fun r s ↦ if s ≤ r then σ s else 0
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hint_prod : IntegrableOn (Function.uncurry g) (uIoc a t ×ˢ uIoc a t) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hσ_uIoc : IntegrableOn σ (uIoc a t) := by
      rw [uIoc_of_le hat]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hσ
    have : IsFiniteMeasure (volume.restrict (uIoc a t)) :=
      ⟨by rw [Measure.restrict_apply_univ, uIoc_of_le hat]; exact measure_Ioc_lt_top⟩
    have hm : AEStronglyMeasurable (Function.uncurry g)
        ((volume.restrict (uIoc a t)).prod (volume.restrict (uIoc a t))) := by
      have : Function.uncurry g = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ σ p.2) := by
        ext p; simp [g, Set.indicator, Function.uncurry]
      rw [this]; exact hσ_uIoc.aestronglyMeasurable.comp_snd.indicator hmeas
    refine (hσ_uIoc.norm.comp_snd _).mono' hm ?_
    filter_upwards with p; dsimp only [Function.uncurry, g]; split_ifs <;> simp
  have hswap := intervalIntegral_intervalIntegral_swap hint_prod
  have hL : (∫ r in a..t, ∫ s in a..t, g r s) = ∫ r in a..t, ∫ s in a..r, σ s := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hat] at hr
    have h1 : IntervalIntegrable (fun s ↦ g r s) volume a r :=
      (hσ.mono_set (by rw [uIcc_of_le hr.1,
        uIcc_of_le hat]; exact Icc_subset_Icc_right hr.2)).congr_ae
        (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
            rw [uIoc_of_le hr.1] at hs
            exact (ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h).symm)
    have h2 : IntervalIntegrable (fun s ↦ g r s) volume r t :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
            rw [uIoc_of_le hr.2] at hs
            exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1)).symm)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have ha1 : (∫ s in a..r, g r s) = ∫ s in a..r, σ s :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards with s hs; rw [uIoc_of_le hr.1] at hs
        exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h)
    have ha2 : (∫ s in r..t, g r s) = 0 :=
      (intervalIntegral.integral_congr_ae (by
        filter_upwards with s hs; rw [uIoc_of_le hr.2] at hs
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1))).trans
        intervalIntegral.integral_zero
    rw [ha1, ha2, add_zero]
  have hR : (∫ s in a..t, ∫ r in a..t, g r s) = ∫ s in a..t, (t - s) * σ s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hat] at hs
    have hne_s : ∀ᵐ r ∂volume, r ≠ s := by rw [ae_iff]; simp [measure_singleton]
    have h1 : IntervalIntegrable (fun r ↦ g r s) volume a s :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        (by filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne_s]
              with r hr hne
            rw [uIoc_of_le hs.1] at hr
            exact (ite_eq_right_iff.mpr fun h ↦
              absurd h (not_le.mpr (lt_of_le_of_ne hr.2 hne))).symm)
    have h2 : IntervalIntegrable (fun r ↦ g r s) volume s t :=
      (intervalIntegrable_const (c := σ s)).congr_ae
        (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
            rw [uIoc_of_le hs.2] at hr
            exact (ite_eq_left_iff.mpr fun h ↦ absurd hr.1.le h).symm)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have ha1 : (∫ r in a..s, g r s) = 0 :=
      (intervalIntegral.integral_congr_ae (by
        filter_upwards [hne_s] with r hne hr; rw [uIoc_of_le hs.1] at hr
        exact ite_eq_right_iff.mpr fun h ↦
          absurd h (not_le.mpr (lt_of_le_of_ne hr.2 hne)))).trans
        intervalIntegral.integral_zero
    have ha2 : (∫ r in s..t, g r s) = (t - s) * σ s := by
      have : (∫ r in s..t, g r s) = ∫ _ in s..t, σ s :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards with r hr; rw [uIoc_of_le hs.2] at hr
          exact ite_eq_left_iff.mpr fun h ↦ absurd hr.1.le h)
      rw [this, intervalIntegral.integral_const, smul_eq_mul]
    rw [ha1, ha2, zero_add]
  rw [← hL, ← hR, hswap]

private lemma integral_greensHmmZeroSmall_mul_eq {T M : ℝ} (hT0 : 0 < T)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) {t : ℝ} (ht : t ∈ symInterval T) :
    (∫ s in (-T)..T, greensHmmZeroSmall T M t s * σ s) =
      (∫ s in (-T)..T, σ s) / (2 * M * T) +
        (∫ s in (-T)..t, (t - s) * σ s) -
        (∫ s in (-T)..0, (-s) * σ s) -
        ((t ^ 2 + 2 * t * T) / (4 * T)) * (∫ s in (-T)..T, σ s) +
        (t / (2 * T)) * (∫ s in (-T)..T, s * σ s) := by
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
  have hS1_int : IntervalIntegrable (fun s ↦ s * σ s) volume (-T) T :=
    hσ_int.continuousOn_mul continuousOn_id
  have hc_lt_t : Continuous (fun s ↦ if s < t then t - s else (0 : ℝ)) := by
    have : (fun s ↦ if s < t then t - s else (0 : ℝ)) = fun s ↦ max (t - s) 0 := by
      ext s; split_ifs <;> [exact (max_eq_left (by linarith)).symm;
        exact (max_eq_right (by linarith)).symm]
    rw [this]; fun_prop
  have hc_lt_0 : Continuous (fun s ↦ if s < 0 then -s else (0 : ℝ)) := by
    have : (fun s ↦ if s < 0 then -s else (0 : ℝ)) = fun s ↦ max (-s) 0 := by
      ext s; split_ifs <;> [exact (max_eq_left (by linarith)).symm;
        exact (max_eq_right (by linarith)).symm]
    rw [this]; fun_prop
  have hexp : (fun s ↦ greensHmmZeroSmall T M t s * σ s) = fun s ↦
      (1 / (2 * M * T)) * σ s + (if s < t then (t - s) * σ s else 0) -
        (if s < 0 then (-s) * σ s else 0) -
        ((t ^ 2 + 2 * t * T) / (4 * T)) * σ s + (t / (2 * T)) * (s * σ s) := by
    ext s; rw [greensHmmZeroSmall_def]; split_ifs <;> ring
  have h2 : IntervalIntegrable (fun s ↦ if s < t then (t - s) * σ s else 0) volume (-T) T := by
    have h2' := hσ_int.continuousOn_mul hc_lt_t.continuousOn
    convert h2' using 1; ext s; split_ifs <;> ring
  have h3 : IntervalIntegrable (fun s ↦ if s < 0 then (-s) * σ s else 0) volume (-T) T := by
    have h3' := hσ_int.continuousOn_mul hc_lt_0.continuousOn
    convert h3' using 1; ext s; split_ifs <;> ring
  have hts_int : IntervalIntegrable (fun s ↦ (t - s) * σ s) volume (-T) T :=
    hσ_int.continuousOn_mul (by fun_prop : Continuous fun s : ℝ ↦ t - s).continuousOn
  have hns_int : IntervalIntegrable (fun s ↦ (-s) * σ s) volume (-T) T :=
    hσ_int.continuousOn_mul (by fun_prop : Continuous fun s : ℝ ↦ -s).continuousOn
  have ht_m := mem_symInterval_iff.mp ht
  rw [hexp, intervalIntegral.integral_add
    (((hσ_int.const_mul _).add h2).sub h3 |>.sub (hσ_int.const_mul _)) (hS1_int.const_mul _),
    intervalIntegral.integral_sub (((hσ_int.const_mul _).add h2).sub h3) (hσ_int.const_mul _),
    intervalIntegral.integral_sub ((hσ_int.const_mul _).add h2) h3,
    intervalIntegral.integral_add (hσ_int.const_mul _) h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral_ite_lt_mul (by linarith) ht_m.1 ht_m.2 hts_int,
    intervalIntegral_ite_lt_mul (by linarith) (by linarith) (by linarith) hns_int]
  ring

/-- Green's kernel characterization for `H_{0,M}` when `m = 0`, `M ≠ 0`, and `T ∈ (0, 1]`. -/
theorem isGreensKernelTot1_greensHmm_of_zero_small {T m M : ℝ} (hm0 : m = 0) (hM : M ≠ 0)
    (hT0 : 0 < T) (hT1 : T ≤ 1) :
    IsGreensKernelTot1 T m M (greensHmm T m M) := by
  rw [isGreensKernelTot1_iff]
  refine ⟨hT0, greensHmm_continuousOn_of_zero_small hm0 hM hT0 hT1, ?_, ?_⟩
  · intro σ hσ
    rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
    have hσ_int : IntervalIntegrable σ volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
    have hσ_ext : Integrable ((symInterval T).indicator σ) volume :=
      hσ.integrable_indicator (by rw [symInterval_def]; exact measurableSet_Icc)
    let σE : ℝ → ℝ := (symInterval T).indicator σ
    have hσE_eq : ∀ a b : ℝ, -T ≤ a → a ≤ b → b ≤ T →
        (∫ s in a..b, σE s) = ∫ s in a..b, σ s := by
      intro a b ha hab hb; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hab] at hs
      exact Set.indicator_of_mem (mem_symInterval_iff.mpr ⟨ha.trans hs.1, hs.2.trans hb⟩) σ
    let S0 : ℝ := ∫ s in (-T)..T, σ s
    let S1 : ℝ := ∫ s in (-T)..T, s * σ s
    let C0 : ℝ := ∫ s in (-T)..0, (-s) * σ s
    let P0 : ℝ → ℝ := fun t ↦ ∫ s in (-T)..t, σE s
    let F : ℝ → ℝ := fun t ↦ ∫ r in (-T)..t, P0 r
    let v : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, greensHmmZeroSmall T M t s * σ s
    let vModel : ℝ → ℝ := fun t ↦
      S0 / (2 * M * T) + F t - C0 - ((t ^ 2 + 2 * t * T) / (4 * T)) * S0 + (t / (2 * T)) * S1
    let vModel' : ℝ → ℝ := fun t ↦ P0 t - ((2 * t + 2 * T) / (4 * T)) * S0 + S1 / (2 * T)
    have hP0_cont : Continuous P0 :=
      intervalIntegral.continuous_primitive (fun _ _ ↦ hσ_ext.intervalIntegrable) (-T)
    have hS1_int : IntervalIntegrable (fun s ↦ s * σ s) volume (-T) T :=
      hσ_int.continuousOn_mul continuousOn_id
    have hC0_int : IntervalIntegrable (fun s ↦ (if s < 0 then -s else 0) * σ s) volume (-T) T := by
      have hc : Continuous (fun s ↦ if s < 0 then -s else (0 : ℝ)) := by
        have : (fun s ↦ if s < 0 then -s else (0 : ℝ)) = fun s ↦ max (-s) 0 := by
          ext s; split_ifs <;> [exact (max_eq_left (by linarith)).symm;
            exact (max_eq_right (by linarith)).symm]
        rw [this]; fun_prop
      exact hσ_int.continuousOn_mul hc.continuousOn
    have h0_val : (∫ s in (-T)..T, (if s < 0 then -s else 0) * σ s) = C0 := by
      have heq : (fun s ↦ (if s < 0 then -s else 0) * σ s) =
          fun s ↦ if s < 0 then (-s) * σ s else 0 := by ext s; split_ifs <;> ring
      rw [heq]
      exact intervalIntegral_ite_lt_mul (by linarith) (by linarith) (by linarith)
        (hσ_int.continuousOn_mul (by fun_prop : Continuous fun s : ℝ ↦ -s).continuousOn)
    have hFT : F T = T * S0 - S1 := by
      have hF_eq : F T = ∫ r in (-T)..T, ∫ s in (-T)..r, σ s :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le (by linarith)] at hr; exact hσE_eq (-T) r le_rfl hr.1 hr.2
      rw [hF_eq, intervalIntegral_primitive_eq_sub_mul (by linarith) hσ_int]
      have hsub : (fun s ↦ (T - s) * σ s) = fun s ↦ T * σ s - s * σ s := by ext s; ring
      rw [hsub, intervalIntegral.integral_sub (hσ_int.const_mul T) hS1_int,
        intervalIntegral.integral_const_mul]
    have hv_eq_all : ∀ x : ℝ, v x = vModel x := by
      intro x
      rcases lt_or_ge x (-T) with hx_lt | hx_ge
      · have hP0_zero : ∀ r ∈ uIcc (-T) x, P0 r = 0 := by
          intro r hr; rw [uIcc_of_ge hx_lt.le] at hr
          dsimp only [P0]; rw [intervalIntegral.integral_symm]
          have h0 : (∫ s in r..(-T), σE s) = 0 := by
            refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
            have hne : ∀ᵐ s ∂volume, s ≠ -T := by rw [ae_iff]; simp [measure_singleton]
            filter_upwards [hne] with s hsne hs
            rw [uIoc_of_le hr.2] at hs
            have hslt : s < -T := lt_of_le_of_ne hs.2 hsne
            exact Set.indicator_of_notMem (fun hm ↦ by linarith [(mem_symInterval_iff.mp hm).1]) σ
          rw [h0, neg_zero]
        have hFx : F x = 0 := by
          dsimp only [F]; rw [intervalIntegral.integral_congr hP0_zero,
            intervalIntegral.integral_zero]
        have hae_x : ∀ᵐ s ∂volume, s ∈ Ι (-T) T →
            greensHmmZeroSmall T M x s * σ s =
              (1 / (2 * M * T)) * σ s - (if s < 0 then -s else 0) * σ s -
                ((x ^ 2 + 2 * x * T) / (4 * T)) * σ s + (x / (2 * T)) * (s * σ s) := by
          filter_upwards with s hs; rw [uIoc_of_le (by linarith)] at hs
          rw [greensHmmZeroSmall_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (hx_lt.le.trans hs.1.le)))]
          ring
        dsimp only [v, vModel]
        rw [hFx, intervalIntegral.integral_congr_ae hae_x,
          intervalIntegral.integral_add
            (((hσ_int.const_mul _).sub hC0_int).sub (hσ_int.const_mul _)) (hS1_int.const_mul _),
          intervalIntegral.integral_sub ((hσ_int.const_mul _).sub hC0_int) (hσ_int.const_mul _),
          intervalIntegral.integral_sub (hσ_int.const_mul _) hC0_int,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, h0_val]
        dsimp only [S0, S1]; ring
      · rcases le_or_gt x T with hx_le | hx_gt
        · dsimp only [v, vModel]
          rw [integral_greensHmmZeroSmall_mul_eq hT0 hσ (mem_symInterval_iff.mpr ⟨hx_ge, hx_le⟩)]
          dsimp only [S0, S1, C0]; congr 4
          have hF_eq : F x = ∫ r in (-T)..x, ∫ s in (-T)..r, σ s :=
            intervalIntegral.integral_congr fun r hr ↦ by
              rw [uIcc_of_le hx_ge] at hr; exact hσE_eq (-T) r le_rfl hr.1 (hr.2.trans hx_le)
          rw [hF_eq, intervalIntegral_primitive_eq_sub_mul hx_ge
            (hσ_int.mono_set (by rw [uIcc_of_le hx_ge,
              uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hx_le))]
        · have hP0_const : ∀ r ∈ uIcc T x, P0 r = S0 := by
            intro r hr; rw [uIcc_of_le hx_gt.le] at hr; dsimp only [P0]
            have hsp : (∫ s in (-T)..r, σE s) = (∫ s in (-T)..T, σE s) + ∫ s in T..r, σE s :=
              (intervalIntegral.integral_add_adjacent_intervals
                hσ_ext.intervalIntegrable hσ_ext.intervalIntegrable).symm
            have h0r : (∫ s in T..r, σE s) = 0 := by
              refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
              filter_upwards with s hs; rw [uIoc_of_le hr.1] at hs
              exact Set.indicator_of_notMem (fun hm ↦ by linarith [(mem_symInterval_iff.mp hm).2,
                hs.1]) σ
            rw [hsp, h0r, add_zero]; exact hσE_eq (-T) T le_rfl (by linarith) le_rfl
          have hFx : F x = x * S0 - S1 := by
            have hsplit : F x = F T + ∫ r in T..x, P0 r :=
              (intervalIntegral.integral_add_adjacent_intervals
                (hP0_cont.intervalIntegrable (-T) T) (hP0_cont.intervalIntegrable T x)).symm
            rw [hsplit, hFT, intervalIntegral.integral_congr hP0_const,
              intervalIntegral.integral_const, smul_eq_mul]; ring
          have hae_x : ∀ᵐ s ∂volume, s ∈ Ι (-T) T →
              greensHmmZeroSmall T M x s * σ s =
                (1 / (2 * M * T)) * σ s + (x * σ s - s * σ s) -
                  (if s < 0 then -s else 0) * σ s -
                  ((x ^ 2 + 2 * x * T) / (4 * T)) * σ s + (x / (2 * T)) * (s * σ s) := by
            filter_upwards with s hs; rw [uIoc_of_le (by linarith)] at hs
            have hslt : s < x := hs.2.trans_lt hx_gt
            rw [greensHmmZeroSmall_def, ite_eq_left_iff.mpr (fun h ↦ absurd hslt h)]; ring
          dsimp only [v, vModel]
          rw [hFx, intervalIntegral.integral_congr_ae hae_x,
            intervalIntegral.integral_add
              (((hσ_int.const_mul _).add ((hσ_int.const_mul x).sub hS1_int)).sub hC0_int |>.sub
                (hσ_int.const_mul _)) (hS1_int.const_mul _),
            intervalIntegral.integral_sub
              (((hσ_int.const_mul _).add ((hσ_int.const_mul x).sub hS1_int)).sub hC0_int)
              (hσ_int.const_mul _),
            intervalIntegral.integral_sub
              ((hσ_int.const_mul _).add ((hσ_int.const_mul x).sub hS1_int)) hC0_int,
            intervalIntegral.integral_add (hσ_int.const_mul _) ((hσ_int.const_mul x).sub hS1_int),
            intervalIntegral.integral_sub (hσ_int.const_mul x) hS1_int,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0_val]
          dsimp only [S0, S1]; ring
    have hv_fun : v = vModel := funext hv_eq_all
    have hv_hd : ∀ t : ℝ, HasDerivAt v (vModel' t) t := by
      intro t; rw [hv_fun]
      have hp1 : HasDerivAt (fun x : ℝ ↦ ((x ^ 2 + 2 * x * T) / (4 * T)) * S0)
          (((2 * t + 2 * T) / (4 * T)) * S0) t := by
        have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 2 * x * T) (2 * t + 2 * T) t :=
          ((hasDerivAt_pow 2 t).fun_add
            (((hasDerivAt_id t).const_mul 2).mul_const T)).congr_deriv (by ring)
        exact (ha.div_const (4 * T)).mul_const S0
      have hp2 : HasDerivAt (fun x : ℝ ↦ (x / (2 * T)) * S1) (S1 / (2 * T)) t :=
        (((hasDerivAt_id t).div_const (2 * T)).mul_const S1).congr_deriv (by ring)
      exact (((((hasDerivAt_const t _).fun_add
        ((hP0_cont.integral_hasStrictDerivAt (-T) t).hasDerivAt)).sub_const C0).fun_sub
          hp1).fun_add hp2).congr_deriv (by dsimp only [vModel']; ring)
    have hderiv_eq : deriv v = vModel' := funext fun t ↦ (hv_hd t).deriv
    have hderiv_end : deriv v (-T) = deriv v T := by
      rw [hderiv_eq]; dsimp only [vModel', P0]
      rw [intervalIntegral.integral_same, hσE_eq (-T) T le_rfl (by linarith) le_rfl]
      field_simp [hT0.ne']; ring
    have hv_c1 : ContDiffOn ℝ 1 v (symInterval T) := by
      have hc' : Continuous vModel' :=
        (hP0_cont.sub (by fun_prop : Continuous fun t : ℝ ↦ ((2 * t + 2 * T) / (4 * T)) * S0)).add
          continuous_const
      exact (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hv_hd t).differentiableAt,
        by rwa [hderiv_eq]⟩).contDiffOn
    have hv_ac : AbsolutelyContinuousOnInterval (deriv v) (-T) T := by
      have hp0_ac : AbsolutelyContinuousOnInterval P0 (-T) T := by
        have hσ_ii := hσ_ext.intervalIntegrable (a := -T) (b := T)
        exact hσ_ii.absolutelyContinuousOnInterval_intervalIntegral
          (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
      have hpoly_ac : AbsolutelyContinuousOnInterval
          (fun t ↦ -((2 * t + 2 * T) / (4 * T)) * S0 + S1 / (2 * T)) (-T) T :=
        (by fun_prop : ContDiffOn ℝ 1
          (fun t : ℝ ↦ -((2 * t + 2 * T) / (4 * T)) * S0 + S1 / (2 * T))
          (uIcc (-T) T)).absolutelyContinuousOnInterval
      rw [hderiv_eq]
      refine (hp0_ac.add hpoly_ac).congr fun t _ ↦ ?_
      dsimp only [vModel', Pi.add_apply]; ring
    have hv0_val : v 0 = S0 / (2 * M * T) := by
      rw [hv_eq_all 0]; dsimp only [vModel]
      have hF0 : F 0 = C0 := by
        have hF_eq : F 0 = ∫ r in (-T)..0, ∫ s in (-T)..r, σ s :=
          intervalIntegral.integral_congr fun r hr ↦ by
            rw [uIcc_of_le (by linarith : -T ≤ 0)] at hr
            exact hσE_eq (-T) r le_rfl hr.1 (hr.2.trans hT0.le)
        rw [hF_eq, intervalIntegral_primitive_eq_sub_mul (by linarith)
          (hσ_int.mono_set (by rw [uIcc_of_le (by linarith : -T ≤ 0),
            uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hT0.le))]
        refine intervalIntegral.integral_congr fun r _ ↦ by ring
      rw [hF0]; ring
    have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv v) (σ t - m * v (-t) - M * v (piecewiseArg t)) t := by
      have hne : ∀ᵐ t ∂volume, t ≠ -T ∧ t ≠ T :=
        (by rw [ae_iff]; simp [measure_singleton] : ∀ᵐ t ∂volume, t ≠ -T).and
          (by rw [ae_iff]; simp [measure_singleton] : ∀ᵐ t ∂volume, t ≠ T)
      have hldt := (hσ_ext.intervalIntegrable (a := -T) (b := T)).ae_hasDerivAt_integral
      have hmem : ∀ᵐ t ∂volume.restrict (symInterval T), t ∈ symInterval T :=
        ae_restrict_mem (by rw [symInterval_def]; exact measurableSet_Icc)
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_of_ae hldt, hmem] with t ⟨ht1, ht2⟩
        ht_ldt ht_mem
      have ht_Ioo : t ∈ Ioo (-T) T :=
        ⟨lt_of_le_of_ne (mem_symInterval_iff.mp ht_mem).1 ht1.symm,
         lt_of_le_of_ne (mem_symInterval_iff.mp ht_mem).2 ht2⟩
      have hP0_d : HasDerivAt P0 (σ t) t := by
        have h1 := ht_ldt (by rw [uIcc_of_le (by linarith)]; exact mem_symInterval_iff.mp ht_mem)
          (-T) (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
        simpa [P0, σE, Set.indicator_of_mem ht_mem] using h1
      have hp_d : HasDerivAt (fun x ↦ -((2 * x + 2 * T) / (4 * T)) * S0 + S1 / (2 * T))
          (-S0 / (2 * T)) t := by
        refine ((((((hasDerivAt_id t).const_mul 2).add_const (2 * T)).div_const
          (4 * T)).neg.mul_const S0).add_const (S1 / (2 * T))).congr_deriv ?_
        field_simp [hT0.ne']; ring
      rw [hderiv_eq,
        piecewiseArg_Ioo_neg_one_one ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩,
        hv0_val, hm0]
      have hfun_m : vModel' = fun x ↦ P0 x + (-((2 * x + 2 * T) / (4 * T)) * S0 + S1 / (2 * T)) :=
        funext fun x ↦ by dsimp only [vModel']; ring
      rw [hfun_m]
      refine (hP0_d.fun_add hp_d).congr_deriv ?_
      field_simp [hM, hT0.ne']; ring
    refine (isLinearSolW21_iff).mpr ⟨(isW21On_iff).mpr ⟨hv_c1, hv_ac⟩, hae, ?_, hderiv_end⟩
    change v T = v (-T)
    rw [hv_eq_all T, hv_eq_all (-T)]
    dsimp only [vModel]
    have hF_negT : F (-T) = 0 := intervalIntegral.integral_same
    rw [hF_negT, hFT]; field_simp [hT0.ne']; ring
  · intro σ v hσ hv t ht
    rw [greensHmm_of_zero_small hm0 hM hT0 hT1]
    obtain ⟨hw, hae, hbc1, hbc2⟩ := (isLinearSolW21_iff.mp hv)
    obtain ⟨hv_c1, hdv_ac⟩ := (isW21On_iff.mp hw)
    have hσ_int : IntervalIntegrable σ volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
    have hσ_ext : Integrable ((symInterval T).indicator σ) volume :=
      hσ.integrable_indicator (by rw [symInterval_def]; exact measurableSet_Icc)
    have hS1_int : IntervalIntegrable (fun s ↦ s * σ s) volume (-T) T :=
      hσ_int.continuousOn_mul continuousOn_id
    let S0 : ℝ := ∫ s in (-T)..T, σ s
    let S1 : ℝ := ∫ s in (-T)..T, s * σ s
    have hae_0 : ∀ᵐ s ∂volume, s ∈ Ι (-T) T → deriv (deriv v) s = σ s - M * v 0 := by
      have hae' := (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hae
      have hne : ∀ᵐ s ∂volume, s ≠ -T ∧ s ≠ T :=
        (by rw [ae_iff]; simp [measure_singleton] : ∀ᵐ s ∂volume, s ≠ -T).and
          (by rw [ae_iff]; simp [measure_singleton] : ∀ᵐ s ∂volume, s ≠ T)
      filter_upwards [hae', hne] with s hs ⟨hs1, hs2⟩ hmem
      rw [uIoc_of_le (by linarith)] at hmem
      have hd := hs (mem_symInterval_iff.mpr ⟨hmem.1.le, hmem.2⟩)
      rw [hd.deriv, hm0, zero_mul, sub_zero,
        piecewiseArg_Ioo_neg_one_one ⟨by linarith [hmem.1, hs1.symm.lt_of_le hmem.1.le],
          by linarith [hmem.2, hs2.lt_of_le hmem.2]⟩]
    have hv0_eq : v 0 = S0 / (2 * M * T) := by
      have hint := hdv_ac.integral_deriv_eq_sub
      rw [intervalIntegral.integral_congr_ae hae_0,
        intervalIntegral.integral_sub hσ_int (intervalIntegrable_const (c := M * v 0)),
        intervalIntegral.integral_const, smul_eq_mul] at hint
      have hmul : 2 * T * M * v 0 = S0 := by dsimp only [S0]; linarith [hbc2]
      field_simp [hM, hT0.ne']; linarith
    have hdv_rep : ∀ r ∈ symInterval T,
        deriv v r = deriv v (-T) + (∫ s in (-T)..r, σ s) - (r + T) * (S0 / (2 * T)) := by
      intro r hr; rw [mem_symInterval_iff] at hr
      have hac := hdv_ac.mono (by rw [uIcc_of_le hr.1,
        uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hr.2)
      have hint := hac.integral_deriv_eq_sub
      have hae_r : ∀ᵐ s ∂volume, s ∈ Ι (-T) r → deriv (deriv v) s = σ s - S0 / (2 * T) := by
        filter_upwards [hae_0] with s hs hmem
        rw [uIoc_of_le hr.1] at hmem
        have h1 := hs (by rw [uIoc_of_le (by linarith)]; exact ⟨hmem.1, hmem.2.trans hr.2⟩)
        rw [h1, hv0_eq]; field_simp [hM, hT0.ne']
      have hσ_r : IntervalIntegrable σ volume (-T) r :=
        hσ_int.mono_set (by rw [uIcc_of_le hr.1,
          uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hr.2)
      rw [intervalIntegral.integral_congr_ae hae_r,
        intervalIntegral.integral_sub hσ_r (intervalIntegrable_const (c := S0 / (2 * T))),
        intervalIntegral.integral_const, smul_eq_mul] at hint
      linarith
    have hv_ac : AbsolutelyContinuousOnInterval v (-T) T := by
      have hc1' := hv_c1; rw [symInterval_def, ← uIcc_of_le (by linarith : -T ≤ T)] at hc1'
      exact hc1'.absolutelyContinuousOnInterval
    have hv_rep : ∀ x ∈ symInterval T,
        v x = v (-T) + (x + T) * deriv v (-T) + (∫ s in (-T)..x, (x - s) * σ s) -
          ((x + T) ^ 2 / 2) * (S0 / (2 * T)) := by
      intro x hx; rw [mem_symInterval_iff] at hx
      have hac := hv_ac.mono (by rw [uIcc_of_le hx.1,
        uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hx.2)
      have hint := hac.integral_deriv_eq_sub
      have hcongr : (∫ r in (-T)..x, deriv v r) =
          ∫ r in (-T)..x, (deriv v (-T) + (∫ s in (-T)..r, σ s) - (r + T) * (S0 / (2 * T))) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hx.1] at hr
          exact hdv_rep r (mem_symInterval_iff.mpr ⟨hr.1, hr.2.trans hx.2⟩)
      rw [hcongr] at hint
      have hp_int : IntervalIntegrable (fun r ↦ ∫ s in (-T)..r, σ s) volume (-T) x := by
        have hpc : Continuous (fun r ↦ ∫ s in (-T)..r, (symInterval T).indicator σ s) :=
          intervalIntegral.continuous_primitive (fun _ _ ↦ hσ_ext.intervalIntegrable) (-T)
        refine (hpc.intervalIntegrable (-T) x).congr fun r hr ↦ ?_
        rw [uIoc_of_le hx.1] at hr
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.1.le] at hs
        exact Set.indicator_of_mem (mem_symInterval_iff.mpr ⟨hs.1,
          hs.2.trans (hr.2.trans hx.2)⟩) σ
      have hlin_int : IntervalIntegrable (fun r ↦ deriv v (-T) - (r +
        T) * (S0 / (2 * T))) volume (-T) x :=
        (by fun_prop : Continuous fun r : ℝ ↦ deriv v (-T) - (r +
          T) * (S0 / (2 * T))).intervalIntegrable (-T) x
      have hrearr : (fun r ↦ deriv v (-T) + (∫ s in (-T)..r, σ s) - (r + T) * (S0 / (2 * T))) =
          fun r ↦ (∫ s in (-T)..r, σ s) + (deriv v (-T) - (r + T) * (S0 / (2 * T))) := by
            ext r; ring
      rw [hrearr, intervalIntegral.integral_add hp_int hlin_int,
        intervalIntegral_primitive_eq_sub_mul hx.1
          (hσ_int.mono_set (by rw [uIcc_of_le hx.1,
            uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hx.2))] at hint
      have hlin_val : (∫ r in (-T)..x, (deriv v (-T) - (r + T) * (S0 / (2 * T)))) =
          (x + T) * deriv v (-T) - ((x + T) ^ 2 / 2) * (S0 / (2 * T)) := by
        have hd : ∀ r ∈ uIcc (-T) x, HasDerivAt
            (fun y ↦ (y + T) * deriv v (-T) - ((y + T) ^ 2 / 2) * (S0 / (2 * T)))
            (deriv v (-T) - (r + T) * (S0 / (2 * T))) r := by
          intro r _
          have h1 : HasDerivAt (fun y : ℝ ↦ (y + T) * deriv v (-T)) (deriv v (-T)) r :=
            (((hasDerivAt_id r).add_const T).mul_const (deriv v (-T))).congr_deriv (by ring)
          have h2 : HasDerivAt (fun y : ℝ ↦ ((y + T) ^ 2 / 2) * (S0 / (2 * T)))
              ((r + T) * (S0 / (2 * T))) r := by
            have hp : HasDerivAt (fun y : ℝ ↦ (y + T) ^ 2) (2 * (r + T)) r := by
              have hcomp := (hasDerivAt_pow 2 (r + T)).comp r ((hasDerivAt_id r).add_const T)
              simpa [Function.comp_def] using hcomp.congr_deriv (by ring)
            exact ((hp.div_const 2).mul_const (S0 / (2 * T))).congr_deriv (by ring)
          exact h1.fun_sub h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlin_int]; ring
      rw [hlin_val] at hint; linarith
    have hd_negT : deriv v (-T) = S1 / (2 * T) := by
      have hT_eq := hv_rep T (mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩)
      have hsub : (fun s ↦ (T - s) * σ s) = fun s ↦ T * σ s - s * σ s := by ext s; ring
      rw [hsub, intervalIntegral.integral_sub (hσ_int.const_mul T) hS1_int,
        intervalIntegral.integral_const_mul] at hT_eq
      have hmul : 2 * T * deriv v (-T) = S1 := by
        dsimp only [S0, S1] at hT_eq ⊢
        have hT2 : ((T + T) ^ 2 / 2) * ((∫ s in (-T)..T, σ s) / (2 * T)) =
            T * ∫ s in (-T)..T, σ s := by field_simp [hT0.ne']; ring
        rw [hT2] at hT_eq
        linarith [hbc1]
      field_simp [hT0.ne']; linarith
    have hv_negT : v (-T) =
        S0 / (2 * M * T) - (∫ s in (-T)..0, (-s) * σ s) + (T / 4) * S0 - (1 / 2) * S1 := by
      have h0_eq := hv_rep 0 (mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩)
      rw [hv0_eq, hd_negT] at h0_eq
      have h0s : (∫ s in (-T)..0, (0 - s) * σ s) = ∫ s in (-T)..0, (-s) * σ s :=
        intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [h0s] at h0_eq
      field_simp [hM, hT0.ne'] at h0_eq ⊢; linarith
    rw [hv_rep t ht, hv_negT, hd_negT, integral_greensHmmZeroSmall_mul_eq hT0 hσ ht]
    dsimp only [S0, S1]
    field_simp [hM, hT0.ne']; ring

/-- Every `W^{2,1}` solution represented via a `IsGreensKernelTot1` kernel with `σ ∈ Λ` lies in
`Ω²` and solves `(tot1)` (`IsLinearBVP1Sol`). -/
theorem isLinearBVP1Sol_integral_greensHmm {T m M : ℝ} {H : ℝ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hH : IsGreensKernelTot1 T m M H) (hσ : IntegrableOn σ (symInterval T))
    (hσL : σ ∈ LambdaSpace T) :
    IsLinearBVP1Sol T m M σ (fun t ↦ ∫ s in (-T)..T, H t s * σ s) :=
  isLinearBVP1Sol_of_isLinearSolW21_of_lambdaSpace ((isGreensKernelTot1_iff.mp hH).2.2.1 σ hσ) hσL

/-! ### Section 4: Resolvent relation `\eqref{relacion}` (`L726–729`) -/

/-- Resolvent relation `\eqref{relacion}` (`L726–729`) between any two Green's kernels `H₀` and
`H₁` of Problem `(tot1)` at parameters `(m, M₀)` and `(m, M₁)`. -/
theorem greensKernelTot1_resolvent_eq {T m M₀ M₁ : ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (hH₀ : IsGreensKernelTot1 T m M₀ H₀) (hH₁ : IsGreensKernelTot1 T m M₁ H₁)
    {t s : ℝ} (ht : t ∈ symInterval T) (hs : s ∈ symInterval T) :
    H₀ t s = H₁ t s + (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (piecewiseArg r) s := by
  obtain ⟨hT, hcont₀, hex₀, _⟩ := (isGreensKernelTot1_iff.mp hH₀)
  obtain ⟨_, hcont₁, _, huniq₁⟩ := (isGreensKernelTot1_iff.mp hH₁)
  have hH1_c : ContinuousOn (fun r ↦ H₁ t r) (symInterval T) :=
    hcont₁.comp (continuousOn_const.prodMk continuousOn_id) (fun r hr ↦ ⟨ht, hr⟩)
  let Δ : ℝ → ℝ := fun y ↦
    H₀ t y - H₁ t y - (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (piecewiseArg r) y
  have hΔ_cont : ContinuousOn Δ (symInterval T) := by
    have h0 : ContinuousOn (fun y ↦ H₀ t y) (symInterval T) :=
      hcont₀.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy ↦ ⟨ht, hy⟩)
    have hsum_cont : ContinuousOn
        (fun y ↦ ∑ i : jumpIndices T,
          (∫ r in (-T)..T, H₁ t r * cellInd (i : ℤ) r) * H₀ (i : ℝ) y) (symInterval T) :=
      continuousOn_finset_sum_real (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
        continuousOn_const.mul
          (hcont₀.comp (continuousOn_const.prodMk continuousOn_id)
            (fun y hy ↦ ⟨jumpIndices_cast_mem_symInterval hT i, hy⟩))
    exact (h0.sub hH1_c).sub (continuousOn_const.mul
      (hsum_cont.congr fun y _ ↦ integral_kernel_comp_piecewiseArg hT hH1_c (fun x ↦ H₀ x y)))
  have hΔ_int : IntegrableOn Δ (symInterval T) := by
    rw [symInterval_def] at hΔ_cont ⊢; exact hΔ_cont.integrableOn_Icc
  have hΔ_i_int : IntervalIntegrable Δ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
    exact hΔ_int
  let v : ℝ → ℝ := fun x ↦ ∫ y in (-T)..T, H₀ x y * Δ y
  have hv₀ := hex₀ Δ hΔ_int
  let σ₁ : ℝ → ℝ := fun x ↦ Δ x + (M₁ - M₀) * v (piecewiseArg x)
  have hσ₁ : IntegrableOn σ₁ (symInterval T) :=
    hΔ_int.add ((integrableOn_comp_piecewiseArg T v).const_mul (M₁ - M₀))
  have hv₁ : IsLinearSolW21 T m M₁ σ₁ v := by
    rw [isLinearSolW21_iff]
    obtain ⟨hw, hae, hbc1, hbc2⟩ := (isLinearSolW21_iff.mp hv₀)
    refine ⟨hw, ?_, hbc1, hbc2⟩
    filter_upwards [hae] with x hx
    convert hx using 1; dsimp only [σ₁]; ring
  have hrep₁ := huniq₁ σ₁ v hσ₁ hv₁ t ht
  have hint_H0 : ∀ x ∈ symInterval T, IntervalIntegrable (fun y ↦ H₀ x y * Δ y) volume (-T) T :=
    fun x hx ↦ hΔ_i_int.continuousOn_mul (hcont₀.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy ↦ ⟨hx, by rw [uIcc_of_le (by linarith), ← symInterval_def] at hy; exact hy⟩))
  have hint_H1 : IntervalIntegrable (fun y ↦ H₁ t y * Δ y) volume (-T) T :=
    hΔ_i_int.continuousOn_mul (by rwa [uIcc_of_le (by linarith), ← symInterval_def])
  have hv_piece_int : IntervalIntegrable (fun r ↦ H₁ t r * v (piecewiseArg r)) volume (-T) T := by
    have hH1_c' : ContinuousOn (fun r ↦ H₁ t r) (uIcc (-T) T) := by
      rwa [uIcc_of_le (by linarith), ← symInterval_def]
    have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T →
        H₁ t r * v (piecewiseArg r) =
          ∑ i : jumpIndices T, (H₁ t r * cellInd (i : ℤ) r) * v (i : ℝ) := by
      have hne : ∀ᵐ r ∂volume, r ≠ T := by rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne] with r hrT hr; rw [uIoc_of_le (by linarith)] at hr
      let k : jumpIndices T := ⟨piecewiseArgInt r, piecewiseArgInt_mem_jumpIndices
        (mem_symInterval_iff.mpr ⟨hr.1.le, hr.2⟩)⟩
      rw [Finset.sum_eq_single k]
      · rw [piecewiseArg_def, show (piecewiseArgInt r : ℝ) = (k : ℝ) from rfl]
        simp [cellInd_apply, k]
      · intro i _ hik
        have hne' : piecewiseArgInt r ≠ (i : ℤ) := fun h ↦ hik (Subtype.ext h.symm)
        simp [cellInd_apply, hne']
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    refine (intervalIntegrable_finset_sum (Finset.univ : Finset (jumpIndices T))
      fun i _ ↦ ?_).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun r hr hmem ↦ (hr hmem).symm))
    have hi_int : IntervalIntegrable (cellInd (i : ℤ)) volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
      exact integrableOn_cellInd T (i : ℤ)
    exact (hi_int.continuousOn_mul hH1_c').mul_const _
  have hswap : (∫ r in (-T)..T, H₁ t r * v (piecewiseArg r)) =
      ∫ y in (-T)..T, (∫ r in (-T)..T, H₁ t r * H₀ (piecewiseArg r) y) * Δ y := by
    rw [integral_kernel_comp_piecewiseArg hT hH1_c v]
    have hae_y : ∀ᵐ y ∂volume, y ∈ Ι (-T) T →
        (∫ r in (-T)..T, H₁ t r * H₀ (piecewiseArg r) y) * Δ y =
          ∑ i : jumpIndices T, (∫ r in (-T)..T, H₁ t r * cellInd (i : ℤ) r) *
            (H₀ (i : ℝ) y * Δ y) := by
      filter_upwards with y hy; rw [uIoc_of_le (by linarith)] at hy
      rw [integral_kernel_comp_piecewiseArg hT hH1_c (fun x ↦ H₀ x y), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [intervalIntegral.integral_congr_ae hae_y,
      intervalIntegral_finset_sum (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
        (hint_H0 (i : ℝ) (jumpIndices_cast_mem_symInterval hT i)).const_mul _]
    simp_rw [intervalIntegral.integral_const_mul]; rfl
  have hv_split : v t = (∫ y in (-T)..T, H₁ t y * Δ y) +
      (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * v (piecewiseArg r) := by
    have hrearr : (fun s ↦ H₁ t s * σ₁ s) =
        fun s ↦ H₁ t s * Δ s + (M₁ - M₀) * (H₁ t s * v (piecewiseArg s)) := by
      ext y; dsimp only [σ₁]; ring
    rw [hrep₁, hrearr, intervalIntegral.integral_add hint_H1 (hv_piece_int.const_mul (M₁ - M₀)),
      intervalIntegral.integral_const_mul]
  have hΔ_sq : ∫ y in (-T)..T, Δ y * Δ y = 0 := by
    have hsub : (fun y ↦ Δ y * Δ y) = fun y ↦
        H₀ t y * Δ y - (H₁ t y * Δ y +
          (M₁ - M₀) * ((∫ r in (-T)..T, H₁ t r * H₀ (piecewiseArg r) y) * Δ y)) := by
      ext y; dsimp only [Δ]; ring
    have hterm3 : IntervalIntegrable
        (fun y ↦ (M₁ - M₀) * ((∫ r in (-T)..T, H₁ t r * H₀ (piecewiseArg r) y) * Δ y))
        volume (-T) T := by
      have hae_y : ∀ᵐ y ∂volume, y ∈ Ι (-T) T →
          (∫ r in (-T)..T, H₁ t r * H₀ (piecewiseArg r) y) * Δ y =
            ∑ i : jumpIndices T, (∫ r in (-T)..T, H₁ t r * cellInd (i : ℤ) r) *
              (H₀ (i : ℝ) y * Δ y) := by
        filter_upwards with y hy; rw [uIoc_of_le (by linarith)] at hy
        rw [integral_kernel_comp_piecewiseArg hT hH1_c (fun x ↦ H₀ x y), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      exact ((intervalIntegrable_finset_sum (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
        (hint_H0 (i : ℝ) (jumpIndices_cast_mem_symInterval hT i)).const_mul _).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr
          (hae_y.mono fun y hy hm ↦ (hy hm).symm))).const_mul _
    rw [hsub, intervalIntegral.integral_sub (hint_H0 t ht) (hint_H1.add hterm3),
      intervalIntegral.integral_add hint_H1 hterm3, intervalIntegral.integral_const_mul, ← hswap]
    dsimp only [v] at hv_split; linarith
  have hΔ_zero : Δ s = 0 := by
    have hcont_sq : ContinuousOn (fun y ↦ Δ y * Δ y) (symInterval T) := hΔ_cont.mul hΔ_cont
    have hae0 : (fun y ↦ Δ y * Δ y) =ᵐ[volume.restrict (Ioc (-T) T)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith)
        (Eventually.of_forall fun y ↦ mul_self_nonneg (Δ y))
        (hΔ_i_int.continuousOn_mul (by rwa [uIcc_of_le (by linarith), ← symInterval_def]))).mp hΔ_sq
    by_contra hne
    have hpos : 0 < Δ s * Δ s := mul_self_pos.mpr hne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont_sq s hs (Δ s * Δ s) hpos
    let a := max (-T) (s - δ / 2)
    let b := min T (s + δ / 2)
    have hab : a < b := by
      dsimp only [a, b]
      have hs_m := mem_symInterval_iff.mp hs
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsub_Ioc : Ioo a b ⊆ Ioc (-T) T := fun y hy ↦
      ⟨(le_max_left (-T) (s - δ / 2)).trans_lt hy.1, hy.2.le.trans (min_le_left T (s + δ / 2))⟩
    have hsub_zero : Ioo a b ⊆ {y : ℝ | (fun z ↦ Δ z * Δ z) y ≠ 0} := by
      intro y hy
      have hym : y ∈ symInterval T := mem_symInterval_iff.mpr
        ⟨(hsub_Ioc hy).1.le, (hsub_Ioc hy).2⟩
      have hdist : dist y s < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : s - δ / 2 < y := (le_max_right (-T) (s - δ / 2)).trans_lt hy.1
        have h2 : y < s + δ / 2 := hy.2.trans_le (min_le_right T (s + δ / 2))
        exact ⟨by linarith, by linarith⟩
      have hlt := hball y hym hdist
      rw [Real.dist_eq, abs_lt] at hlt
      have hpos_y : 0 < Δ y * Δ y := by linarith [hlt.1]
      exact hpos_y.ne'
    have hmeas0 : volume.restrict (Ioc (-T) T) (Ioo a b) = 0 :=
      measure_mono_null hsub_zero (ae_iff.mp hae0)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_Ioc,
      Real.volume_Ioo] at hmeas0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hmeas0
  dsimp only [Δ] at hΔ_zero; linarith

/-- Resolvent relation `\eqref{relacion}` specialized to `greensHmm`. -/
theorem greensHmm_resolvent_eq {T m M₀ M₁ : ℝ}
    (hH₀ : IsGreensKernelTot1 T m M₀ (greensHmm T m M₀))
    (hH₁ : IsGreensKernelTot1 T m M₁ (greensHmm T m M₁))
    {t s : ℝ} (ht : t ∈ symInterval T) (hs : s ∈ symInterval T) :
    greensHmm T m M₀ t s =
      greensHmm T m M₁ t s +
        (M₁ - M₀) * ∫ r in (-T)..T, greensHmm T m M₁ t r * greensHmm T m M₀ (piecewiseArg r) s :=
  greensKernelTot1_resolvent_eq hH₀ hH₁ ht hs

end Papers.arxiv_2601_13291
