module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19898.QMetallic
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Holomorphic Representation and Convergence Radius of `q`-Metallic Series

This module formalizes the holomorphic branch and radius-of-convergence results in Section 5 of
Emmanuel Pedon, *Analytical properties of `q`-metallic numbers* (`arXiv:2604.19898v2`): the
holomorphic representation `qMetallicHolomorphic` of `Φ_n(q)` on `Metric.ball 0 (qMetallicRadius n)`
and the exact radius of convergence `radius_qMetallicSeries`. The canonical singular amplitudes
`qMetallicGamma` (`\eqref{gaj}`) and generic coefficient asymptotics
`qMetallicCoeff_asymptotic_generic` (`\label{thm-asymp}` part 1, `\eqref{asymp-gen}`) live in
`Papers.arxiv_2604_19898.SingularityAsymptotics`. All results are proved under standard Lean
axioms.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - `\eqref{rhon}` (L549–553), `\eqref{PhinSA}` (L1110–1138): `domFactorPoly`, `nonDomPoly`,
    `nonDomSqrt`, `qMetallicSqrt`, `qMetallicHolomorphic`, `qMetallicHolomorphic_quadratic`,
    `differentiableOn_qMetallicHolomorphic`, `hasFPowerSeriesOnBall_qMetallicHolomorphic`,
    `radius_qMetallicSeries`.
-/

public section

namespace Papers.arxiv_2604_19898

open Filter Asymptotics
open scoped Nat Topology ENNReal

/-! ### 1. Dominant-Root Factorization, Holomorphic Square Root, and Convergence Radius -/

private theorem mem_dominantRoots_ne_zero {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : ζ ∈ dominantRoots n) : ζ ≠ 0 :=
  norm_pos_iff.mp (((mem_dominantRoots_iff hn).mp hζ).2 ▸ qMetallicRadius_pos hn)

private theorem mem_dominantRoots_conj_iff {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} :
    starRingEnd ℂ ζ ∈ dominantRoots n ↔ ζ ∈ dominantRoots n := by
  rw [mem_dominantRoots_iff hn, mem_dominantRoots_iff hn, ← evalQ_eq_zero_iff_conj,
    Complex.norm_conj]

private theorem aeval_qMetallicR_zero {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.aeval (0 : ℂ) (qMetallicR n) = -1 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, eq_intCast, coeff_qMetallicR_zero hn]; simp

private theorem differentiable_aeval_int (P : Polynomial ℤ) :
    Differentiable ℂ (fun z : ℂ ↦ Polynomial.aeval z P) := by
  simpa [Polynomial.aeval_def, Polynomial.eval_map] using
    Polynomial.differentiable (P.map (algebraMap ℤ ℂ))

private theorem one_sub_div_mem_slitPlane_of_norm_le {z ζ : ℂ} (hζ : ζ ≠ 0)
    (hle : ‖z‖ ≤ ‖ζ‖) (hne : z ≠ ζ) : 1 - z / ζ ∈ Complex.slitPlane := by
  left
  have hnorm : ‖z / ζ‖ ≤ 1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hζ)).mpr hle
  have hre_lt : (z / ζ).re < 1 := by
    by_contra hge; push Not at hge
    have hre1 : (z / ζ).re = 1 := le_antisymm ((Complex.re_le_norm _).trans hnorm) hge
    have him0 : (z / ζ).im = 0 := by
      have hsq := Complex.sq_norm (z / ζ); rw [Complex.normSq_apply] at hsq
      nlinarith [norm_nonneg (z / ζ), sq_nonneg (z / ζ).im]
    exact hne ((div_eq_one_iff_eq hζ).mp (Complex.ext (by simp [hre1]) (by simp [him0])))
  simp only [Complex.sub_re, Complex.one_re]; linarith

private theorem cpow_half_sq' (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num]
  exact Complex.cpow_nat_inv_pow w two_ne_zero

private theorem conj_cpow_half_of_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    (starRingEnd ℂ w) ^ (1 / 2 : ℂ) = starRingEnd ℂ (w ^ (1 / 2 : ℂ)) := by
  have harg : w.arg ≠ Real.pi := fun hpi ↦ Complex.mem_slitPlane_iff_not_le_zero.mp hw
    ⟨(Complex.arg_eq_pi_iff.mp hpi).1.le, (Complex.arg_eq_pi_iff.mp hpi).2⟩
  simpa [map_div₀, map_one, map_ofNat] using Complex.conj_cpow w (1 / 2 : ℂ) harg

private theorem differentiableAt_one_sub_div_cpow {ζ z s : ℂ}
    (hz : 1 - z / ζ ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w / ζ) ^ s) z :=
  (((hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).div_const ζ)).cpow_const
    hz).differentiableAt

private theorem differentiableAt_finset_prod_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simpa only [Finset.prod_insert has] using (h a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The product of normalized linear factors `∏_{ζ ∈ dominantRoots n} (1 - X / ζ)` in `ℂ[X]`. -/
noncomputable def domFactorPoly (n : ℕ) : Polynomial ℂ :=
  ∏ ζ ∈ dominantRoots n, (1 - Polynomial.C ζ⁻¹ * Polynomial.X)

/-- Definitional unfolding of `domFactorPoly`. -/
theorem domFactorPoly_def (n : ℕ) :
    domFactorPoly n = ∏ ζ ∈ dominantRoots n, (1 - Polynomial.C ζ⁻¹ * Polynomial.X) := by rfl

/-- The non-dominant quotient polynomial `P_n(X) / ∏_{ζ ∈ dominantRoots n} (1 - X / ζ)`. -/
noncomputable def nonDomPoly (n : ℕ) : Polynomial ℂ :=
  ((qMetallicP n).map (algebraMap ℤ ℂ)) / domFactorPoly n

/-- Definitional unfolding of `nonDomPoly`. -/
theorem nonDomPoly_def (n : ℕ) :
    nonDomPoly n = ((qMetallicP n).map (algebraMap ℤ ℂ)) / domFactorPoly n := by rfl

private theorem eval_domFactorPoly (n : ℕ) (z : ℂ) :
    (domFactorPoly n).eval z = ∏ ζ ∈ dominantRoots n, (1 - z / ζ) := by
  rw [domFactorPoly_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun ζ _ ↦ by
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, div_eq_mul_inv]
    ring

private theorem domFactorPoly_ne_zero (n : ℕ) : domFactorPoly n ≠ 0 := fun h0 ↦ by
  have h := eval_domFactorPoly n 0; rw [h0, Polynomial.eval_zero] at h
  simp only [zero_div, sub_zero, Finset.prod_const_one] at h; exact zero_ne_one h

/-- `domFactorPoly n` divides `(qMetallicP n).map (algebraMap ℤ ℂ)` for `n ≥ 1`. -/
theorem domFactorPoly_dvd_qMetallicP {n : ℕ} (hn : 1 ≤ n) :
    domFactorPoly n ∣ (qMetallicP n).map (algebraMap ℤ ℂ) := by
  set p := (qMetallicP n).map (algebraMap ℤ ℂ)
  suffices ∀ s : Finset ℂ, s ⊆ dominantRoots n →
      (∏ ζ ∈ s, (1 - Polynomial.C ζ⁻¹ * Polynomial.X)) ∣ p from this _ Finset.Subset.rfl
  intro s; induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert ζ s hζs ih =>
    intro hsub
    have hζ := hsub (Finset.mem_insert_self ζ s); have hζ0 := mem_dominantRoots_ne_zero hn hζ
    obtain ⟨q, hq⟩ := ih (Finset.Subset.trans (Finset.subset_insert ζ s) hsub)
    have hpζ : p.eval ζ = 0 := by
      rw [show p.eval ζ = evalP n ζ by rw [evalP_def, Polynomial.aeval_def, ← Polynomial.eval_map],
        evalP_eq_mul_evalQ hn, ((mem_dominantRoots_iff hn).mp hζ).1, mul_zero]
    have hprod_ne : (∏ η ∈ s, (1 - Polynomial.C η⁻¹ * Polynomial.X)).eval ζ ≠ 0 := by
      rw [Polynomial.eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun η hη h0 ↦ hζs ?_
      have hη0 := mem_dominantRoots_ne_zero hn (hsub (Finset.mem_insert_of_mem hη))
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at h0
      have h1 : η⁻¹ * ζ = 1 := by linear_combination -h0
      rwa [show ζ = η by rw [← one_mul ζ, ← mul_inv_cancel₀ hη0, mul_assoc, h1, mul_one]]
    have hqζ : q.eval ζ = 0 :=
      (mul_eq_zero.mp (by simpa [hpζ, Polynomial.eval_mul] using
        (congr_arg (Polynomial.eval ζ) hq).symm)).resolve_left hprod_ne
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hqζ
    have hlin : (1 - Polynomial.C ζ⁻¹ * Polynomial.X) * Polynomial.C (-ζ) =
        Polynomial.X - Polynomial.C ζ := by
      rw [sub_mul, one_mul, mul_right_comm, ← Polynomial.C_mul, show ζ⁻¹ * (-ζ) = -1 by field_simp,
        map_neg, map_neg, map_one]; ring
    exact ⟨Polynomial.C (-ζ) * r, by rw [Finset.prod_insert hζs, hq, hr, ← hlin]; ring⟩

private theorem domFactorPoly_mul_nonDomPoly {n : ℕ} (hn : 1 ≤ n) :
    domFactorPoly n * nonDomPoly n = (qMetallicP n).map (algebraMap ℤ ℂ) :=
  EuclideanDomain.mul_div_cancel' (domFactorPoly_ne_zero n) (domFactorPoly_dvd_qMetallicP hn)

/-- Factorization `P_n(z) = (∏_{ζ ∈ dominantRoots n} (1 - z / ζ)) * nonDomPoly n z`. -/
theorem evalP_eq_prod_mul_nonDomPoly {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    evalP n z = (∏ ζ ∈ dominantRoots n, (1 - z / ζ)) * (nonDomPoly n).eval z := by
  have hev := congr_arg (Polynomial.eval z) (domFactorPoly_mul_nonDomPoly hn)
  rw [Polynomial.eval_mul, eval_domFactorPoly, Polynomial.eval_map, ← Polynomial.aeval_def,
    ← evalP_def] at hev; exact hev.symm

/-- Normalization `(nonDomPoly n).eval 0 = 1` for `n ≥ 1`. -/
theorem eval_nonDomPoly_zero {n : ℕ} (hn : 1 ≤ n) : (nonDomPoly n).eval 0 = 1 := by
  have h := evalP_eq_prod_mul_nonDomPoly hn 0
  rw [evalP_eq_mul_evalQ hn, evalQ_zero hn] at h; simpa using h.symm

/-- `nonDomPoly n` is nonvanishing on a disk `Metric.ball 0 R` with `R > qMetallicRadius n`. -/
theorem exists_radius_gt_qMetallicRadius_nonDomPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ∃ R > qMetallicRadius n, R ≤ 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, (nonDomPoly n).eval z ≠ 0 := by
  obtain ⟨R, hR_gt, hR_le, hno⟩ := exists_radius_gt_qMetallicRadius_no_other_roots hn
  refine ⟨R, hR_gt, hR_le, fun z hz hnd0 ↦ ?_⟩
  by_cases hzd : z ∈ dominantRoots n
  · have hP0 : evalP n z = 0 := by
      rw [evalP_eq_mul_evalQ hn, ((mem_dominantRoots_iff hn).mp hzd).1, mul_zero]
    let G : ℂ → ℂ := fun w ↦
      (∏ η ∈ (dominantRoots n).erase z, (1 - w / η)) * (nonDomPoly n).eval w
    have hG_diff : DifferentiableAt ℂ G z := (differentiableAt_finset_prod_complex _ _ z fun η _ ↦
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const η)).mul
      (Polynomial.differentiableAt (nonDomPoly n))
    have hd_lin : HasDerivAt (fun w : ℂ ↦ 1 - w / z) (-(1 / z)) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).div_const z)
    have hdP : HasDerivAt (evalP n) (-(1 / z) * G z + (1 - z / z) * deriv G z) z := by
      rw [show evalP n = fun w ↦ (1 - w / z) * G w from funext fun w ↦ by
        rw [evalP_eq_prod_mul_nonDomPoly hn w, ← Finset.mul_prod_erase _ _ hzd]; ring]
      exact hd_lin.fun_mul hG_diff.hasDerivAt
    exact deriv_evalP_ne_zero_of_evalP_eq_zero hn hP0 (by
      rw [hdP.deriv, show G z = 0 by simp [G, hnd0], div_self (mem_dominantRoots_ne_zero hn hzd)]
      simp)
  · exact hno z hzd (by simpa using hz) (by rw [evalP_eq_prod_mul_nonDomPoly hn z, hnd0, mul_zero])

private theorem map_conj_nonDomPoly {n : ℕ} (hn : 1 ≤ n) :
    (nonDomPoly n).map (starRingEnd ℂ) = nonDomPoly n := by
  have hdom : (domFactorPoly n).map (starRingEnd ℂ) = domFactorPoly n := by
    rw [domFactorPoly_def, Polynomial.map_prod]
    refine Finset.prod_bij (fun ζ _ ↦ starRingEnd ℂ ζ)
      (fun _ hζ ↦ (mem_dominantRoots_conj_iff hn).mpr hζ)
      (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective h)
      (fun ζ hζ ↦ ⟨starRingEnd ℂ ζ, (mem_dominantRoots_conj_iff hn).mpr hζ, by simp⟩)
      fun _ _ ↦ by simp [Polynomial.map_sub, Polynomial.map_mul]
  have hmap := congr_arg (Polynomial.map (starRingEnd ℂ)) (domFactorPoly_mul_nonDomPoly hn)
  rw [Polynomial.map_mul, hdom, Polynomial.map_map, show (starRingEnd ℂ).comp (algebraMap ℤ ℂ) =
    algebraMap ℤ ℂ by ext; simp, ← domFactorPoly_mul_nonDomPoly hn] at hmap
  exact mul_left_cancel₀ (domFactorPoly_ne_zero n) hmap

/-- Conjugation symmetry of `nonDomPoly n` for `n ≥ 1`. -/
theorem eval_nonDomPoly_conj {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (nonDomPoly n).eval (starRingEnd ℂ z) = starRingEnd ℂ ((nonDomPoly n).eval z) := by
  conv_lhs => rw [← map_conj_nonDomPoly hn]
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

private theorem nonDomPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : nonDomPoly n ≠ 0 := fun h0 ↦ by
  have h := eval_nonDomPoly_zero hn; rw [h0, Polynomial.eval_zero] at h; exact zero_ne_one h

private theorem eval_nonDomPoly_eq_roots_prod {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (nonDomPoly n).eval z = ((nonDomPoly n).roots.map fun α ↦ 1 - z / α).prod := by
  have hev : ∀ w : ℂ, (nonDomPoly n).eval w =
      (nonDomPoly n).leadingCoeff * ((nonDomPoly n).roots.map fun α ↦ w - α).prod := fun w ↦ by
    conv_lhs => rw [(IsAlgClosed.splits (nonDomPoly n)).eq_prod_roots]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have h0 : (nonDomPoly n).leadingCoeff * ((nonDomPoly n).roots.map fun α ↦ -α).prod = 1 := by
    simpa [eval_nonDomPoly_zero hn] using (hev 0).symm
  have hmul : ((nonDomPoly n).roots.map fun α ↦ -α).prod *
      ((nonDomPoly n).roots.map fun α ↦ 1 - z / α).prod =
      ((nonDomPoly n).roots.map fun α ↦ z - α).prod := by
    rw [← Multiset.prod_map_mul]
    refine congr_arg Multiset.prod (Multiset.map_congr rfl fun α hα ↦ ?_)
    have hα0 : α ≠ 0 := fun h0' ↦ one_ne_zero (by
      have hrt := (Polynomial.mem_roots (nonDomPoly_ne_zero hn)).mp hα
      rw [h0', Polynomial.IsRoot, eval_nonDomPoly_zero hn] at hrt
      exact hrt)
    field_simp; ring
  rw [hev z, ← hmul, ← mul_assoc, h0, one_mul]

private theorem one_sub_div_slitPlane_of_root_nonDomPoly {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) R, (nonDomPoly n).eval z ≠ 0) {z α : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R) (hα : α ∈ (nonDomPoly n).roots) :
    1 - z / α ∈ Complex.slitPlane := by
  have hz_lt : ‖z‖ < R := by simpa using hz
  have hαR : R ≤ ‖α‖ := by
    by_contra hlt; push Not at hlt
    exact hne α (by simpa using hlt) ((Polynomial.mem_roots (nonDomPoly_ne_zero hn)).mp hα)
  exact one_sub_div_mem_slitPlane_of_norm_le
    (norm_pos_iff.mp ((norm_nonneg z).trans_lt (hz_lt.trans_le hαR)))
    (hz_lt.trans_le hαR).le fun h ↦ absurd (h ▸ hz_lt) (not_lt.mpr hαR)

/-- Holomorphic branch of `√(nonDomPoly n z)` normalized to `1` at `z = 0`, expressed via the
principal square-root factorization over all non-dominant roots of `P_n`. -/
noncomputable def nonDomSqrt (n : ℕ) (z : ℂ) : ℂ :=
  ((nonDomPoly n).roots.map fun α ↦ (1 - z / α) ^ (1 / 2 : ℂ)).prod

/-- Definitional unfolding of `nonDomSqrt`. -/
theorem nonDomSqrt_def (n : ℕ) (z : ℂ) :
    nonDomSqrt n z = ((nonDomPoly n).roots.map fun α ↦ (1 - z / α) ^ (1 / 2 : ℂ)).prod := by rfl

@[simp]
theorem nonDomSqrt_zero (n : ℕ) : nonDomSqrt n 0 = 1 := by
  rw [nonDomSqrt_def, Multiset.map_congr rfl (g := fun _ ↦ (1 : ℂ)) (fun _ _ ↦ by simp),
    Multiset.map_const', Multiset.prod_replicate, one_pow]

/-- `nonDomSqrt n` is holomorphic on any disk `Metric.ball 0 R` where `nonDomPoly n` has no
zeros. -/
theorem differentiableOn_nonDomSqrt {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) R, (nonDomPoly n).eval z ≠ 0) :
    DifferentiableOn ℂ (nonDomSqrt n) (Metric.ball 0 R) := fun z hz ↦ by
  have hprod_diff : ∀ s : Multiset ℂ, (∀ α ∈ s, 1 - z / α ∈ Complex.slitPlane) →
      DifferentiableAt ℂ (fun w : ℂ ↦ (s.map fun α ↦ (1 - w / α) ^ (1 / 2 : ℂ)).prod) z := by
    intro s; induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons α s ih =>
      intro hs
      simpa only [Multiset.map_cons, Multiset.prod_cons] using
        (differentiableAt_one_sub_div_cpow (hs α (Multiset.mem_cons_self α s))).fun_mul
          (ih fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ))
  exact (hprod_diff _ fun α hα ↦
    one_sub_div_slitPlane_of_root_nonDomPoly hn hne hz hα).differentiableWithinAt

/-- Squaring identity `nonDomSqrt n z ^ 2 = (nonDomPoly n).eval z` for all `z : ℂ`. -/
theorem nonDomSqrt_sq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    nonDomSqrt n z ^ 2 = (nonDomPoly n).eval z := by
  rw [nonDomSqrt_def, eval_nonDomPoly_eq_roots_prod hn z, ← Multiset.prod_map_pow]
  exact congr_arg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ cpow_half_sq' (1 - z / α))

/-- Conjugation symmetry of `nonDomSqrt n` on a zero-free disk. -/
theorem nonDomSqrt_conj {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) R, (nonDomPoly n).eval z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    nonDomSqrt n (starRingEnd ℂ z) = starRingEnd ℂ (nonDomSqrt n z) := by
  have hroots_conj : (nonDomPoly n).roots.map (starRingEnd ℂ) = (nonDomPoly n).roots := by
    have hmap := Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
      ((IsAlgClosed.splits (nonDomPoly n)).natDegree_eq_card_roots.symm)
    rwa [map_conj_nonDomPoly hn] at hmap
  rw [nonDomSqrt_def, nonDomSqrt_def, map_multiset_prod, Multiset.map_map]
  conv_lhs => rw [← hroots_conj, Multiset.map_map]
  refine congr_arg Multiset.prod (Multiset.map_congr rfl fun α hα ↦ ?_)
  simpa [Function.comp_def, map_sub, map_one, map_div₀] using
    conj_cpow_half_of_slitPlane (one_sub_div_slitPlane_of_root_nonDomPoly hn hne hz hα)

/-- Canonical holomorphic branch of `√P_n(z)` on `Metric.ball 0 (qMetallicRadius n)` normalized to
`1` at `z = 0`. -/
noncomputable def qMetallicSqrt (n : ℕ) (z : ℂ) : ℂ :=
  nonDomSqrt n z * ∏ ζ ∈ dominantRoots n, (1 - z / ζ) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `qMetallicSqrt`. -/
theorem qMetallicSqrt_def (n : ℕ) (z : ℂ) :
    qMetallicSqrt n z =
      nonDomSqrt n z * ∏ ζ ∈ dominantRoots n, (1 - z / ζ) ^ (1 / 2 : ℂ) := by rfl

@[simp]
theorem qMetallicSqrt_zero (n : ℕ) : qMetallicSqrt n 0 = 1 := by simp [qMetallicSqrt_def]

/-- `qMetallicSqrt n` is holomorphic on `Metric.ball 0 (qMetallicRadius n)` for `n ≥ 1`. -/
theorem differentiableOn_qMetallicSqrt {n : ℕ} (hn : 1 ≤ n) :
    DifferentiableOn ℂ (qMetallicSqrt n) (Metric.ball 0 (qMetallicRadius n)) := by
  obtain ⟨R, hR_gt, _, hne⟩ := exists_radius_gt_qMetallicRadius_nonDomPoly_ne_zero hn
  refine ((differentiableOn_nonDomSqrt hn hne).mono (Metric.ball_subset_ball hR_gt.le)).mul
    fun z hz ↦ (differentiableAt_finset_prod_complex _ _ z fun ζ hζ ↦
      differentiableAt_one_sub_div_cpow (one_sub_div_mem_slitPlane_of_norm_le
        (mem_dominantRoots_ne_zero hn hζ)
        (((mem_dominantRoots_iff hn).mp hζ).2 ▸ (by simpa using hz : ‖z‖ < _).le)
        fun heq ↦ (by simpa using hz : ‖z‖ < _).ne
          (by rw [heq, ((mem_dominantRoots_iff hn).mp hζ).2]))).differentiableWithinAt

/-- Squaring identity `qMetallicSqrt n z ^ 2 = evalP n z` for all `z : ℂ`. -/
theorem qMetallicSqrt_sq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    qMetallicSqrt n z ^ 2 = evalP n z := by
  rw [qMetallicSqrt_def, mul_pow, nonDomSqrt_sq hn z, ← Finset.prod_pow]
  simp_rw [cpow_half_sq']; rw [evalP_eq_prod_mul_nonDomPoly hn z, mul_comm]

/-- Holomorphic function `Φ_n(z) = (R_n(z) + √P_n(z)) / (2 z)` (`\eqref{PhinSA}`) on
`Metric.ball 0 (qMetallicRadius n)` with removable singularity `Φ_n(0) = 1`. -/
noncomputable def qMetallicHolomorphic (n : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 1 else (Polynomial.aeval z (qMetallicR n) + qMetallicSqrt n z) / (2 * z)

/-- Definitional unfolding of `qMetallicHolomorphic`. -/
theorem qMetallicHolomorphic_def (n : ℕ) (z : ℂ) :
    qMetallicHolomorphic n z =
      if z = 0 then 1
      else (Polynomial.aeval z (qMetallicR n) + qMetallicSqrt n z) / (2 * z) := by rfl

@[simp]
theorem qMetallicHolomorphic_zero (n : ℕ) : qMetallicHolomorphic n 0 = 1 := by
  simp [qMetallicHolomorphic_def]

/-- Linear relation `2 * z * qMetallicHolomorphic n z = R_n(z) + qMetallicSqrt n z` for all `z`. -/
theorem two_mul_qMetallicHolomorphic {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    2 * z * qMetallicHolomorphic n z = Polynomial.aeval z (qMetallicR n) + qMetallicSqrt n z := by
  by_cases hz : z = 0
  · subst hz; simp [aeval_qMetallicR_zero hn]
  · rw [qMetallicHolomorphic_def, ite_eq_right hz, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hz)]

/-- Quadratic functional equation `z * Φ_n(z)^2 = R_n(z) * Φ_n(z) + 1` for all `z : ℂ`. -/
theorem qMetallicHolomorphic_quadratic {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    z * qMetallicHolomorphic n z ^ 2 =
      Polynomial.aeval z (qMetallicR n) * qMetallicHolomorphic n z + 1 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [aeval_qMetallicR_zero hn]
  · have h1 : (2 * z * qMetallicHolomorphic n z - Polynomial.aeval z (qMetallicR n)) ^ 2 =
        Polynomial.aeval z (qMetallicR n) ^ 2 + 4 * z := by
      rw [show 2 * z * qMetallicHolomorphic n z - Polynomial.aeval z (qMetallicR n) =
          qMetallicSqrt n z by linear_combination two_mul_qMetallicHolomorphic hn z,
        qMetallicSqrt_sq hn z, evalP_def, qMetallicP_def, map_add, map_pow, map_mul, map_ofNat,
        Polynomial.aeval_X]
    have h4z : 4 * z * (z * qMetallicHolomorphic n z ^ 2 -
        Polynomial.aeval z (qMetallicR n) * qMetallicHolomorphic n z - 1) = 0 := by
      linear_combination h1
    linear_combination (mul_eq_zero.mp h4z).resolve_left (mul_ne_zero (by norm_num) hz0)

/-- `qMetallicHolomorphic n` is holomorphic on `Metric.ball 0 (qMetallicRadius n)` for `n ≥ 1`. -/
theorem differentiableOn_qMetallicHolomorphic {n : ℕ} (hn : 1 ≤ n) :
    DifferentiableOn ℂ (qMetallicHolomorphic n) (Metric.ball 0 (qMetallicRadius n)) := by
  let g : ℂ → ℂ := (fun z ↦ Polynomial.aeval z (qMetallicR n)) + qMetallicSqrt n
  have h0mem : (0 : ℂ) ∈ Metric.ball 0 (qMetallicRadius n) :=
    Metric.mem_ball_self (qMetallicRadius_pos hn)
  have hdg0 : deriv g 0 = 2 := by
    have hR_at := (differentiable_aeval_int (qMetallicR n)).differentiableAt (x := (0 : ℂ))
    have hS_at := (differentiableOn_qMetallicSqrt hn).differentiableAt
      (Metric.isOpen_ball.mem_nhds h0mem)
    have hev : (fun z ↦ Polynomial.aeval z (qMetallicR n) ^ 2 + 4 * z) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ qMetallicSqrt n z ^ 2 :=
      Filter.Eventually.of_forall fun z ↦ by
        dsimp only
        rw [qMetallicSqrt_sq hn z, evalP_def, qMetallicP_def, map_add, map_pow, map_mul, map_ofNat,
          Polynomial.aeval_X]
    have hd1 : HasDerivAt (fun z ↦ qMetallicSqrt n z ^ 2)
        (2 * qMetallicSqrt n 0 * deriv (qMetallicSqrt n) 0) 0 := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using hS_at.hasDerivAt.fun_pow 2
    have hd2 : HasDerivAt (fun z ↦ Polynomial.aeval z (qMetallicR n) ^ 2 + 4 * z)
        (2 * Polynomial.aeval (0 : ℂ) (qMetallicR n) *
          deriv (fun z : ℂ ↦ Polynomial.aeval z (qMetallicR n)) 0 + 4) 0 := by
      simpa using (hR_at.hasDerivAt.fun_pow 2).fun_add ((hasDerivAt_id (0 : ℂ)).const_mul 4)
    have heq := (hd1.congr_of_eventuallyEq hev).unique hd2
    rw [qMetallicSqrt_zero, aeval_qMetallicR_zero hn] at heq
    linear_combination deriv_add hR_at hS_at + heq / 2
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (qMetallicRadius n)) :=
    (differentiable_aeval_int (qMetallicR n)).differentiableOn.add
      (differentiableOn_qMetallicSqrt hn)
  refine (((Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds h0mem)).mpr
    hg_diff).div_const 2).congr fun z _ ↦ ?_
  by_cases hz : z = 0
  · subst hz; simp [hdg0]
  · rw [qMetallicHolomorphic_def, ite_eq_right hz, dslope_of_ne _ hz, slope_def_field,
      show g 0 = 0 by simp [g, aeval_qMetallicR_zero hn], sub_zero, sub_zero]
    simp only [g, Pi.add_apply]; ring

private theorem hasFPowerSeriesOnBall_ofScalars_of_differentiableOn {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ fun l ↦ iteratedDeriv l f 0 / (l ! : ℂ))
      0 (ENNReal.ofReal R) := by
  let a : ℕ → ℂ := fun l ↦ iteratedDeriv l f 0 / (l ! : ℂ)
  set p := FormalMultilinearSeries.ofScalars ℂ a
  have hsum : ∀ {y : ℂ}, y ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) →
      HasSum (fun l ↦ p l fun _ ↦ y) (f (0 + y)) := fun {y} hy ↦ by
    have hyb : y ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at hy
    simpa [p, a, FormalMultilinearSeries.ofScalars_apply_eq, div_eq_inv_mul, mul_comm, mul_assoc,
      mul_left_comm] using Complex.hasSum_taylorSeries_on_ball hf hyb
  refine ⟨le_of_forall_lt fun r hr ↦ ?_, ENNReal.ofReal_pos.mpr hR, hsum⟩
  have hrf : r ≠ ⊤ := ne_top_of_lt hr
  have hs_lt : r.toReal < R := by rwa [← ENNReal.ofReal_lt_ofReal_iff hR, ENNReal.ofReal_toReal hrf]
  let t : ℝ := (r.toReal + R) / 2
  have ht0 : 0 < t := by dsimp only [t]; linarith [ENNReal.toReal_nonneg (a := r)]
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hsum (by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0]; exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by dsimp only [t]; linarith)
    )).summable.tendsto_atTop_zero.norm).subset_closedBall (0 : ℝ)
  rw [show p.radius = (PowerSeries.mk a).radius by
    rw [PowerSeries.radius_eq_radius_ofScalars ℂ]; congr 1; ext l; simp [p]]
  refine (show r < ENNReal.ofReal t by
    rw [← ENNReal.ofReal_toReal hrf, ENNReal.ofReal_lt_ofReal_iff ht0]; dsimp only [t]; linarith
    ).trans_le (by
      rw [ENNReal.ofReal_eq_coe_nnreal ht0.le]
      refine PowerSeries.le_radius_of_bound C (r := NNReal.mk t ht0.le) fun l ↦ ?_
      have hmem := hC (Set.mem_range_self l)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        at hmem
      simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, norm_mul, norm_pow, mul_comm,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, PowerSeries.coeff_mk] using hmem)

private theorem taylorCoeff_aeval_polynomial (P : Polynomial ℤ) (l : ℕ) :
    iteratedDeriv l (fun z : ℂ ↦ Polynomial.aeval z P) 0 / (l ! : ℂ) = (P.coeff l : ℂ) := by
  set p := P.map (algebraMap ℤ ℂ)
  rw [show (fun z : ℂ ↦ Polynomial.aeval z P) = fun z ↦ p.eval z from
    funext fun z ↦ by simp [p, Polynomial.aeval_def, Polynomial.eval_map]]
  have hder : ∀ k (q : Polynomial ℂ),
      iteratedDeriv k (fun z : ℂ ↦ q.eval z) 0 = (k ! : ℂ) * q.coeff k := fun k ↦ by
    induction k with
    | zero => intro q; simp [← Polynomial.coeff_zero_eq_eval_zero]
    | succ k ih =>
      intro q; rw [iteratedDeriv_succ', show deriv (fun z : ℂ ↦ q.eval z) =
        fun z ↦ q.derivative.eval z from funext fun z ↦ (Polynomial.hasDerivAt q z).deriv,
        ih q.derivative, Polynomial.coeff_derivative, Nat.factorial_succ]; push_cast; ring
  rw [hder l p, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr l.factorial_ne_zero)]; simp [p]

private theorem taylorCoeff_mul {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (l : ℕ) :
    iteratedDeriv l (fun z ↦ f z * g z) 0 / (l ! : ℂ) =
      ∑ i ∈ Finset.range (l + 1),
        (iteratedDeriv i f 0 / (i ! : ℂ)) * (iteratedDeriv (l - i) g 0 / ((l - i)! : ℂ)) := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  rw [show (fun z ↦ f z * g z) = f * g from rfl,
    iteratedDeriv_mul (((hf.analyticOnNhd Metric.isOpen_ball) 0 h0).contDiffAt.of_le le_top)
      (((hg.analyticOnNhd Metric.isOpen_ball) 0 h0).contDiffAt.of_le le_top), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (l.choose i : ℂ) * (i ! : ℂ) * ((l - i)! : ℂ) = (l ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hil
  have : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have : ((l - i)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (l - i).factorial_ne_zero
  have : (l.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hil).ne'
  rw [← hchoose]; field_simp

/-- The Taylor coefficients of `qMetallicHolomorphic n` at `0` coincide with `qMetallicCoeff n`. -/
theorem iteratedDeriv_qMetallicHolomorphic_zero {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    iteratedDeriv l (qMetallicHolomorphic n) 0 / (l ! : ℂ) = (qMetallicCoeff n l : ℂ) := by
  let f := qMetallicHolomorphic n; let a : ℕ → ℂ := fun k ↦ iteratedDeriv k f 0 / (k ! : ℂ)
  set Φ := PowerSeries.mk a; set Ψ := (qMetallicSeries n).map (Int.castRingHom ℂ)
  set Rc := (qMetallicR n : PowerSeries ℤ).map (Int.castRingHom ℂ)
  have hf := differentiableOn_qMetallicHolomorphic hn; have hρ := qMetallicRadius_pos hn
  have hR_diff := (differentiable_aeval_int (qMetallicR n)).differentiableOn
    (s := Metric.ball 0 (qMetallicRadius n))
  have hΦ_quad : PowerSeries.X * Φ ^ 2 = Rc * Φ + 1 := by
    ext k
    have hlhs : iteratedDeriv k (fun z ↦ z * (f z * f z)) 0 / (k ! : ℂ) =
        PowerSeries.coeff k (PowerSeries.X * Φ ^ 2) := by
      rw [taylorCoeff_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ f z * f z) hρ
        differentiableOn_id (hf.mul hf) k]
      simp_rw [show ∀ i, iteratedDeriv i (fun z : ℂ ↦ z) 0 / (i ! : ℂ) = if i = 1 then 1 else 0
        from fun i ↦ by simpa [Polynomial.coeff_X, eq_comm] using
          taylorCoeff_aeval_polynomial Polynomial.X i]
      cases k with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ m =>
        rw [Finset.sum_eq_single 1 (fun i _ hi ↦ by simp [hi])
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), ite_eq_left rfl, one_mul,
          Nat.succ_sub_one, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
            PowerSeries.coeff i Φ * PowerSeries.coeff j Φ)]
        simp only [Φ, PowerSeries.coeff_mk]; exact taylorCoeff_mul hρ hf hf m
    have hrhs : iteratedDeriv k (fun z ↦ Polynomial.aeval z (qMetallicR n) * f z + 1) 0 /
        (k ! : ℂ) = PowerSeries.coeff k (Rc * Φ + 1) := by
      dsimp only [f]
      have hmul_eq : (fun z ↦ Polynomial.aeval z (qMetallicR n) * qMetallicHolomorphic n z) =
          (fun z ↦ Polynomial.aeval z (qMetallicR n)) * qMetallicHolomorphic n := rfl
      rw [iteratedDeriv_fun_add (hmul_eq ▸ (((hR_diff.mul hf).analyticOnNhd Metric.isOpen_ball) 0
          (Metric.mem_ball_self hρ)).contDiffAt.of_le le_top) contDiffAt_const, add_div,
        taylorCoeff_mul hρ hR_diff hf k, show iteratedDeriv k (fun _ : ℂ ↦ (1 : ℂ)) 0 / (k ! : ℂ) =
          PowerSeries.coeff k (1 : PowerSeries ℂ) from by cases k <;> simp [iteratedDeriv_const],
        map_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          PowerSeries.coeff i Rc * PowerSeries.coeff j Φ)]
      exact congr_arg (· + _) (Finset.sum_congr rfl fun i _ ↦ by
        rw [taylorCoeff_aeval_polynomial, PowerSeries.coeff_map, Polynomial.coeff_coe,
          PowerSeries.coeff_mk]; simp [a, f])
    rw [← hlhs, ← hrhs, show (fun z ↦ z * (f z * f z)) =
      fun z ↦ Polynomial.aeval z (qMetallicR n) * f z + 1 from funext fun z ↦ by
        simpa [sq, f] using qMetallicHolomorphic_quadratic hn z]
  have hΨ_quad : PowerSeries.X * Ψ ^ 2 = Rc * Ψ + 1 := by
    simpa only [map_mul, map_pow, map_add, map_one, PowerSeries.map_X] using
      congrArg (PowerSeries.map (Int.castRingHom ℂ)) (qMetallicSeries_quadratic_eq hn)
  suffices ∀ k, PowerSeries.coeff k Φ = PowerSeries.coeff k Ψ by
    simpa [Φ, Ψ, a, qMetallicCoeff_def] using this l
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    have hdiff : PowerSeries.coeff k (Rc * (Φ - Ψ)) =
        PowerSeries.coeff k (PowerSeries.X * (Φ ^ 2 - Ψ ^ 2)) := by
      rw [show Rc * (Φ - Ψ) = PowerSeries.X * (Φ ^ 2 - Ψ ^ 2) by
        linear_combination -hΦ_quad + hΨ_quad]
    have hlhs : PowerSeries.coeff k (Rc * (Φ - Ψ)) =
        -(PowerSeries.coeff k Φ - PowerSeries.coeff k Ψ) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i Rc * PowerSeries.coeff j (Φ - Ψ)), Finset.sum_range_succ',
        Finset.sum_eq_zero fun j hj ↦ by
          have := Finset.mem_range.mp hj
          rw [map_sub, ih (k - (j + 1)) (by omega), sub_self, mul_zero],
        zero_add, show PowerSeries.coeff 0 Rc = -1 by
          simp [Rc, PowerSeries.coeff_map, Polynomial.coeff_coe, coeff_qMetallicR_zero hn],
        Nat.sub_zero, map_sub]; ring
    have hrhs : PowerSeries.coeff k (PowerSeries.X * (Φ ^ 2 - Ψ ^ 2)) = 0 := by
      cases k with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, map_sub, sq, sq, PowerSeries.coeff_mul,
          PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ PowerSeries.coeff i Φ * PowerSeries.coeff j Φ),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ PowerSeries.coeff i Ψ * PowerSeries.coeff j Ψ),
          Finset.sum_congr rfl fun i hi ↦ by
            have := Finset.mem_range.mp hi; rw [ih i (by omega), ih (m - i) (by omega)], sub_self]
    rw [hlhs, hrhs] at hdiff; linear_combination -hdiff

/-- Exact Taylor series of `qMetallicHolomorphic n` on `Metric.ball 0 (qMetallicRadius n)`. -/
theorem hasFPowerSeriesOnBall_qMetallicHolomorphic {n : ℕ} (hn : 1 ≤ n) :
    HasFPowerSeriesOnBall (qMetallicHolomorphic n)
      (FormalMultilinearSeries.ofScalars ℂ fun l ↦ (qMetallicCoeff n l : ℂ))
      0 (ENNReal.ofReal (qMetallicRadius n)) := by
  simpa only [iteratedDeriv_qMetallicHolomorphic_zero hn] using
    hasFPowerSeriesOnBall_ofScalars_of_differentiableOn (qMetallicRadius_pos hn)
      (differentiableOn_qMetallicHolomorphic hn)

/-- **Exact radius of convergence** (`\eqref{rhon}`, Section 5): the complex power series
`Φ_n(q) = ∑_{l ≥ 0} κ_l(φ_n) q^l` has radius of convergence exactly `qMetallicRadius n`. -/
theorem radius_qMetallicSeries {n : ℕ} (hn : 1 ≤ n) :
    ((qMetallicSeries n).map (Int.castRingHom ℂ)).radius = ENNReal.ofReal (qMetallicRadius n) := by
  set p := FormalMultilinearSeries.ofScalars ℂ fun l ↦ (qMetallicCoeff n l : ℂ)
  rw [show ((qMetallicSeries n).map (Int.castRingHom ℂ)).radius = p.radius by
    rw [PowerSeries.radius_eq_radius_ofScalars ℂ]; congr 1; ext l
    simp [p, PowerSeries.coeff_map, eq_intCast]]
  refine le_antisymm ?_ (hasFPowerSeriesOnBall_qMetallicHolomorphic hn).r_le
  by_contra hlt; push Not at hlt
  obtain ⟨R', hR'_gt, hR'_lt⟩ :
      ∃ R' : ℝ, qMetallicRadius n < R' ∧ ENNReal.ofReal R' < p.radius := by
    rcases eq_or_ne p.radius ⊤ with htop | hne
    · exact ⟨qMetallicRadius n + 1, by linarith, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hs := ENNReal.toReal_pos
        (lt_trans (ENNReal.ofReal_pos.mpr (qMetallicRadius_pos hn)) hlt).ne' hne
      have hρ_lt : qMetallicRadius n < p.radius.toReal := by
        rwa [← ENNReal.ofReal_lt_ofReal_iff hs, ENNReal.ofReal_toReal hne]
      exact ⟨(qMetallicRadius n + p.radius.toReal) / 2, by linarith, by
        simpa [ENNReal.ofReal_toReal hne] using
          (ENNReal.ofReal_lt_ofReal_iff hs).mpr (by linarith : _ < p.radius.toReal)⟩
  have hR'_pos : 0 < R' := lt_trans (qMetallicRadius_pos hn) hR'_gt
  have hfps := (p.hasFPowerSeriesOnBall (lt_trans (ENNReal.ofReal_pos.mpr (qMetallicRadius_pos hn))
    hlt)).mono (ENNReal.ofReal_pos.mpr hR'_pos) hR'_lt.le
  let F : ℂ → ℂ := fun z ↦ 2 * z * p.sum z - Polynomial.aeval z (qMetallicR n)
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 R') :=
    ((analyticOnNhd_const.mul analyticOnNhd_id).mul fun z hz ↦ hfps.analyticAt_of_mem (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR'_pos]
      simpa using hz)).sub ((differentiable_aeval_int (qMetallicR n)).differentiableOn.analyticOnNhd
        isOpen_univ |>.mono (Set.subset_univ _))
  have hP_an : AnalyticOnNhd ℂ (evalP n) (Metric.ball 0 R') := by
    rw [show evalP n = fun w ↦ Polynomial.aeval w (qMetallicP n) from funext (evalP_def n)]
    exact ((differentiable_aeval_int (qMetallicP n)).differentiableOn.analyticOnNhd
      isOpen_univ).mono (Set.subset_univ _)
  have hF_sq : ∀ z ∈ Metric.ball (0 : ℂ) R', F z ^ 2 = evalP n z :=
    (hF_an.pow 2).eqOn_of_preconnected_of_eventuallyEq hP_an (convex_ball (0 : ℂ) R').isPreconnected
      (Metric.mem_ball_self hR'_pos) (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (qMetallicRadius_pos hn))) fun z hz ↦ by
        have hze : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (qMetallicRadius n)) := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
            ENNReal.ofReal_lt_ofReal_iff (qMetallicRadius_pos hn)]; simpa using hz
        have hsum_eq : p.sum z = qMetallicHolomorphic n z := by
          simpa using (hfps.hasSum (Metric.eball_subset_eball
            (ENNReal.ofReal_le_ofReal hR'_gt.le) hze)).unique
              ((hasFPowerSeriesOnBall_qMetallicHolomorphic hn).hasSum hze)
        rw [Pi.pow_apply, show F z = qMetallicSqrt n z by
          simp only [F, hsum_eq]; linear_combination two_mul_qMetallicHolomorphic hn z,
          qMetallicSqrt_sq hn z])
  obtain ⟨ζ, hζ⟩ := dominantRoots_nonempty hn
  obtain ⟨hQζ, hnormζ⟩ := (mem_dominantRoots_iff hn).mp hζ
  have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) R' := by
    rw [Metric.mem_ball, dist_zero_right, hnormζ]; exact hR'_gt
  have hPζ : evalP n ζ = 0 := by rw [evalP_eq_mul_evalQ hn, hQζ, mul_zero]
  have hFζ : F ζ = 0 := sq_eq_zero_iff.mp ((hF_sq ζ hζ_ball).trans hPζ)
  have hd_sq : HasDerivAt (fun z ↦ F z ^ 2) (2 * F ζ * deriv F ζ) ζ := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      (hF_an ζ hζ_ball).differentiableAt.hasDerivAt.fun_pow 2
  exact deriv_evalP_ne_zero_of_evalP_eq_zero hn hPζ (by
    rw [(hd_sq.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds hζ_ball) fun z hz ↦ (hF_sq z hz).symm)).deriv, hFζ]; simp)

end Papers.arxiv_2604_19898
