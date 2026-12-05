module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144 (v1),
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.LocalMetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Second-Order Taylor Expansion of Forward Tangent-Centered Discrepancy

Constructs smooth local semi-dual potential charts via the inverse function theorem on the
simplex affine hull and proves the second-order Taylor expansion of
$D_\gamma^{\mathrm{TC}}(q \Vert p)$ around $p \in \Delta_m^\circ$ (`thm:hessian`,
`main.tex:309-310`) for `arXiv:2610.30144v1`.

## Main declarations

* `Papers.arxiv_2610_30144.exists_localPotentialChart`: smooth local inverse chart for
  $\nabla A_{\gamma, p}$ along the simplex affine hull.
* `Papers.arxiv_2610_30144.tendsto_tcDivergence_sub_quadraticForm_nhdsWithin`: second-order
  Taylor expansion $D_\gamma^{\mathrm{TC}}(q \Vert p) =
  \frac{1}{2} (q - p)^{\mathsf T} H_{\gamma, p} (q - p) + o(\|q - p\|_2^2)$ (`thm:hessian`).

## Source correspondence

* `main.tex` (`\label{thm:hessian}`, `main.tex:309-310`).
* `appendix.tex` (`\label{app:calibration-proofs}`,
  `appendix.tex:313-315`).

## Formalization notes

None.
-/

public section

open Finset Real
open scoped BigOperators Matrix Topology RealInnerProductSpace

namespace Papers.arxiv_2610_30144

section SecondOrderTaylor

variable {m : ℕ}

lemma isOpen_pos_orthant (m : ℕ) : IsOpen {x : Fin m → ℝ | ∀ j, 0 < x j} := by
  have heq : {x : Fin m → ℝ | ∀ j, 0 < x j} = ⋂ j : Fin m, {x : Fin m → ℝ | 0 < x j} := by
    ext x; simp
  rw [heq]; exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)

private noncomputable def hessianCLM (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (hessianLogPartitionA C γ p u).mulVec v
      map_add' := fun v w ↦ Matrix.mulVec_add _ v w
      map_smul' := fun (a : ℝ) v ↦ Matrix.mulVec_smul _ a v }

private lemma hessianCLM_apply (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u v : Fin m → ℝ) :
    hessianCLM C γ p u v = (hessianLogPartitionA C γ p u).mulVec v :=
  (rfl)

private lemma hessianLogPartitionA_mulVec_eq (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p u v : Fin m → ℝ) :
    (hessianLogPartitionA C γ p u).mulVec v = (γ⁻¹ • localCovarianceM C γ p u).mulVec v := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, localCovarianceM_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]

private lemma hasStrictFDerivAt_gradLogPartitionA (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) (p u : Fin m → ℝ) :
    HasStrictFDerivAt (gradLogPartitionA C γ p) (hessianCLM C γ p u) u := by
  have hsoft (j i : Fin m) :
      HasStrictFDerivAt (fun w : Fin m → ℝ ↦ condSoftmax C γ w j i)
        (∑ k, (γ⁻¹ * ((if j = k then condSoftmax C γ u j i else 0) -
          condSoftmax C γ u j i * condSoftmax C γ u k i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) u := by
    have hexp (k : Fin m) :
        HasStrictFDerivAt (fun w : Fin m → ℝ ↦ Real.exp ((w k - C k i) / γ))
          (Real.exp ((u k - C k i) / γ) •
            (γ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k)) u := by
      have hlin : HasStrictFDerivAt (fun w : Fin m → ℝ ↦ (w k - C k i) / γ)
          (γ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) u := by
        simpa [div_eq_mul_inv, mul_comm] using
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
            k).hasStrictFDerivAt.sub_const (C k i)).mul_const γ⁻¹
      exact (Real.hasStrictDerivAt_exp ((u k - C k i) / γ)).comp_hasStrictFDerivAt u hlin
    have hden : HasStrictFDerivAt (fun w : Fin m → ℝ ↦ ∑ k, Real.exp ((w k - C k i) / γ))
        (∑ k, Real.exp ((u k - C k i) / γ) •
          (γ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k)) u :=
      HasStrictFDerivAt.fun_sum fun k _ ↦ hexp k
    set D : ℝ := ∑ k, Real.exp ((u k - C k i) / γ)
    have hD_pos : 0 < D := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
    have hinv := (hasStrictDerivAt_inv hD_pos.ne').comp_hasStrictFDerivAt u hden
    refine (((hexp j).mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by
        simp [condSoftmax_def, div_eq_mul_inv])).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, condSoftmax_def, Finset.mul_sum, Function.comp_apply]
    have hdiag : (∑ k, γ⁻¹ * (if j = k then Real.exp ((u j - C j i) / γ) / D else 0) * v k) =
        γ⁻¹ * (Real.exp ((u j - C j i) / γ) / D) * v j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj]) (by simp)]; simp
    simp only [D, sub_mul, mul_sub, Finset.sum_sub_distrib] at hdiag ⊢
    rw [hdiag, add_comm, sub_eq_add_neg]
    congr 1
    · field_simp [hD_pos.ne']
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hD_pos.ne']
  have hpi : HasStrictFDerivAt (fun w j ↦ gradLogPartitionA C γ p w j)
      (ContinuousLinearMap.pi fun j ↦
        ∑ i, p i • ∑ k, (γ⁻¹ * ((if j = k then condSoftmax C γ u j i else 0) -
          condSoftmax C γ u j i * condSoftmax C γ u k i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) u := by
    rw [hasStrictFDerivAt_pi]
    intro j; simp only [gradLogPartitionA_def]
    exact HasStrictFDerivAt.fun_sum fun i _ ↦ (hsoft j i).const_mul (p i)
  refine hpi.congr_fderiv ?_
  ext v j
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    hessianCLM_apply, Matrix.mulVec, dotProduct, hessianLogPartitionA_apply,
    sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasFDerivAt_gradLogPartitionA (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p u : Fin m → ℝ) :
    HasFDerivAt (gradLogPartitionA C γ p) (hessianCLM C γ p u) u :=
  (hasStrictFDerivAt_gradLogPartitionA C hγ p u).hasFDerivAt

lemma gradLogPartitionA_eq_implies_sub_const (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    {u₁ u₂ : Fin m → ℝ} (heq : gradLogPartitionA C γ p u₁ = gradLogPartitionA C γ p u₂) :
    ∃ c : ℝ, ∀ j, u₁ j - u₂ j = c := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  let d : Fin m → ℝ := u₁ - u₂
  let g' : ℝ → ℝ := fun t ↦ vecDot (gradLogPartitionA C γ p (u₂ + t • d)) d
  let g'' : ℝ → ℝ := fun t ↦
    ∑ j, ∑ k, d j * (hessianLogPartitionA C γ p (u₂ + t • d) j k * d k)
  have hg'_deriv (t : ℝ) : HasDerivAt g' (g'' t) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ u₂ + s • d) d t := by
      simpa using (hasDerivAt_const t u₂).fun_add ((hasDerivAt_id t).smul_const d)
    have hgrad_line := (hasFDerivAt_gradLogPartitionA C hγ p (u₂ + t • d)).comp_hasDerivAt t hline
    have hterm (j : Fin m) :
        HasDerivAt (fun s : ℝ ↦ gradLogPartitionA C γ p (u₂ + s • d) j * d j)
          (((hessianLogPartitionA C γ p (u₂ + t • d)).mulVec d j) * d j) t :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
        j).hasFDerivAt.comp_hasDerivAt t hgrad_line).mul_const (d j)
    rw [show g' = fun s : ℝ ↦ ∑ j, gradLogPartitionA C γ p (u₂ + s • d) j * d j from
      funext fun s ↦ vecDot_def _ _]
    refine (HasDerivAt.fun_sum fun j _ ↦ hterm j).congr_deriv ?_
    simp only [g'', Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hg'01 : g' 0 = g' 1 := by
    have hu1 : u₂ + (1 : ℝ) • d = u₁ := by ext j; simp [d]
    simp only [g', zero_smul, add_zero, hu1, heq]
  obtain ⟨t₀, _, ht₀⟩ := exists_hasDerivAt_eq_slope g' g''
    zero_lt_one (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hg'_deriv t)
  rw [← hg'01, sub_self, zero_div] at ht₀
  exact (hessianLogPartitionA_quadraticForm_eq_zero_iff C hγ hp (u₂ + t₀ • d) d).1 ht₀

lemma tcDivergence_eq_anchor_bregman {q r p u : Fin m → ℝ}
    (hq : q ∈ interiorSimplex m) (hr : r ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hgrad : gradLogPartitionA C γ p u = q) :
    tcDivergence C γ (semiDualPotential C γ p p) q p =
      tcDivergence C γ (semiDualPotential C γ p p) r p +
        vecDot (u - semiDualPotential C γ p p) (q - r) -
        (logPartitionA C γ p u - logPartitionA C γ p (semiDualPotential C γ r p) -
          vecDot r (u - semiDualPotential C γ r p)) := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  obtain ⟨_, hq1⟩ := mem_interiorSimplex_iff.1 hq
  obtain ⟨_, hp1⟩ := mem_interiorSimplex_iff.1 hp
  obtain ⟨c, hc⟩ := gradLogPartitionA_eq_implies_sub_const C hγ hp
    (hgrad.trans (gradLogPartitionA_semiDualPotential hq hp C hγ).symm)
  set uq := semiDualPotential C γ q p
  set ur := semiDualPotential C γ r p
  set up := semiDualPotential C γ p p
  have hlogA_shift : logPartitionA C γ p u = logPartitionA C γ p uq + c := by
    have hterm (i : Fin m) :
        Real.log (∑ j, Real.exp ((u j - C j i) / γ)) =
          Real.log (∑ j, Real.exp ((uq j - C j i) / γ)) + c / γ := by
      have hexp : ∑ j, Real.exp ((u j - C j i) / γ) =
          Real.exp (c / γ) * ∑ j, Real.exp ((uq j - C j i) / γ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have huj : (u j - C j i) / γ = c / γ + (uq j - C j i) / γ := by
          have := hc j; field_simp [hγ.ne']; linarith
        rw [huj, Real.exp_add]
      have hden : 0 < ∑ j, Real.exp ((uq j - C j i) / γ) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
      rw [hexp, Real.log_mul (Real.exp_pos _).ne' hden.ne', Real.log_exp]; ring
    rw [logPartitionA_def, logPartitionA_def]
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    have hsum_c : γ * ∑ i, p i * (c / γ) = c := by
      have h1 : ∑ i, p i * (c / γ) = (c / γ) * ∑ i, p i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hp1, mul_one]; field_simp [hγ.ne']
    linarith
  have hdot_shift : vecDot u q = vecDot uq q + c := by
    simp only [vecDot_def]
    have hterm (j : Fin m) : u j * q j = uq j * q j + c * q j := by
      have := hc j; linear_combination q j * this
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hq1, mul_one]
  rw [tcDivergence_def, tcDivergence_def,
    eotValue_eq_semiDualPotential hq hp C hγ, eotValue_eq_semiDualPotential hr hp C hγ]
  simp only [vecDot_def, Pi.sub_apply] at hlogA_shift hdot_shift ⊢
  have hsum_expand :
      (∑ j, (u j - up j) * (q j - r j)) =
        (∑ j, u j * q j) - (∑ j, u j * r j) - (∑ j, up j * (q j - p j)) +
          (∑ j, up j * (r j - p j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_r : (∑ j, r j * (u j - ur j)) = (∑ j, u j * r j) - (∑ j, ur j * r j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma isLittleO_logPartitionA_taylor (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) (p u₀ : Fin m → ℝ) :
    (fun w : Fin m → ℝ ↦
      logPartitionA C γ p (u₀ + w) - logPartitionA C γ p u₀ -
        vecDot (gradLogPartitionA C γ p u₀) w -
        2⁻¹ * ∑ j, ∑ k, w j * (hessianLogPartitionA C γ p u₀ j k * w k)) =o[𝓝 0]
      fun w ↦ ‖w‖ ^ 2 := by
  let vecDotCLM (y : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
    ∑ j, y j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j
  let R : (Fin m → ℝ) → ℝ := fun w ↦
    logPartitionA C γ p (u₀ + w) - logPartitionA C γ p u₀ -
      vecDot (gradLogPartitionA C γ p u₀) w -
      2⁻¹ * ∑ j, ∑ k, w j * (hessianLogPartitionA C γ p u₀ j k * w k)
  let DR (w : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
    vecDotCLM (gradLogPartitionA C γ p (u₀ + w) - gradLogPartitionA C γ p u₀ -
      (hessianLogPartitionA C γ p u₀).mulVec w)
  have hDR (w : Fin m → ℝ) : HasFDerivAt R (DR w) w := by
    have hadd : HasFDerivAt (fun z : Fin m → ℝ ↦ u₀ + z) (ContinuousLinearMap.id ℝ _) w := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) w).const_add u₀
    have h1 := (hasFDerivAt_logPartitionA C hγ p (u₀ + w)).comp w hadd
    have h2 : HasFDerivAt (fun z : Fin m → ℝ ↦ vecDot (gradLogPartitionA C γ p u₀) z)
        (vecDotCLM (gradLogPartitionA C γ p u₀)) w := by
      simp only [vecDot_def]
      exact HasFDerivAt.fun_sum fun j _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt.const_mul _
    have h3 : HasFDerivAt
        (fun z : Fin m → ℝ ↦ 2⁻¹ * ∑ j, ∑ k, z j * (hessianLogPartitionA C γ p u₀ j k * z k))
        (vecDotCLM ((hessianLogPartitionA C γ p u₀).mulVec w)) w := by
      have hterm (j k : Fin m) :
          HasFDerivAt (fun z : Fin m → ℝ ↦ z j * (hessianLogPartitionA C γ p u₀ j k * z k))
            ((w j * hessianLogPartitionA C γ p u₀ j k) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k +
             (hessianLogPartitionA C γ p u₀ j k * w k) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) w := by
        have hpj :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt (x := w)
        have hpk :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt (x := w)
        refine (hpj.mul (hpk.const_mul (hessianLogPartitionA C γ p u₀ j k))).congr_fderiv ?_
        ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
      refine ((HasFDerivAt.fun_sum fun j _ ↦
        HasFDerivAt.fun_sum fun k _ ↦ hterm j k).const_mul (2⁻¹ : ℝ)).congr_fderiv ?_
      ext v
      have hsymm : ∀ j k, hessianLogPartitionA C γ p u₀ j k =
          hessianLogPartitionA C γ p u₀ k j := by
        intro j k
        have ht := congrFun (congrFun (localCovarianceM_transpose C γ p u₀) j) k
        simp only [Matrix.transpose_apply, localCovarianceM_apply] at ht
        exact (mul_left_cancel₀ hγ.ne' ht).symm
      simp only [vecDotCLM, smul_apply, sum_apply, add_apply,
        ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
        Finset.sum_add_distrib]
      have hswap :
          (∑ j, ∑ k, w j * hessianLogPartitionA C γ p u₀ j k * v k) =
            ∑ j, ∑ k, hessianLogPartitionA C γ p u₀ j k * w k * v j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsymm k j]; ring
      rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    refine (((h1.sub_const (logPartitionA C γ p u₀)).sub h2).sub h3).congr_fderiv ?_
    ext v
    simp only [DR, vecDotCLM, Pi.sub_apply, sub_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hgrad_fderiv :
      HasFDerivAt (fun w : Fin m → ℝ ↦ gradLogPartitionA C γ p (u₀ + w) -
          gradLogPartitionA C γ p u₀ - (hessianLogPartitionA C γ p u₀).mulVec w)
        (0 : (Fin m → ℝ) →L[ℝ] Fin m → ℝ) 0 := by
    have hadd : HasFDerivAt (fun w : Fin m → ℝ ↦ u₀ + w) (ContinuousLinearMap.id ℝ _) 0 := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin m → ℝ)).const_add u₀
    have h1 : HasFDerivAt (fun w : Fin m → ℝ ↦ gradLogPartitionA C γ p (u₀ + w))
        (hessianCLM C γ p u₀) 0 := by
      simpa using (hasFDerivAt_gradLogPartitionA C hγ p (u₀ + 0)).comp (0 : Fin m → ℝ) hadd
    simpa [hessianCLM_apply] using
      (h1.sub_const (gradLogPartitionA C γ p u₀)).sub (hessianCLM C γ p u₀).hasFDerivAt
  have hDR_o : ∀ ⦃c : ℝ⦄, 0 < c → ∀ᶠ w : Fin m → ℝ in 𝓝 0, ‖DR w‖ ≤ c * ‖w‖ := by
    have ho := hgrad_fderiv.isLittleO
    simp only [add_zero, sub_self, Matrix.mulVec_zero, sub_zero, zero_apply] at ho
    rw [Asymptotics.isLittleO_iff] at ho
    intro c hc
    have hc' : 0 < c / ((m : ℝ) + 1) := div_pos hc (by positivity)
    filter_upwards [ho hc'] with w hw
    rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg hc.le (norm_nonneg w))]
    intro v
    simp only [DR, vecDotCLM, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    calc ‖∑ j : Fin m, (gradLogPartitionA C γ p (u₀ + w) j - gradLogPartitionA C γ p u₀ j -
            (hessianLogPartitionA C γ p u₀).mulVec w j) * v j‖
      _ ≤ ∑ j : Fin m, ‖(gradLogPartitionA C γ p (u₀ + w) j - gradLogPartitionA C γ p u₀ j -
            (hessianLogPartitionA C γ p u₀).mulVec w j) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, (c / ((m : ℝ) + 1) * ‖w‖) * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          refine mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
          exact (norm_le_pi_norm _ j).trans (by
            simpa [Real.norm_of_nonneg (norm_nonneg w)] using hw)
      _ = (m : ℝ) * (c / ((m : ℝ) + 1) * ‖w‖ * ‖v‖) := by simp [mul_assoc]
      _ ≤ c * ‖w‖ * ‖v‖ := by
          have hm_le : (m : ℝ) * (c / ((m : ℝ) + 1)) ≤ c := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          calc (m : ℝ) * (c / ((m : ℝ) + 1) * ‖w‖ * ‖v‖)
            _ = ((m : ℝ) * (c / ((m : ℝ) + 1))) * (‖w‖ * ‖v‖) := by ring
            _ ≤ c * (‖w‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_right hm_le (mul_nonneg (norm_nonneg w) (norm_nonneg v))
            _ = c * ‖w‖ * ‖v‖ := by ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hDR_o hc)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin m → ℝ) hδ_pos] with w hw
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := R) (f' := DR) (s := Metric.closedBall (0 : Fin m → ℝ) ‖w‖)
    (C := c * ‖w‖)
    (fun z hz ↦ (hDR z).hasFDerivWithinAt)
    (fun z hz ↦ by
      have hz_le : ‖z‖ ≤ ‖w‖ := by simpa using Metric.mem_closedBall.mp hz
      have hz_lt : dist z 0 < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
        (by simpa [dist_zero_right] using hw)
      exact (hδ hz_lt).trans (mul_le_mul_of_nonneg_left hz_le hc.le))
    (convex_closedBall (0 : Fin m → ℝ) ‖w‖)
    (Metric.mem_closedBall_self (norm_nonneg w))
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
  have hR0 : R 0 = 0 := by simp [R, vecDot_def]
  rw [sub_zero, hR0, sub_zero] at hmvt
  rw [Real.norm_of_nonneg (sq_nonneg ‖w‖)]
  simpa [sq, mul_assoc] using hmvt

/-- Smooth local inverse chart for $\nabla A_{\gamma, p}$ along the simplex affine hull. -/
lemma exists_localPotentialChart {r p : Fin m → ℝ}
    (hr : r ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (U : (Fin m → ℝ) → (Fin m → ℝ)) (dU : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)),
      U r = semiDualPotential C γ r p ∧
      (∀ᶠ q in 𝓝[{q : Fin m → ℝ | ∑ j, q j = 1}] r,
        gradLogPartitionA C γ p (U q) = q) ∧
      HasFDerivAt U dU r ∧
      (∀ {v : Fin m → ℝ}, v ∈ tangentSpace m →
        dU v = (localMetricH C γ p (semiDualPotential C γ r p)).mulVec v) := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  set ur := semiDualPotential C γ r p
  let meanCLM : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ((∑ j, v j) / (m : ℝ)) • onesVec m
        map_add' := fun x y ↦ by ext j; simp [Finset.sum_add_distrib, add_div]
        map_smul' := fun (a : ℝ) x ↦ by ext j; simp [← Finset.mul_sum, mul_div_assoc] }
  have hmean_sum (v : Fin m → ℝ) : ∑ j, meanCLM v j = ∑ j, v j := by
    simp only [meanCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have hmean_tang {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) : meanCLM v = 0 := by
    ext j; simp [meanCLM, mem_tangentSpace_iff.1 hv]
  have hmean_one : meanCLM (onesVec m) = onesVec m := by
    ext j
    simp only [meanCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  let H_CLM : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (localMetricH C γ p ur).mulVec v
        map_add' := fun v w ↦ Matrix.mulVec_add _ v w
        map_smul' := fun (a : ℝ) v ↦ Matrix.mulVec_smul _ a v }
  let L_fwd : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := hessianCLM C γ p ur + meanCLM
  let L_inv : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := H_CLM + meanCLM
  have hB_H {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) : hessianCLM C γ p ur (H_CLM v) = v := by
    rw [hessianCLM_apply, hessianLogPartitionA_mulVec_eq C hγ]
    exact inv_smul_localCovarianceM_mulVec_localMetricH C hγ hp ur hv
  have hH_B {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) : H_CLM (hessianCLM C γ p ur v) = v := by
    change (localMetricH C γ p ur).mulVec ((hessianLogPartitionA C γ p ur).mulVec v) = v
    rw [hessianLogPartitionA_mulVec_eq C hγ]
    exact localMetricH_mulVec_inv_smul_localCovarianceM C hγ hp ur hv
  have hB_ones : hessianCLM C γ p ur (onesVec m) = 0 := by
    rw [hessianCLM_apply, hessianLogPartitionA_mulVec_eq C hγ, Matrix.smul_mulVec,
      localCovarianceM_mulVec_onesVec, smul_zero]
  have hH_ones : H_CLM (onesVec m) = 0 := localMetricH_mulVec_onesVec C hγ hp ur
  have h_right : Function.RightInverse L_inv L_fwd := fun w ↦ by
    let c : ℝ := (∑ j, w j) / (m : ℝ)
    let w₀ : Fin m → ℝ := fun j ↦ w j - c
    have hw₀ : w₀ ∈ tangentSpace m := sub_mean_mem_tangentSpace w
    have hw_eq : w = w₀ + c • onesVec m := by ext j; simp [w₀]
    have hmean_H : meanCLM (H_CLM w₀) = 0 :=
      hmean_tang (localMetricH_mulVec_mem_tangentSpace C hγ hp ur w₀)
    have h1 : L_inv w = H_CLM w₀ + c • onesVec m := by
      rw [hw_eq]; simp [L_inv, map_add, map_smul, hH_ones, hmean_tang hw₀, hmean_one]
    rw [h1]
    simp only [L_fwd, add_apply, map_add, map_smul, hB_H hw₀, hB_ones,
      hmean_H, hmean_one, add_zero, zero_add]
    exact hw_eq.symm
  have h_left : Function.LeftInverse L_inv L_fwd := fun v ↦ by
    let c : ℝ := (∑ j, v j) / (m : ℝ)
    let v₀ : Fin m → ℝ := fun j ↦ v j - c
    have hv₀ : v₀ ∈ tangentSpace m := sub_mean_mem_tangentSpace v
    have hv_eq : v = v₀ + c • onesVec m := by ext j; simp [v₀]
    have hB_mem : hessianCLM C γ p ur v₀ ∈ tangentSpace m := by
      rw [hessianCLM_apply, hessianLogPartitionA_mulVec_eq C hγ, Matrix.smul_mulVec]
      exact (tangentSpace m).smul_mem γ⁻¹ (localCovarianceM_mulVec_mem_tangentSpace C γ p ur v₀)
    have h1 : L_fwd v = hessianCLM C γ p ur v₀ + c • onesVec m := by
      rw [hv_eq]; simp [L_fwd, map_add, map_smul, hB_ones, hmean_tang hv₀, hmean_one]
    rw [h1]
    simp only [L_inv, add_apply, map_add, map_smul, hH_B hv₀, hH_ones,
      hmean_tang hB_mem, hmean_one, add_zero, zero_add]
    exact hv_eq.symm
  let e := ContinuousLinearEquiv.equivOfInverse L_fwd L_inv h_left h_right
  let Ψ : (Fin m → ℝ) → (Fin m → ℝ) := fun u ↦ gradLogPartitionA C γ p u + meanCLM (u - ur)
  have hΨ_ur : Ψ ur = r := by simp [Ψ, ur, gradLogPartitionA_semiDualPotential hr hp C hγ]
  have hstrict : HasStrictFDerivAt Ψ (e : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) ur :=
    (hasStrictFDerivAt_gradLogPartitionA C hγ p ur).add
      (meanCLM.hasStrictFDerivAt.comp ur ((hasStrictFDerivAt_id ur).sub_const ur))
  let U : (Fin m → ℝ) → (Fin m → ℝ) := hstrict.localInverse Ψ e ur
  refine ⟨U, (e.symm : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)),
    by simpa [U, hΨ_ur] using hstrict.localInverse_apply_image, ?_,
    by simpa [U, hΨ_ur] using hstrict.to_localInverse.hasFDerivAt,
    fun hv ↦ by simp [e, L_inv, H_CLM, hmean_tang hv]⟩
  have hright_nhds : ∀ᶠ q in 𝓝 r, Ψ (U q) = q := by
    simpa [U, hΨ_ur] using hstrict.eventually_right_inverse
  filter_upwards [nhdsWithin_le_nhds hright_nhds, self_mem_nhdsWithin] with q hright_q hq_sum
  have hgrad_sum : ∑ j, gradLogPartitionA C γ p (U q) j = 1 := by
    simp only [gradLogPartitionA_def]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_condSoftmax, mul_one]; exact (mem_interiorSimplex_iff.1 hp).2
  have hsum_eq := congrArg (fun x : Fin m → ℝ ↦ ∑ j, x j) hright_q
  simp only [Ψ, Pi.add_apply, Finset.sum_add_distrib, hgrad_sum, hmean_sum] at hsum_eq
  have hmean0 : meanCLM (U q - ur) = 0 :=
    hmean_tang (mem_tangentSpace_iff.2 (by linarith [show ∑ j, q j = 1 from hq_sum]))
  simp only [Ψ, hmean0, add_zero] at hright_q
  exact hright_q

/-- Second-order Taylor expansion of $D_\gamma^{\mathrm{TC}}(q \Vert p)$ around
$p \in \Delta_m^\circ$ (`thm:hessian`, `main.tex:309-310`):
$D_\gamma^{\mathrm{TC}}(q \Vert p) = \frac{1}{2} (q - p)^{\mathsf T} H_{\gamma, p} (q - p) +
o(\|q - p\|_2^2)$ as $q \to p$ within $\Delta_m$. -/
theorem tendsto_tcDivergence_sub_quadraticForm_nhdsWithin {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (fun q : Fin m → ℝ ↦
      tcDivergence C γ (semiDualPotential C γ p p) q p -
        2⁻¹ * ∑ j, ∑ k, (q j - p j) *
          (localMetricH C γ p (semiDualPotential C γ p p) j k * (q k - p k))) =o[𝓝[simplex m] p]
      fun q ↦ l2NormSq (q - p) := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  set up := semiDualPotential C γ p p
  set H := localMetricH C γ p up
  obtain ⟨U, dU, hUp, hU_grad, hU_deriv, hdU_tang⟩ := exists_localPotentialChart hp hp C hγ
  have hsub_nhds : 𝓝[simplex m] p ≤ 𝓝[{q : Fin m → ℝ | ∑ j, q j = 1}] p :=
    nhdsWithin_mono p fun q hq ↦ (mem_simplex_iff.1 hq).2
  have hU_grad_simplex : ∀ᶠ q in 𝓝[simplex m] p,
      q ∈ interiorSimplex m ∧ gradLogPartitionA C γ p (U q) = q := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_pos_orthant m).mem_nhds hp0), self_mem_nhdsWithin,
      hsub_nhds hU_grad] with q hq_pos hq_simp hq_g
    exact ⟨mem_interiorSimplex_iff.2 ⟨hq_pos, (mem_simplex_iff.1 hq_simp).2⟩, hq_g⟩
  have hU_o_amb : (fun q : Fin m → ℝ ↦ U q - up - dU (q - p)) =o[𝓝 p] fun q ↦ ‖q - p‖ := by
    simpa [hUp] using hU_deriv.isLittleO
  have hU_o : (fun q : Fin m → ℝ ↦ U q - up - H.mulVec (q - p)) =o[𝓝[simplex m] p]
      fun q ↦ ‖q - p‖ := by
    refine (hU_o_amb.mono nhdsWithin_le_nhds).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with q hq_simp
    rw [hdU_tang (sub_mem_tangentSpace hq_simp (interiorSimplex_subset_simplex m hp))]
  have hU_O : (fun q : Fin m → ℝ ↦ U q - up) =O[𝓝 p] fun q ↦ ‖q - p‖ := by
    have hlin_O : (fun q : Fin m → ℝ ↦ dU (q - p)) =O[𝓝 p] fun q ↦ ‖q - p‖ :=
      Asymptotics.IsBigO.of_bound ‖dU‖ (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact dU.le_opNorm (q - p))
    exact (hU_o_amb.isBigO.add hlin_O).congr'
      (Filter.Eventually.of_forall fun q ↦ by ext j; simp) Filter.EventuallyEq.rfl
  have htay_comp :
      (fun q : Fin m → ℝ ↦
        logPartitionA C γ p (U q) - logPartitionA C γ p up -
          vecDot p (U q - up) -
          2⁻¹ * ∑ j, ∑ k, (U q - up) j * (hessianLogPartitionA C γ p up j k * (U q - up) k)) =o[𝓝 p]
        fun q ↦ ‖q - p‖ ^ 2 := by
    have hgrad_p : gradLogPartitionA C γ p up = p := gradLogPartitionA_semiDualPotential hp hp C hγ
    have htend0 : Filter.Tendsto (fun q : Fin m → ℝ ↦ U q - up) (𝓝 p) (𝓝 0) := by
      rw [← sub_eq_zero.mpr hUp]
      exact hU_deriv.continuousAt.tendsto.sub tendsto_const_nhds
    have hO_sq : (fun q : Fin m → ℝ ↦ ‖U q - up‖ ^ 2) =O[𝓝 p] fun q ↦ ‖q - p‖ ^ 2 := by
      rw [Asymptotics.isBigO_iff] at hU_O ⊢
      obtain ⟨C₀, hC₀⟩ := hU_O
      refine ⟨C₀ ^ 2, ?_⟩
      filter_upwards [hC₀] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hq) 2
    refine (((isLittleO_logPartitionA_taylor C hγ p up).comp_tendsto htend0).trans_isBigO
      hO_sq).congr' (Filter.Eventually.of_forall fun q ↦ by simp [hgrad_p, add_sub_cancel])
      Filter.EventuallyEq.rfl
  have hdot_le (a b : Fin m → ℝ) : |vecDot a b| ≤ (m : ℝ) * (‖a‖ * ‖b‖) := by
    simp only [vecDot_def]
    calc |∑ j : Fin m, a j * b j| ≤ ∑ j : Fin m, |a j * b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm a j) (norm_le_pi_norm b j)
            (abs_nonneg _) (norm_nonneg _)
      _ = (m : ℝ) * (‖a‖ * ‖b‖) := by simp
  have hdot_o {f g : (Fin m → ℝ) → (Fin m → ℝ)} {l : Filter (Fin m → ℝ)}
      (hf : f =o[l] fun q ↦ ‖q - p‖) (hg : g =O[l] fun q ↦ ‖q - p‖) :
      (fun q ↦ vecDot (f q) (g q)) =o[l] fun q ↦ ‖q - p‖ ^ 2 := by
    have hprod := (hf.norm_left.mul_isBigO hg.norm_left).const_mul_left (m : ℝ)
    rw [Asymptotics.isLittleO_iff] at hprod ⊢
    intro c hc
    filter_upwards [hprod hc] with q hq
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hq
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc |vecDot (f q) (g q)| ≤ (m : ℝ) * (‖f q‖ * ‖g q‖) := hdot_le _ _
      _ ≤ c * (‖q - p‖ * ‖q - p‖) := hq
      _ = c * ‖q - p‖ ^ 2 := by ring
  have hid_O : (fun q : Fin m → ℝ ↦ q - p) =O[𝓝 p] fun q ↦ ‖q - p‖ :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun _ ↦ by simp)
  have h1_o :
      (fun q : Fin m → ℝ ↦
        vecDot (U q - up) (q - p) -
          ∑ j, ∑ k, (q j - p j) * (H j k * (q k - p k))) =o[𝓝[simplex m] p]
        fun q ↦ ‖q - p‖ ^ 2 := by
    refine (hdot_o hU_o (hid_O.mono nhdsWithin_le_nhds)).congr'
      (Filter.Eventually.of_forall fun q ↦ ?_) Filter.EventuallyEq.rfl
    simp only [vecDot_def, Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2_o :
      (fun q : Fin m → ℝ ↦
        (∑ j, ∑ k, (U q - up) j * (hessianLogPartitionA C γ p up j k * (U q - up) k)) -
          ∑ j, ∑ k, (q j - p j) * (H j k * (q k - p k))) =o[𝓝[simplex m] p]
        fun q ↦ ‖q - p‖ ^ 2 := by
    let B := hessianCLM C γ p up
    have hB_symm : ∀ x y : Fin m → ℝ, vecDot x (B y) = vecDot y (B x) := by
      intro x y
      simp only [B, hessianCLM_apply, vecDot_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have ht := congrFun (congrFun (localCovarianceM_transpose C γ p up) j) k
      simp only [Matrix.transpose_apply, localCovarianceM_apply] at ht
      rw [mul_left_cancel₀ hγ.ne' ht]; ring
    have hBw_O : (fun q ↦ B (U q - up)) =O[𝓝[simplex m] p] fun q ↦ ‖q - p‖ :=
      (Asymptotics.IsBigO.of_bound ‖B‖
        (Filter.Eventually.of_forall fun q ↦ B.le_opNorm _)).trans (hU_O.mono nhdsWithin_le_nhds)
    refine ((hdot_o hU_o hBw_O).add (hdot_o hU_o (hid_O.mono nhdsWithin_le_nhds))).congr'
      ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with q hq_simp
    have hqp_mem := sub_mem_tangentSpace hq_simp (interiorSimplex_subset_simplex m hp)
    set w := U q - up
    set z := H.mulVec (q - p)
    have hB_z : B z = q - p := by
      rw [hessianCLM_apply, hessianLogPartitionA_mulVec_eq C hγ]
      exact inv_smul_localCovarianceM_mulVec_localMetricH C hγ hp up hqp_mem
    have h1 : (∑ j, ∑ k, w j * (hessianLogPartitionA C γ p up j k * w k)) = vecDot w (B w) := by
      simp [B, hessianCLM_apply, vecDot_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
    have h2 : (∑ j, ∑ k, (q j - p j) * (H j k * (q k - p k))) = vecDot z (B z) := by
      have hq_quad : (∑ j, ∑ k, (q j - p j) * (H j k * (q k - p k))) =
          ∑ j, (q - p) j * (H.mulVec (q - p) j) := by
        simpa [Pi.sub_apply, H] using
          symm_quadraticForm_eq_dot_mulVec (localMetricH_transpose C γ p up) (q - p)
      rw [hq_quad, hB_z]
      simp only [z, vecDot_def, Pi.sub_apply]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [h1, h2]
    have hsym := hB_symm z w
    rw [hB_z] at hsym ⊢
    simp only [vecDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hsym ⊢
    linarith
  have hmain_norm :
      (fun q : Fin m → ℝ ↦
        tcDivergence C γ (semiDualPotential C γ p p) q p -
          2⁻¹ * ∑ j, ∑ k, (q j - p j) *
            (localMetricH C γ p (semiDualPotential C γ p p) j k * (q k - p k))) =o[𝓝[simplex m] p]
        fun q ↦ ‖q - p‖ ^ 2 := by
    refine (h1_o.sub ((htay_comp.mono nhdsWithin_le_nhds).add
      (h2_o.const_mul_left (2⁻¹ : ℝ)))).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hU_grad_simplex] with q ⟨hq_int, hq_g⟩
    have hanc := tcDivergence_eq_anchor_bregman hq_int hp hp C hγ hq_g
    simp only [tcDivergence_self, zero_add, vecDot_def, Pi.sub_apply] at hanc ⊢
    dsimp only [up, H] at hanc ⊢
    linarith
  have hnorm_l2 : (fun q : Fin m → ℝ ↦ ‖q - p‖ ^ 2) =O[𝓝[simplex m] p]
      fun q ↦ l2NormSq (q - p) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (l2NormSq_nonneg _), one_mul]
    have hle_sqrt : ‖q - p‖ ≤ Real.sqrt (l2NormSq (q - p)) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      have hj : (q - p) j ^ 2 ≤ l2NormSq (q - p) := by
        rw [l2NormSq_def]
        exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ((q - p) k)) (Finset.mem_univ j)
      calc ‖(q - p) j‖ = Real.sqrt ((q - p) j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (l2NormSq (q - p)) := Real.sqrt_le_sqrt hj
    calc ‖q - p‖ ^ 2 ≤ Real.sqrt (l2NormSq (q - p)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2
      _ = l2NormSq (q - p) := Real.sq_sqrt (l2NormSq_nonneg _)
  exact hmain_norm.trans_isBigO hnorm_l2

end SecondOrderTaylor

end Papers.arxiv_2610_30144

end
