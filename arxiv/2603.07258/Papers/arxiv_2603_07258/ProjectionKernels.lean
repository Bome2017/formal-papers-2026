/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald R. Coifman, Jacques Peyrière,
   "Blaschke products and unwinding in higher dimensions", arXiv:2603.07258,
   https://arxiv.org/abs/2603.07258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2603_07258.TorusOperators

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Szegő Reproducing Kernel, Blaschke Projection Kernels, and Degree-(1, 1) Example

Formalization of Section 5.2 ("Kernel for orthogonal projection") and Section 5.2.1 ("An example")
of Ronald R. Coifman and Jacques Peyrière, *Blaschke products and unwinding in higher dimensions*
(`arXiv:2603.07258`), under standard Lean axioms.

## Main declarations

* `szegoKernel`, `blaschkeProjKernel`, `szegoVec`, `genFunVec`: Szegő reproducing kernel, inner
  projection kernel, and reproducing/generating vectors in `H²_d`.
* `instHasOrthogonalProjection_blaschkeSubspace`, `starProjection_blaschkeSubspace_eq`: orthogonal
  projections onto `(P*/P) H²_d` via `V ∘ V*`.
* `evalPolydisk_eq_integral_szegoKernel`, `evalPolydisk_starProjection_blaschkeSubspace`,
  `evalPolydisk_starProjection_blaschkeSubspace_orthogonal`,
  `evalPolydisk_starProjection_blaschkeSubspace_orthogonal_genFun`: integral representations over
  `UnitAddTorus (Fin d)` (whose Haar probability measure `volume` incorporates `(2π)^{-d}`).
* `degOneOnePoly`, `mapleProjFormula`, `maplePhi1`, `maplePhi1Reduced`, `maplePhi2`,
  `evalPolydisk_degOneOne_proj_exact`, `evalPolydisk_degOneOne_proj_cleared_denom`,
  `evalPolydisk_degOneOne_proj_maple`, `evalPolydisk_degOneOne_mul_proj_eq_phi1_add_phi2_reduced`,
  `evalPolydisk_degOneOne_mul_proj_eq_phi1_add_phi2`: exact degree-`(1, 1)` generating-function
  projection and `P * proj = φ₁(z₁) + φ₂(w)` decomposition.

## Source correspondence

Corresponds to Section 5.2 and Section 5.2.1 of `Blaschke-nD.tex` (`arXiv:2603.07258`, lines
332–409).

## Formalization Notes

None in Section 5.2 or 5.2.1; see `README.md#formalization-notes` for discrepancies in
Section 5.1.1 and other sections.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2603_07258

private theorem isProb_volume (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance

/-- Congruence of `Submodule.starProjection` along an equality of closed subspaces. -/
theorem starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K₁ K₂ : Submodule ℂ E} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection := by subst h; rfl

/-- Evaluation on `𝔻^d` distributes over finite sums in `H²_d`. -/
theorem evalPolydisk_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → HardyPolydisk d) {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (∑ i ∈ s, F i) z = ∑ i ∈ s, evalPolydisk (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalPolydisk_of_mem _ hz]
  | insert i s hi ih => rw [Finset.sum_insert hi, evalPolydisk_add, ih, Finset.sum_insert hi]

private theorem norm_sq_eq_mul_conj (x : ℂ) : ((‖x‖ : ℂ) ^ 2) = x * conj x := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

private theorem conj_ne_zero_of_ne_zero {x : ℂ} (hx : x ≠ 0) : conj x ≠ 0 :=
  fun h ↦ hx (by simpa using congrArg conj h)

/-- Updating one coordinate of a point in `𝔻^d` by a point of `𝔻` remains in `𝔻^d`. -/
theorem update_mem_polydiskSet {d : ℕ} {z : Fin d → ℂ} (hz : z ∈ polydiskSet d)
    (i : Fin d) {a : ℂ} (ha : ‖a‖ < 1) : Function.update z i a ∈ polydiskSet d :=
  mem_polydiskSet_iff.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using ha
    · simp [hji, (mem_polydiskSet_iff.mp hz) j]

/-- Nonvanishing of `1 - conj(a) * z` for `‖a‖ < 1` and `‖z‖ ≤ 1`. -/
theorem one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  intro h0
  have hn := congrArg norm (sub_eq_zero.mp h0).symm
  rw [norm_mul, Complex.norm_conj, norm_one] at hn
  exact absurd hn (ne_of_lt ((mul_le_mul_of_nonneg_left hz (norm_nonneg a)).trans_lt
    (by simpa using ha)))

private theorem mul_div_cancel_factor (x y z w : ℂ) (hz : z ≠ 0) (h : x = w * z) :
    x * (y / z) = w * y := by
  rw [h, mul_assoc, mul_comm z, div_mul_cancel₀ _ hz]

/-- Complex conjugation preserves the open unit polydisk `𝔻^d`. -/
theorem conj_mem_polydiskSet {d : ℕ} {t : Fin d → ℂ} (ht : t ∈ polydiskSet d) :
    (fun i ↦ conj (t i)) ∈ polydiskSet d :=
  mem_polydiskSet_iff.mpr fun i ↦ by simpa [Complex.norm_conj] using (mem_polydiskSet_iff.mp ht) i

/-- Two multivariate polynomials agreeing on the distinguished boundary `∂*𝔻^d` are equal. -/
theorem mvPolynomial_eq_of_eval_distinguishedBoundary {d : ℕ}
    {P Q : MvPolynomial (Fin d) ℂ}
    (h : ∀ z ∈ distinguishedBoundary d, MvPolynomial.eval z P = MvPolynomial.eval z Q) :
    P = Q := by
  have hmul_eq : polyMulOp P (HardyMultidisk.constVec (Fin d) 1) =
      polyMulOp Q (HardyMultidisk.constVec (Fin d) 1) := by
    apply (toTorusL2 d).injective; rw [toTorusL2_polyMulOp, toTorusL2_polyMulOp]
    have hb : polyBoundary P = polyBoundary Q := by
      ext θ; rw [polyBoundary_apply, polyBoundary_apply]
      exact h _ (toTorusPoint_mem_distinguishedBoundary θ)
    rw [hb]
  have hcoeff : ∀ R : MvPolynomial (Fin d) ℂ,
      polyMulOp R (HardyMultidisk.constVec (Fin d) 1) =
        ∑ m ∈ R.support, HardyMultidisk.monomialVec (Fin d) m (R.coeff m) := fun R ↦
    sub_eq_zero.mp <| eq_zero_of_forall_evalPolydisk_eq_zero fun z hz ↦ by
      rw [evalPolydisk_sub, evalPolydisk_polyMulOp R _ hz, evalPolydisk_of_mem _ hz,
        HardyMultidisk.evalAt_constVec, mul_one, evalPolydisk_finset_sum _ _ hz,
        MvPolynomial.eval_eq', sub_eq_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [evalPolydisk_of_mem _ hz, HardyMultidisk.evalAt_monomialVec,
        HardyMultidisk.monomialEval_def, smul_eq_mul, mul_comm]; congr 1
      exact ((Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).trans
        (Finset.prod_congr rfl fun i _ ↦ by rw [toMultidiskAmbient_apply])).symm
  have hval : ∀ (R : MvPolynomial (Fin d) ℂ) (m : Fin d →₀ ℕ),
      (∑ n ∈ R.support, HardyMultidisk.monomialVec (Fin d) n (R.coeff n)) m = R.coeff m := by
    intro R m
    have hfin : ∀ (s : Finset (Fin d →₀ ℕ)) (F : (Fin d →₀ ℕ) → HardyPolydisk d),
        (∑ n ∈ s, F n) m = ∑ n ∈ s, (F n) m := fun s F ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert n s hn ih =>
        rw [Finset.sum_insert hn, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert hn]
    rw [hfin]
    by_cases hm : m ∈ R.support
    · rw [Finset.sum_eq_single m (fun n _ hne ↦ HardyMultidisk.monomialVec_apply_ne hne.symm _)
        (fun hnot ↦ absurd hm hnot), HardyMultidisk.monomialVec_apply_self]
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact Finset.sum_eq_zero fun n hn ↦
        HardyMultidisk.monomialVec_apply_ne (fun heq : m = n ↦ hm (heq ▸ hn)) _
  ext m; rw [← hval P m, ← hval Q m, ← hcoeff P, ← hcoeff Q, hmul_eq]

/-- Closed Blaschke subspaces admit orthogonal projections in `HardyPolydisk d`. -/
instance instHasOrthogonalProjection_blaschkeSubspace {d : ℕ} (P : AdmissiblePoly d) :
    (blaschkeSubspace P).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_blaschkeSubspace P)

/-! ### Section 1: Szegő reproducing kernel and orthogonal projection kernel -/

/-- The normalized Szegő reproducing kernel `∏_i (1 - z_i conj(ζ_i))⁻¹` on `𝔻^d × 𝔻̄^d`.
In integrals over `UnitAddTorus (Fin d)`, the Haar probability measure `volume` already
incorporates the `(2π)^{-d}` factor from the `2π`-periodic torus parametrization. -/
noncomputable def szegoKernel {d : ℕ} (z ζ : Fin d → ℂ) : ℂ :=
  ∏ i : Fin d, (1 - z i * conj (ζ i))⁻¹

theorem szegoKernel_def {d : ℕ} :
    szegoKernel (d := d) = fun z ζ ↦ ∏ i : Fin d, (1 - z i * conj (ζ i))⁻¹ := by rfl

@[simp]
theorem szegoKernel_apply {d : ℕ} (z ζ : Fin d → ℂ) :
    szegoKernel z ζ = ∏ i : Fin d, (1 - z i * conj (ζ i))⁻¹ := by rfl

theorem conj_szegoKernel {d : ℕ} (z ζ : Fin d → ℂ) :
    conj (szegoKernel z ζ) = szegoKernel ζ z := by
  simp only [szegoKernel_apply, map_prod, map_inv₀, map_sub, map_one, map_mul,
    Complex.conj_conj, mul_comm]

/-- The orthogonal projection kernel `(1 - B_P(z) conj(B_P(ζ))) * szegoKernel z ζ` onto
`H²_d ⊖ (P*/P) H²_d` with respect to `volume` on `UnitAddTorus (Fin d)`. -/
noncomputable def blaschkeProjKernel {d : ℕ} (P : AdmissiblePoly d) (z ζ : Fin d → ℂ) : ℂ :=
  (1 - blaschkeFun P z * conj (blaschkeFun P ζ)) * szegoKernel z ζ

theorem blaschkeProjKernel_def {d : ℕ} (P : AdmissiblePoly d) :
    blaschkeProjKernel P = fun z ζ ↦
      (1 - blaschkeFun P z * conj (blaschkeFun P ζ)) * szegoKernel z ζ := by rfl

@[simp]
theorem blaschkeProjKernel_apply {d : ℕ} (P : AdmissiblePoly d) (z ζ : Fin d → ℂ) :
    blaschkeProjKernel P z ζ =
      (1 - blaschkeFun P z * conj (blaschkeFun P ζ)) * szegoKernel z ζ := by rfl

private theorem hasSum_fin_prod_pow_complex {d : ℕ} (c : Fin d → ℂ) (hc : ∀ i, ‖c i‖ < 1) :
    HasSum (fun α : Fin d → ℕ ↦ ∏ i : Fin d, (c i) ^ (α i)) (∏ i : Fin d, (1 - c i)⁻¹) ∧
      Summable (fun α : Fin d → ℕ ↦ ∏ i : Fin d, ‖c i‖ ^ (α i)) := by
  induction d with
  | zero =>
    exact ⟨by change HasSum (fun _ : Fin 0 → ℕ ↦ (1 : ℂ)) 1; simp,
      ⟨1, by change HasSum (fun _ : Fin 0 → ℕ ↦ (1 : ℝ)) 1; simp⟩⟩
  | succ d ih =>
    have h0 := hasSum_geometric_of_norm_lt_one (hc 0)
    have h0r := (hasSum_geometric_of_lt_one (norm_nonneg (c 0)) (hc 0)).summable
    obtain ⟨htail, htailr⟩ := ih (fun i ↦ c i.succ) (fun i ↦ hc i.succ)
    have hprod_r := h0r.mul_of_nonneg htailr (fun _ ↦ pow_nonneg (norm_nonneg _) _)
      (fun _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (norm_nonneg _) _)
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      ⟨fun α ↦ (α 0, fun i ↦ α i.succ), fun p ↦ Fin.cons p.1 p.2,
        fun α ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, fun ⟨_, _⟩ ↦ by ext <;> rfl⟩
    have hsum_norm : Summable (fun p : ℕ × (Fin d → ℕ) ↦
        ‖(c 0) ^ p.1 * ∏ i : Fin d, (c i.succ) ^ (p.2 i)‖) :=
      hprod_r.congr fun p ↦ by simp [norm_pow, norm_prod]
    rw [Fin.prod_univ_succ]
    refine ⟨((Equiv.hasSum_iff e).mpr (h0.mul htail hsum_norm.of_norm)).congr_fun fun α ↦ ?_,
      ((Equiv.summable_iff e).mpr hprod_r).congr fun α ↦ ?_⟩ <;> simp [e, Fin.prod_univ_succ]

/-- The Szegő reproducing kernel vector `k_z ∈ H²_d` for `z ∈ 𝔻^d`, whose Taylor coefficients
are `α ↦ ∏_i (conj(z_i))^(α_i)` and which satisfies `⟪k_z, f⟫_ℂ = evalPolydisk f z`. -/
noncomputable def szegoVec {d : ℕ} (z : Fin d → ℂ) (hz : z ∈ polydiskSet d) : HardyPolydisk d :=
  ⟨fun α ↦ ∏ i : Fin d, (conj (z i)) ^ (α i), memℓp_gen <| by
    have hpow : Summable (fun α : Fin d →₀ ℕ ↦ ‖∏ i : Fin d, (conj (z i)) ^ (α i)‖ ^ (2 : ℝ)) :=
      (HardyMultidisk.summable_norm_monomialEval_sq
        (toMultidiskAmbient_mem_multidisk_iff.mpr hz)).congr fun α ↦ by
        rw [HardyMultidisk.norm_monomialEval, norm_prod, Real.rpow_two]
        congr 1
        refine (Finset.prod_subset (Finset.subset_univ α.support) fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).trans
          (Finset.prod_congr rfl fun i _ ↦ by
            rw [toMultidiskAmbient_apply, norm_pow, Complex.norm_conj])
    simpa using hpow⟩

@[simp]
theorem szegoVec_apply {d : ℕ} (z : Fin d → ℂ) (hz : z ∈ polydiskSet d) (α : Fin d →₀ ℕ) :
    szegoVec z hz α = ∏ i : Fin d, (conj (z i)) ^ (α i) := by rfl

/-- The generating function `g_t(z) = ∏_i (1 - t_i z_i)⁻¹` as a vector in `H²_d` for `t ∈ 𝔻^d`. -/
noncomputable def genFunVec {d : ℕ} (t : Fin d → ℂ) (ht : t ∈ polydiskSet d) : HardyPolydisk d :=
  szegoVec (fun i ↦ conj (t i)) (conj_mem_polydiskSet ht)

theorem genFunVec_def {d : ℕ} (t : Fin d → ℂ) (ht : t ∈ polydiskSet d) :
    genFunVec t ht = szegoVec (fun i ↦ conj (t i)) (conj_mem_polydiskSet ht) := by rfl

/-- Reproducing property of `szegoVec z hz`: `⟪szegoVec z hz, f⟫_ℂ = evalPolydisk f z`. -/
theorem inner_szegoVec_left {d : ℕ} (z : Fin d → ℂ) (hz : z ∈ polydiskSet d)
    (f : HardyPolydisk d) : ⟪szegoVec z hz, f⟫_ℂ = evalPolydisk f z := by
  rw [lp.inner_eq_tsum, evalPolydisk_eq_tsum f hz]
  refine tsum_congr fun α ↦ ?_
  rw [RCLike.inner_apply, szegoVec_apply, map_prod]
  simp only [map_pow, Complex.conj_conj, mul_comm]

/-- Pointwise evaluation of `szegoVec w hw` at `z ∈ 𝔻^d` equals `szegoKernel z w`. -/
theorem evalPolydisk_szegoVec {d : ℕ} (w : Fin d → ℂ) (hw : w ∈ polydiskSet d)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (szegoVec w hw) z = szegoKernel z w := by
  rw [evalPolydisk_eq_tsum _ hz, szegoKernel_apply]
  have hc : ∀ i : Fin d, ‖z i * conj (w i)‖ < 1 := fun i ↦ by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [(mem_polydiskSet_iff.mp hz) i, (mem_polydiskSet_iff.mp hw) i,
      norm_nonneg (z i), norm_nonneg (w i)]
  have hsum := (Equiv.hasSum_iff (Finsupp.equivFunOnFinite (α := Fin d) (M := ℕ))).mpr
    (hasSum_fin_prod_pow_complex (fun i ↦ z i * conj (w i)) hc).1
  rw [← hsum.tsum_eq]
  refine tsum_congr fun α ↦ ?_
  rw [szegoVec_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (mul_pow _ _ _).symm

@[simp]
theorem evalPolydisk_genFunVec {d : ℕ} (t : Fin d → ℂ) (ht : t ∈ polydiskSet d)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (genFunVec t ht) z = ∏ i : Fin d, (1 - t i * z i)⁻¹ := by
  rw [genFunVec_def, evalPolydisk_szegoVec _ _ hz, szegoKernel_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.conj_conj, mul_comm]

theorem norm_sq_szegoVec {d : ℕ} (z : Fin d → ℂ) (hz : z ∈ polydiskSet d) :
    ‖szegoVec z hz‖ ^ 2 = ∏ i : Fin d, (1 - ‖z i‖ ^ 2)⁻¹ := by
  have hinner : ((‖szegoVec z hz‖ ^ 2 : ℝ) : ℂ) = ⟪szegoVec z hz, szegoVec z hz⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [inner_szegoVec_left, evalPolydisk_szegoVec z hz hz, szegoKernel_apply] at hinner
  refine Complex.ofReal_injective (hinner.trans ?_)
  push_cast; exact Finset.prod_congr rfl fun i _ ↦ by rw [← norm_sq_eq_mul_conj]

private theorem fourier_natCast_eq_pow (n : ℕ) (t : UnitAddCircle) :
    fourier (T := (1 : ℝ)) (n : ℤ) t = (fourier (T := (1 : ℝ)) (1 : ℤ) t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private noncomputable def szegoBoundaryCont {d : ℕ} (z : Fin d → ℂ) (hz : z ∈ polydiskSet d) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ⟨fun θ ↦ szegoKernel (toTorusPoint θ) z, by
    rw [szegoKernel_def]
    have hterm : ∀ i : Fin d,
        Continuous (fun θ : UnitAddTorus (Fin d) ↦ (1 - toTorusPoint θ i * conj (z i))⁻¹) :=
      fun i ↦ Continuous.inv₀ (continuous_const.sub
          (((continuous_apply i).comp (continuous_toTorusPoint d)).mul continuous_const))
        fun θ h0 ↦ by
          have hn := congrArg norm (sub_eq_zero.mp h0).symm
          rw [norm_mul, norm_toTorusPoint_apply, one_mul, Complex.norm_conj, norm_one] at hn
          exact absurd hn (ne_of_lt ((mem_polydiskSet_iff.mp hz) i))
    have hprod : ∀ S : Finset (Fin d), Continuous (fun θ : UnitAddTorus (Fin d) ↦
        ∏ i ∈ S, (1 - toTorusPoint θ i * conj (z i))⁻¹) := fun S ↦ by
        classical
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i S hi ih =>
          refine (continuous_mul.comp ((hterm i).prodMk ih)).congr fun θ ↦ ?_
          exact (Finset.prod_insert (f := fun j : Fin d ↦
            (1 - toTorusPoint θ j * conj (z j))⁻¹) hi).symm
    exact hprod Finset.univ⟩

/-- The `L²(𝕋^d)` boundary trace of `szegoVec z hz` agrees a.e. with
`θ ↦ szegoKernel (toTorusPoint θ) z`. -/
theorem coeFn_toTorusL2_szegoVec {d : ℕ} (z : Fin d → ℂ) (hz : z ∈ polydiskSet d) :
    ((toTorusL2 d (szegoVec z hz) : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      fun θ ↦ szegoKernel (toTorusPoint θ) z := by
  have hprob := isProb_volume d
  let termC : (Fin d →₀ ℕ) → C(UnitAddTorus (Fin d), ℂ) := fun α ↦
    szegoVec z hz α • UnitAddTorus.mFourier (d := Fin d) (finsuppToInt α)
  have hnorm_le : ∀ α : Fin d →₀ ℕ, ‖termC α‖ ≤ ∏ i : Fin d, ‖z i‖ ^ (α i) := fun α ↦ by
    rw [ContinuousMap.norm_le _ (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)]
    intro θ
    simp only [termC, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
      szegoVec_apply, norm_prod, norm_pow, Complex.norm_conj]
    have hm : ‖UnitAddTorus.mFourier (d := Fin d) (finsuppToInt α) θ‖ = 1 := by
      change ‖∏ i : Fin d, fourier (T := (1 : ℝ)) (finsuppToInt α i) (θ i)‖ = 1
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ ↦ by rw [fourier_apply, Circle.norm_coe]
    rw [hm, mul_one]
  have hsum_real : Summable (fun α : Fin d →₀ ℕ ↦ ∏ i : Fin d, ‖z i‖ ^ (α i)) :=
    (Equiv.summable_iff (Finsupp.equivFunOnFinite (α := Fin d) (M := ℕ))).mpr
      (hasSum_fin_prod_pow_complex z (mem_polydiskSet_iff.mp hz)).2
  have hhasC : HasSum termC (szegoBoundaryCont z hz) := by
    obtain ⟨v, hv⟩ := Summable.of_norm_bounded hsum_real hnorm_le
    suffices hveq : v = szegoBoundaryCont z hz by rwa [← hveq]
    ext θ
    have heval := hv.map (ContinuousMap.evalCLM ℂ θ) (ContinuousMap.evalCLM ℂ θ).continuous
    have hc : ∀ i : Fin d, ‖toTorusPoint θ i * conj (z i)‖ < 1 := fun i ↦ by
      rw [norm_mul, norm_toTorusPoint_apply, one_mul, Complex.norm_conj]
      exact (mem_polydiskSet_iff.mp hz) i
    have hpt : HasSum (fun α : Fin d →₀ ℕ ↦ termC α θ) (szegoBoundaryCont z hz θ) :=
      ((Equiv.hasSum_iff (Finsupp.equivFunOnFinite (α := Fin d) (M := ℕ))).mpr
        (hasSum_fin_prod_pow_complex (fun i ↦ toTorusPoint θ i * conj (z i)) hc).1).congr_fun
        fun α ↦ by
          simp only [termC, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, szegoVec_apply,
            Function.comp_apply, Finsupp.equivFunOnFinite_apply]
          change (∏ i : Fin d, conj (z i) ^ α i) *
              ∏ i : Fin d, fourier (T := (1 : ℝ)) (finsuppToInt α i) (θ i) =
            ∏ i : Fin d, (toTorusPoint θ i * conj (z i)) ^ α i
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [mul_pow, mul_comm, toTorusPoint_apply, finsuppToInt_apply, fourier_natCast_eq_pow]
    exact heval.unique hpt
  let toLpCLM : C(UnitAddTorus (Fin d), ℂ) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
  have hhasLp1 : HasSum (fun α : Fin d →₀ ℕ ↦
      szegoVec z hz α • mFourierLpVol (d := d) (finsuppToInt α))
      (toLpCLM (szegoBoundaryCont z hz)) :=
    (hhasC.map toLpCLM toLpCLM.continuous).congr_fun fun α ↦ by
      simp only [Function.comp_apply, termC, map_smul]; congr 1; apply MeasureTheory.Lp.ext
      exact (coeFn_mFourierLpVol (finsuppToInt α)).trans
        (ContinuousMap.coeFn_toLp (p := 2) (μ := volume) _).symm
  have hhasLp2 : HasSum (fun α : Fin d →₀ ℕ ↦
      szegoVec z hz α • mFourierLpVol (d := d) (finsuppToInt α)) (toTorusL2 d (szegoVec z hz)) :=
    ((HardyMultidisk.hasSum_monomialVec (szegoVec z hz)).map
      (toTorusL2 d).toLinearMap (toTorusL2 d).continuous).congr_fun fun α ↦
      (toTorusL2_monomialVec α (szegoVec z hz α)).symm
  rw [hhasLp2.unique hhasLp1]
  exact ContinuousMap.coeFn_toLp (E := ℂ) (p := 2)
    (μ := (volume : Measure (UnitAddTorus (Fin d)))) (szegoBoundaryCont z hz)

/-- For a linear isometry `V` on a complex Hilbert space, the orthogonal projection onto `range V`
equals `V ∘ V*`. -/
theorem starProjection_range_of_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (V : E →L[ℂ] E) (hV : Isometry V)
    [(LinearMap.range V.toLinearMap).HasOrthogonalProjection] :
    (LinearMap.range V.toLinearMap).starProjection = V ∘L ContinuousLinearMap.adjoint V := by
  ext x
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨ContinuousLinearMap.adjoint V x, rfl⟩ ?_
  rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
  have hVu : ContinuousLinearMap.adjoint V (V u) = u := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : E →L[ℂ] E ↦ T u)
      ((ContinuousLinearMap.isometry_iff_adjoint_comp_self V).mp hV)
  simp only [ContinuousLinearMap.coe_coe, inner_sub_right, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left V _ (V u), hVu,
    ContinuousLinearMap.adjoint_inner_right, sub_self]

theorem starProjection_blaschkeSubspace_eq {d : ℕ} (P : AdmissiblePoly d) :
    (blaschkeSubspace P).starProjection =
      blaschkeMulOp P ∘L ContinuousLinearMap.adjoint (blaschkeMulOp P) := by
  have hsub : blaschkeSubspace P = LinearMap.range (blaschkeMulOp P).toLinearMap := by
    ext f; simp [mem_blaschkeSubspace_iff]
  have : (LinearMap.range (blaschkeMulOp P).toLinearMap).HasOrthogonalProjection :=
    hsub ▸ inferInstance
  rw [starProjection_congr hsub]
  exact starProjection_range_of_isometry (blaschkeMulOp P) (blaschkeMulOp_isometry P)

/-- Reproducing integral formula for `f ∈ H²_d` via the Szegő kernel. -/
theorem evalPolydisk_eq_integral_szegoKernel {d : ℕ} (f : HardyPolydisk d)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk f z =
      ∫ θ : UnitAddTorus (Fin d),
        szegoKernel z (toTorusPoint θ) *
          ((toTorusL2 d f : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) θ ∂volume := by
  rw [← inner_szegoVec_left z hz f, ← inner_toTorusL2, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toTorusL2_szegoVec z hz] with θ hθ
  rw [RCLike.inner_apply, hθ, conj_szegoKernel, mul_comm]

/-- Integral kernel representation for orthogonal projection onto `(P*/P) H²_d`. -/
theorem evalPolydisk_starProjection_blaschkeSubspace {d : ℕ} (P : AdmissiblePoly d)
    (f : HardyPolydisk d) {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk ((blaschkeSubspace P).starProjection f) z =
      ∫ θ : UnitAddTorus (Fin d),
        blaschkeFun P z * szegoKernel z (toTorusPoint θ) *
          conj (blaschkeFun P (toTorusPoint θ)) *
          ((toTorusL2 d f : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) θ ∂volume := by
  rw [starProjection_blaschkeSubspace_eq, ContinuousLinearMap.comp_apply,
    evalPolydisk_blaschkeMulOp P _ hz, ← inner_szegoVec_left z hz,
    ContinuousLinearMap.adjoint_inner_right, ← inner_toTorusL2, toTorusL2_blaschkeMulOp,
    MeasureTheory.L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (contToLinfty (blaschkeBoundary P))
      (toTorusL2 d (szegoVec z hz)), contToLinfty_ae (blaschkeBoundary P),
    coeFn_toTorusL2_szegoVec z hz] with θ h1 h2 h3
  rw [RCLike.inner_apply, h1, smul_eq_mul, h2, h3, blaschkeBoundary_apply, map_mul,
    conj_szegoKernel]; ring

/-- Integral kernel representation for orthogonal projection onto `H²_d ⊖ (P*/P) H²_d`. -/
theorem evalPolydisk_starProjection_blaschkeSubspace_orthogonal {d : ℕ} (P : AdmissiblePoly d)
    (f : HardyPolydisk d) {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection f) z =
      ∫ θ : UnitAddTorus (Fin d),
        blaschkeProjKernel P z (toTorusPoint θ) *
          ((toTorusL2 d f : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) θ ∂volume := by
  rw [Submodule.starProjection_orthogonal_val, evalPolydisk_sub,
    evalPolydisk_eq_integral_szegoKernel f hz,
    evalPolydisk_starProjection_blaschkeSubspace P f hz]
  have hint1 : Integrable (fun θ : UnitAddTorus (Fin d) ↦ szegoKernel z (toTorusPoint θ) *
      ((toTorusL2 d f : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) θ) volume :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (toTorusL2 d (szegoVec z hz))
      (toTorusL2 d f)).congr <| by
      filter_upwards [coeFn_toTorusL2_szegoVec z hz] with θ hθ
      rw [RCLike.inner_apply, hθ, conj_szegoKernel, mul_comm]
  have hint2 : Integrable (fun θ : UnitAddTorus (Fin d) ↦
      blaschkeFun P z * szegoKernel z (toTorusPoint θ) *
        conj (blaschkeFun P (toTorusPoint θ)) *
        ((toTorusL2 d f : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) θ) volume := by
    have hmul_ae : ((toTorusL2 d (blaschkeMulOp P (szegoVec z hz)) : Lp ℂ 2 volume) :
        UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] fun θ ↦ contToLinfty (blaschkeBoundary P) θ •
        ((toTorusL2 d (szegoVec z hz) : Lp ℂ 2 volume) : UnitAddTorus (Fin d) → ℂ) θ := by
      rw [toTorusL2_blaschkeMulOp]; exact MeasureTheory.Lp.multiplicationOperator_ae _ _
    refine ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
      (toTorusL2 d (blaschkeMulOp P (szegoVec z hz))) (toTorusL2 d f)).const_mul
      (blaschkeFun P z)).congr ?_
    filter_upwards [hmul_ae, contToLinfty_ae (blaschkeBoundary P),
      coeFn_toTorusL2_szegoVec z hz] with θ h1 h2 h3
    rw [RCLike.inner_apply, h1, smul_eq_mul, h2, h3, blaschkeBoundary_apply, map_mul,
      conj_szegoKernel]; ring
  rw [← integral_sub hint1 hint2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
    dsimp only; rw [blaschkeProjKernel_apply]; ring)

/-- Exact projection of the generating function `g_t(z) = ∏_i (1 - t_i z_i)⁻¹` onto
`H²_d ⊖ (P*/P) H²_d`: equals `g_t(z) * (1 - B_P(z) conj(B_P(conj(t))))`. -/
theorem evalPolydisk_starProjection_blaschkeSubspace_orthogonal_genFun {d : ℕ}
    (P : AdmissiblePoly d) {t z : Fin d → ℂ} (ht : t ∈ polydiskSet d) (hz : z ∈ polydiskSet d) :
    evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection (genFunVec t ht)) z =
      (∏ i : Fin d, (1 - t i * z i)⁻¹) *
        (1 - blaschkeFun P z * conj (blaschkeFun P (fun i ↦ conj (t i)))) := by
  have hprojB : evalPolydisk ((blaschkeSubspace P).starProjection (genFunVec t ht)) z =
      blaschkeFun P z * conj (blaschkeFun P (fun i ↦ conj (t i))) *
        (∏ i : Fin d, (1 - t i * z i)⁻¹) := by
    rw [starProjection_blaschkeSubspace_eq, ContinuousLinearMap.comp_apply,
      evalPolydisk_blaschkeMulOp P _ hz, ← inner_szegoVec_left z hz,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, genFunVec_def,
      inner_szegoVec_left _ (conj_mem_polydiskSet ht),
      evalPolydisk_blaschkeMulOp P _ (conj_mem_polydiskSet ht),
      evalPolydisk_szegoVec z hz (conj_mem_polydiskSet ht), map_mul, conj_szegoKernel,
      szegoKernel_apply]
    have hprod : (∏ i : Fin d, (1 - z i * conj (conj (t i)))⁻¹) =
        ∏ i : Fin d, (1 - t i * z i)⁻¹ :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Complex.conj_conj, mul_comm]
    rw [hprod]; ring
  rw [Submodule.starProjection_orthogonal_val, evalPolydisk_sub, evalPolydisk_genFunVec t ht hz,
    hprojB]; ring

/-! ### Section 2: Degree-`(1, 1)` 2D Maple example -/

/-- The general 2D polynomial `P(z₁, z₂) = 1 - conj(a) z₁ - conj(b) z₂ + conj(c) z₁ z₂`. -/
noncomputable def degOneOnePoly (a b c : ℂ) : MvPolynomial (Fin 2) ℂ :=
  1 - MvPolynomial.C (conj a) * MvPolynomial.X 0 - MvPolynomial.C (conj b) * MvPolynomial.X 1 +
    MvPolynomial.C (conj c) * MvPolynomial.X 0 * MvPolynomial.X 1

theorem degOneOnePoly_def (a b c : ℂ) :
    degOneOnePoly a b c =
      1 - MvPolynomial.C (conj a) * MvPolynomial.X 0 -
        MvPolynomial.C (conj b) * MvPolynomial.X 1 +
        MvPolynomial.C (conj c) * MvPolynomial.X 0 * MvPolynomial.X 1 := by rfl

@[simp]
theorem eval_degOneOnePoly (a b c z₁ w : ℂ) :
    MvPolynomial.eval ![z₁, w] (degOneOnePoly a b c) =
      1 - conj a * z₁ - conj b * w + conj c * z₁ * w := by simp [degOneOnePoly]

theorem eval_recipPoly_degOneOnePoly (a b c z₁ w : ℂ)
    (hdeg : ∀ i : Fin 2, polyMultiDeg (degOneOnePoly a b c) i = 1) :
    MvPolynomial.eval ![z₁, w] (recipPoly (degOneOnePoly a b c)) =
      z₁ * w - a * w - b * z₁ + c := by
  have hpoly : recipPoly (degOneOnePoly a b c) =
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 1 -
        MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C c := by
    refine mvPolynomial_eq_of_eval_distinguishedBoundary fun z hz ↦ ?_
    rw [recipPoly_eval_on_distinguishedBoundary _ hz, Fin.prod_univ_two, hdeg 0, hdeg 1,
      pow_one, pow_one]
    have hz0 : z 0 * conj (z 0) = 1 := by
      rw [← norm_sq_eq_mul_conj, (mem_distinguishedBoundary_iff.mp hz) 0]; norm_num
    have hz1 : z 1 * conj (z 1) = 1 := by
      rw [← norm_sq_eq_mul_conj, (mem_distinguishedBoundary_iff.mp hz) 1]; norm_num
    simp only [degOneOnePoly, map_add, map_sub, map_one, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Complex.conj_conj]
    linear_combination (-a * z 1) * hz0 + (-b * z 0) * hz1 +
      (c * z 0 * conj (z 0)) * hz1 + c * hz0
  rw [hpoly]; simp

/-- The literal two-term rational fraction formula for the degree-`(1, 1)` generating-function
projection onto `(B H²_2)ᗮ`. -/
noncomputable def mapleProjFormula (a b c t₁ t₂ z₁ w : ℂ) : ℂ :=
  -(conj c * b * z₁ ^ 2 + z₁ * (‖a‖ : ℂ) ^ 2 - z₁ * (‖b‖ : ℂ) ^ 2 - z₁ * (‖c‖ : ℂ) ^ 2 -
        conj a * z₁ ^ 2 + conj b * c - a + z₁) /
      ((t₁ * z₁ - 1) * (b * t₂ * z₁ - c * t₂ + a - z₁) *
        (-z₁ * w * conj c + z₁ * conj a + w * conj b - 1)) +
    ((a * w + b * z₁ - w * z₁ - c) *
        (-conj a * c * t₂ ^ 2 + t₂ * (‖a‖ : ℂ) ^ 2 - t₂ * (‖b‖ : ℂ) ^ 2 + t₂ * (‖c‖ : ℂ) ^ 2 +
          b * t₂ ^ 2 - conj c * a + conj b - t₂)) /
      ((w * t₂ - 1) * (-c * t₁ * t₂ + a * t₁ + b * t₂ - 1) *
        (-z₁ * w * conj c + z₁ * conj a + w * conj b - 1) *
        (b * t₂ * z₁ - c * t₂ + a - z₁))

/-- The quadratic numerator in `z₁` of `φ₁(z₁)` in the `P * proj = φ₁(z₁) + φ₂(w)` identity. -/
noncomputable def maplePhi1Num (a b c t₁ t₂ z₁ : ℂ) : ℂ :=
  (b * t₂ - 1) * (-conj a * c * t₁ * t₂ + (‖a‖ : ℂ) ^ 2 * t₁ - (‖b‖ : ℂ) ^ 2 * t₁ +
      b * t₁ * t₂ + conj c * b - conj a) * z₁ ^ 2 +
    (conj a * c ^ 2 * t₁ * t₂ ^ 2 + conj a * b * c * t₂ ^ 2 -
        2 * (‖a‖ : ℂ) ^ 2 * c * t₁ * t₂ + 2 * (‖b‖ : ℂ) ^ 2 * c * t₁ * t₂ -
        b * c * t₁ * t₂ ^ 2 - 2 * (‖c‖ : ℂ) ^ 2 * b * t₂ + (‖a‖ : ℂ) ^ 2 * a * t₁ -
        (‖b‖ : ℂ) ^ 2 * a * t₁ - b ^ 2 * t₂ ^ 2 + conj c * a * b - conj b * c * t₁ +
        (‖c‖ : ℂ) ^ 2 - (‖a‖ : ℂ) ^ 2 + a * t₁ + 2 * b * t₂ - 1) * z₁ +
    (-conj a * c ^ 2 * t₂ ^ 2 - conj b * c ^ 2 * t₁ * t₂ + conj b * a * c * t₁ +
      (‖c‖ : ℂ) ^ 2 * c * t₂ + (‖a‖ : ℂ) ^ 2 * c * t₂ + a * c * t₁ * t₂ + b * c * t₂ ^ 2 -
      a * (‖c‖ : ℂ) ^ 2 - a ^ 2 * t₁ - a * b * t₂ - c * t₂ + a)

/-- The literal rational expression for `φ₁(z₁)` in the `P * proj = φ₁(z₁) + φ₂(w)` identity. -/
noncomputable def maplePhi1 (a b c t₁ t₂ z₁ : ℂ) : ℂ :=
  maplePhi1Num a b c t₁ t₂ z₁ /
    ((b * t₂ * z₁ - c * t₂ + a - z₁) * (t₁ * z₁ - 1) * (-c * t₁ * t₂ + a * t₁ + b * t₂ - 1))

/-- The globally well-defined reduced form of `φ₁(z₁)` on `𝔻` after cancelling the removable
factor `b * t₂ * z₁ - c * t₂ + a - z₁`. -/
noncomputable def maplePhi1Reduced (a b c t₁ t₂ z₁ : ℂ) : ℂ :=
  ((1 - conj a * z₁) * (1 - a * t₁ - b * t₂ + c * t₁ * t₂) -
      (c - b * z₁) * (t₁ * t₂ - conj a * t₂ - conj b * t₁ + conj c)) /
    ((1 - t₁ * z₁) * (1 - a * t₁ - b * t₂ + c * t₁ * t₂))

/-- The rational expression for `φ₂(w)` in the `P * proj = φ₁(z₁) + φ₂(w)` identity. -/
noncomputable def maplePhi2 (a b c t₁ t₂ w : ℂ) : ℂ :=
  -(w * (-conj a * c * t₂ ^ 2 + t₂ * (‖c‖ : ℂ) ^ 2 + t₂ * (‖a‖ : ℂ) ^ 2 - t₂ * (‖b‖ : ℂ) ^ 2 +
        b * t₂ ^ 2 - conj c * a + conj b - t₂)) /
    ((w * t₂ - 1) * (-c * t₁ * t₂ + a * t₁ + b * t₂ - 1))

theorem maplePhi1Num_eq_factor (a b c t₁ t₂ z₁ : ℂ) :
    maplePhi1Num a b c t₁ t₂ z₁ =
      (b * t₂ * z₁ - c * t₂ + a - z₁) *
        ((1 - conj a * z₁) * (1 - a * t₁ - b * t₂ + c * t₁ * t₂) -
          (c - b * z₁) * (t₁ * t₂ - conj a * t₂ - conj b * t₁ + conj c)) := by
  simp only [maplePhi1Num, norm_sq_eq_mul_conj]; ring

theorem maplePhi1_eq_maplePhi1Reduced (a b c t₁ t₂ z₁ : ℂ)
    (hrem : b * t₂ * z₁ - c * t₂ + a - z₁ ≠ 0) :
    maplePhi1 a b c t₁ t₂ z₁ = maplePhi1Reduced a b c t₁ t₂ z₁ := by
  rw [maplePhi1, maplePhi1Num_eq_factor, maplePhi1Reduced,
    show (b * t₂ * z₁ - c * t₂ + a - z₁) * (t₁ * z₁ - 1) * (-c * t₁ * t₂ + a * t₁ + b * t₂ - 1) =
        (b * t₂ * z₁ - c * t₂ + a - z₁) * ((1 - t₁ * z₁) * (1 - a * t₁ - b * t₂ + c * t₁ * t₂))
      by ring, mul_div_mul_left _ _ hrem]

private theorem degOneOne_denom_ne_zero {a b c t₁ t₂ z₁ w : ℂ} (P : AdmissiblePoly 2)
    (hP : P.poly = degOneOnePoly a b c)
    (ht : ![t₁, t₂] ∈ polydiskSet 2) (hz : ![z₁, w] ∈ polydiskSet 2) :
    (1 - t₁ * z₁ ≠ 0) ∧ (1 - t₂ * w ≠ 0) ∧
      (1 - conj a * z₁ - conj b * w + conj c * z₁ * w ≠ 0) ∧
      (1 - a * t₁ - b * t₂ + c * t₁ * t₂ ≠ 0) := by
  have ht1 : ‖t₁‖ < 1 := by simpa using (mem_polydiskSet_iff.mp ht) 0
  have ht2 : ‖t₂‖ < 1 := by simpa using (mem_polydiskSet_iff.mp ht) 1
  have hz1 : ‖z₁‖ < 1 := by simpa using (mem_polydiskSet_iff.mp hz) 0
  have hw : ‖w‖ < 1 := by simpa using (mem_polydiskSet_iff.mp hz) 1
  refine ⟨by simpa using one_sub_conj_mul_ne_zero (a := conj t₁) (by simpa using ht1) hz1.le,
    by simpa using one_sub_conj_mul_ne_zero (a := conj t₂) (by simpa using ht2) hw.le,
    by have := P.no_zero_polydisk ![z₁, w] hz; rwa [hP, eval_degOneOnePoly] at this, ?_⟩
  have htbar : ![conj t₁, conj t₂] ∈ polydiskSet 2 :=
    mem_polydiskSet_iff.mpr fun i ↦ by fin_cases i <;> simp [ht1, ht2]
  have hne := P.no_zero_polydisk ![conj t₁, conj t₂] htbar
  rw [hP, eval_degOneOnePoly] at hne
  simpa only [map_add, map_sub, map_one, map_mul, Complex.conj_conj] using
    conj_ne_zero_of_ne_zero hne

/-- Exact projection of `g(z₁, w) = 1/((1 - t₁ z₁)(1 - t₂ w))` onto `(B H²_2)ᗮ` for a
degree-`(1, 1)` admissible polynomial `P(z₁, w) = 1 - conj(a) z₁ - conj(b) w + conj(c) z₁ w`. -/
theorem evalPolydisk_degOneOne_proj_exact {a b c t₁ t₂ z₁ w : ℂ} (P : AdmissiblePoly 2)
    (hP : P.poly = degOneOnePoly a b c) (hdeg : ∀ i : Fin 2, polyMultiDeg P.poly i = 1)
    (ht : ![t₁, t₂] ∈ polydiskSet 2) (hz : ![z₁, w] ∈ polydiskSet 2) :
    evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection (genFunVec ![t₁, t₂] ht)) ![z₁, w] =
      ((1 - t₁ * z₁) * (1 - t₂ * w))⁻¹ *
        (1 - ((z₁ * w - a * w - b * z₁ + c) / (1 - conj a * z₁ - conj b * w + conj c * z₁ * w)) *
          ((t₁ * t₂ - conj a * t₂ - conj b * t₁ + conj c) /
            (1 - a * t₁ - b * t₂ + c * t₁ * t₂))) := by
  rw [evalPolydisk_starProjection_blaschkeSubspace_orthogonal_genFun P ht hz]
  have hprod : (∏ i : Fin 2, (1 - (![t₁, t₂] : Fin 2 → ℂ) i * (![z₁, w] : Fin 2 → ℂ) i)⁻¹) =
      ((1 - t₁ * z₁) * (1 - t₂ * w))⁻¹ := by rw [Fin.prod_univ_two, mul_inv]; simp
  have hB1 : blaschkeFun P ![z₁, w] =
      (z₁ * w - a * w - b * z₁ + c) / (1 - conj a * z₁ - conj b * w + conj c * z₁ * w) := by
    rw [blaschkeFun_def, hP, eval_degOneOnePoly,
      eval_recipPoly_degOneOnePoly a b c z₁ w (hP ▸ hdeg)]
  have hB2 : conj (blaschkeFun P (fun i : Fin 2 ↦ conj ((![t₁, t₂] : Fin 2 → ℂ) i))) =
      (t₁ * t₂ - conj a * t₂ - conj b * t₁ + conj c) / (1 - a * t₁ - b * t₂ + c * t₁ * t₂) := by
    rw [show (fun i : Fin 2 ↦ conj ((![t₁, t₂] : Fin 2 → ℂ) i)) = ![conj t₁, conj t₂] from
        funext fun i ↦ by fin_cases i <;> simp,
      blaschkeFun_def, hP, eval_degOneOnePoly,
      eval_recipPoly_degOneOnePoly a b c (conj t₁) (conj t₂) (hP ▸ hdeg)]
    simp only [map_div₀, map_add, map_sub, map_one, map_mul, Complex.conj_conj]
  rw [hprod, hB1, hB2]

private theorem degOneOne_proj_mul_base_denom {a b c t₁ t₂ z₁ w : ℂ} (P : AdmissiblePoly 2)
    (hP : P.poly = degOneOnePoly a b c) (hdeg : ∀ i : Fin 2, polyMultiDeg P.poly i = 1)
    (ht : ![t₁, t₂] ∈ polydiskSet 2) (hz : ![z₁, w] ∈ polydiskSet 2) :
    ((1 - t₁ * z₁) * (1 - t₂ * w) * (1 - conj a * z₁ - conj b * w + conj c * z₁ * w) *
        (1 - a * t₁ - b * t₂ + c * t₁ * t₂)) *
      evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection (genFunVec ![t₁, t₂] ht)) ![z₁, w] =
      (1 - conj a * z₁ - conj b * w + conj c * z₁ * w) * (1 - a * t₁ - b * t₂ + c * t₁ * t₂) -
        (z₁ * w - a * w - b * z₁ + c) * (t₁ * t₂ - conj a * t₂ - conj b * t₁ + conj c) := by
  rw [evalPolydisk_degOneOne_proj_exact P hP hdeg ht hz]
  obtain ⟨h1, h2, h3, h4⟩ := degOneOne_denom_ne_zero P hP ht hz
  rw [← div_eq_inv_mul,
    mul_div_cancel_factor _ _ _ ((1 - conj a * z₁ - conj b * w + conj c * z₁ * w) *
      (1 - a * t₁ - b * t₂ + c * t₁ * t₂)) (mul_ne_zero h1 h2) (by ring),
    mul_sub, mul_one, div_mul_div_comm,
    mul_div_cancel_factor _ _ _ 1 (mul_ne_zero h3 h4) (by ring), one_mul]

/-- Cleared-denominator equivalence between the exact projection of `g` and the two-term rational
formula, valid globally on all of `𝔻²` (including along `b * t₂ * z₁ - c * t₂ + a - z₁ = 0`). -/
theorem evalPolydisk_degOneOne_proj_cleared_denom {a b c t₁ t₂ z₁ w : ℂ} (P : AdmissiblePoly 2)
    (hP : P.poly = degOneOnePoly a b c) (hdeg : ∀ i : Fin 2, polyMultiDeg P.poly i = 1)
    (ht : ![t₁, t₂] ∈ polydiskSet 2) (hz : ![z₁, w] ∈ polydiskSet 2) :
    ((t₁ * z₁ - 1) * (w * t₂ - 1) * (-c * t₁ * t₂ + a * t₁ + b * t₂ - 1) *
        (-z₁ * w * conj c + z₁ * conj a + w * conj b - 1) * (b * t₂ * z₁ - c * t₂ + a - z₁)) *
      evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection (genFunVec ![t₁, t₂] ht)) ![z₁, w] =
      -((conj c * b * z₁ ^ 2 + z₁ * (‖a‖ : ℂ) ^ 2 - z₁ * (‖b‖ : ℂ) ^ 2 - z₁ * (‖c‖ : ℂ) ^ 2 -
            conj a * z₁ ^ 2 + conj b * c - a + z₁) *
          ((w * t₂ - 1) * (-c * t₁ * t₂ + a * t₁ + b * t₂ - 1))) +
        ((a * w + b * z₁ - w * z₁ - c) *
          (-conj a * c * t₂ ^ 2 + t₂ * (‖a‖ : ℂ) ^ 2 - t₂ * (‖b‖ : ℂ) ^ 2 + t₂ * (‖c‖ : ℂ) ^ 2 +
            b * t₂ ^ 2 - conj c * a + conj b - t₂)) * (t₁ * z₁ - 1) := by
  have hfac : (t₁ * z₁ - 1) * (w * t₂ - 1) * (-c * t₁ * t₂ + a * t₁ + b * t₂ - 1) *
      (-z₁ * w * conj c + z₁ * conj a + w * conj b - 1) * (b * t₂ * z₁ - c * t₂ + a - z₁) =
      (b * t₂ * z₁ - c * t₂ + a - z₁) *
        ((1 - t₁ * z₁) * (1 - t₂ * w) * (1 - conj a * z₁ - conj b * w + conj c * z₁ * w) *
          (1 - a * t₁ - b * t₂ + c * t₁ * t₂)) := by ring
  rw [hfac, mul_assoc, degOneOne_proj_mul_base_denom P hP hdeg ht hz]
  simp only [norm_sq_eq_mul_conj]; ring

/-- Literal rational-fraction formula for `proj(g, (B H²_2)ᗮ)` on the complement of the removable
locus `b * t₂ * z₁ - c * t₂ + a - z₁ = 0`. -/
theorem evalPolydisk_degOneOne_proj_maple {a b c t₁ t₂ z₁ w : ℂ} (P : AdmissiblePoly 2)
    (hP : P.poly = degOneOnePoly a b c) (hdeg : ∀ i : Fin 2, polyMultiDeg P.poly i = 1)
    (ht : ![t₁, t₂] ∈ polydiskSet 2) (hz : ![z₁, w] ∈ polydiskSet 2)
    (hrem : b * t₂ * z₁ - c * t₂ + a - z₁ ≠ 0) :
    evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection (genFunVec ![t₁, t₂] ht)) ![z₁, w] =
      mapleProjFormula a b c t₁ t₂ z₁ w := by
  obtain ⟨h1, h2, h3, h4⟩ := degOneOne_denom_ne_zero P hP ht hz
  have h1' : t₁ * z₁ - 1 ≠ 0 := fun h ↦ h1 (by linear_combination -h)
  have h2' : w * t₂ - 1 ≠ 0 := fun h ↦ h2 (by linear_combination -h)
  have h3' : -z₁ * w * conj c + z₁ * conj a + w * conj b - 1 ≠ 0 :=
    fun h ↦ h3 (by linear_combination -h)
  have h4' : -c * t₁ * t₂ + a * t₁ + b * t₂ - 1 ≠ 0 := fun h ↦ h4 (by linear_combination -h)
  apply mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1' h2') h4') h3') hrem)
  rw [evalPolydisk_degOneOne_proj_cleared_denom P hP hdeg ht hz, mapleProjFormula, mul_add,
    mul_div_cancel_factor _ _ _ ((w * t₂ - 1) * (-c * t₁ * t₂ + a * t₁ + b * t₂ - 1))
      (mul_ne_zero (mul_ne_zero h1' hrem) h3') (by ring),
    mul_div_cancel_factor _ _ _ (t₁ * z₁ - 1)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h2' h4') h3') hrem) (by ring)]
  ring

/-- Global decomposition `P(z₁, w) * proj(g, (B H²_2)ᗮ)(z₁, w) = φ₁_reduced(z₁) + φ₂(w)` on all
of `𝔻²`. -/
theorem evalPolydisk_degOneOne_mul_proj_eq_phi1_add_phi2_reduced {a b c t₁ t₂ z₁ w : ℂ}
    (P : AdmissiblePoly 2) (hP : P.poly = degOneOnePoly a b c)
    (hdeg : ∀ i : Fin 2, polyMultiDeg P.poly i = 1)
    (ht : ![t₁, t₂] ∈ polydiskSet 2) (hz : ![z₁, w] ∈ polydiskSet 2) :
    MvPolynomial.eval ![z₁, w] P.poly *
      evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection (genFunVec ![t₁, t₂] ht)) ![z₁, w] =
      maplePhi1Reduced a b c t₁ t₂ z₁ + maplePhi2 a b c t₁ t₂ w := by
  obtain ⟨h1, h2, _, h4⟩ := degOneOne_denom_ne_zero P hP ht hz
  have h2' : w * t₂ - 1 ≠ 0 := fun h ↦ h2 (by linear_combination -h)
  have h4' : -c * t₁ * t₂ + a * t₁ + b * t₂ - 1 ≠ 0 := fun h ↦ h4 (by linear_combination -h)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h1 h2) h4)
  have hL : ((1 - t₁ * z₁) * (1 - t₂ * w) * (1 - a * t₁ - b * t₂ + c * t₁ * t₂)) *
      (MvPolynomial.eval ![z₁, w] P.poly *
        evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection (genFunVec ![t₁, t₂] ht)) ![z₁, w]) =
      (1 - conj a * z₁ - conj b * w + conj c * z₁ * w) * (1 - a * t₁ - b * t₂ + c * t₁ * t₂) -
        (z₁ * w - a * w - b * z₁ + c) * (t₁ * t₂ - conj a * t₂ - conj b * t₁ + conj c) := by
    rw [hP, eval_degOneOnePoly]
    calc _ = ((1 - t₁ * z₁) * (1 - t₂ * w) * (1 - conj a * z₁ - conj b * w + conj c * z₁ * w) *
          (1 - a * t₁ - b * t₂ + c * t₁ * t₂)) *
          evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection (genFunVec ![t₁, t₂] ht)) ![z₁, w] :=
            by ring
      _ = _ := degOneOne_proj_mul_base_denom P hP hdeg ht hz
  have hR : ((1 - t₁ * z₁) * (1 - t₂ * w) * (1 - a * t₁ - b * t₂ + c * t₁ * t₂)) *
      (maplePhi1Reduced a b c t₁ t₂ z₁ + maplePhi2 a b c t₁ t₂ w) =
      (1 - t₂ * w) * ((1 - conj a * z₁) * (1 - a * t₁ - b * t₂ + c * t₁ * t₂) -
          (c - b * z₁) * (t₁ * t₂ - conj a * t₂ - conj b * t₁ + conj c)) +
        (1 - t₁ * z₁) * (-(w * (-conj a * c * t₂ ^ 2 + t₂ * (‖c‖ : ℂ) ^ 2 + t₂ * (‖a‖ : ℂ) ^ 2 -
          t₂ * (‖b‖ : ℂ) ^ 2 + b * t₂ ^ 2 - conj c * a + conj b - t₂))) := by
    rw [mul_add, maplePhi1Reduced, maplePhi2,
      mul_div_cancel_factor _ _ _ (1 - t₂ * w) (mul_ne_zero h1 h4) (by ring),
      mul_div_cancel_factor _ _ _ (1 - t₁ * z₁) (mul_ne_zero h2' h4') (by ring)]
  rw [hL, hR]; simp only [norm_sq_eq_mul_conj]; ring

/-- Literal decomposition `P(z₁, w) * proj(g, (B H²_2)ᗮ)(z₁, w) = φ₁(z₁) + φ₂(w)` on the
complement of `b * t₂ * z₁ - c * t₂ + a - z₁ = 0`. -/
theorem evalPolydisk_degOneOne_mul_proj_eq_phi1_add_phi2 {a b c t₁ t₂ z₁ w : ℂ}
    (P : AdmissiblePoly 2) (hP : P.poly = degOneOnePoly a b c)
    (hdeg : ∀ i : Fin 2, polyMultiDeg P.poly i = 1)
    (ht : ![t₁, t₂] ∈ polydiskSet 2) (hz : ![z₁, w] ∈ polydiskSet 2)
    (hrem : b * t₂ * z₁ - c * t₂ + a - z₁ ≠ 0) :
    MvPolynomial.eval ![z₁, w] P.poly *
      evalPolydisk ((blaschkeSubspace P)ᗮ.starProjection (genFunVec ![t₁, t₂] ht)) ![z₁, w] =
      maplePhi1 a b c t₁ t₂ z₁ + maplePhi2 a b c t₁ t₂ w := by
  rw [maplePhi1_eq_maplePhi1Reduced a b c t₁ t₂ z₁ hrem]
  exact evalPolydisk_degOneOne_mul_proj_eq_phi1_add_phi2_reduced P hP hdeg ht hz

end Papers.arxiv_2603_07258
