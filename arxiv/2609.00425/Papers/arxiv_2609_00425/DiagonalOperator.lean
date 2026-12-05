module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, "Individual and Uniform
   Eventual Positivity of Self-Adjoint Semigroups", arXiv:2609.00425,
   https://arxiv.org/abs/2609.00425. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00425.Definitions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert

/-!
# Diagonal Operator $D$, Semigroup $(\mathrm{e}^{-t D})_{t \ge 0}$, and Shared Helpers

This module formalizes shared operator, semigroup, and $\ell^2(\mathbb{Z})$ coordinate helper
lemmas, together with the diagonal operator $D$ and the contraction semigroup
$S_{-D}(t) = \mathrm{e}^{-t D}$ from Alexander Dobrick's preprint *Individual and Uniform Eventual
Positivity of Self-Adjoint Semigroups* (`arXiv:2609.00425`).

## Main declarations

- Shared operator and semigroup helpers: `linearPMap_congr_apply`, `isCompactOperator_rankOneOp`,
  `isCompactOperator_finset_sum_rankOneOp`, `isSelfAdjoint_of_isFormalAdjoint_of_surjective`,
  `hasCompactResolvent_vadd_of_isMDissipative`, `isSelfAdjointSemigroup_of_isSelfAdjoint_generator`,
  `exists_realOperator_eq_exp_smul`.
- Shared $\ell^2(\mathbb{Z})$ and even/odd projection helpers: `summable_int_iff_pnat`,
  `lp2_norm_sq_eq_tsum`, `lp2_summable_sq`, `lp2_inner_eq_tsum`, `lp2_summable_mul`,
  `reflectL2Z`, `evenPart`, `starProjection_Heven_eq`, `starProjection_Hodd_eq`,
  `isReducing_Hodd_of_Heven`, `pnatSuccEquiv`.
- Diagonal operator $D$ and multiplication semigroup $S_{-D}$: `dWeight`, `dSeq`, `S_negD`,
  `S_negD_apply_apply`, `S_negD_realOperator_apply_of_nonneg`, `S_negD_isPositiveOp`,
  `S_negD_isSelfAdjointSemigroup`, `S_negD_hasGrowthBound`, `S_negD_isMDissipative_generator`,
  `S_negD_resolvent_apply_apply`, `D_op`, `neg_D_op_eq_generator`, `mem_D_op_domain_iff`,
  `mem_D_op_domain_iff_summable`, `D_op_apply_apply`, `D_op_e`, `D_op_p`, `D_op_q`,
  `isSelfAdjoint_neg_D_op`, `isSelfAdjoint_D_op`, `norm_sq_le_inner_D_op`, `D_op_inner_nonneg`,
  `hasCompactResolvent_D_op`, `isReducing_D_op_Heven`, `isReducing_D_op_Hodd`,
  `lemma_properties_of_d`.

## Source correspondence

- Section 2 (`final.tex`, lines 221–250):
  `dWeight`, `D_op`, `lemma_properties_of_d`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory TauCeti.Semigroups
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2609_00425

/-! ### 1. General Operator, Semigroup, and Index Helpers -/

section Helpers

/-- Evaluate equal `LinearPMap`s at equal underlying vectors in their respective domains. -/
theorem linearPMap_congr_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A B : H →ₗ.[ℝ] H} (h : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h
  rfl

/-- Every rank-one bounded linear operator is compact. -/
theorem isCompactOperator_rankOneOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v w : H) : IsCompactOperator (rankOneOp v w) := by
  rw [rankOneOp_def, InnerProductSpace.rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ w)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ v)

/-- A finite sum of compact continuous linear operators is compact. -/
theorem isCompactOperator_finset_sum_rankOneOp {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : Finset ι) (c : ι → H →L[ℝ] H)
    (hc : ∀ i, IsCompactOperator (c i)) : IsCompactOperator (⇑(∑ i ∈ s, c i)) := by
  classical
  have hcoe : (⇑(∑ i ∈ s, c i) : H → H) = ∑ i ∈ s, ⇑(c i) := by
    ext x
    simp
  rw [hcoe]
  refine Finset.induction_on s ?_ fun i s' hi ih ↦ ?_
  · simp only [Finset.sum_empty]
    exact isCompactOperator_zero
  · rw [Finset.sum_insert hi]
    exact (hc i).add ih

/-- A densely defined symmetric operator `A` is self-adjoint if `lam • I - A` is surjective for
some real scalar `lam`. -/
theorem isSelfAdjoint_of_isFormalAdjoint_of_surjective {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hdense : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) {lam : ℝ}
    (hsurj : Function.Surjective fun x : A.domain ↦ lam • (x : H) - A x) :
    IsSelfAdjoint A := by
  have hle : A ≤ A.adjoint := hsym.le_adjoint hdense
  have hdom : A.adjoint.domain ≤ A.domain := fun y hy ↦ by
    obtain ⟨x, hx⟩ := hsurj (lam • y - A.adjoint ⟨y, hy⟩)
    have horth : ∀ z : H, ⟪y - (x : H), z⟫_ℝ = 0 := fun z ↦ by
      obtain ⟨w, rfl⟩ := hsurj z
      have h1 := (LinearPMap.adjoint_isFormalAdjoint hdense ⟨y, hy⟩ w).symm
      have h2 := (hsym x w).symm
      have hsub : ⟪y - (x : H), lam • (w : H) - A w⟫_ℝ =
          ⟪(lam • y - A.adjoint ⟨y, hy⟩) - (lam • (x : H) - A x), (w : H)⟫_ℝ := by
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          h1, h2]
        ring
      rw [hsub, ← hx, sub_self, inner_zero_left]
    have hzero : y - (x : H) = 0 := inner_self_eq_zero.mp (horth (y - (x : H)))
    rw [sub_eq_zero] at hzero
    exact hzero ▸ x.2
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

/-- Adding a bounded operator preserves compact resolvent for m-dissipative operators. -/
theorem hasCompactResolvent_vadd_of_isMDissipative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hA : IsMDissipative A) (hcomp : A.HasCompactResolvent) (B : H →L[ℝ] H) :
    ((B : H →ₗ[ℝ] H) +ᵥ A).HasCompactResolvent := by
  let lam : ℝ := ‖B‖ + 1
  have hlam : 0 < lam := by positivity
  have hmem : lam ∈ A.resolventSet := hA.mem_resolventSet hlam
  have hnorm : ‖B * A.resolvent lam‖ < 1 := by
    calc
      ‖B * A.resolvent lam‖ ≤ ‖B‖ * ‖A.resolvent lam‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖B‖ * lam⁻¹ := mul_le_mul_of_nonneg_left (hA.norm_resolvent_le hlam) (norm_nonneg B)
      _ < 1 := by rw [← div_eq_mul_inv, div_lt_one hlam]; linarith
  have hres := ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one B hmem hnorm
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hres.mem_resolventSet ?_
  rw [LinearPMap.resolvent_eq_of_isResolventAt hres, ContinuousLinearMap.mul_def]
  exact (hcomp.isCompactOperator_resolvent hmem).comp_clm _

/-- A contraction semigroup whose generator is self-adjoint is a self-adjoint semigroup. -/
theorem isSelfAdjointSemigroup_of_isSelfAdjoint_generator {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ContractionSemigroup H)
    (hgen : IsSelfAdjoint S.toStronglyContinuousSemigroup.generator) :
    IsSelfAdjointSemigroup S.toStronglyContinuousSemigroup := by
  let S0 : StronglyContinuousSemigroup H := S.toStronglyContinuousSemigroup
  let Tc : ContractionSemigroup H :=
    { toFun := fun t ↦ ContinuousLinearMap.adjoint (S t)
      map_zero' := by
        change ContinuousLinearMap.adjoint (S0 0) = ContinuousLinearMap.id ℝ H
        rw [S0.map_zero, ContinuousLinearMap.adjoint_id]
      map_add' := fun s t ↦ by
        have hcomm : S (s + t) = S (t + s) := by rw [add_comm]
        rw [hcomm, ← S.toStronglyContinuousSemigroup_apply, S0.map_add]
        exact ContinuousLinearMap.adjoint_comp (S t) (S s)
      continuousAt_zero' := fun x ↦ by
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        have h0 : 2 * ‖x‖ ^ 2 - 2 * ⟪x, (S 0) x⟫_ℝ = 0 := by
          rw [← S.toStronglyContinuousSemigroup_apply, S0.map_zero_apply,
            real_inner_self_eq_norm_sq]
          ring
        have hlim : Tendsto (fun t : ℝ≥0 ↦ 2 * ‖x‖ ^ 2 - 2 * ⟪x, S t x⟫_ℝ) (𝓝 0) (𝓝 0) := by
          rw [← h0]
          exact (tendsto_const_nhds (x := 2 * ‖x‖ ^ 2)).sub
            ((continuousAt_const.inner (S0.continuousAt_zero x)).tendsto.const_mul 2)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (by simpa using hlim.sqrt)
        have h0x : ContinuousLinearMap.adjoint (S 0) x = x := by
          change ContinuousLinearMap.adjoint (S0 0) x = x
          rw [S0.map_zero, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
        have hadj_norm : ‖ContinuousLinearMap.adjoint (S t) x‖ ≤ ‖x‖ := by
          have h1 : ‖ContinuousLinearMap.adjoint (S t)‖ ≤ 1 := by
            rw [LinearIsometryEquiv.norm_map]
            exact S.contracting t
          exact ((ContinuousLinearMap.adjoint (S t)).le_opNorm x).trans
            (mul_le_of_le_one_left (norm_nonneg x) h1)
        have hadj_sq : ‖ContinuousLinearMap.adjoint (S t) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hadj_norm 2
        rw [h0x, ← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rw [norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_left]
        nlinarith
      contracting := fun t ↦ by rw [LinearIsometryEquiv.norm_map]; exact S.contracting t }
  let T : StronglyContinuousSemigroup H := Tc.toStronglyContinuousSemigroup
  have h1S : (1 : ℝ) ∈ S0.generator.resolventSet :=
    S0.mem_resolventSet_generator S.hasGrowthBound zero_lt_one
  have h1T : (1 : ℝ) ∈ T.generator.resolventSet :=
    T.mem_resolventSet_generator Tc.hasGrowthBound zero_lt_one
  have hres_eq : T.generator.resolvent 1 = S0.generator.resolvent 1 := by
    ext x
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [T.generator_resolvent_eq Tc.hasGrowthBound zero_lt_one,
      S0.generator_resolvent_eq S.hasGrowthBound zero_lt_one, T.resolvent_apply]
    have hT_int := (T.integrableOn_resolvent_integrand Tc.hasGrowthBound 1 zero_lt_one x).integrable
    have hS_int := (S0.integrableOn_resolvent_integrand S.hasGrowthBound 1 zero_lt_one y).integrable
    rw [real_inner_comm]
    change (innerSL ℝ y) (∫ t in Set.Ioi (0 : ℝ), _) = _
    rw [← (innerSL ℝ y).integral_comp_comm hT_int]
    have hpt : ∀ t : ℝ, (innerSL ℝ y) (Real.exp (-(1 * t)) • T.realOperator t x) =
        (innerSL ℝ x) (Real.exp (-(1 * t)) • S0.realOperator t y) := fun t ↦ by
      simp only [innerSL_apply_apply, real_inner_smul_right]
      have hadj : ⟪y, T.realOperator t x⟫_ℝ = ⟪x, S0.realOperator t y⟫_ℝ := by
        rw [real_inner_comm, T.realOperator_def, S0.realOperator_def]
        exact ContinuousLinearMap.adjoint_inner_left (S t.toNNReal) y x
      rw [hadj]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ hpt t),
      (innerSL ℝ x).integral_comp_comm hS_int]
    change ⟪x, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 * t)) • S0.realOperator t y⟫_ℝ =
      ⟪S0.resolvent S.hasGrowthBound 1 zero_lt_one x, y⟫_ℝ
    rw [← S0.resolvent_apply S.hasGrowthBound 1 zero_lt_one y,
      ← S0.generator_resolvent_eq S.hasGrowthBound zero_lt_one,
      ← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (hgen.isSelfAdjoint_resolvent h1S rfl)]
  have hgen_eq : T.generator = S0.generator := by
    refine LinearPMap.ext ?_ fun x hxT hxS ↦ ?_
    · ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hx_eq : T.generator.resolvent 1 ((1 : ℝ) • x - T.generator ⟨x, hx⟩) = x :=
          LinearPMap.resolvent_smul_sub_apply h1T ⟨x, hx⟩
        rw [← hx_eq, hres_eq]
        exact LinearPMap.resolvent_mem_domain h1S _
      · have hx_eq : S0.generator.resolvent 1 ((1 : ℝ) • x - S0.generator ⟨x, hx⟩) = x :=
          LinearPMap.resolvent_smul_sub_apply h1S ⟨x, hx⟩
        rw [← hx_eq, ← hres_eq]
        exact LinearPMap.resolvent_mem_domain h1T _
    · let y := (1 : ℝ) • x - T.generator ⟨x, hxT⟩
      have hx_eq : S0.generator.resolvent 1 y = x := by
        rw [← hres_eq]
        exact LinearPMap.resolvent_smul_sub_apply h1T ⟨x, hxT⟩
      have hyS := LinearPMap.smul_sub_apply_resolvent h1S y
      have hsub : (⟨S0.generator.resolvent 1 y, LinearPMap.resolvent_mem_domain h1S y⟩ :
          S0.generator.domain) = ⟨x, hxS⟩ := Subtype.ext hx_eq
      rw [hsub, hx_eq] at hyS
      exact sub_right_inj.mp hyS.symm
  intro t
  have ht := congrArg (fun (U : StronglyContinuousSemigroup H) ↦ U t)
    (StronglyContinuousSemigroup.eq_of_generator_eq hgen_eq)
  change ContinuousLinearMap.adjoint (S t) = S t at ht
  exact ContinuousLinearMap.isSelfAdjoint_iff'.mpr ht

/-- Eigenvectors of a semigroup generator evolve exponentially under `S.realOperator`. -/
theorem exists_realOperator_eq_exp_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (S : StronglyContinuousSemigroup H)
    {A : H →ₗ.[ℝ] H} (hgen : S.generator = A) {v : H} (hv : v ∈ A.domain) {lam : ℝ}
    (hAv : A ⟨v, hv⟩ = lam • v) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t v = Real.exp (lam * t) • v := by
  let γ : ℝ → H := fun s ↦ Real.exp (lam * s) • v
  have hcl : IsClassicalSolution S.generator v γ := by
    rw [isClassicalSolution_iff]
    refine ⟨by simp [γ], fun s ↦ (lam * Real.exp (lam * s)) • v,
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_smul
        lam).continuousOn.smul continuousOn_const, fun s _ ↦ ?_⟩
    have hdom0 : γ s ∈ A.domain := A.domain.smul_mem _ hv
    have hdom : γ s ∈ S.generator.domain := by rw [hgen]; exact hdom0
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (lam * r)) (lam * Real.exp (lam * s)) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (lam * s)).comp s ((hasDerivAt_id s).const_mul lam)
    refine ⟨hdom, (h1.smul_const v).hasDerivWithinAt, ?_⟩
    rw [linearPMap_congr_apply hgen hdom hdom0]
    have hsub : (⟨γ s, hdom0⟩ : A.domain) = Real.exp (lam * s) • ⟨v, hv⟩ := rfl
    rw [hsub, A.map_smul, hAv, smul_smul, mul_comm]
  exact (hcl.eq_realOperator ht).symm

/-- Summability over `ℤ` in terms of summability over `ℕ+` on positive and negative indices. -/
theorem summable_int_iff_pnat {f : ℤ → ℝ} :
    Summable f ↔
      Summable (fun n : ℕ+ ↦ f (n : ℤ)) ∧ Summable (fun n : ℕ+ ↦ f (-(n : ℤ))) := by
  rw [summable_int_iff_summable_nat_and_neg, ← summable_pnat_iff_summable_nat,
    ← summable_pnat_iff_summable_nat (f := fun n : ℕ ↦ f (-n))]

/-- Norm squared of a vector in `l2Z` equals the sum of squared coordinates. -/
theorem lp2_norm_sq_eq_tsum (x : l2Z) : ‖x‖ ^ 2 = ∑' k : ℤ, (x k) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) x

/-- Coordinates of any vector in `l2Z` are square-summable. -/
theorem lp2_summable_sq (x : l2Z) : Summable fun k : ℤ ↦ (x k) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp x).summable (by norm_num)

/-- Inner product on `l2Z` equals the sum of coordinatewise products. -/
theorem lp2_inner_eq_tsum (x y : l2Z) : ⟪x, y⟫_ℝ = ∑' k : ℤ, x k * y k := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun k ↦ by simp [mul_comm]

/-- Coordinatewise products of two vectors in `l2Z` are summable. -/
theorem lp2_summable_mul (x y : l2Z) : Summable fun k : ℤ ↦ x k * y k :=
  (lp.summable_inner (𝕜 := ℝ) (ι := ℤ) (G := fun _ : ℤ ↦ ℝ) x y).congr fun k ↦ by
    simp [mul_comm]

/-- Reflection `x ↦ (k ↦ x (-k))` on `l2Z`. -/
def reflectL2Z (x : l2Z) : l2Z where
  val k := x (-k)
  property := by
    have h : Summable fun k : ℤ ↦ (x (-k)) ^ 2 := (lp2_summable_sq x).comp_injective neg_injective
    have hs : Summable fun k : ℤ ↦ ‖x (-k)‖ ^ (2 : ℝ≥0∞).toReal := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
    exact memℓp_gen hs

@[simp]
theorem reflectL2Z_apply (x : l2Z) (k : ℤ) : reflectL2Z x k = x (-k) :=
  rfl

/-- Even symmetrization `(x k + x (-k)) / 2` in `l2Z`. -/
def evenPart (x : l2Z) : l2Z := (2⁻¹ : ℝ) • (x + reflectL2Z x)

@[simp]
theorem evenPart_apply (x : l2Z) (k : ℤ) : evenPart x k = (x k + x (-k)) / 2 := by
  simp only [evenPart, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    reflectL2Z_apply]
  ring

theorem evenPart_mem_Heven (x : l2Z) : evenPart x ∈ Heven := fun k ↦ by
  rw [evenPart_apply, evenPart_apply, neg_neg, add_comm]

theorem sub_evenPart_mem_Hodd (x : l2Z) : x - evenPart x ∈ Hodd := fun k ↦ by
  simp only [lp.coeFn_sub, Pi.sub_apply, evenPart_apply, neg_neg]
  ring

/-- Orthogonal projection onto `Heven` equals `evenPart`. -/
theorem starProjection_Heven_eq (x : l2Z) : Heven.starProjection x = evenPart x :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (evenPart_mem_Heven x) fun y hy ↦ by
    rw [real_inner_comm]
    exact orthogonal_Heven_Hodd hy (sub_evenPart_mem_Hodd x)

/-- Orthogonal projection onto `Hodd` equals `x - evenPart x`. -/
theorem starProjection_Hodd_eq (x : l2Z) : Hodd.starProjection x = x - evenPart x :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (sub_evenPart_mem_Hodd x) fun y hy ↦ by
    rw [sub_sub_cancel]
    exact orthogonal_Heven_Hodd (evenPart_mem_Heven x) hy

/-- Since `Hodd = Hevenᗮ`, reducing `Heven` implies reducing `Hodd`. -/
theorem isReducing_Hodd_of_Heven {A : l2Z →ₗ.[ℝ] l2Z} (h : A.IsReducing Heven) :
    A.IsReducing Hodd where
  starProjection_mem_domain {x} hx := by
    rw [starProjection_Hodd_eq]
    exact A.domain.sub_mem hx (starProjection_Heven_eq x ▸ h.starProjection_mem_domain hx)
  isInvariant := LinearPMap.isInvariant_iff.mpr fun x hx ↦
    Heven_orthogonal_eq_Hodd ▸ LinearPMap.isInvariant_iff.mp h.isInvariant_orthogonal x
      (Heven_orthogonal_eq_Hodd.symm ▸ hx)
  isInvariant_orthogonal := LinearPMap.isInvariant_iff.mpr fun x hx ↦
    Hodd_orthogonal_eq_Heven ▸ LinearPMap.isInvariant_iff.mp h.isInvariant x
      (Hodd_orthogonal_eq_Heven.symm ▸ hx)

/-- Order-preserving bijection between `ℕ` and `ℕ+`. -/
def pnatSuccEquiv : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun j := (j : ℕ) - 1
  left_inv _ := rfl
  right_inv j := PNat.eq (Nat.sub_add_cancel j.pos)

@[simp]
theorem pnatSuccEquiv_coe (n : ℕ) : ((pnatSuccEquiv n : ℕ+) : ℕ) = n + 1 :=
  rfl

end Helpers

/-! ### 2. The Diagonal Operator $D$ and Multiplication Semigroup $S_{-D}$ -/

section DiagonalOperator

/-- Diagonal weight $d_k$: $|k|$ for $k \neq 0$, and $1$ for $k = 0$. -/
def dWeight (k : ℤ) : ℝ := if k = 0 then 1 else |(k : ℝ)|

theorem dWeight_def (k : ℤ) : dWeight k = if k = 0 then 1 else |(k : ℝ)| := rfl

@[simp]
theorem dWeight_zero : dWeight 0 = 1 := by simp [dWeight]

theorem dWeight_of_ne_zero {k : ℤ} (hk : k ≠ 0) : dWeight k = |(k : ℝ)| := by simp [dWeight, hk]

@[simp]
theorem dWeight_neg (k : ℤ) : dWeight (-k) = dWeight k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [dWeight_of_ne_zero hk, dWeight_of_ne_zero (neg_ne_zero.mpr hk), Int.cast_neg, abs_neg]

theorem one_le_dWeight (k : ℤ) : 1 ≤ dWeight k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [dWeight_of_ne_zero hk, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk

theorem dWeight_pos (k : ℤ) : 0 < dWeight k := lt_of_lt_of_le zero_lt_one (one_le_dWeight k)

@[simp]
theorem dWeight_nat_pos (n : ℕ+) : dWeight (n : ℤ) = (n : ℝ) := by
  rw [dWeight_of_ne_zero (by exact_mod_cast n.ne_zero), abs_of_nonneg (by positivity)]
  norm_cast

theorem dWeight_neg_nat_pos (n : ℕ+) : dWeight (-(n : ℤ)) = (n : ℝ) := by
  rw [dWeight_neg, dWeight_nat_pos]

/-- Sequence of even-mode eigenvalues $d_0 = 1$, $d_j = j$ ($j \ge 1$). -/
def dSeq (j : ℕ) : ℝ := if j = 0 then 1 else (j : ℝ)

theorem dSeq_def (j : ℕ) : dSeq j = if j = 0 then 1 else (j : ℝ) := rfl

@[simp]
theorem dSeq_zero : dSeq 0 = 1 := by simp [dSeq]

@[simp]
theorem dSeq_of_ne_zero {j : ℕ} (hj : j ≠ 0) : dSeq j = (j : ℝ) := by simp [dSeq, hj]

theorem one_le_dSeq (j : ℕ) : 1 ≤ dSeq j := by
  by_cases hj : j = 0
  · subst hj; simp
  · rw [dSeq_of_ne_zero hj]
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj)

/-- Nonnegative diagonal weights $d_k$ as `ℝ≥0`. -/
def dNNWeight (k : ℤ) : ℝ≥0 := ⟨dWeight k, (dWeight_pos k).le⟩

@[simp]
theorem dNNWeight_coe (k : ℤ) : (dNNWeight k : ℝ) = dWeight k := rfl

/-- The contraction semigroup $(\mathrm{e}^{-t D})_{t \ge 0}$ on $\ell^2(\mathbb{Z})$. -/
def S_negD : ContractionSemigroup l2Z :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  ContractionSemigroup.ofLpMultiplication (p := (2 : ℝ≥0∞)) (by norm_num) dNNWeight

theorem S_negD_apply_apply (t : ℝ≥0) (x : l2Z) (k : ℤ) :
    S_negD t x k = Real.exp (-((t : ℝ) * dWeight k)) * x k := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact ContractionSemigroup.ofLpMultiplication_apply_apply_apply (p := (2 : ℝ≥0∞))
    (by norm_num) dNNWeight t x k

theorem S_negD_realOperator_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : l2Z) (k : ℤ) :
    S_negD.toStronglyContinuousSemigroup.realOperator t x k =
      Real.exp (-(t * dWeight k)) * x k := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  change S_negD t.toNNReal x k = _
  rw [S_negD_apply_apply, Real.coe_toNNReal t ht]

theorem S_negD_resolvent_apply_apply {c : ℝ} (hc : 0 < c) (x : l2Z) (k : ℤ) :
    S_negD.resolvent c hc x k = (c + dWeight k)⁻¹ * x k := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact ContractionSemigroup.ofLpMultiplication_resolvent_apply_apply (p := (2 : ℝ≥0∞))
    (by norm_num) dNNWeight hc x k

theorem S_negD_hasGrowthBound : S_negD.toStronglyContinuousSemigroup.HasGrowthBound 0 1 :=
  S_negD.hasGrowthBound

theorem S_negD_isMDissipative_generator :
    IsMDissipative S_negD.toStronglyContinuousSemigroup.generator :=
  S_negD.isMDissipative_generator

theorem S_negD_isPositiveOp (t : ℝ≥0) : IsPositiveOp (S_negD t) := fun x hx k ↦ by
  change 0 ≤ S_negD t x k
  rw [S_negD_apply_apply]
  exact mul_nonneg (Real.exp_pos _).le (lp.nonneg_iff.mp hx k)

theorem S_negD_isSelfAdjointSemigroup :
    IsSelfAdjointSemigroup S_negD.toStronglyContinuousSemigroup := by
  rw [isSelfAdjointSemigroup_iff_inner]
  intro t x y
  rw [lp2_inner_eq_tsum, lp2_inner_eq_tsum]
  exact tsum_congr fun k ↦ by
    change S_negD t x k * y k = x k * S_negD t y k
    rw [S_negD_apply_apply, S_negD_apply_apply]
    ring

/-- The positive self-adjoint diagonal operator
$D \colon \mathrm{dom}(D) \to \ell^2(\mathbb{Z})$. -/
def D_op : l2Z →ₗ.[ℝ] l2Z := -S_negD.toStronglyContinuousSemigroup.generator

theorem neg_D_op_eq_generator : -D_op = S_negD.toStronglyContinuousSemigroup.generator := by
  rw [D_op, neg_neg]

theorem mem_D_op_domain_iff (x : l2Z) :
    x ∈ D_op.domain ↔ Memℓp (fun k : ℤ ↦ dWeight k * x k) 2 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [D_op, LinearPMap.neg_domain, StronglyContinuousSemigroup.generator_domain]
  exact ContractionSemigroup.ofLpMultiplication_mem_domain_iff (p := (2 : ℝ≥0∞))
    (by norm_num) dNNWeight x

theorem mem_D_op_domain_iff_summable (x : l2Z) :
    x ∈ D_op.domain ↔ Summable fun k : ℤ ↦ (k : ℝ) ^ 2 * (x k) ^ 2 := by
  rw [mem_D_op_domain_iff, memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  have hdiff : Summable fun k : ℤ ↦ (dWeight k) ^ 2 * (x k) ^ 2 - (k : ℝ) ^ 2 * (x k) ^ 2 := by
    refine summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun k hk ↦ ?_
    rw [dWeight_of_ne_zero (by simpa using hk), sq_abs, sub_self]
  exact ⟨fun h ↦ (h.sub hdiff).congr fun k ↦ by ring,
    fun h ↦ (h.add hdiff).congr fun k ↦ by ring⟩

theorem D_op_apply_apply (x : D_op.domain) (k : ℤ) : D_op x k = dWeight k * (x : l2Z) k := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let x0 : (ContractionSemigroup.ofLpMultiplication (p := (2 : ℝ≥0∞)) (by norm_num)
      dNNWeight).toStronglyContinuousSemigroup.generator.domain := ⟨(x : l2Z), x.2⟩
  have h := ContractionSemigroup.ofLpMultiplication_generator_apply_apply
    (p := (2 : ℝ≥0∞)) (by norm_num) dNNWeight x0 k
  change (-((ContractionSemigroup.ofLpMultiplication (p := (2 : ℝ≥0∞)) (by norm_num)
    dNNWeight).toStronglyContinuousSemigroup.generator x0)) k = _
  rw [lp.coeFn_neg, Pi.neg_apply, h, dNNWeight_coe]
  ring

theorem e_mem_D_op_domain (k : ℤ) : e k ∈ D_op.domain := by
  rw [mem_D_op_domain_iff_summable]
  exact summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
    rw [e_apply_ne (by simpa using hj)]
    ring

theorem D_op_e (k : ℤ) : D_op ⟨e k, e_mem_D_op_domain k⟩ = dWeight k • e k := by
  ext j
  rw [D_op_apply_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply]
  split_ifs with h <;> simp [h]

theorem p_mem_D_op_domain (n : ℕ) : p n ∈ D_op.domain := by
  by_cases hn : n = 0
  · subst hn; simpa [p_zero] using e_mem_D_op_domain 0
  · rw [p_of_ne_zero hn]
    exact D_op.domain.smul_mem _
      (D_op.domain.add_mem (e_mem_D_op_domain n) (e_mem_D_op_domain (-n)))

theorem D_op_p (n : ℕ) : D_op ⟨p n, p_mem_D_op_domain n⟩ = dSeq n • p n := by
  ext k
  rw [D_op_apply_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hn : n = 0
  · subst hn
    simp only [p_zero, dSeq_zero, one_mul, e_apply]
    split_ifs with hk <;> simp [hk]
  · rw [p_apply_of_ne_zero hn, dSeq_of_ne_zero hn]
    split_ifs with hk
    · rcases hk with rfl | rfl
      · rw [dWeight_of_ne_zero (by exact_mod_cast hn), abs_of_nonneg (by positivity)]
        norm_cast
      · rw [dWeight_of_ne_zero (by omega), Int.cast_neg, abs_neg, abs_of_nonneg (by positivity)]
        norm_cast
    · ring

theorem q_mem_D_op_domain (n : ℕ+) : q n ∈ D_op.domain := by
  rw [q_def]
  exact D_op.domain.smul_mem _
    (D_op.domain.sub_mem (e_mem_D_op_domain n) (e_mem_D_op_domain (-n)))

theorem D_op_q (n : ℕ+) : D_op ⟨q n, q_mem_D_op_domain n⟩ = (n : ℝ) • q n := by
  ext k
  rw [D_op_apply_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, q_apply]
  split_ifs with h1 h2
  · subst h1; simp
  · subst h2; simp
  · ring

theorem D_op_isFormalAdjoint : D_op.IsFormalAdjoint D_op := fun x y ↦ by
  rw [lp2_inner_eq_tsum, lp2_inner_eq_tsum]
  exact tsum_congr fun k ↦ by rw [D_op_apply_apply, D_op_apply_apply]; ring

theorem isSelfAdjoint_neg_D_op : IsSelfAdjoint (-D_op) := by
  rw [neg_D_op_eq_generator]
  refine isSelfAdjoint_of_isFormalAdjoint_of_surjective ?_ ?_
    (S_negD.toStronglyContinuousSemigroup.smul_sub_generator_surjective S_negD.hasGrowthBound
      zero_lt_one)
  · rw [S_negD.toStronglyContinuousSemigroup.generator_domain]
    exact S_negD.toStronglyContinuousSemigroup.dense_domain
  · intro x y
    have hx : (x : l2Z) ∈ D_op.domain := x.2
    have hy : (y : l2Z) ∈ D_op.domain := y.2
    rw [linearPMap_congr_apply neg_D_op_eq_generator.symm x.2 hx,
      linearPMap_congr_apply neg_D_op_eq_generator.symm y.2 hy]
    simp only [LinearPMap.neg_apply, inner_neg_left, inner_neg_right,
      D_op_isFormalAdjoint ⟨x, hx⟩ ⟨y, hy⟩]

theorem isSelfAdjoint_D_op : IsSelfAdjoint D_op := by
  refine isSelfAdjoint_of_isFormalAdjoint_of_surjective ?_ D_op_isFormalAdjoint (lam := -1) ?_
  · rw [D_op, LinearPMap.neg_domain, S_negD.toStronglyContinuousSemigroup.generator_domain]
    exact S_negD.toStronglyContinuousSemigroup.dense_domain
  · intro y
    obtain ⟨x, hx⟩ := S_negD.toStronglyContinuousSemigroup.smul_sub_generator_surjective
      S_negD.hasGrowthBound zero_lt_one (-y)
    dsimp only at hx
    have hxD : (x : l2Z) ∈ D_op.domain := x.2
    refine ⟨⟨x, hxD⟩, ?_⟩
    have heq := linearPMap_congr_apply neg_D_op_eq_generator.symm x.2 hxD
    rw [LinearPMap.neg_apply] at heq
    have hx' : (1 : ℝ) • (x : l2Z) + D_op ⟨x, hxD⟩ = -y := by rw [← hx, heq]; abel
    calc (-1 : ℝ) • (x : l2Z) - D_op ⟨x, hxD⟩ = -((1 : ℝ) • (x : l2Z) + D_op ⟨x, hxD⟩) := by
          rw [neg_one_smul, one_smul]; abel
      _ = y := by rw [hx', neg_neg]

theorem norm_sq_le_inner_D_op (x : D_op.domain) : ‖(x : l2Z)‖ ^ 2 ≤ ⟪D_op x, (x : l2Z)⟫_ℝ := by
  rw [lp2_norm_sq_eq_tsum, lp2_inner_eq_tsum]
  refine (lp2_summable_sq (x : l2Z)).tsum_le_tsum (fun k ↦ ?_) (lp2_summable_mul (D_op x) (x : l2Z))
  rw [D_op_apply_apply, mul_assoc, ← sq]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_dWeight k)

theorem D_op_inner_nonneg (x : D_op.domain) : 0 ≤ ⟪D_op x, (x : l2Z)⟫_ℝ :=
  (sq_nonneg _).trans (norm_sq_le_inner_D_op x)

theorem hasCompactResolvent_D_op : D_op.HasCompactResolvent := by
  rw [← LinearPMap.hasCompactResolvent_neg_iff, neg_D_op_eq_generator]
  let S := S_negD.toStronglyContinuousSemigroup
  let R : l2Z →L[ℝ] l2Z := LinearPMap.resolvent S.generator 1
  have hR_apply : ∀ (x : l2Z) (k : ℤ), R x k = (1 + dWeight k)⁻¹ * x k := fun x k ↦ by
    dsimp only [R, S]
    rw [S.generator_resolvent_eq S_negD.hasGrowthBound zero_lt_one,
      ← ContractionSemigroup.resolvent_eq_stronglyContinuousSemigroup_resolvent]
    exact S_negD_resolvent_apply_apply zero_lt_one x k
  let c : ℤ → l2Z →L[ℝ] l2Z := fun k ↦ (1 + dWeight k)⁻¹ • rankOneOp (e k) (e k)
  let Rfin : ℕ → l2Z →L[ℝ] l2Z := fun N ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k
  have hRfin_comp : ∀ N : ℕ, IsCompactOperator (⇑(Rfin N)) := fun N ↦
    isCompactOperator_finset_sum_rankOneOp (Finset.Icc (-(N : ℤ)) (N : ℤ)) c fun k ↦ by
      change IsCompactOperator ((1 + dWeight k)⁻¹ • ⇑(rankOneOp (e k) (e k)))
      exact (isCompactOperator_rankOneOp (e k) (e k)).smul _
  have hRfin_apply : ∀ (N : ℕ) (x : l2Z) (j : ℤ),
      Rfin N x j = if j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (1 + dWeight j)⁻¹ * x j else 0 := by
    intro N x j
    dsimp only [Rfin, c]
    rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
    simp_rw [smul_apply, rankOneOp_apply, inner_e_left, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, e_apply]
    by_cases hj : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
    · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (fun h ↦ absurd hj h)]
      simp [hj]
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
        simp [hjk]]
      simp [hj]
  have hnorm_le : ∀ N : ℕ, ‖R - Rfin N‖ ≤ ((N : ℝ) + 2)⁻¹ := fun N ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum, ← tsum_mul_left]
    have hs2 : Summable fun k : ℤ ↦ ((N : ℝ) + 2)⁻¹ ^ 2 * (x k) ^ 2 :=
      (lp2_summable_sq x).mul_left _
    refine (lp2_summable_sq ((R - Rfin N) x)).tsum_le_tsum (fun k ↦ ?_) hs2
    rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, hR_apply, hRfin_apply]
    by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
    · simp only [hk, ↓reduceIte, sub_self, zero_pow two_ne_zero]
      positivity
    · simp only [hk, ↓reduceIte, sub_zero, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      have hd_pos : 0 < 1 + dWeight k := by linarith [dWeight_pos k]
      have hd_ge : (N : ℝ) + 2 ≤ 1 + dWeight k := by
        rcases hk with hk | hk
        · have hk0 : k ≠ 0 := by omega
          have h1 : (N : ℤ) + 1 ≤ -k := by omega
          have hkneg : (k : ℝ) < 0 := by exact_mod_cast (by omega : k < 0)
          rw [dWeight_of_ne_zero hk0, abs_of_neg hkneg]
          have h2 : (N : ℝ) + 1 ≤ -(k : ℝ) := by exact_mod_cast h1
          linarith
        · have hk0 : k ≠ 0 := by omega
          have h1 : (N : ℤ) + 1 ≤ k := by omega
          have hkpos : 0 ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
          rw [dWeight_of_ne_zero hk0, abs_of_nonneg hkpos]
          have h2 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
          linarith
      exact pow_le_pow_left₀ (inv_nonneg.mpr hd_pos.le)
        (inv_anti₀ (by positivity) hd_ge) 2
  have htend : Tendsto Rfin atTop (𝓝 R) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ (norm_sub_rev (Rfin N) R).le.trans (hnorm_le N)) ?_
    exact Tendsto.inv_tendsto_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  exact LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (S.mem_resolventSet_generator S_negD.hasGrowthBound zero_lt_one)
    (isCompactOperator_of_tendsto htend (Eventually.of_forall hRfin_comp))

theorem isReducing_D_op_Heven : D_op.IsReducing Heven where
  starProjection_mem_domain {x} hx := by
    rw [starProjection_Heven_eq]
    rw [mem_D_op_domain_iff] at hx ⊢
    have hneg : Memℓp (fun k : ℤ ↦ dWeight k * x (-k)) 2 := by
      have h1 : (fun k : ℤ ↦ dWeight k * x (-k)) = fun k : ℤ ↦ dWeight (-k) * x (-k) :=
        funext fun k ↦ by rw [dWeight_neg]
      rw [h1, memℓp_gen_iff (by norm_num)]
      exact (Equiv.neg ℤ).summable_iff.mpr (hx.summable (by norm_num))
    convert (hx.add hneg).const_smul (2⁻¹ : ℝ) using 1
    funext k
    simp only [evenPart_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  isInvariant := LinearPMap.isInvariant_iff.mpr fun x hx k ↦ by
    rw [D_op_apply_apply, D_op_apply_apply, dWeight_neg, (mem_Heven_iff _).mp hx k]
  isInvariant_orthogonal := LinearPMap.isInvariant_iff.mpr fun x hx ↦ by
    rw [Heven_orthogonal_eq_Hodd] at hx ⊢
    intro k
    rw [D_op_apply_apply, D_op_apply_apply, dWeight_neg, (mem_Hodd_iff _).mp hx k]
    ring

theorem isReducing_D_op_Hodd : D_op.IsReducing Hodd :=
  isReducing_Hodd_of_Heven isReducing_D_op_Heven

/-- Properties of the diagonal operator $D$. -/
theorem lemma_properties_of_d :
    IsSelfAdjoint D_op ∧ (∀ x : D_op.domain, 0 ≤ ⟪D_op x, (x : l2Z)⟫_ℝ) ∧
      D_op.HasCompactResolvent ∧ D_op.IsReducing Heven ∧ D_op.IsReducing Hodd ∧
      (∀ n : ℕ+, ∃ hn : q n ∈ D_op.domain, D_op ⟨q n, hn⟩ = (n : ℝ) • q n) :=
  ⟨isSelfAdjoint_D_op, D_op_inner_nonneg, hasCompactResolvent_D_op,
    isReducing_D_op_Heven, isReducing_D_op_Hodd, fun n ↦ ⟨q_mem_D_op_domain n, D_op_q n⟩⟩

end DiagonalOperator

end Papers.arxiv_2609_00425

end
