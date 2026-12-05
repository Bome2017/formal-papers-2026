module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratiksha, "On normality and
   $\varphi$-normality of holomorphic functions in several complex variables",
   arXiv:2606.24209v1, https://arxiv.org/abs/2606.24209. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.SeveralComplexVariables.Zalcman
public import Papers.arxiv_2606_24209.PartialAndTotalDeriv

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Counterexamples and Sharpness Examples for Total Differential Monomials on $\mathbb{C}^n$

Sharpness examples and boundary counterexamples accompanying the normality criteria for total
differential monomials and iterated total derivatives in Pratiksha, *"On normality and
$\varphi$-normality of holomorphic functions in several complex variables"*,
`arXiv:2606.24209v1`, proved under standard Lean axioms.

## Main declarations

* `counterexample_totalDiffMonomial_non_starConvex_domain`:
  counterexample showing that Theorems 1.7 and 1.9 do not hold on general non-star-convex open
  connected domains `U ⊆ ℂⁿ` containing a ball around `0`, for every dimension `n ≥ 2`, every
  order `k`, every exponent tuple `m : Fin k → ℕ`, and globally non-vanishing entire families.
* `counterexample_totalDiffMonomial_local_zeroFree_higher_order`:
  counterexample showing that Theorems 1.7 and 1.9 do not hold for order `k ≥ 2` when
  non-vanishing is assumed only on a proper sub-ball `ball 0 δ ⊂ U`.
* `example_totalDiffMonomial_zeroFree_essential`:
  Example 1.9 showing non-vanishing near the origin cannot be omitted.

## Source correspondence

In `Pratiksha_paper_1.tex` (`arXiv:2606.24209v1`):
* Example 1.9 (`Pratiksha_paper_1.tex:310-311`): `example_totalDiffMonomial_zeroFree_essential`.

## Formalization notes

* In `Pratiksha_paper_1.tex:285-304` (`arXiv:2606.24209v1`),
  Theorems 1.7 and 1.9 state normality under non-vanishing on a
  sub-ball `ball 0 δ ⊂ U` for general orders `k ≥ 1` and general domains `U ⊆ ℂⁿ`.
* For `k ≥ 2`, non-vanishing on `ball 0 δ ⊂ U` alone does not suffice even on the unit disc
  `U = ball 0 1 ⊆ ℂ¹`, as shown by `counterexample_totalDiffMonomial_local_zeroFree_higher_order`.
* In dimension `n ≥ 2`, star-convexity of `U` with respect to `0` is also needed even for
  globally non-vanishing entire families and every order `k ≥ 1` and exponent tuple `m`, as shown
  by `counterexample_totalDiffMonomial_non_starConvex_domain`.
* See `Papers/arxiv_2606_24209/README.md` (`## Formalization Notes`) and `MonomialNormality.lean`
  for the repaired theorems under global non-vanishing (or `k = 1`) on star-convex domains in
  `ℂⁿ` and open preconnected domains in `ℂ¹`.
-/

public section

namespace Papers.arxiv_2606_24209

open Filter MeasureTheory Metric Set
open scoped Topology

/-! ### 1. Shared Helpers -/

section Helpers

private lemma totalDiffMonomialDeg_eq {k : ℕ} (m : Fin k → ℕ) :
    totalDiffMonomialDeg m = ∑ j : Fin k, m j := totalDiffMonomialDeg_def m

private lemma totalDiffMonomial_single {n k : ℕ} (idx : Fin k)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    totalDiffMonomial (Pi.single idx 1) f z = iterTotalDeriv (idx.1 + 1) f z := by
  rw [totalDiffMonomial_def]; dsimp only
  rw [Finset.prod_eq_single idx]
  · simp
  · intro j _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ idx) hnot

private lemma totalDiffMonomialDeg_single {k : ℕ} (idx : Fin k) :
    totalDiffMonomialDeg (Pi.single idx 1) = 1 := by
  rw [totalDiffMonomialDeg_eq, Finset.sum_eq_single idx]
  · simp
  · intro j _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ idx) hnot

private lemma not_isNormalFamilyOn_of_zero_and_unbounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {F : ℕ → E → ℂ} {z₀ z₁ : E} (hz₀ : z₀ ∈ U) (hz₁ : z₁ ∈ U)
    (hzero : ∀ t, F t z₀ = 0) (hunb : Tendsto (fun t ↦ ‖F t z₁‖) atTop atTop) :
    ¬ Complex.IsNormalFamilyOn F U := by
  intro hnorm
  obtain ⟨φ, hφ, ⟨g, _, hconv⟩ | hdiv⟩ :=
    (Complex.isNormalFamilyOn_iff F U).mp hnorm id strictMono_id
  · exact not_tendsto_nhds_of_tendsto_atTop (hunb.comp hφ.tendsto_atTop) ‖g z₁‖
      (hconv.tendsto_at hz₁).norm
  · obtain ⟨k, hk⟩ := (hdiv 1 {z₀} (singleton_subset_iff.mpr hz₀) isCompact_singleton).exists
    have h1 : 1 ≤ ‖F (φ k) z₀‖ := hk z₀ rfl
    rw [hzero (φ k), norm_zero] at h1; linarith

private lemma not_isNormalFamilyOn_of_norm_le_and_unbounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {F : ℕ → E → ℂ} {z₀ z₁ : E} {B : ℝ}
    (hz₀ : z₀ ∈ U) (hz₁ : z₁ ∈ U) (hbdd : ∀ t, ‖F t z₀‖ ≤ B)
    (hunb : Tendsto (fun t ↦ ‖F t z₁‖) atTop atTop) :
    ¬ Complex.IsNormalFamilyOn F U := by
  intro hnorm
  obtain ⟨φ, hφ, ⟨g, _, hconv⟩ | hdiv⟩ :=
    (Complex.isNormalFamilyOn_iff F U).mp hnorm id strictMono_id
  · exact not_tendsto_nhds_of_tendsto_atTop (hunb.comp hφ.tendsto_atTop) ‖g z₁‖
      (hconv.tendsto_at hz₁).norm
  · obtain ⟨k, hk⟩ :=
      (hdiv (B + 1) {z₀} (singleton_subset_iff.mpr hz₀) isCompact_singleton).exists
    have h1 : B + 1 ≤ ‖F (φ k) z₀‖ := hk z₀ rfl
    linarith [hbdd (φ k)]

private lemma totalDeriv_mul {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    totalDeriv (fun w ↦ f w * g w) z = f z * totalDeriv g z + totalDeriv f z * g z := by
  rw [totalDeriv_def, totalDeriv_def, totalDeriv_def]; dsimp only
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm]

private lemma norm_exp_sub_one_le_two_mul {η : ℂ} (hη : ‖η‖ ≤ (1 : ℝ) / 1000) :
    ‖Complex.exp η - 1‖ ≤ 2 * ‖η‖ := by
  have hexp_bound : Real.exp ((1 : ℝ) / 1000) ≤ 2 := by
    have h1 : (1 : ℝ) - 1 / 1000 ≤ Real.exp (-(1 / 1000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))]
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp ((1 : ℝ) / 1000) := Real.exp_pos _
    have h2 : ((1 : ℝ) - 1 / 1000) * Real.exp ((1 : ℝ) / 1000) ≤ 1 := by
      calc ((1 : ℝ) - 1 / 1000) * Real.exp ((1 : ℝ) / 1000)
          ≤ (Real.exp ((1 : ℝ) / 1000))⁻¹ * Real.exp ((1 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have hlip := (convex_closedBall (0 : ℂ) ((1 : ℝ) / 1000)).norm_image_sub_le_of_norm_deriv_le
    (f := Complex.exp) (C := 2)
    (fun ζ _ ↦ Complex.differentiable_exp ζ)
    (fun ζ hζ ↦ by
      rw [Complex.deriv_exp, Complex.norm_exp]
      have hre : ζ.re ≤ (1 : ℝ) / 1000 :=
        (Complex.re_le_norm ζ).trans (mem_closedBall_zero_iff.mp hζ)
      exact (Real.exp_le_exp.mpr hre).trans hexp_bound)
    (mem_closedBall_self (by norm_num))
    (mem_closedBall_zero_iff.mpr hη)
  simpa using hlip

end Helpers

/-! ### 2. Non-Star-Convex Domain Counterexample (`n ≥ 2`) -/

section NonStarConvexCounterexample

private def nscQuad {n : ℕ} (hn : 2 ≤ n) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (z ⟨0, by omega⟩ - 1) ^ 2 + (z ⟨1, by omega⟩) ^ 2

private noncomputable def nscP {n : ℕ} (hn : 2 ≤ n) (t : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ((t : ℂ) + 1) * Complex.exp (-((t : ℂ) + 1) * nscQuad hn z)

private noncomputable def nscH {n : ℕ} (hn : 2 ≤ n) (t : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  z ⟨0, by omega⟩ * nscP hn t z

private noncomputable def nscG {n : ℕ} (hn : 2 ≤ n) (t : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∫ s in (0 : ℝ)..1, z ⟨0, by omega⟩ * nscP hn t ((s : ℂ) • z)

private noncomputable def nscF {n : ℕ} (hn : 2 ≤ n) (t : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  Complex.exp (nscG hn t z)

private noncomputable def nscPoly {n : ℕ} (hn : 2 ≤ n) :
    ℕ → ℕ → EuclideanSpace ℂ (Fin n) → ℂ
  | 0, _, _ => 1
  | j + 1, t, z => nscPoly hn j t z * nscH hn t z + totalDeriv (nscPoly hn j t) z

private lemma hasFDerivAt_nscQuad {n : ℕ} (hn : 2 ≤ n) (w : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (nscQuad hn)
      ((2 * (w ⟨0, by omega⟩ - 1)) • EuclideanSpace.proj (𝕜 := ℂ) (⟨0, by omega⟩ : Fin n) +
        (2 * w ⟨1, by omega⟩) • EuclideanSpace.proj (𝕜 := ℂ) (⟨1, by omega⟩ : Fin n)) w := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj i₀
  let e₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj i₁
  have hsub : HasFDerivAt (fun z ↦ e₀ z - 1) e₀ w := by
    have h := e₀.hasFDerivAt.fun_sub (hasFDerivAt_const (1 : ℂ) w)
    rwa [sub_zero] at h
  have h0 : HasFDerivAt (fun z ↦ (e₀ z - 1) ^ 2) ((2 * (e₀ w - 1)) • e₀) w := by
    have h := (hasDerivAt_pow 2 (e₀ w - 1)).comp_hasFDerivAt w hsub
    have heq : (((2 : ℕ) : ℂ) * (e₀ w - 1) ^ (2 - 1)) • e₀ = (2 * (e₀ w - 1)) • e₀ := by
      simp
    rw [heq] at h
    exact h
  have h1 : HasFDerivAt (fun z ↦ (e₁ z) ^ 2) ((2 * e₁ w) • e₁) w := by
    have h := (hasDerivAt_pow 2 (e₁ w)).comp_hasFDerivAt w e₁.hasFDerivAt
    have heq : (((2 : ℕ) : ℂ) * e₁ w ^ (2 - 1)) • e₁ = (2 * e₁ w) • e₁ := by
      simp
    rw [heq] at h
    exact h
  exact h0.fun_add h1

private lemma continuous_nscQuad {n : ℕ} (hn : 2 ≤ n) : Continuous (nscQuad hn) :=
  Differentiable.continuous fun w ↦ (hasFDerivAt_nscQuad hn w).differentiableAt

private lemma hasFDerivAt_nscP {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (w : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (nscP hn t)
      ((-((t : ℂ) + 1) * nscP hn t w) •
        ((2 * (w ⟨0, by omega⟩ - 1)) • EuclideanSpace.proj (𝕜 := ℂ) (⟨0, by omega⟩ : Fin n) +
          (2 * w ⟨1, by omega⟩) • EuclideanSpace.proj (𝕜 := ℂ) (⟨1, by omega⟩ : Fin n))) w := by
  let c : ℂ := (t : ℂ) + 1
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
    (2 * (w ⟨0, by omega⟩ - 1)) • EuclideanSpace.proj (𝕜 := ℂ) (⟨0, by omega⟩ : Fin n) +
      (2 * w ⟨1, by omega⟩) • EuclideanSpace.proj (𝕜 := ℂ) (⟨1, by omega⟩ : Fin n)
  have h1 : HasFDerivAt (fun z ↦ -c * nscQuad hn z) ((-c) • L) w :=
    (hasFDerivAt_nscQuad hn w).const_mul (-c)
  have h2 := (Complex.hasDerivAt_exp (-c * nscQuad hn w)).comp_hasFDerivAt w h1
  have h3 := h2.const_mul c
  have hL : c • (Complex.exp (-c * nscQuad hn w) • ((-c) • L)) =
      (-((t : ℂ) + 1) * nscP hn t w) • L := by
    rw [smul_smul, smul_smul]
    congr 1
    simp only [nscP, c]; ring
  rw [hL] at h3
  exact h3

private lemma differentiable_nscP {n : ℕ} (hn : 2 ≤ n) (t : ℕ) : Differentiable ℂ (nscP hn t) :=
  fun w ↦ (hasFDerivAt_nscP hn t w).differentiableAt

private lemma differentiable_nscH {n : ℕ} (hn : 2 ≤ n) (t : ℕ) : Differentiable ℂ (nscH hn t) :=
  (EuclideanSpace.proj (𝕜 := ℂ) (⟨0, by omega⟩ : Fin n)).differentiable.mul
    (differentiable_nscP hn t)

private lemma differentiable_nscG {n : ℕ} (hn : 2 ≤ n) (t : ℕ) : Differentiable ℂ (nscG hn t) := by
  intro z₀
  let e₀ : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj ⟨0, by omega⟩
  let e₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj ⟨1, by omega⟩
  let q' : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := fun w ↦
    (2 * (w ⟨0, by omega⟩ - 1)) • e₀ + (2 * w ⟨1, by omega⟩) • e₁
  let p' : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := fun w ↦
    (-((t : ℂ) + 1) * nscP hn t w) • q' w
  let Φ : EuclideanSpace ℂ (Fin n) → ℝ → ℂ := fun z s ↦ z ⟨0, by omega⟩ * nscP hn t ((s : ℂ) • z)
  let Φ' : EuclideanSpace ℂ (Fin n) → ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := fun z s ↦
    (z ⟨0, by omega⟩ * (s : ℂ)) • p' ((s : ℂ) • z) + nscP hn t ((s : ℂ) • z) • e₀
  have hcont_smul : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ (p.2 : ℂ) • p.1) :=
    (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
  have hcont_p : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
      nscP hn t ((p.2 : ℂ) • p.1)) :=
    (differentiable_nscP hn t).continuous.comp hcont_smul
  have hcont_q' : Continuous q' :=
    ((continuous_const.mul (e₀.continuous.sub continuous_const)).smul continuous_const).add
      ((continuous_const.mul e₁.continuous).smul continuous_const)
  have hcont_p' : Continuous p' :=
    (continuous_const.mul (differentiable_nscP hn t).continuous).smul hcont_q'
  have hcont_Φ' : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ Φ' p.1 p.2) :=
    (((e₀.continuous.comp continuous_fst).mul
        (Complex.continuous_ofReal.comp continuous_snd)).smul
      (hcont_p'.comp hcont_smul)).add (hcont_p.smul continuous_const)
  have hcompact : IsCompact (Metric.closedBall z₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ 1).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hcont_Φ'.continuousOn
  have hΦ_diff : ∀ s : ℝ, ∀ z : EuclideanSpace ℂ (Fin n),
      HasFDerivAt (fun w ↦ Φ w s) (Φ' z s) z := by
    intro s z
    have hsm : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ (s : ℂ) • w)
        ((s : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) z :=
      (hasFDerivAt_id z).const_smul (s : ℂ)
    have hp : HasFDerivAt (fun w ↦ nscP hn t ((s : ℂ) • w))
        ((p' ((s : ℂ) • z)).comp ((s : ℂ) • ContinuousLinearMap.id ℂ _)) z :=
      (hasFDerivAt_nscP hn t ((s : ℂ) • z)).comp z hsm
    have hmul := e₀.hasFDerivAt.fun_mul hp
    have hL : e₀ z • (p' ((s : ℂ) • z)).comp ((s : ℂ) • ContinuousLinearMap.id ℂ _) +
        nscP hn t ((s : ℂ) • z) • e₀ = Φ' z s := by
      ext v
      simp only [Φ', ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, add_apply, smul_apply]
      rw [show e₀ z = z ⟨0, by omega⟩ from rfl]
      ring
    rw [hL] at hmul
    exact hmul
  have hmeas_Φ : ∀ z, Continuous (fun s : ℝ ↦ Φ z s) := fun z ↦
    continuous_const.mul ((differentiable_nscP hn t).continuous.comp
      (Complex.continuous_ofReal.smul continuous_const))
  have hmeas_Φ' : Continuous (fun s : ℝ ↦ Φ' z₀ s) :=
    hcont_Φ'.comp (continuous_const.prodMk continuous_id)
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (F := Φ) (F' := Φ') (bound := fun _ ↦ B)
    (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (hmeas_Φ z).aestronglyMeasurable)
    ((hmeas_Φ z₀).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    hmeas_Φ'.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs z hz
      exact hB (z, s) ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self hs⟩)
    (integrableOn_const (hs := by simp))
    (Eventually.of_forall fun s z _ ↦ hΦ_diff s z)
  have heq : nscG hn t = fun z ↦ ∫ s, Φ z s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    ext z
    exact intervalIntegral.integral_of_le zero_le_one
  rw [heq]
  exact hderiv.differentiableAt

private lemma differentiable_nscF {n : ℕ} (hn : 2 ≤ n) (t : ℕ) : Differentiable ℂ (nscF hn t) :=
  Complex.differentiable_exp.comp (differentiable_nscG hn t)

private lemma totalDeriv_nscG {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    totalDeriv (nscG hn t) z = nscH hn t z := by
  let f : ℝ → ℂ := fun τ ↦ z ⟨0, by omega⟩ * nscP hn t ((τ : ℂ) • z)
  have hscale : ∀ u : ℝ, nscG hn t ((u : ℂ) • z) = ∫ τ in (0 : ℝ)..u, f τ := by
    intro u
    have h1 : nscG hn t ((u : ℂ) • z) = u • ∫ s in (0 : ℝ)..1, f (s * u) := by
      unfold nscG
      rw [← intervalIntegral.integral_smul]
      congr 1; ext s
      simp only [f, PiLp.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
        smul_smul]
      ring_nf
    rw [h1, intervalIntegral.smul_integral_comp_mul_right (f := f) (a := 0) (b := 1) u]
    simp
  have hcont_f : Continuous f :=
    continuous_const.mul ((differentiable_nscP hn t).continuous.comp
      (Complex.continuous_ofReal.smul continuous_const))
  have hrhs : HasDerivAt (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, f τ) (f 1) 1 :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont_f.intervalIntegrable 0 1)
      (hcont_f.stronglyMeasurableAtFilter volume (𝓝 1))
      hcont_f.continuousAt
  have hlhs_c : HasDerivAt (fun ζ : ℂ ↦ nscG hn t (ζ • z)) (totalDeriv (nscG hn t) z) 1 := by
    rw [totalDeriv_def]
    have hcomp := (differentiable_nscG hn t ((1 : ℂ) • z)).hasFDerivAt.comp_hasDerivAt (1 : ℂ)
      ((hasDerivAt_id (1 : ℂ)).smul_const z)
    rw [one_smul] at hcomp
    exact hcomp
  have hlhs : HasDerivAt (fun u : ℝ ↦ nscG hn t ((u : ℂ) • z)) (totalDeriv (nscG hn t) z) 1 :=
    hlhs_c.comp_ofReal
  have heq : (fun u : ℝ ↦ nscG hn t ((u : ℂ) • z)) = fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, f τ :=
    funext hscale
  rw [heq] at hlhs
  have huniq := hlhs.unique hrhs
  simpa [f, nscH] using huniq

private lemma differentiable_nscPoly {n : ℕ} (hn : 2 ≤ n) (j t : ℕ) :
    Differentiable ℂ (nscPoly hn j t) := by
  induction j with
  | zero => exact differentiable_const 1
  | succ j ih =>
    exact (ih.mul (differentiable_nscH hn t)).add (differentiable_totalDeriv ih)

private lemma iterTotalDeriv_nscF {n : ℕ} (hn : 2 ≤ n) (j t : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    iterTotalDeriv j (nscF hn t) z = nscF hn t z * nscPoly hn j t z := by
  induction j generalizing z with
  | zero => simp [nscPoly]
  | succ j ih =>
    rw [iterTotalDeriv_succ,
      show iterTotalDeriv j (nscF hn t) = fun w ↦ nscF hn t w * nscPoly hn j t w from funext ih,
      totalDeriv_mul (differentiable_nscF hn t z) (differentiable_nscPoly hn j t z)]
    have hF_td : totalDeriv (nscF hn t) z = nscF hn t z * nscH hn t z := by
      rw [totalDeriv_def]; dsimp only
      have hcomp := (Complex.hasDerivAt_exp (nscG hn t z)).comp_hasFDerivAt z
        (differentiable_nscG hn t z).hasFDerivAt
      rw [show nscF hn t = Complex.exp ∘ nscG hn t from rfl, hcomp.fderiv]
      simp only [smul_apply, smul_eq_mul]
      rw [(totalDeriv_apply (nscG hn t) z).symm, totalDeriv_nscG hn t z]
      rfl
    rw [hF_td]
    simp only [nscPoly]
    ring

private lemma norm_nscH_le_of_mem_V {n : ℕ} (hn : 2 ≤ n) (t : ℕ)
    {w : EuclideanSpace ℂ (Fin n)} (hw_norm : ‖w‖ < 6) (hw_re : (1 / 4 : ℝ) < (nscQuad hn w).re) :
    ‖nscH hn t w‖ ≤ 24 := by
  have hw0 : ‖w ⟨0, by omega⟩‖ ≤ 6 := (PiLp.norm_apply_le w ⟨0, by omega⟩).trans hw_norm.le
  have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hre : (-((t : ℂ) + 1) * nscQuad hn w).re = -((t : ℝ) + 1) * (nscQuad hn w).re := by
    simp [Complex.mul_re]
  have hexp_le : Real.exp (-((t : ℝ) + 1) * (nscQuad hn w).re) ≤
      Real.exp (-(((t : ℝ) + 1) / 4)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hx_exp : (((t : ℝ) + 1) / 4) * Real.exp (-(((t : ℝ) + 1) / 4)) ≤ 1 := by
    have h1 : ((t : ℝ) + 1) / 4 ≤ Real.exp (((t : ℝ) + 1) / 4) := by
      linarith [Real.add_one_le_exp (((t : ℝ) + 1) / 4)]
    rw [Real.exp_neg]
    calc (((t : ℝ) + 1) / 4) * (Real.exp (((t : ℝ) + 1) / 4))⁻¹
        ≤ Real.exp (((t : ℝ) + 1) / 4) * (Real.exp (((t : ℝ) + 1) / 4))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hnorm_p : ‖nscP hn t w‖ ≤ 4 := by
    unfold nscP
    rw [norm_mul, show ((t : ℂ) + 1) = (((t : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos, Complex.norm_exp,
      show -((((t : ℝ) + 1 : ℝ) : ℂ)) * nscQuad hn w =
        -((t : ℂ) + 1) * nscQuad hn w by push_cast; rfl, hre]
    have h1 : ((t : ℝ) + 1) * Real.exp (-((t : ℝ) + 1) * (nscQuad hn w).re) ≤
        ((t : ℝ) + 1) * Real.exp (-(((t : ℝ) + 1) / 4)) :=
      mul_le_mul_of_nonneg_left hexp_le ht_pos.le
    linarith
  unfold nscH
  rw [norm_mul]
  calc ‖w ⟨0, by omega⟩‖ * ‖nscP hn t w‖
      ≤ 6 * 4 := mul_le_mul hw0 hnorm_p (norm_nonneg _) (by norm_num)
    _ = 24 := by norm_num

private lemma exp_smul_mem_V {n : ℕ} (hn : 2 ≤ n) {z : EuclideanSpace ℂ (Fin n)}
    (hz_norm : ‖z‖ < 5) (hz_re : (1 / 2 : ℝ) < (nscQuad hn z).re)
    {η : ℂ} (hη : ‖η‖ ≤ (1 : ℝ) / 1000) :
    ‖Complex.exp η • z‖ < 6 ∧ (1 / 4 : ℝ) < (nscQuad hn (Complex.exp η • z)).re := by
  let w : EuclideanSpace ℂ (Fin n) := Complex.exp η • z
  have hw_sub : ‖w - z‖ ≤ (1 : ℝ) / 100 := by
    have h1 : w - z = (Complex.exp η - 1) • z := by simp [w, sub_smul]
    rw [h1, norm_smul]
    calc ‖Complex.exp η - 1‖ * ‖z‖
        ≤ (2 * ‖η‖) * 5 := mul_le_mul (norm_exp_sub_one_le_two_mul hη) hz_norm.le
          (norm_nonneg _) (by positivity)
      _ ≤ (2 * ((1 : ℝ) / 1000)) * 5 := by nlinarith
      _ = 1 / 100 := by norm_num
  have hw_norm : ‖w‖ < 6 := by
    have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
      calc ‖w‖ = ‖z + (w - z)‖ := by congr 1; abel
        _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
    linarith
  have hq_diff : ‖nscQuad hn w - nscQuad hn z‖ < 1 / 4 := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hid : nscQuad hn w - nscQuad hn z =
        (w i₀ - z i₀) * (w i₀ + z i₀ - 2) + (w i₁ - z i₁) * (w i₁ + z i₁) := by
      unfold nscQuad; ring
    have hd0 : ‖w i₀ - z i₀‖ ≤ 1 / 100 := by
      simpa using (PiLp.norm_apply_le (w - z) i₀).trans hw_sub
    have hd1 : ‖w i₁ - z i₁‖ ≤ 1 / 100 := by
      simpa using (PiLp.norm_apply_le (w - z) i₁).trans hw_sub
    have hs0 : ‖w i₀ + z i₀ - 2‖ ≤ 13 := by
      calc ‖w i₀ + z i₀ - 2‖ ≤ ‖w i₀ + z i₀‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ ≤ (‖w i₀‖ + ‖z i₀‖) + 2 := by
            gcongr
            · exact norm_add_le _ _
            · norm_num
        _ ≤ (6 + 5) + 2 := by
            linarith [(PiLp.norm_apply_le w i₀).trans hw_norm.le,
              (PiLp.norm_apply_le z i₀).trans hz_norm.le]
        _ = 13 := by norm_num
    have hs1 : ‖w i₁ + z i₁‖ ≤ 11 := by
      calc ‖w i₁ + z i₁‖ ≤ ‖w i₁‖ + ‖z i₁‖ := norm_add_le _ _
        _ ≤ 6 + 5 := by
            linarith [(PiLp.norm_apply_le w i₁).trans hw_norm.le,
              (PiLp.norm_apply_le z i₁).trans hz_norm.le]
        _ = 11 := by norm_num
    rw [hid]
    calc ‖(w i₀ - z i₀) * (w i₀ + z i₀ - 2) + (w i₁ - z i₁) * (w i₁ + z i₁)‖
        ≤ ‖(w i₀ - z i₀) * (w i₀ + z i₀ - 2)‖ + ‖(w i₁ - z i₁) * (w i₁ + z i₁)‖ :=
          norm_add_le _ _
      _ = ‖w i₀ - z i₀‖ * ‖w i₀ + z i₀ - 2‖ + ‖w i₁ - z i₁‖ * ‖w i₁ + z i₁‖ := by
          simp
      _ ≤ (1 / 100) * 13 + (1 / 100) * 11 :=
          add_le_add (mul_le_mul hd0 hs0 (norm_nonneg _) (by norm_num))
            (mul_le_mul hd1 hs1 (norm_nonneg _) (by norm_num))
      _ < 1 / 4 := by norm_num
  have hre_diff : (nscQuad hn z).re - (nscQuad hn w).re < 1 / 4 := by
    have h1 : (nscQuad hn z - nscQuad hn w).re ≤ ‖nscQuad hn z - nscQuad hn w‖ :=
      Complex.re_le_norm _
    rw [Complex.sub_re, norm_sub_rev] at h1
    linarith
  exact ⟨hw_norm, by linarith⟩

private lemma exists_bound_nscPoly {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℕ) (z : EuclideanSpace ℂ (Fin n)),
      ‖z‖ < 5 → (1 / 2 : ℝ) < (nscQuad hn z).re →
      ∀ η : ℂ, ‖η‖ ≤ ((1 : ℝ) / 1000) / (2 : ℝ) ^ j →
        ‖nscPoly hn j t (Complex.exp η • z)‖ ≤ M := by
  induction j with
  | zero =>
    refine ⟨1, zero_le_one, fun _ _ _ _ _ _ ↦ ?_⟩
    simp [nscPoly]
  | succ j ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    let R : ℝ := ((1 : ℝ) / 1000) / (2 : ℝ) ^ (j + 1)
    have hR : 0 < R := by positivity
    refine ⟨M * 24 + M / R, by positivity, fun t z hz_norm hz_re η hη ↦ ?_⟩
    have h2pow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ, mul_comm]
    have hR_add : R + R = ((1 : ℝ) / 1000) / (2 : ℝ) ^ j := by
      dsimp only [R]; rw [h2pow]; ring
    have hη_prev : ‖η‖ ≤ ((1 : ℝ) / 1000) / (2 : ℝ) ^ j := by linarith
    have hη_r0 : ‖η‖ ≤ (1 : ℝ) / 1000 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      have h2 : R ≤ (1 : ℝ) / 1000 := div_le_self (by norm_num) h1
      exact hη.trans h2
    have hV := exp_smul_mem_V hn hz_norm hz_re hη_r0
    have hH_le : ‖nscH hn t (Complex.exp η • z)‖ ≤ 24 :=
      norm_nscH_le_of_mem_V hn t hV.1 hV.2
    have hP_le : ‖nscPoly hn j t (Complex.exp η • z)‖ ≤ M :=
      hM t z hz_norm hz_re η hη_prev
    have hTD_le : ‖totalDeriv (nscPoly hn j t) (Complex.exp η • z)‖ ≤ M / R := by
      let φ : ℂ → ℂ := fun ξ ↦ nscPoly hn j t (Complex.exp ξ • z)
      have hφ_diff : Differentiable ℂ φ :=
        (differentiable_nscPoly hn j t).comp (Complex.differentiable_exp.smul_const z)
      have hderiv_eq : deriv φ η = totalDeriv (nscPoly hn j t) (Complex.exp η • z) := by
        have h := deriv_comp_exp_smul (ρ := 1) (η := η) (z := z)
          (differentiable_nscPoly hn j t (Complex.exp (1 * η) • z))
        simpa [φ] using h
      rw [← hderiv_eq]
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hφ_diff.diffContOnCl ?_
      intro ζ hζ
      have hζ_norm : ‖ζ‖ ≤ ((1 : ℝ) / 1000) / (2 : ℝ) ^ j := by
        have hdist : ‖ζ - η‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hζ
        have htri : ‖ζ‖ ≤ ‖ζ - η‖ + ‖η‖ := by
          calc ‖ζ‖ = ‖(ζ - η) + η‖ := by congr 1; abel
            _ ≤ ‖ζ - η‖ + ‖η‖ := norm_add_le _ _
        linarith
      exact hM t z hz_norm hz_re ζ hζ_norm
    simp only [nscPoly]
    calc ‖nscPoly hn j t (Complex.exp η • z) * nscH hn t (Complex.exp η • z) +
            totalDeriv (nscPoly hn j t) (Complex.exp η • z)‖
        ≤ ‖nscPoly hn j t (Complex.exp η • z) * nscH hn t (Complex.exp η • z)‖ +
            ‖totalDeriv (nscPoly hn j t) (Complex.exp η • z)‖ := norm_add_le _ _
      _ = ‖nscPoly hn j t (Complex.exp η • z)‖ * ‖nscH hn t (Complex.exp η • z)‖ +
            ‖totalDeriv (nscPoly hn j t) (Complex.exp η • z)‖ := by rw [norm_mul]
      _ ≤ M * 24 + M / R :=
          add_le_add (mul_le_mul hP_le hH_le (norm_nonneg _) hM0) hTD_le

private lemma tendsto_norm_nscF_p2 {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun t ↦ ‖nscF hn t ((2 : ℂ) • EuclideanSpace.single ⟨0, by omega⟩ 1)‖)
      atTop atTop := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let p₂ : EuclideanSpace ℂ (Fin n) := (2 : ℂ) • EuclideanSpace.single i₀ 1
  have hne : i₁ ≠ i₀ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  have hp₂0 : p₂ ⟨0, by omega⟩ = 2 := by simp [p₂, i₀]
  have hp₂1 : p₂ ⟨1, by omega⟩ = 0 := by
    change (2 : ℂ) * (EuclideanSpace.single i₀ (1 : ℂ) i₁) = 0
    simp [hne]
  have hre_ge : ∀ t : ℕ, Real.exp (-1) * Real.sqrt ((t : ℝ) + 1) ≤ (nscG hn t p₂).re := by
    intro t
    let c : ℝ := (t : ℝ) + 1
    have hc : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hc_pos : 0 < c := by linarith
    let ψ : ℝ → ℝ := fun s ↦ 2 * c * Real.exp (-c * (2 * s - 1) ^ 2)
    have hψ_cont : Continuous ψ :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const |>.pow 2)))
    have hψ_nn : ∀ s, 0 ≤ ψ s := fun s ↦ by dsimp [ψ]; positivity
    have hg_eq : nscG hn t p₂ = ((∫ s in (0 : ℝ)..1, ψ s : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      unfold nscG
      congr 1; ext s
      have hq : nscQuad hn ((s : ℂ) • p₂) = (((2 * s - 1) ^ 2 : ℝ) : ℂ) := by
        unfold nscQuad
        simp only [PiLp.smul_apply, smul_eq_mul, hp₂0, hp₂1, mul_zero, zero_pow two_ne_zero,
          add_zero]
        push_cast; ring
      unfold nscP
      rw [hp₂0, hq]
      dsimp only [ψ, c]
      push_cast; ring
    rw [hg_eq, Complex.ofReal_re]
    let a : ℝ := 1 / 2
    let b : ℝ := 1 / 2 + 1 / (2 * Real.sqrt c)
    have hsqrt_ge : 1 ≤ Real.sqrt c := by simpa using Real.sqrt_le_sqrt hc
    have hsqrt_pos : 0 < Real.sqrt c := by linarith
    have hab : a ≤ b := by
      dsimp [a, b]
      linarith [div_pos one_pos (mul_pos two_pos hsqrt_pos)]
    have hb1 : b ≤ 1 := by
      have hdiv : 1 / (2 * Real.sqrt c) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      dsimp [b]; linarith
    have hsplit1 : (∫ s in (0 : ℝ)..a, ψ s) + (∫ s in a..b, ψ s) = ∫ s in (0 : ℝ)..b, ψ s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable 0 a) (hψ_cont.intervalIntegrable a b)
    have hsplit2 : (∫ s in (0 : ℝ)..b, ψ s) + (∫ s in b..1, ψ s) = ∫ s in (0 : ℝ)..1, ψ s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable 0 b) (hψ_cont.intervalIntegrable b 1)
    have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..a, ψ s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ hψ_nn s
    have hnn2 : 0 ≤ ∫ s in b..1, ψ s :=
      intervalIntegral.integral_nonneg hb1 fun s _ ↦ hψ_nn s
    have hmid : Real.exp (-1) * Real.sqrt c ≤ ∫ s in a..b, ψ s := by
      have hconst : ∫ _ in a..b, (2 * c * Real.exp (-1) : ℝ) ≤ ∫ s in a..b, ψ s := by
        refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (hψ_cont.intervalIntegrable a b) fun s hs ↦ ?_
        dsimp only [ψ]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hs1 : 0 ≤ 2 * s - 1 := by dsimp [a] at hs; linarith [hs.1]
        have hs2 : 2 * s - 1 ≤ 1 / Real.sqrt c := by
          have h2 : 2 * b - 1 = 1 / Real.sqrt c := by dsimp [b]; field_simp; ring
          linarith [hs.2]
        have hsq : (2 * s - 1) ^ 2 ≤ 1 / c := by
          have h := pow_le_pow_left₀ hs1 hs2 2
          rwa [div_pow, one_pow, Real.sq_sqrt hc_pos.le] at h
        have hmul := mul_le_mul_of_nonneg_left hsq hc_pos.le
        rw [mul_one_div_cancel hc_pos.ne'] at hmul
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
      have hcalc : (b - a) * (2 * c * Real.exp (-1)) = Real.exp (-1) * Real.sqrt c := by
        have hba : b - a = 1 / (2 * Real.sqrt c) := by dsimp [a, b]; ring
        rw [hba]
        have hcsq : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc_pos.le).symm
        field_simp [hsqrt_pos.ne']
        linarith [hcsq]
      linarith
    linarith
  have hsqrt_top : Tendsto (fun t : ℕ ↦ Real.sqrt ((t : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hre_top : Tendsto (fun t : ℕ ↦ (nscG hn t p₂).re) atTop atTop :=
    tendsto_atTop_mono hre_ge (hsqrt_top.const_mul_atTop (Real.exp_pos (-1)))
  have hexp_top : Tendsto (fun t : ℕ ↦ Real.exp (nscG hn t p₂).re) atTop atTop :=
    Real.tendsto_exp_atTop.comp hre_top
  simpa [nscF, Complex.norm_exp] using hexp_top

/-- On any dimension `n ≥ 2`, there exist an open connected domain `U ⊆ ℂⁿ` containing
`Metric.ball 0 (1 / 8)` and a family `F : ℕ → ℂⁿ → ℂ` of globally non-vanishing entire functions
satisfying `F t 0 = 1` for all `t` such that for every order `k`, every total differential
monomial exponent tuple `m : Fin k → ℕ`, and every finite set `S : Finset ℂ`, both
`‖totalDiffMonomial m (F t) z‖` and `‖iterTotalDeriv k (F t) z‖` are uniformly bounded on
`{z ∈ U | F t z ∈ S}`, yet `F` is not a normal family on `U`. -/
theorem counterexample_totalDiffMonomial_non_starConvex_domain {n : ℕ} (hn : 2 ≤ n) :
    ∃ (U : Set (EuclideanSpace ℂ (Fin n))) (F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ),
      IsOpen U ∧ IsConnected U ∧
      Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 8) ⊆ U ∧
      (∀ t, Differentiable ℂ (F t)) ∧
      (∀ t z, F t z ≠ 0) ∧
      (∀ t, F t 0 = 1) ∧
      (∀ (k : ℕ) (m : Fin k → ℕ) (S : Finset ℂ),
        ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ z ∈ U, F t z ∈ S →
          ‖totalDiffMonomial m (F t) z‖ ≤ C) ∧
      (∀ (k : ℕ) (S : Finset ℂ),
        ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ z ∈ U, F t z ∈ S →
          ‖iterTotalDeriv k (F t) z‖ ≤ C) ∧
      ¬ Complex.IsNormalFamilyOn F U := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  let U_raw : Set (EuclideanSpace ℂ (Fin n)) :=
    {z | ‖z‖ < 5 ∧ (1 / 2 : ℝ) < (nscQuad hn z).re}
  let U : Set (EuclideanSpace ℂ (Fin n)) := connectedComponentIn U_raw 0
  have hU_raw_open : IsOpen U_raw :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_nscQuad hn)))
  have h0_raw : (0 : EuclideanSpace ℂ (Fin n)) ∈ U_raw := by
    refine ⟨by norm_num, ?_⟩
    simp [nscQuad]; norm_num
  have hU_open : IsOpen U :=
    locallyConnectedSpace_iff_connectedComponentIn_open.mp inferInstance U_raw hU_raw_open 0 h0_raw
  have hU_conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr h0_raw
  have hU_sub : U ⊆ U_raw := connectedComponentIn_subset U_raw 0
  have hball_raw : Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 8) ⊆ U_raw := by
    intro z hz
    have hzn : ‖z‖ < 1 / 8 := mem_ball_zero_iff.mp hz
    have hz0 : ‖z i₀‖ < 1 / 8 := (PiLp.norm_apply_le z i₀).trans_lt hzn
    have hz1 : ‖z i₁‖ < 1 / 8 := (PiLp.norm_apply_le z i₁).trans_lt hzn
    have hre0 : |(z i₀).re| < 1 / 8 := (Complex.abs_re_le_norm (z i₀)).trans_lt hz0
    have him0 : |(z i₀).im| < 1 / 8 := (Complex.abs_im_le_norm (z i₀)).trans_lt hz0
    have him1 : |(z i₁).im| < 1 / 8 := (Complex.abs_im_le_norm (z i₁)).trans_lt hz1
    have hre0_ub : (z i₀).re < 1 / 8 := (abs_lt.mp hre0).2
    have him0_sq : (z i₀).im ^ 2 < (1 / 8 : ℝ) ^ 2 := by
      have h := sq_lt_sq' (abs_lt.mp him0).1 (abs_lt.mp him0).2
      simpa using h
    have him1_sq : (z i₁).im ^ 2 < (1 / 8 : ℝ) ^ 2 := by
      have h := sq_lt_sq' (abs_lt.mp him1).1 (abs_lt.mp him1).2
      simpa using h
    have hq_re : (nscQuad hn z).re =
        ((z i₀).re - 1) ^ 2 - (z i₀).im ^ 2 + (z i₁).re ^ 2 - (z i₁).im ^ 2 := by
      unfold nscQuad
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, sub_zero]
      ring
    refine ⟨by linarith, ?_⟩
    rw [hq_re]
    nlinarith [sq_nonneg (z i₁).re]
  have hball_U : Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 8) ⊆ U :=
    (convex_ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 8)).isPreconnected.subset_connectedComponentIn
      (mem_ball_self (by norm_num)) hball_raw
  have h0_U : (0 : EuclideanSpace ℂ (Fin n)) ∈ U := hball_U (mem_ball_self (by norm_num))
  let p₂ : EuclideanSpace ℂ (Fin n) := (2 : ℂ) • EuclideanSpace.single i₀ 1
  have hp₂_U : p₂ ∈ U := by
    let γ₁ : ℝ → EuclideanSpace ℂ (Fin n) := fun s ↦
      (s : ℂ) • EuclideanSpace.single i₀ 1 + ((2 * s : ℝ) : ℂ) • EuclideanSpace.single i₁ 1
    let γ₂ : ℝ → EuclideanSpace ℂ (Fin n) := fun s ↦
      (2 : ℂ) • EuclideanSpace.single i₀ 1 + ((2 * s : ℝ) : ℂ) • EuclideanSpace.single i₁ 1
    have hγ₁_cont : Continuous γ₁ :=
      (Complex.continuous_ofReal.smul continuous_const).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).smul
          continuous_const)
    have hγ₂_cont : Continuous γ₂ :=
      continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).smul
          continuous_const)
    have hnorm_two : ∀ (a b : ℝ),
        ‖(a : ℂ) • EuclideanSpace.single i₀ (1 : ℂ) +
          (b : ℂ) • EuclideanSpace.single i₁ (1 : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      rw [EuclideanSpace.norm_sq_eq]
      let v : EuclideanSpace ℂ (Fin n) :=
        (a : ℂ) • EuclideanSpace.single i₀ 1 + (b : ℂ) • EuclideanSpace.single i₁ 1
      have hv : ∀ j : Fin n, ‖v j‖ ^ 2 =
          (if j = i₀ then a ^ 2 else 0) + (if j = i₁ then b ^ 2 else 0) := by
        intro j
        by_cases hj0 : j = i₀
        · subst hj0
          simp [v, hi_ne]
        · by_cases hj1 : j = i₁
          · subst hj1
            simp [v, hi_ne.symm]
          · simp [v, hj0, hj1]
      change ∑ j : Fin n, ‖v j‖ ^ 2 = a ^ 2 + b ^ 2
      simp [hv, Finset.sum_add_distrib]
    have hγ₁_raw : γ₁ '' Set.Icc (0 : ℝ) 2 ⊆ U_raw := by
      rintro _ ⟨s, ⟨hs0, hs2⟩, rfl⟩
      have hnsq : ‖γ₁ s‖ ^ 2 = 5 * s ^ 2 := by
        have h := hnorm_two s (2 * s)
        change ‖(s : ℂ) • EuclideanSpace.single i₀ (1 : ℂ) +
          ((2 * s : ℝ) : ℂ) • EuclideanSpace.single i₁ (1 : ℂ)‖ ^ 2 = 5 * s ^ 2
        rw [h]; ring
      have hnlt : ‖γ₁ s‖ < 5 := by nlinarith [norm_nonneg (γ₁ s)]
      have hq : (nscQuad hn (γ₁ s)).re = 5 * s ^ 2 - 2 * s + 1 := by
        unfold nscQuad
        have h0 : γ₁ s ⟨0, by omega⟩ = (s : ℂ) := by
          change (s : ℂ) * EuclideanSpace.single i₀ (1 : ℂ) i₀ +
            ((2 * s : ℝ) : ℂ) * EuclideanSpace.single i₁ (1 : ℂ) i₀ = (s : ℂ)
          simp [hi_ne]
        have h1 : γ₁ s ⟨1, by omega⟩ = ((2 * s : ℝ) : ℂ) := by
          change (s : ℂ) * EuclideanSpace.single i₀ (1 : ℂ) i₁ +
            ((2 * s : ℝ) : ℂ) * EuclideanSpace.single i₁ (1 : ℂ) i₁ = ((2 * s : ℝ) : ℂ)
          simp [hi_ne.symm]
        rw [h0, h1]
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
        ring
      refine ⟨hnlt, ?_⟩
      rw [hq]
      nlinarith [sq_nonneg (s - 1 / 5)]
    have hγ₂_raw : γ₂ '' Set.Icc (0 : ℝ) 2 ⊆ U_raw := by
      rintro _ ⟨s, ⟨hs0, hs2⟩, rfl⟩
      have hnsq : ‖γ₂ s‖ ^ 2 = 4 + 4 * s ^ 2 := by
        have h := hnorm_two 2 (2 * s)
        have hcast : ((2 : ℝ) : ℂ) = 2 := by norm_num
        rw [hcast] at h
        change ‖(2 : ℂ) • EuclideanSpace.single i₀ (1 : ℂ) +
          ((2 * s : ℝ) : ℂ) • EuclideanSpace.single i₁ (1 : ℂ)‖ ^ 2 = 4 + 4 * s ^ 2
        rw [h]; ring
      have hnlt : ‖γ₂ s‖ < 5 := by nlinarith [norm_nonneg (γ₂ s)]
      have hq : (nscQuad hn (γ₂ s)).re = 1 + 4 * s ^ 2 := by
        unfold nscQuad
        have h0 : γ₂ s ⟨0, by omega⟩ = 2 := by
          change (2 : ℂ) * EuclideanSpace.single i₀ (1 : ℂ) i₀ +
            ((2 * s : ℝ) : ℂ) * EuclideanSpace.single i₁ (1 : ℂ) i₀ = 2
          simp [hi_ne]
        have h1 : γ₂ s ⟨1, by omega⟩ = ((2 * s : ℝ) : ℂ) := by
          change (2 : ℂ) * EuclideanSpace.single i₀ (1 : ℂ) i₁ +
            ((2 * s : ℝ) : ℂ) * EuclideanSpace.single i₁ (1 : ℂ) i₁ = ((2 * s : ℝ) : ℂ)
          simp [hi_ne.symm]
        rw [h0, h1]
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
          Complex.re_ofNat, Complex.im_ofNat]
        ring
      refine ⟨hnlt, ?_⟩
      rw [hq]
      nlinarith [sq_nonneg s]
    have hγ₁_sub : γ₁ '' Set.Icc (0 : ℝ) 2 ⊆ U := by
      refine (isPreconnected_Icc.image γ₁ hγ₁_cont.continuousOn).subset_connectedComponentIn ?_
        hγ₁_raw
      exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp [γ₁]⟩
    have hp₁_U : γ₁ 2 ∈ U := hγ₁_sub ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hcomp_eq : connectedComponentIn U_raw (γ₁ 2) = U :=
      (connectedComponentIn_eq hp₁_U).symm
    have hγ₂_sub : γ₂ '' Set.Icc (0 : ℝ) 2 ⊆ U := by
      rw [← hcomp_eq]
      refine (isPreconnected_Icc.image γ₂ hγ₂_cont.continuousOn).subset_connectedComponentIn ?_
        hγ₂_raw
      refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
      simp only [γ₁, γ₂, Complex.ofReal_ofNat]
    exact hγ₂_sub ⟨0, ⟨le_rfl, by norm_num⟩, by simp [γ₂, p₂]⟩
  have hiter_bound : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ∀ z ∈ U,
      ‖iterTotalDeriv j (nscF hn t) z‖ ≤ M * ‖nscF hn t z‖ := by
    intro j
    obtain ⟨M, hM0, hM⟩ := exists_bound_nscPoly hn j
    refine ⟨M, hM0, fun t z hz ↦ ?_⟩
    have hz_raw := hU_sub hz
    have h0_le : ‖(0 : ℂ)‖ ≤ ((1 : ℝ) / 1000) / (2 : ℝ) ^ j := by rw [norm_zero]; positivity
    have hP := hM t z hz_raw.1 hz_raw.2 0 h0_le
    simp only [Complex.exp_zero, one_smul] at hP
    rw [iterTotalDeriv_nscF hn j t z, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hP (norm_nonneg _)
  have hF0_eq : ∀ t, nscF hn t 0 = 1 := fun t ↦ by
    have hg0 : nscG hn t 0 = 0 := by simp [nscG]
    simp [nscF, hg0]
  refine ⟨U, nscF hn, hU_open, hU_conn, hball_U, differentiable_nscF hn,
    fun t z ↦ Complex.exp_ne_zero _, hF0_eq, ?_, ?_, ?_⟩
  · intro k m S
    choose M hM0 hM using fun j : Fin k ↦ hiter_bound (j.1 + 1)
    let K : ℝ := ∑ c ∈ S, ‖c‖
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hpos : 0 < (∏ j : Fin k, (M j * K) ^ m j) + 1 :=
      add_pos_of_nonneg_of_pos
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (mul_nonneg (hM0 j) hK0) _) zero_lt_one
    refine ⟨(∏ j : Fin k, (M j * K) ^ m j) + 1, hpos, fun t z hz hmem ↦ ?_⟩
    have hFz : ‖nscF hn t z‖ ≤ K :=
      Finset.single_le_sum (f := fun c : ℂ ↦ ‖c‖) (fun _ _ ↦ norm_nonneg _) hmem
    rw [totalDiffMonomial_def]; dsimp only
    rw [norm_prod]
    have hprod : ∏ j : Fin k, ‖iterTotalDeriv (j.1 + 1) (nscF hn t) z ^ m j‖ ≤
        ∏ j : Fin k, (M j * K) ^ m j := by
      gcongr with j _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((hM j t z hz).trans (mul_le_mul_of_nonneg_left hFz (hM0 j))) (m j)
    linarith
  · intro k S
    obtain ⟨M, hM0, hM⟩ := hiter_bound k
    let K : ℝ := ∑ c ∈ S, ‖c‖
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine ⟨M * K + 1, by positivity, fun t z hz hmem ↦ ?_⟩
    have hFz : ‖nscF hn t z‖ ≤ K :=
      Finset.single_le_sum (f := fun c : ℂ ↦ ‖c‖) (fun _ _ ↦ norm_nonneg _) hmem
    linarith [(hM t z hz).trans (mul_le_mul_of_nonneg_left hFz hM0)]
  · have hF0 : ∀ t, ‖nscF hn t 0‖ ≤ 1 := fun t ↦ by rw [hF0_eq t, norm_one]
    exact not_isNormalFamilyOn_of_norm_le_and_unbounded h0_U hp₂_U hF0 (tendsto_norm_nscF_p2 hn)

end NonStarConvexCounterexample

/-! ### 3. Coordinate-Power Helpers, Local Non-Vanishing Counterexample, and Sharpness Example -/

section Counterexamples

private lemma iterTotalDeriv_const_mul {n : ℕ} (l : ℕ) (c : ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    iterTotalDeriv l (fun w ↦ c * f w) z = c * iterTotalDeriv l f z := by
  induction l generalizing z with
  | zero => simp
  | succ l ih =>
    rw [iterTotalDeriv_succ, iterTotalDeriv_succ,
      show iterTotalDeriv l (fun w ↦ c * f w) = fun w ↦ c * iterTotalDeriv l f w from funext ih,
      totalDeriv_const_mul]

private lemma iterTotalDeriv_add {n : ℕ} (l : ℕ) {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (z : EuclideanSpace ℂ (Fin n)) :
    iterTotalDeriv l (fun w ↦ f w + g w) z = iterTotalDeriv l f z + iterTotalDeriv l g z := by
  induction l generalizing z with
  | zero => simp
  | succ l ih =>
    rw [iterTotalDeriv_succ, iterTotalDeriv_succ, iterTotalDeriv_succ,
      show iterTotalDeriv l (fun w ↦ f w + g w) =
        fun w ↦ iterTotalDeriv l f w + iterTotalDeriv l g w from funext ih,
      totalDeriv_add (differentiable_iterTotalDeriv l hf z)
        (differentiable_iterTotalDeriv l hg z)]

private lemma totalDeriv_coord_pow {n : ℕ} (i : Fin n) (d : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    totalDeriv (fun w : EuclideanSpace ℂ (Fin n) ↦ w i ^ d) z = (d : ℂ) * z i ^ d := by
  let e : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj i
  have h1 := (hasDerivAt_pow d (e z)).comp_hasFDerivAt z e.hasFDerivAt
  rw [totalDeriv_def]; dsimp only
  rw [show (fun w : EuclideanSpace ℂ (Fin n) ↦ w i ^ d) = (fun x : ℂ ↦ x ^ d) ∘ e from rfl,
    h1.fderiv]
  cases d with
  | zero => simp
  | succ d => simp [e, pow_succ]; ring

private lemma iterTotalDeriv_coord_pow {n : ℕ} (i : Fin n) (d l : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    iterTotalDeriv l (fun w : EuclideanSpace ℂ (Fin n) ↦ w i ^ d) z = (d : ℂ) ^ l * z i ^ d := by
  induction l generalizing z with
  | zero => simp
  | succ l ih =>
    rw [iterTotalDeriv_succ,
      show iterTotalDeriv l (fun w : EuclideanSpace ℂ (Fin n) ↦ w i ^ d) =
        fun w ↦ (d : ℂ) ^ l * w i ^ d from funext ih,
      totalDeriv_const_mul, totalDeriv_coord_pow, pow_succ, mul_assoc]

/-- Counterexample for every higher order `k ≥ 2` under local non-vanishing: on the unit disc
`Metric.ball 0 1 ⊆ ℂ¹`, the family `F t z = (t + 1) (z₀ - 1/2) (2^{k-1} - 1/2 - z₀)` is
holomorphic on `ball 0 1`, non-vanishing on `ball 0 (1 / 4) ⊆ ball 0 1`, vanishes at
`z₀ = 1/2 ∈ ball 0 1` for every `t`, satisfies a uniform bound on
`‖D_*^k (F t) z‖ = ‖M_{D_*}[F t] z‖` over `F t z ∈ S` for every finite set `S : Finset ℂ`, yet is
not a normal family on `ball 0 1`. -/
theorem counterexample_totalDiffMonomial_local_zeroFree_higher_order {k : ℕ} (hk : 2 ≤ k) :
    ∃ (F : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ) (m : Fin k → ℕ),
      totalDiffMonomialDeg m = 1 ∧
      Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) (1 / 4) ⊆ Metric.ball 0 1 ∧
      (∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 1)) ∧
      (∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) (1 / 4), F t z ≠ 0) ∧
      (∀ t, ∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1, F t z = 0) ∧
      (∀ S : Finset ℂ, ∃ C : ℝ, 0 < C ∧
        ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1, F t z ∈ S →
          ‖iterTotalDeriv k (F t) z‖ ≤ C ∧ ‖totalDiffMonomial m (F t) z‖ ≤ C) ∧
      ¬ Complex.IsNormalFamilyOn F (Metric.ball 0 1) := by
  classical
  let a : ℂ := (2 : ℂ) ^ (k - 1) - 1 / 2
  let F : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ :=
    fun t z ↦ ((t : ℂ) + 1) * ((z 0 - 1 / 2) * (a - z 0))
  let m : Fin k → ℕ := Pi.single (⟨k - 1, by omega⟩ : Fin k) 1
  have hk1 : 1 ≤ k := by omega
  have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k - 1)
  have ha_norm : ‖a‖ = (2 : ℝ) ^ (k - 1) - 1 / 2 := by
    rw [show a = (((2 : ℝ) ^ (k - 1) - 1 / 2 : ℝ) : ℂ) by dsimp [a]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hF_diff : ∀ t, Differentiable ℂ (F t) := fun t ↦ by
    let e : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj 0
    exact (differentiable_const _).mul ((e.differentiable.sub (differentiable_const _)).mul
      ((differentiable_const _).sub e.differentiable))
  have hF_nz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) (1 / 4), F t z ≠ 0 := by
    intro t z hz
    have hz0 : ‖z 0‖ < 1 / 4 := (PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz)
    refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero t) (mul_ne_zero ?_ ?_)
    · exact fun h0 ↦ by rw [sub_eq_zero.mp h0] at hz0; norm_num at hz0
    · exact fun h0 ↦ by rw [(sub_eq_zero.mp h0).symm, ha_norm] at hz0; linarith
  have hD_eq : ∀ t z, (a - z 0) * iterTotalDeriv k (F t) z = -(2 : ℂ) ^ k * z 0 * F t z := by
    intro t z
    let e : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj 0
    have hpoly : F t = fun w ↦ ((t : ℂ) + 1) *
        (((-1 : ℂ) * w 0 ^ 2 + (a + 1 / 2) * w 0 ^ 1) + (-(a / 2)) * w 0 ^ 0) := by
      funext w; dsimp [F]; ring
    have hd2 : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin 1) ↦ (-1 : ℂ) * w 0 ^ 2) :=
      (differentiable_const _).fun_mul (e.differentiable.fun_pow 2)
    have hd1 : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin 1) ↦ (a + 1 / 2) * w 0 ^ 1) :=
      (differentiable_const _).fun_mul (e.differentiable.fun_pow 1)
    have hd0 : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin 1) ↦ (-(a / 2)) * w 0 ^ 0) :=
      (differentiable_const _).fun_mul (e.differentiable.fun_pow 0)
    conv_lhs => rw [hpoly]
    rw [iterTotalDeriv_const_mul, iterTotalDeriv_add k (hd2.fun_add hd1) hd0,
      iterTotalDeriv_add k hd2 hd1, iterTotalDeriv_const_mul, iterTotalDeriv_const_mul,
      iterTotalDeriv_const_mul, iterTotalDeriv_coord_pow, iterTotalDeriv_coord_pow,
      iterTotalDeriv_coord_pow]
    have h2k : (2 : ℂ) ^ k = 2 * (2 : ℂ) ^ (k - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk1]
    simp only [Nat.cast_ofNat, Nat.cast_one, one_pow, pow_one, Nat.cast_zero,
      zero_pow (by omega : k ≠ 0), zero_mul, mul_zero, add_zero,
      show a + 1 / 2 = (2 : ℂ) ^ (k - 1) by dsimp [a]; ring]
    dsimp [F]; rw [h2k]; ring
  have hbd : ∀ S : Finset ℂ, ∃ C : ℝ, 0 < C ∧
      ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1, F t z ∈ S →
        ‖iterTotalDeriv k (F t) z‖ ≤ C ∧ ‖totalDiffMonomial m (F t) z‖ ≤ C := by
    intro S
    let M : ℝ := ∑ c ∈ S, ‖c‖
    refine ⟨(2 : ℝ) ^ (k + 1) * M + 1, by positivity, fun t z hz hmem ↦ ?_⟩
    have hz0 : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz)
    have ha_sub : (1 / 2 : ℝ) ≤ ‖a - z 0‖ := by
      have htri := norm_sub_norm_le a (z 0); rw [ha_norm] at htri; linarith
    have hFz_le : ‖F t z‖ ≤ M :=
      Finset.single_le_sum (f := fun c : ℂ ↦ ‖c‖) (fun _ _ ↦ norm_nonneg _) hmem
    have hnorm_id := congrArg norm (hD_eq t z)
    simp only [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat] at hnorm_id
    have hle : ‖iterTotalDeriv k (F t) z‖ ≤ (2 : ℝ) ^ (k + 1) * M + 1 := by
      have h1 : (1 / 2 : ℝ) * ‖iterTotalDeriv k (F t) z‖ ≤ (2 : ℝ) ^ k * ‖z 0‖ * ‖F t z‖ := by
        rw [← hnorm_id]; exact mul_le_mul_of_nonneg_right ha_sub (norm_nonneg _)
      have h2 : (2 : ℝ) ^ k * ‖z 0‖ * ‖F t z‖ ≤ (2 : ℝ) ^ k * M := by
        have h2a : (2 : ℝ) ^ k * ‖z 0‖ ≤ (2 : ℝ) ^ k := by
          simpa using mul_le_mul_of_nonneg_left hz0.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
        exact mul_le_mul h2a hFz_le (norm_nonneg _) (by positivity)
      rw [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by rw [pow_succ, mul_comm]]
      linarith
    have hm_eq : totalDiffMonomial m (F t) z = iterTotalDeriv k (F t) z := by
      rw [show m = Pi.single (⟨k - 1, by omega⟩ : Fin k) 1 from rfl,
        totalDiffMonomial_single, Nat.sub_add_cancel hk1]
    exact ⟨hle, by rwa [hm_eq]⟩
  let z₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℂ)
  have hz₀_mem : z₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
    rw [mem_ball_zero_iff]; simp [z₀]; norm_num
  have hnot : ¬ Complex.IsNormalFamilyOn F (Metric.ball 0 1) := by
    have hunb : Tendsto (fun t ↦ ‖F t 0‖) atTop atTop := by
      have hadd : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      refine tendsto_atTop_mono (fun t ↦ ?_)
        (hadd.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 4))
      rw [show F t 0 = (((t : ℝ) + 1 : ℝ) : ℂ) * (-1 / 2) * a by dsimp [F]; push_cast; ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1), ha_norm,
        show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      nlinarith
    exact not_isNormalFamilyOn_of_zero_and_unbounded hz₀_mem (mem_ball_self one_pos)
      (fun t ↦ by simp [F, z₀]) hunb
  exact ⟨F, m, totalDiffMonomialDeg_single ⟨k - 1, by omega⟩,
    Metric.ball_subset_ball (by norm_num), fun t ↦ (hF_diff t).differentiableOn, hF_nz,
    fun t ↦ ⟨z₀, hz₀_mem, by simp [F, z₀]⟩, hbd, hnot⟩

/-- Sharpness example showing non-vanishing near the origin cannot be omitted: on
`Metric.ball 0 1 ⊆ ℂ⁴`, the family `F t z = (t + 1) (z₀³ + z₁³ + z₂³ + z₃³)` vanishes at `0`,
satisfies `D_* (F t) * D_*^k (F t) = 3^{k + 1} (F t)²` (hence is uniformly bounded on `F t z ∈ S`
for every finite set `S : Finset ℂ`), and is not normal on `Metric.ball 0 1`. -/
theorem example_totalDiffMonomial_zeroFree_essential {k : ℕ} (hk : 1 ≤ k) :
    let F : ℕ → EuclideanSpace ℂ (Fin 4) → ℂ :=
      fun t z ↦ ((t : ℂ) + 1) * (z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3 + z 3 ^ 3)
    let m : Fin k → ℕ :=
      Pi.single (⟨0, by omega⟩ : Fin k) 1 + Pi.single (⟨k - 1, by omega⟩ : Fin k) 1
    totalDiffMonomialDeg m = 2 ∧
      (∀ t z, totalDiffMonomial m (F t) z = totalDeriv (F t) z * iterTotalDeriv k (F t) z) ∧
      (∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 1)) ∧
      (∀ t, F t 0 = 0) ∧
      (∀ t z, totalDeriv (F t) z * iterTotalDeriv k (F t) z = (3 : ℂ) ^ (k + 1) * F t z ^ 2) ∧
      (∀ S : Finset ℂ, ∃ C : ℝ, 0 < C ∧
        ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 4)) 1, F t z ∈ S →
          ‖totalDeriv (F t) z * iterTotalDeriv k (F t) z‖ ≤ C) ∧
      ¬ Complex.IsNormalFamilyOn F (Metric.ball 0 1) := by
  intro F m
  have hm_deg : totalDiffMonomialDeg m = 2 := by
    rw [totalDiffMonomialDeg_eq]
    simp_rw [m, Pi.add_apply]
    rw [Finset.sum_add_distrib]
    change totalDiffMonomialDeg (Pi.single (⟨0, by omega⟩ : Fin k) 1) +
        totalDiffMonomialDeg (Pi.single (⟨k - 1, by omega⟩ : Fin k) 1) = 2
    rw [totalDiffMonomialDeg_single, totalDiffMonomialDeg_single]
  have hm_val : ∀ t z, totalDiffMonomial m (F t) z =
      totalDeriv (F t) z * iterTotalDeriv k (F t) z := fun t z ↦ by
    rw [totalDiffMonomial_def]; dsimp only
    simp_rw [m, Pi.add_apply, pow_add]
    rw [Finset.prod_mul_distrib]
    change totalDiffMonomial (Pi.single (⟨0, by omega⟩ : Fin k) 1) (F t) z *
        totalDiffMonomial (Pi.single (⟨k - 1, by omega⟩ : Fin k) 1) (F t) z = _
    rw [totalDiffMonomial_single, totalDiffMonomial_single, Nat.sub_add_cancel hk]; rfl
  have hp_diff : ∀ i : Fin 4, Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 4) ↦ z i ^ 3) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.fun_pow 3
  have hF_diff : ∀ t, Differentiable ℂ (F t) := fun t ↦
    (differentiable_const _).fun_mul
      ((((hp_diff 0).fun_add (hp_diff 1)).fun_add (hp_diff 2)).fun_add (hp_diff 3))
  have hiter : ∀ l t z, iterTotalDeriv l (F t) z = (3 : ℂ) ^ l * F t z := fun l t z ↦ by
    dsimp [F]
    rw [iterTotalDeriv_const_mul,
      iterTotalDeriv_add l (((hp_diff 0).fun_add (hp_diff 1)).fun_add (hp_diff 2)) (hp_diff 3),
      iterTotalDeriv_add l ((hp_diff 0).fun_add (hp_diff 1)) (hp_diff 2),
      iterTotalDeriv_add l (hp_diff 0) (hp_diff 1),
      iterTotalDeriv_coord_pow, iterTotalDeriv_coord_pow,
      iterTotalDeriv_coord_pow, iterTotalDeriv_coord_pow]
    push_cast; ring
  have hprod : ∀ t z, totalDeriv (F t) z * iterTotalDeriv k (F t) z =
      (3 : ℂ) ^ (k + 1) * F t z ^ 2 := fun t z ↦ by
    have h1 : totalDeriv (F t) z = (3 : ℂ) * F t z := by
      simpa [iterTotalDeriv_succ] using hiter 1 t z
    rw [h1, hiter k t z, pow_succ]; ring
  refine ⟨hm_deg, hm_val, fun t ↦ (hF_diff t).differentiableOn, fun t ↦ by simp [F], hprod, ?_,
    ?_⟩
  · intro S
    let M : ℝ := ∑ c ∈ S, ‖c‖ ^ 2
    refine ⟨(3 : ℝ) ^ (k + 1) * M + 1, by positivity, fun t z _ hmem ↦ ?_⟩
    rw [hprod t z, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
    have hle : ‖F t z‖ ^ 2 ≤ M :=
      Finset.single_le_sum (f := fun c : ℂ ↦ ‖c‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
    linarith [mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (k + 1))]
  · let z₁ : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.single 0 (1 / 2 : ℂ)
    have hz₁_mem : z₁ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 4)) 1 := by
      rw [mem_ball_zero_iff]; simp [z₁]; norm_num
    have hunb : Tendsto (fun t ↦ ‖F t z₁‖) atTop atTop := by
      have heq : ∀ t : ℕ, ‖F t z₁‖ = (1 / 8 : ℝ) * ((t : ℝ) + 1) := fun t ↦ by
        have hval : F t z₁ = (((t : ℝ) + 1 : ℝ) : ℂ) * (1 / 8 : ℂ) := by
          have hz0 : z₁ 0 = 1 / 2 := by simp [z₁]
          have hz1 : z₁ 1 = 0 := by simp [z₁]
          have hz2 : z₁ 2 = 0 := by simp [z₁]
          have hz3 : z₁ 3 = 0 := by simp [z₁]
          dsimp [F]; rw [hz0, hz1, hz2, hz3]; push_cast; ring
        rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1)]
        norm_num; ring
      simp_rw [heq]
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num)
    exact not_isNormalFamilyOn_of_zero_and_unbounded (mem_ball_self one_pos) hz₁_mem
      (fun t ↦ by simp [F]) hunb

end Counterexamples

end Papers.arxiv_2606_24209
