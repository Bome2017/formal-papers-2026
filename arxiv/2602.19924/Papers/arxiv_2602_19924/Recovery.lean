module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muñoz-Cabello, T. Nishimura, R. Oset
   Sinha, "Recovery problem of parametrizations from Legendre data", arXiv:2602.19924v1,
   https://arxiv.org/abs/2602.19924v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19924.Defs
public import Papers.arxiv_2602_19924.SphereFrame
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Recovery Theorems for Regular and Pseudo Regular Frontals

This module formalizes Fact 1, Note 1, Eq. (1), Theorem 1, Theorem 2(1), and the Section 3
non-uniqueness remark from C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha,
*Recovery problem of parametrizations from Legendre data* (`arXiv:2602.19924`):

* **Fact 1**: Coordinate-free envelope characterization and canonical representation
  `f(x) = ω(x) + a(x) ν(x)` of envelopes created by hyperplane families `ℋ_{(ν, a)}`;
* **Height Derivative Identity and Coordinate-Free Recovery**: `da_x(v) = f(x) · dν_x(v)` and
  `recoverFromLegendreData ν a x = f(x)` at regular points `x ∈ Reg(ν)`;
* **Eq. (1) Spherical Frame Recovery**: Pullback recovery formula along a spherical coordinate
  chart `ν = ν^n ∘ θ` on `Reg(ν)`;
* **Theorem 1 and Theorem 2(1)**: Openness and density of `Reg(ν)` and `Reg(ν|_{Reg(f)})`,
  sequential limit recovery `recoverFromLegendreData ν a (x_i) → f(x)`, and uniqueness;
* **Note 1 and Section 3 Remark**: Regular frontals are frontals, counterexample and sharp repair
  for Note 1(2) (`Reg(f)` dense in `U`), and non-uniqueness of Legendre-data recovery for
  non-pseudo-regular frontals (parallel cuspidal edges).
-/

public section

noncomputable section

open Set Topology TopologicalSpace Filter
open scoped Matrix Real

namespace Papers.arxiv_2602_19924

section Helpers

private theorem inner_eq_sum {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u v = ∑ i : Fin m, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => mul_comm (v i) (u i)

private theorem norm_eq_one_of_inner_sq {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    (h : ∑ i : Fin m, (v i) ^ 2 = 1) : ‖v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq, h]

private theorem analyticOnNhd_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (F : ι → E → ℝ) {U : Set E}
    (hF : ∀ i ∈ s, AnalyticOnNhd ℝ (F i) U) :
    AnalyticOnNhd ℝ (fun x => ∑ i ∈ s, F i x) U := by
  classical
  induction s using Finset.induction with
  | empty => simpa using analyticOnNhd_const
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem analyticOnNhd_coord {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hg : AnalyticOnNhd ℝ g U) (k : Fin m) :
    AnalyticOnNhd ℝ (fun x => g x k) U :=
  fun x hx => (EuclideanSpace.proj (𝕜 := ℝ) k).analyticAt (g x) |>.comp (hg x hx)

private theorem analyticOnNhd_inner {n m : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U) :
    AnalyticOnNhd ℝ (fun x => inner ℝ (f x) (g x)) U := by
  have heq : (fun x => inner ℝ (f x) (g x)) = fun x => ∑ k : Fin m, f x k * g x k := by
    ext x
    exact inner_eq_sum (f x) (g x)
  rw [heq]
  exact analyticOnNhd_finset_sum Finset.univ (fun k x => f x k * g x k) fun k _ =>
    (analyticOnNhd_coord hf k).mul (analyticOnNhd_coord hg k)

private theorem isOpen_regularSet_of_analytic {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hU : IsOpen U) (hg : AnalyticOnNhd ℝ g U) :
    IsOpen (regularSet U g) :=
  isOpen_regularSet hU hg.fderiv.continuousOn

private theorem eqOn_of_closure_of_continuousOn {n m : ℕ}
    {U S : Set (EuclideanSpace ℝ (Fin n))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hU : IsOpen U) (hU_cl : U ⊆ closure S)
    (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U) (heq : EqOn f₁ f₂ S) :
    EqOn f₁ f₂ U := by
  intro x hx
  obtain ⟨xSeq, hxSeq_mem, hxSeq_tend⟩ := mem_closure_iff_seq_limit.mp (hU_cl hx)
  have h1 : Tendsto (fun i => f₁ (xSeq i)) atTop (𝓝 (f₁ x)) :=
    (hf₁.continuousAt (hU.mem_nhds hx)).tendsto.comp hxSeq_tend
  have h2 : Tendsto (fun i => f₂ (xSeq i)) atTop (𝓝 (f₂ x)) :=
    (hf₂.continuousAt (hU.mem_nhds hx)).tendsto.comp hxSeq_tend
  have h12 : (fun i => f₁ (xSeq i)) = fun i => f₂ (xSeq i) :=
    funext fun i => heq (hxSeq_mem i)
  rw [h12] at h1
  exact tendsto_nhds_unique h1 h2

private theorem isOpen_inter_dense {n : ℕ} {U A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA_open : IsOpen A) (hB_open : IsOpen B) (hAU : A ⊆ U)
    (hU_clA : U ⊆ closure A) (hU_clB : U ⊆ closure B) :
    IsOpen (A ∩ B) ∧ U ⊆ closure (A ∩ B) := by
  refine ⟨hA_open.inter hB_open, fun x hx => ?_⟩
  rw [mem_closure_iff]
  intro W hW_open hxW
  obtain ⟨y, hyW, hyA⟩ := mem_closure_iff.mp (hU_clA hx) W hW_open hxW
  obtain ⟨z, ⟨hzW, hzA⟩, hzB⟩ :=
    mem_closure_iff.mp (hU_clB (hAU hyA)) (W ∩ A) (hW_open.inter hA_open) ⟨hyW, hyA⟩
  exact ⟨z, hzW, hzA, hzB⟩

private theorem dense_inter_of_isOpen_left {n : ℕ} {U A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA_open : IsOpen A) (hAU : A ⊆ U) (hU_clB : U ⊆ closure B) :
    A ⊆ closure (A ∩ B) := by
  intro x hx
  rw [mem_closure_iff]
  intro W hW_open hxW
  obtain ⟨y, ⟨hyW, hyA⟩, hyB⟩ :=
    mem_closure_iff.mp (hU_clB (hAU hx)) (W ∩ A) (hW_open.inter hA_open) ⟨hxW, hx⟩
  exact ⟨y, hyW, hyA, hyB⟩

end Helpers

section DerivativeIdentities

/-- Differentiating `‖ν(y)‖ = 1` near `x` yields `ν(x) · dν_x(v) = 0` for all `v`. -/
theorem inner_nu_fderiv_nu_eq_zero {n m : ℕ}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : s ∈ 𝓝 x) (hν : DifferentiableAt ℝ ν x) (hunit : ∀ y ∈ s, ‖ν y‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (ν x) (fderiv ℝ ν x v) = 0 := by
  have hconst : (fun y => inner ℝ (ν y) (ν y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem hs fun y hy => by
      dsimp only
      rw [real_inner_self_eq_norm_sq, hunit y hy, one_pow]
  have h1 : HasFDerivAt (fun y => inner ℝ (ν y) (ν y)) (0 : _ →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hconst
  have h2 := HasFDerivAt.inner ℝ hν.hasFDerivAt hν.hasFDerivAt
  have heq := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) (h2.unique h1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at heq
  have hcomm : inner ℝ (fderiv ℝ ν x v) (ν x) = inner ℝ (ν x) (fderiv ℝ ν x v) :=
    real_inner_comm _ _
  rw [hcomm] at heq
  linarith

/-- Derivative identity for the height function `a(x) = f(x) · ν(x)`
(`_23022026_recovery.tex:939-944`): if `df_x(v) · ν(x) = 0`, then `da_x(v) = f(x) · dν_x(v)`. -/
theorem fderiv_heightFunction_eq_inner_fderiv_nu {n : ℕ}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hν : DifferentiableAt ℝ ν x)
    (horth : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ (fderiv ℝ f x v) (ν x) = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (heightFunction f ν) x v = inner ℝ (f x) (fderiv ℝ ν x v) := by
  have hderiv := HasFDerivAt.inner ℝ hf.hasFDerivAt hν.hasFDerivAt
  have hfun : (fun y => inner ℝ (f y) (ν y)) = heightFunction f ν :=
    funext fun y => (heightFunction_apply f ν y).symm
  rw [hfun] at hderiv
  have heq := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) hderiv.fderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at heq
  rw [horth v, add_zero] at heq
  exact heq

end DerivativeIdentities

section Fact1

/-- **Fact 1(2)** (`_23022026_recovery.tex:546-564`): If `f` is an envelope created by
`ℋ_{(ν, a)}` on an open set `U`, then `ω(x) := f(x) - a(x) ν(x)` is real-analytic on `U`,
satisfies `ω(x) · ν(x) = 0` and `da_x(v) = ω(x) · dν_x(v)` on `U`, and decomposes `f` as
`f(x) = ω(x) + a(x) ν(x)`. -/
theorem fact1_part2_envelope_representation {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hU : IsOpen U) (hν_an : AnalyticOnNhd ℝ ν U)
    (hν_unit : ∀ x ∈ U, ν x ∈ unitSphere n) (hf : IsEnvelope U ν a f) :
    let ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun x => f x - a x • ν x
    AnalyticOnNhd ℝ ω U ∧
      (∀ x ∈ U, inner ℝ (ω x) (ν x) = 0) ∧
      (∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ a x v = inner ℝ (ω x) (fderiv ℝ ν x v)) ∧
      (∀ x ∈ U, f x = ω x + a x • ν x) := by
  rw [isEnvelope_iff] at hf
  rcases hf with ⟨hf_an, hha, horth⟩
  have ha_an : AnalyticOnNhd ℝ a U := (analyticOnNhd_inner hf_an hν_an).congr hU hha
  refine ⟨hf_an.sub (ha_an.smul hν_an), ?_, ?_, fun x _ => (sub_add_cancel _ _).symm⟩
  · intro x hx
    have hnorm : inner ℝ (ν x) (ν x) = 1 := by
      rw [real_inner_self_eq_norm_sq, (mem_unitSphere_iff _).mp (hν_unit x hx), one_pow]
    rw [inner_sub_left, real_inner_smul_left, hha x hx, hnorm, mul_one, sub_self]
  · intro x hx v
    have hf_diff : DifferentiableAt ℝ f x := (hf_an x hx).differentiableAt
    have hν_diff : DifferentiableAt ℝ ν x := (hν_an x hx).differentiableAt
    have ha_eq : a =ᶠ[𝓝 x] heightFunction f ν :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => by rw [heightFunction_apply, hha y hy]
    rw [ha_eq.fderiv_eq, fderiv_heightFunction_eq_inner_fderiv_nu hf_diff hν_diff (horth x hx) v]
    have hperp : inner ℝ (ν x) (fderiv ℝ ν x v) = 0 :=
      inner_nu_fderiv_nu_eq_zero (hU.mem_nhds hx) hν_diff
        (fun y hy => (mem_unitSphere_iff _).mp (hν_unit y hy)) v
    rw [inner_sub_left, real_inner_smul_left, hperp, mul_zero, sub_zero]

/-- **Fact 1(1)** (`_23022026_recovery.tex:494-545`): The hyperplane family `ℋ_{(ν, a)}` creates
an envelope on an open set `U` iff there exists a real-analytic field `ω : U → ℝ^{n+1}` with
`ω(x) · ν(x) = 0` and `da_x(v) = ω(x) · dν_x(v)` on `U`. -/
theorem fact1_part1_envelope_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hν_an : AnalyticOnNhd ℝ ν U)
    (hν_unit : ∀ x ∈ U, ν x ∈ unitSphere n) (ha_an : AnalyticOnNhd ℝ a U) :
    (∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
        IsEnvelope U ν a f) ↔
      ∃ ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
        AnalyticOnNhd ℝ ω U ∧
          (∀ x ∈ U, inner ℝ (ω x) (ν x) = 0) ∧
          (∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n),
            fderiv ℝ a x v = inner ℝ (ω x) (fderiv ℝ ν x v)) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hω_an, hω_orth, hω_deriv, _⟩ :=
      fact1_part2_envelope_representation hU hν_an hν_unit hf
    exact ⟨fun x => f x - a x • ν x, hω_an, hω_orth, hω_deriv⟩
  · rintro ⟨ω, hω_an, hω_orth, hω_deriv⟩
    refine ⟨fun x => ω x + a x • ν x, ?_⟩
    rw [isEnvelope_iff]
    refine ⟨hω_an.add (ha_an.smul hν_an), ?_, ?_⟩
    · intro x hx
      have hnorm : inner ℝ (ν x) (ν x) = 1 := by
        rw [real_inner_self_eq_norm_sq, (mem_unitSphere_iff _).mp (hν_unit x hx), one_pow]
      rw [inner_add_left, real_inner_smul_left, hω_orth x hx, hnorm, zero_add, mul_one]
    · intro x hx v
      have hω_diff : DifferentiableAt ℝ ω x := (hω_an x hx).differentiableAt
      have ha_diff : DifferentiableAt ℝ a x := (ha_an x hx).differentiableAt
      have hν_diff : DifferentiableAt ℝ ν x := (hν_an x hx).differentiableAt
      have hsum : HasFDerivAt (fun y => ω y + a y • ν y)
          (fderiv ℝ ω x + (a x • fderiv ℝ ν x + (fderiv ℝ a x).smulRight (ν x))) x :=
        hω_diff.hasFDerivAt.add (ha_diff.hasFDerivAt.smul hν_diff.hasFDerivAt)
      have hdf : fderiv ℝ (fun y => ω y + a y • ν y) x v =
          fderiv ℝ ω x v + a x • fderiv ℝ ν x v + fderiv ℝ a x v • ν x := by
        have h := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] _ => L v) hsum.fderiv
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h
        rw [h, add_assoc]
      have hd_ων : HasFDerivAt (fun y => inner ℝ (ω y) (ν y)) (0 : _ →L[ℝ] ℝ) x :=
        (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hx) hω_orth)
      have hω_d_eq := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v)
        ((HasFDerivAt.inner ℝ hω_diff.hasFDerivAt hν_diff.hasFDerivAt).unique hd_ων)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, zero_apply] at hω_d_eq
      have hν_perp : inner ℝ (fderiv ℝ ν x v) (ν x) = 0 := by
        rw [real_inner_comm]
        exact inner_nu_fderiv_nu_eq_zero (hU.mem_nhds hx) hν_diff
          (fun y hy => (mem_unitSphere_iff _).mp (hν_unit y hy)) v
      have hnorm : inner ℝ (ν x) (ν x) = 1 := by
        rw [real_inner_self_eq_norm_sq, (mem_unitSphere_iff _).mp (hν_unit x hx), one_pow]
      rw [hdf, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hν_perp, hnorm, hω_deriv x hx v]
      linarith

end Fact1

section RecoveryFormulas

private theorem recoverFromLegendreData_eq_of_nhds {n : ℕ}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : s ∈ 𝓝 x)
    (hinj : Function.Injective (fderiv ℝ ν x))
    (hf : DifferentiableAt ℝ f x) (hν : DifferentiableAt ℝ ν x)
    (hν_unit : ∀ y ∈ s, ν y ∈ unitSphere n)
    (horth : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ (fderiv ℝ f x v) (ν x) = 0)
    (ha : a =ᶠ[𝓝 x] heightFunction f ν) :
    recoverFromLegendreData ν a x = f x := by
  let V := EuclideanSpace ℝ (Fin (n + 1))
  let K : Submodule ℝ V := (Submodule.span ℝ {ν x})ᗮ
  have hν_norm : ‖ν x‖ = 1 := (mem_unitSphere_iff _).mp (hν_unit x (mem_of_mem_nhds hs))
  have hν_ne : ν x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hν_norm; exact zero_ne_one hν_norm
  have hν_perp : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ (ν x) (fderiv ℝ ν x v) = 0 :=
    inner_nu_fderiv_nu_eq_zero hs hν fun y hy => (mem_unitSphere_iff _).mp (hν_unit y hy)
  have hrange_le : LinearMap.range (fderiv ℝ ν x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V) ≤ K := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hcomm : inner ℝ (c • ν x) ((fderiv ℝ ν x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V) v) =
        c * inner ℝ (ν x) (fderiv ℝ ν x v) := real_inner_smul_left _ _ _
    rw [hcomm, hν_perp v, mul_zero]
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ {ν x}) = 1 :=
    finrank_span_singleton hν_ne
  have hfin_add := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {ν x})
  have hfin_V : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
    finrank_euclideanSpace_fin
  have hfin_K : Module.finrank ℝ K = n := by
    change Module.finrank ℝ (Submodule.span ℝ {ν x})ᗮ = n
    omega
  have hfin_range :
      Module.finrank ℝ (LinearMap.range (fderiv ℝ ν x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)) = n := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hrange_eq : LinearMap.range (fderiv ℝ ν x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V) = K :=
    Submodule.eq_of_le_of_finrank_eq hrange_le (by rw [hfin_range, hfin_K])
  let w : V := f x - a x • ν x
  have hax : a x = inner ℝ (f x) (ν x) := by
    simpa [heightFunction_apply] using ha.eq_of_nhds
  have hw_K : w ∈ K := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hnorm : inner ℝ (ν x) (ν x) = 1 := by
      rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
    have hcomm : inner ℝ (ν x) (f x) = inner ℝ (f x) (ν x) := real_inner_comm _ _
    have hinner_w : inner ℝ (ν x) w = 0 := by
      dsimp [w]
      rw [inner_sub_right, real_inner_smul_right, hcomm, hax, hnorm, mul_one, sub_self]
    rw [real_inner_smul_left, hinner_w, mul_zero]
  obtain ⟨v, hv⟩ := show w ∈ LinearMap.range (fderiv ℝ ν x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)
    from hrange_eq ▸ hw_K
  change fderiv ℝ ν x v = w at hv
  let c₀ : Fin n → ℝ := fun i => v i
  have hv_sum : v = ∑ i : Fin n, c₀ i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [c₀, Pi.single_apply]
  have hw_sum : w = ∑ i : Fin n, c₀ i • fderiv ℝ ν x (EuclideanSpace.single i 1) := by
    rw [← hv]
    conv_lhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
  set J := jacobianMatrix ν x
  let g : Fin n → ℝ := fun j => fderiv ℝ a x (EuclideanSpace.single j 1)
  have hJc : J.mulVec c₀ = fun k => w k := by
    ext k
    rw [← hv]
    exact (fderiv_apply_eq_jacobianMatrix_mulVec ν x v k).symm
  have hgram : (Jᵀ * J).mulVec c₀ = g := by
    ext j
    rw [← Matrix.mulVec_mulVec, hJc]
    have hmul : (Jᵀ.mulVec fun k => w k) j =
        inner ℝ w (fderiv ℝ ν x (EuclideanSpace.single j 1)) := by
      rw [inner_eq_sum]
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, J, jacobianMatrix_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hmul]
    have hw_inner : inner ℝ w (fderiv ℝ ν x (EuclideanSpace.single j 1)) =
        inner ℝ (f x) (fderiv ℝ ν x (EuclideanSpace.single j 1)) := by
      dsimp [w]
      rw [inner_sub_left, real_inner_smul_left, hν_perp, mul_zero, sub_zero]
    rw [hw_inner, ← fderiv_heightFunction_eq_inner_fderiv_nu hf hν horth, ← ha.fderiv_eq]
  have hdet : (Jᵀ * J).det ≠ 0 := (injective_fderiv_iff_gram_det_ne_zero ν x).mp hinj
  have hc₀ : (Jᵀ * J)⁻¹.mulVec g = c₀ := by
    rw [← hgram, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  rw [recoverFromLegendreData_def]
  change a x • ν x + ∑ i : Fin n, ((Jᵀ * J)⁻¹.mulVec g i) •
      fderiv ℝ ν x (EuclideanSpace.single i 1) = f x
  rw [hc₀, ← hw_sum]
  exact add_sub_cancel (a x • ν x) (f x)

/-- Coordinate-free recovery at a regular point `x ∈ Reg(ν)` (`_23022026_recovery.tex:935-1019`):
`recoverFromLegendreData ν a x = f x` whenever `ν` is a unit Gauss map of `f` on open `U` and
`a = heightFunction f ν` on `U`. -/
theorem recoverFromLegendreData_eq {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hx : x ∈ regularSet U ν)
    (hf : DifferentiableAt ℝ f x) (hν : DifferentiableAt ℝ ν x)
    (hν_unit : ∀ y ∈ U, ν y ∈ unitSphere n)
    (horth : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ (fderiv ℝ f x v) (ν x) = 0)
    (ha : ∀ y ∈ U, a y = heightFunction f ν y) :
    recoverFromLegendreData ν a x = f x := by
  rw [mem_regularSet_iff] at hx
  exact recoverFromLegendreData_eq_of_nhds (hU.mem_nhds hx.1) hx.2 hf hν hν_unit horth
    (Filter.eventually_of_mem (hU.mem_nhds hx.1) ha)

/-- **Eq. (1) spherical frame recovery** (`_23022026_recovery.tex:946-1019`):
given a spherical coordinate lifting `ν = ν^n ∘ θ` near `x ∈ Reg(ν)`, `θ(x)` is regular for
`ν^n`, `dθ_x` is invertible, the Jacobian system `(Jθ(x))ᵀ b = ∇a(x)` has a unique solution
`b_j = f(x) · μ̃_j(θ(x))`, and `f(x)` is recovered both in the orthonormal spherical frame and by
`recoverFromLegendreData ν a x`. -/
theorem eq1_spherical_frame_recovery {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hx : x ∈ regularSet U ν)
    (hf : DifferentiableAt ℝ f x) (hθ : DifferentiableAt ℝ θ x)
    (hνθ : ν =ᶠ[𝓝 x] sphereParam n ∘ θ)
    (horth : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ (fderiv ℝ f x v) (ν x) = 0)
    (ha : ∀ y ∈ U, a y = heightFunction f ν y) :
    θ x ∈ regularSet Set.univ (sphereParam n) ∧
      (jacobianMatrix θ x).det ≠ 0 ∧
      (∃! b : Fin n → ℝ,
        (jacobianMatrix θ x)ᵀ.mulVec b = fun i => fderiv ℝ a x (EuclideanSpace.single i 1)) ∧
      (∀ b : Fin n → ℝ,
        (jacobianMatrix θ x)ᵀ.mulVec b = (fun i => fderiv ℝ a x (EuclideanSpace.single i 1)) →
        (∀ j : Fin n, b j = inner ℝ (f x) (sphereDeriv n j (θ x))) ∧
          f x = a x • ν x +
            ∑ j : Fin n,
              (b j / ‖sphereDeriv n j (θ x)‖) • sphereUnitDeriv n j (θ x) ∧
          recoverFromLegendreData ν a x = f x) := by
  rw [mem_regularSet_iff] at hx
  have hν_fderiv : HasFDerivAt ν ((fderiv ℝ (sphereParam n) (θ x)).comp (fderiv ℝ θ x)) x :=
    ((differentiable_sphereParam n (θ x)).hasFDerivAt.comp x hθ.hasFDerivAt).congr_of_eventuallyEq
      hνθ
  have hν_diff : DifferentiableAt ℝ ν x := hν_fderiv.differentiableAt
  have hdf_comp : fderiv ℝ ν x = (fderiv ℝ (sphereParam n) (θ x)).comp (fderiv ℝ θ x) :=
    hν_fderiv.fderiv
  have hθ_inj : Function.Injective (fderiv ℝ θ x) := fun v₁ v₂ heq =>
    hx.2 (by rw [hdf_comp]; simp [heq])
  have hθ_surj : Function.Surjective (fderiv ℝ θ x) :=
    (fderiv ℝ θ x).toLinearMap.injective_iff_surjective.mp hθ_inj
  have hsp_inj : Function.Injective (fderiv ℝ (sphereParam n) (θ x)) := by
    intro w₁ w₂ heq
    obtain ⟨v₁, rfl⟩ := hθ_surj w₁
    obtain ⟨v₂, rfl⟩ := hθ_surj w₂
    exact congrArg (fderiv ℝ θ x) (hx.2 (by rw [hdf_comp]; exact heq))
  have hθ_reg : θ x ∈ regularSet Set.univ (sphereParam n) :=
    (mem_regularSet_iff).mpr ⟨trivial, hsp_inj⟩
  have hdet_θ : (jacobianMatrix θ x).det ≠ 0 := by
    rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨w, hw_ne, hw0⟩
    set v : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm w
    have hv0 : fderiv ℝ θ x v = 0 := by
      ext j
      rw [fderiv_apply_eq_jacobianMatrix_mulVec]
      exact congr_fun hw0 j
    have hv_eq : v = 0 := hθ_inj (hv0.trans (map_zero _).symm)
    apply hw_ne
    ext i
    exact congr_fun (congr_arg WithLp.ofLp hv_eq) i
  have hdet_T : (jacobianMatrix θ x)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let g : Fin n → ℝ := fun i => fderiv ℝ a x (EuclideanSpace.single i 1)
  let b₀ : Fin n → ℝ := fun j => inner ℝ (f x) (sphereDeriv n j (θ x))
  have ha_ev : a =ᶠ[𝓝 x] heightFunction f ν :=
    Filter.eventually_of_mem (hU.mem_nhds hx.1) ha
  have hb₀_sol : (jacobianMatrix θ x)ᵀ.mulVec b₀ = g := by
    ext i
    have hgi : g i = fderiv ℝ (heightFunction f ν) x (EuclideanSpace.single i 1) := by
      dsimp [g]; rw [ha_ev.fderiv_eq]
    rw [hgi, fderiv_heightFunction_eq_inner_fderiv_nu hf hν_diff horth]
    have hdθ_exp : fderiv ℝ θ x (EuclideanSpace.single i 1) =
        ∑ j : Fin n, (jacobianMatrix θ x j i) • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [jacobianMatrix_apply, Pi.single_apply]
    have hdν_exp : fderiv ℝ ν x (EuclideanSpace.single i 1) =
        ∑ j : Fin n, (jacobianMatrix θ x j i) • sphereDeriv n j (θ x) := by
      rw [hdf_comp, ContinuousLinearMap.comp_apply, hdθ_exp, map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, sphereDeriv_def]
    rw [hdν_exp, inner_sum]
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right]
  have hb_uniq : ∀ b : Fin n → ℝ, (jacobianMatrix θ x)ᵀ.mulVec b = g → b = b₀ := fun b hb =>
    sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet_T
      (by rw [Matrix.mulVec_sub, hb, hb₀_sol, sub_self]))
  have hν_eq : ν x = sphereParam n (θ x) := hνθ.eq_of_nhds
  have hrec_eq1 : f x = a x • ν x +
      ∑ j : Fin n, (b₀ j / ‖sphereDeriv n j (θ x)‖) • sphereUnitDeriv n j (θ x) := by
    conv_lhs => rw [eq_sum_sphereFrame hθ_reg (f x)]
    rw [← hν_eq, ← heightFunction_apply f ν x, ← ha x hx.1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sphereUnitDeriv_def, real_inner_smul_right, div_eq_mul_inv, mul_comm]
  have hrec_coord : recoverFromLegendreData ν a x = f x := by
    let s : Set (EuclideanSpace ℝ (Fin n)) := { y | ν y = (sphereParam n ∘ θ) y }
    have hunit_nhds : ∀ y ∈ s, ν y ∈ unitSphere n := fun y hy => by
      change ν y = sphereParam n (θ y) at hy
      rw [hy]
      exact sphereParam_mem_unitSphere n (θ y)
    exact recoverFromLegendreData_eq_of_nhds hνθ hx.2 hf hν_diff hunit_nhds horth ha_ev
  refine ⟨hθ_reg, hdet_θ, ⟨b₀, hb₀_sol, hb_uniq⟩, fun b hb => ?_⟩
  have hbb₀ := hb_uniq b hb
  subst hbb₀
  exact ⟨fun _ => rfl, hrec_eq1, hrec_coord⟩

end RecoveryFormulas

section Theorems1And2

/-- **Theorem 1** (`_23022026_recovery.tex:747-761`): For a regular frontal `(f, ν)` on open `U`
with height function `a = f · ν`, `Reg(ν)` is open and dense in `U`, every `x ∈ U` is approached
by a sequence in `Reg(ν)`, and `recoverFromLegendreData ν a (x_i i) → f(x)` along every such
sequence. -/
theorem theorem1_regular_frontal_recovery {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hU : IsOpen U) (hreg : IsRegularFrontalWith U f ν) :
    let a := heightFunction f ν
    IsOpen (regularSet U ν) ∧
      U ⊆ closure (regularSet U ν) ∧
      (∀ x ∈ U, ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ i, xSeq i ∈ regularSet U ν) ∧ Tendsto xSeq atTop (𝓝 x)) ∧
      (∀ x ∈ U, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ i, xSeq i ∈ regularSet U ν) → Tendsto xSeq atTop (𝓝 x) →
        Tendsto (fun i => recoverFromLegendreData ν a (xSeq i)) atTop (𝓝 (f x))) := by
  rw [isRegularFrontalWith_iff, isGaussMap_iff] at hreg
  rcases hreg with ⟨hf_an, ⟨hν_an, hν_norm, horth⟩, hdense⟩
  have hν_unit : ∀ y ∈ U, ν y ∈ unitSphere n := fun y hy =>
    (mem_unitSphere_iff _).mpr (hν_norm y hy)
  refine ⟨isOpen_regularSet_of_analytic hU hν_an, hdense,
    fun x hx => mem_closure_iff_seq_limit.mp (hdense hx), ?_⟩
  intro x hx xSeq hxSeq_reg hxSeq_tend
  have htend : Tendsto (fun i => f (xSeq i)) atTop (𝓝 (f x)) :=
    (hf_an.continuousOn.continuousAt (hU.mem_nhds hx)).tendsto.comp hxSeq_tend
  refine htend.congr fun i => ?_
  have hi := hxSeq_reg i
  have hi1 : xSeq i ∈ U := (mem_regularSet_iff.mp hi).1
  exact (recoverFromLegendreData_eq hU hi
    (hf_an (xSeq i) hi1).differentiableAt
    (hν_an (xSeq i) hi1).differentiableAt
    hν_unit (horth (xSeq i) hi1) fun _ _ => rfl).symm

/-- **Theorem 1 (uniqueness, general Legendre data)**: Two regular frontals on open `U` whose
Legendre data `(ν_i, a_i)` agree on `Reg(ν_1)` agree on all of `U`. -/
theorem theorem1_regular_frontal_unique_of_legendreData {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f₁ f₂ ν₁ ν₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hU : IsOpen U)
    (hf₁ : IsRegularFrontalWith U f₁ ν₁) (hf₂ : IsRegularFrontalWith U f₂ ν₂)
    (hν : EqOn ν₁ ν₂ (regularSet U ν₁))
    (ha : EqOn (heightFunction f₁ ν₁) (heightFunction f₂ ν₂) (regularSet U ν₁)) :
    EqOn f₁ f₂ U := by
  rw [isRegularFrontalWith_iff, isGaussMap_iff] at hf₁ hf₂
  rcases hf₁ with ⟨hf₁_an, ⟨hν₁_an, hν₁_norm, horth₁⟩, hdense₁⟩
  rcases hf₂ with ⟨hf₂_an, ⟨hν₂_an, hν₂_norm, horth₂⟩, _⟩
  have hν₁_unit : ∀ y ∈ U, ν₁ y ∈ unitSphere n := fun y hy =>
    (mem_unitSphere_iff _).mpr (hν₁_norm y hy)
  have hν₂_unit : ∀ y ∈ U, ν₂ y ∈ unitSphere n := fun y hy =>
    (mem_unitSphere_iff _).mpr (hν₂_norm y hy)
  have hreg_open : IsOpen (regularSet U ν₁) := isOpen_regularSet_of_analytic hU hν₁_an
  refine eqOn_of_closure_of_continuousOn hU hdense₁
    hf₁_an.continuousOn hf₂_an.continuousOn fun y hy => ?_
  have hy' := mem_regularSet_iff.mp hy
  have hν_ev : ν₁ =ᶠ[𝓝 y] ν₂ := Filter.eventually_of_mem (hreg_open.mem_nhds hy) hν
  have ha_ev : heightFunction f₁ ν₁ =ᶠ[𝓝 y] heightFunction f₂ ν₂ :=
    Filter.eventually_of_mem (hreg_open.mem_nhds hy) ha
  have hy₂ : y ∈ regularSet U ν₂ := by
    rw [mem_regularSet_iff]
    exact ⟨hy'.1, by rw [← hν_ev.fderiv_eq]; exact hy'.2⟩
  have hrec₁ : recoverFromLegendreData ν₁ (heightFunction f₁ ν₁) y = f₁ y :=
    recoverFromLegendreData_eq hU hy (hf₁_an y hy'.1).differentiableAt
      (hν₁_an y hy'.1).differentiableAt hν₁_unit (horth₁ y hy'.1) fun _ _ => rfl
  have hrec₂ : recoverFromLegendreData ν₂ (heightFunction f₂ ν₂) y = f₂ y :=
    recoverFromLegendreData_eq hU hy₂ (hf₂_an y hy'.1).differentiableAt
      (hν₂_an y hy'.1).differentiableAt hν₂_unit (horth₂ y hy'.1) fun _ _ => rfl
  have hJ_eq : jacobianMatrix ν₁ y = jacobianMatrix ν₂ y := by
    ext j i
    simp only [jacobianMatrix_apply]
    rw [hν_ev.fderiv_eq]
  have hrec_eq : recoverFromLegendreData ν₁ (heightFunction f₁ ν₁) y =
      recoverFromLegendreData ν₂ (heightFunction f₂ ν₂) y := by
    simp only [recoverFromLegendreData_def]
    rw [hJ_eq, hν_ev.eq_of_nhds, hν_ev.fderiv_eq, ha_ev.eq_of_nhds, ha_ev.fderiv_eq]
  rw [← hrec₁, hrec_eq, hrec₂]

/-- **Theorem 1 (uniqueness)** (`_23022026_recovery.tex:747-761`): Two regular frontals on open
`U` sharing the same Gauss map `ν` and height function on `Reg(ν)` agree on all of `U`. -/
theorem theorem1_regular_frontal_unique {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f₁ f₂ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hU : IsOpen U) (hf₁ : IsRegularFrontalWith U f₁ ν)
    (hf₂ : IsRegularFrontalWith U f₂ ν)
    (ha : EqOn (heightFunction f₁ ν) (heightFunction f₂ ν) (regularSet U ν)) :
    EqOn f₁ f₂ U :=
  theorem1_regular_frontal_unique_of_legendreData hU hf₁ hf₂ (fun _ _ => rfl) ha

/-- For a pseudo regular frontal `(f, ν)` on open `U`, `Reg(ν|_{Reg(f)})` is open. -/
theorem isOpen_regularSet_prf_gauss {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hU : IsOpen U) (hprf : IsPseudoRegularFrontalWith U f ν) :
    IsOpen (regularSet (regularSet U f) ν) := by
  rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff] at hprf
  rcases hprf with ⟨hf_an, _, ⟨hν_an, _, _⟩, _⟩
  exact isOpen_regularSet_of_analytic (isOpen_regularSet_of_analytic hU hf_an) hν_an

/-- For a pseudo regular frontal `(f, ν)` on `U`, `Reg(ν|_{Reg(f)})` is dense in `U`. -/
theorem dense_regularSet_prf_gauss {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hprf : IsPseudoRegularFrontalWith U f ν) :
    U ⊆ closure (regularSet (regularSet U f) ν) := by
  rw [isPseudoRegularFrontalWith_iff] at hprf
  exact hprf.2.1.trans (closure_minimal hprf.2.2.2 isClosed_closure)

/-- **Theorem 2(1)** (`_23022026_recovery.tex:776-788`): For a pseudo regular frontal `(f, ν)` on
open `U` with height function `a = f · ν`, every `x ∈ U` is approximated by a sequence in
`Reg(ν|_{Reg(f)})`, and `recoverFromLegendreData ν a (x_i i) → f(x)` along every such
sequence. -/
theorem theorem2_part1_prf_recovery {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hU : IsOpen U) (hprf : IsPseudoRegularFrontalWith U f ν) :
    let a := heightFunction f ν
    (∀ x ∈ U, ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ i, xSeq i ∈ regularSet (regularSet U f) ν) ∧ Tendsto xSeq atTop (𝓝 x)) ∧
    (∀ x ∈ U, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ i, xSeq i ∈ regularSet (regularSet U f) ν) → Tendsto xSeq atTop (𝓝 x) →
      Tendsto (fun i => recoverFromLegendreData ν a (xSeq i)) atTop (𝓝 (f x))) := by
  have hdense : U ⊆ closure (regularSet (regularSet U f) ν) := dense_regularSet_prf_gauss hprf
  rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff] at hprf
  rcases hprf with ⟨hf_an, _, ⟨hν_an, hν_norm, horth⟩, _⟩
  have hν_unit : ∀ y ∈ regularSet U f, ν y ∈ unitSphere n := fun y hy =>
    (mem_unitSphere_iff _).mpr (hν_norm y hy)
  have hreg_f_open : IsOpen (regularSet U f) := isOpen_regularSet_of_analytic hU hf_an
  refine ⟨fun x hx => mem_closure_iff_seq_limit.mp (hdense hx), ?_⟩
  intro x hx xSeq hxSeq_reg hxSeq_tend
  have htend : Tendsto (fun i => f (xSeq i)) atTop (𝓝 (f x)) :=
    (hf_an.continuousOn.continuousAt (hU.mem_nhds hx)).tendsto.comp hxSeq_tend
  refine htend.congr fun i => ?_
  have hi := hxSeq_reg i
  have hi_f : xSeq i ∈ regularSet U f := (mem_regularSet_iff.mp hi).1
  have hi_U : xSeq i ∈ U := (mem_regularSet_iff.mp hi_f).1
  exact (recoverFromLegendreData_eq hreg_f_open hi
    (hf_an (xSeq i) hi_U).differentiableAt
    (hν_an (xSeq i) hi_f).differentiableAt
    hν_unit (horth (xSeq i) hi_f) fun _ _ => rfl).symm

/-- **Theorem 2(1) (uniqueness)** (`_23022026_recovery.tex:776-788`): Two pseudo regular frontals
on open `U` sharing `ν` and the height function on their common Gauss-regular locus agree on `U`. -/
theorem theorem2_part1_prf_unique {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f₁ f₂ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hU : IsOpen U) (hf₁ : IsPseudoRegularFrontalWith U f₁ ν)
    (hf₂ : IsPseudoRegularFrontalWith U f₂ ν)
    (ha : EqOn (heightFunction f₁ ν) (heightFunction f₂ ν)
      (regularSet (regularSet U f₁) ν ∩ regularSet (regularSet U f₂) ν)) :
    EqOn f₁ f₂ U := by
  let S₁ := regularSet (regularSet U f₁) ν
  let S₂ := regularSet (regularSet U f₂) ν
  obtain ⟨hinter_open, hinter_dense⟩ :=
    isOpen_inter_dense (isOpen_regularSet_prf_gauss hU hf₁) (isOpen_regularSet_prf_gauss hU hf₂)
      (regularSet_subset.trans regularSet_subset)
      (dense_regularSet_prf_gauss hf₁) (dense_regularSet_prf_gauss hf₂)
  rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff] at hf₁ hf₂
  rcases hf₁ with ⟨hf₁_an, _, ⟨hν₁_an, hν₁_norm, horth₁⟩, _⟩
  rcases hf₂ with ⟨hf₂_an, _, ⟨hν₂_an, hν₂_norm, horth₂⟩, _⟩
  have hν₁_unit : ∀ y ∈ regularSet U f₁, ν y ∈ unitSphere n := fun y hy =>
    (mem_unitSphere_iff _).mpr (hν₁_norm y hy)
  have hν₂_unit : ∀ y ∈ regularSet U f₂, ν y ∈ unitSphere n := fun y hy =>
    (mem_unitSphere_iff _).mpr (hν₂_norm y hy)
  have hreg₁_open : IsOpen (regularSet U f₁) := isOpen_regularSet_of_analytic hU hf₁_an
  have hreg₂_open : IsOpen (regularSet U f₂) := isOpen_regularSet_of_analytic hU hf₂_an
  refine eqOn_of_closure_of_continuousOn hU hinter_dense
    hf₁_an.continuousOn hf₂_an.continuousOn fun y hy => ?_
  have hy₁ := mem_regularSet_iff.mp hy.1
  have hy₂ := mem_regularSet_iff.mp hy.2
  have ha_ev : heightFunction f₁ ν =ᶠ[𝓝 y] heightFunction f₂ ν :=
    Filter.eventually_of_mem (hinter_open.mem_nhds hy) ha
  have hrec₁ : recoverFromLegendreData ν (heightFunction f₁ ν) y = f₁ y :=
    recoverFromLegendreData_eq hreg₁_open hy.1
      (hf₁_an y (mem_regularSet_iff.mp hy₁.1).1).differentiableAt
      (hν₁_an y hy₁.1).differentiableAt hν₁_unit (horth₁ y hy₁.1) fun _ _ => rfl
  have hrec₂ : recoverFromLegendreData ν (heightFunction f₂ ν) y = f₂ y :=
    recoverFromLegendreData_eq hreg₂_open hy.2
      (hf₂_an y (mem_regularSet_iff.mp hy₂.1).1).differentiableAt
      (hν₂_an y hy₂.1).differentiableAt hν₂_unit (horth₂ y hy₂.1) fun _ _ => rfl
  have hrec_eq : recoverFromLegendreData ν (heightFunction f₁ ν) y =
      recoverFromLegendreData ν (heightFunction f₂ ν) y := by
    simp only [recoverFromLegendreData_def]
    rw [ha_ev.eq_of_nhds, ha_ev.fderiv_eq]
  rw [← hrec₁, hrec_eq, hrec₂]

end Theorems1And2

section Note1AndRemark

/-- **Note 1(1)** (`_23022026_recovery.tex:660`): Every regular frontal is a frontal. -/
theorem note1_part1_regular_imp_frontal {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hreg : IsRegularFrontal U f) : IsFrontal U f := by
  rw [isRegularFrontal_iff] at hreg
  rcases hreg with ⟨ν, hregw⟩
  rw [isRegularFrontalWith_iff] at hregw
  rw [isFrontal_iff]
  exact ⟨hregw.1, ν, hregw.2.1⟩

/-- **Note 1(2) counterexample** (`_23022026_recovery.tex:662`): For `n ≥ 1`, the zero mapping
`f(x) = 0` on `ℝ^n` is a regular frontal (with Gauss map `sphereParam n`), yet is not a pseudo
regular frontal because `Reg(f) = ∅`. -/
theorem note1_part2_counterexample {n : ℕ} (hn : 0 < n) :
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun _ => 0
    IsRegularFrontal Set.univ f ∧ ¬ IsPseudoRegularFrontal Set.univ f := by
  intro f
  rw [isRegularFrontal_iff, isPseudoRegularFrontal_iff]
  refine ⟨⟨sphereParam n, ?_⟩, ?_⟩
  · rw [isRegularFrontalWith_iff, isGaussMap_iff]
    refine ⟨analyticOnNhd_const,
      ⟨analyticOnNhd_sphereParam n, fun x _ => norm_sphereParam n x, ?_⟩, ?_⟩
    · intro x _ v
      have hdf : fderiv ℝ f x = 0 := fderiv_const_apply (0 : EuclideanSpace ℝ (Fin (n + 1)))
      rw [hdf, zero_apply, inner_zero_left]
    · intro θ _
      let δ : ℕ → ℝ := fun k => min (1 / ((k : ℝ) + 1)) (Real.pi / 4)
      let θSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
        (EuclideanSpace.equiv (Fin n) ℝ).symm
          (fun j => if Real.cos (θ j) ≠ 0 then θ j else θ j + δ k)
      have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => lt_min (by positivity) (by positivity)
      have hδ_lt : ∀ k : ℕ, δ k < Real.pi := fun k =>
        lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
      have hmem : ∀ k : ℕ, θSeq k ∈ regularSet Set.univ (sphereParam n) := by
        intro k
        rw [mem_regularSet_sphereParam_on_iff]
        refine ⟨trivial, fun j _ => ?_⟩
        change Real.cos (if Real.cos (θ j) ≠ 0 then θ j else θ j + δ k) ≠ 0
        split_ifs with hcos
        · exact hcos
        · rw [not_ne_iff] at hcos
          rw [Real.cos_add, hcos, zero_mul, zero_sub, neg_ne_zero]
          have hsin2 : Real.sin (θ j) ^ 2 = 1 := by
            have h := Real.sin_sq_add_cos_sq (θ j)
            rw [hcos, zero_pow two_ne_zero, add_zero] at h
            exact h
          have hsin_ne : Real.sin (θ j) ≠ 0 := fun hs => by
            rw [hs, zero_pow two_ne_zero] at hsin2; exact zero_ne_one hsin2
          exact mul_ne_zero hsin_ne
            (Real.sin_pos_of_pos_of_lt_pi (hδ_pos k) (hδ_lt k)).ne'
      have htend_fn : Tendsto
          (fun k (j : Fin n) => if Real.cos (θ j) ≠ 0 then θ j else θ j + δ k)
          atTop (𝓝 fun j => θ j) := by
        rw [tendsto_pi_nhds]
        intro j
        by_cases hcos : Real.cos (θ j) ≠ 0
        · simp [hcos]
        · simp only [hcos, ↓reduceIte]
          have hδ0 : Tendsto δ atTop (𝓝 0) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              tendsto_one_div_add_atTop_nhds_zero_nat
              (fun k => (hδ_pos k).le) (fun k => min_le_left _ _)
          simpa using tendsto_const_nhds.add hδ0
      have htend : Tendsto θSeq atTop (𝓝 θ) := by
        have hθ_eq : (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j => θ j) = θ := by ext j; rfl
        have hcomp :=
          (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.continuousAt.tendsto.comp htend_fn
        rwa [hθ_eq] at hcomp
      exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)
  · rintro ⟨_, hprf⟩
    rw [isPseudoRegularFrontalWith_iff] at hprf
    rcases hprf with ⟨_, hdense, _, _⟩
    have hreg_empty : regularSet Set.univ f = ∅ := by
      ext x
      simp only [mem_regularSet_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
      intro hinj
      let i₀ : Fin n := ⟨0, hn⟩
      have hdf : fderiv ℝ f x (EuclideanSpace.single i₀ 1) = 0 := by
        have h0 : fderiv ℝ f x = 0 := fderiv_const_apply (0 : EuclideanSpace ℝ (Fin (n + 1)))
        rw [h0, zero_apply]
      have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v i₀)
        (hinj (hdf.trans (map_zero _).symm))
      simp at hcoord
    rw [hreg_empty, closure_empty] at hdense
    exact hdense (mem_univ 0)

/-- **Note 1(2) (repaired)** (`_23022026_recovery.tex:662`): Every regular frontal on an open set
`U` whose own regular locus `Reg(f)` is dense in `U` is a pseudo regular frontal. -/
theorem note1_part2_repaired {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hU : IsOpen U) (hreg : IsRegularFrontal U f)
    (hdense : U ⊆ closure (regularSet U f)) :
    IsPseudoRegularFrontal U f := by
  rw [isRegularFrontal_iff] at hreg
  rcases hreg with ⟨ν, hregw⟩
  rw [isRegularFrontalWith_iff, isGaussMap_iff] at hregw
  rcases hregw with ⟨hf_an, ⟨hν_an, hν_norm, horth⟩, hν_dense⟩
  rw [isPseudoRegularFrontal_iff]
  refine ⟨ν, ?_⟩
  rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff]
  refine ⟨hf_an, hdense,
    ⟨hν_an.mono regularSet_subset, fun x hx => hν_norm x (mem_regularSet_iff.mp hx).1,
      fun x hx v => horth x (mem_regularSet_iff.mp hx).1 v⟩, ?_⟩
  have hreg_f_open : IsOpen (regularSet U f) := isOpen_regularSet_of_analytic hU hf_an
  have hinter_eq : regularSet (regularSet U f) ν = regularSet U f ∩ regularSet U ν := by
    ext x
    simp only [mem_regularSet_iff, mem_inter_iff]
    exact ⟨fun ⟨hx, hinj⟩ => ⟨hx, hx.1, hinj⟩, fun ⟨hx, _, hinj⟩ => ⟨hx, hinj⟩⟩
  rw [hinter_eq]
  exact dense_inter_of_isOpen_left hreg_f_open regularSet_subset hν_dense

private theorem analyticOnNhd_vec3 {n : ℕ} {g₀ g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    (h₀ : AnalyticOnNhd ℝ g₀ s) (h₁ : AnalyticOnNhd ℝ g₁ s) (h₂ : AnalyticOnNhd ℝ g₂ s) :
    AnalyticOnNhd ℝ (fun x => !₂[g₀ x, g₁ x, g₂ x]) s := by
  have hpi : AnalyticOnNhd ℝ (fun x (j : Fin 3) => ![g₀ x, g₁ x, g₂ x] j) s :=
    AnalyticOnNhd.pi fun j => by fin_cases j <;> simpa using ‹_›
  have heq : (fun x => !₂[g₀ x, g₁ x, g₂ x]) =
      fun x => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j : Fin 3 => ![g₀ x, g₁ x, g₂ x] j) :=
    rfl
  rw [heq]
  exact fun x hx =>
    AnalyticAt.comp ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.analyticAt _)
      (hpi x hx)

private theorem analyticAt_real_sqrt {y₀ : ℝ} (hy₀ : 0 < y₀) : AnalyticAt ℝ Real.sqrt y₀ := by
  let g : ℝ → ℝ := fun t => √y₀ * (1 + (t - y₀) / y₀) ^ (1 / 2 : ℝ)
  have hpow : AnalyticAt ℝ (fun u : ℝ => (1 + u) ^ (1 / 2 : ℝ)) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have hlin : AnalyticAt ℝ (fun t : ℝ => (t - y₀) / y₀) y₀ :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_const hy₀.ne'
  have hlin0 : (y₀ - y₀) / y₀ = 0 := by simp
  have hcomp : AnalyticAt ℝ (fun t : ℝ => (1 + (t - y₀) / y₀) ^ (1 / 2 : ℝ)) y₀ :=
    AnalyticAt.comp (𝕜 := ℝ) (g := fun u : ℝ => (1 + u) ^ (1 / 2 : ℝ)) (hlin0 ▸ hpow) hlin
  have hg : AnalyticAt ℝ g y₀ := analyticAt_const.mul hcomp
  refine hg.congr ?_
  filter_upwards [Metric.ball_mem_nhds y₀ hy₀] with t ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  have htpos : 0 < t := by linarith
  have h1u : 0 ≤ 1 + (t - y₀) / y₀ := by
    have : 1 + (t - y₀) / y₀ = t / y₀ := by field_simp; ring
    rw [this]
    positivity
  have hgnn : 0 ≤ g t := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1u _)
  have hsq : g t ^ 2 = t := by
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt hy₀.le, ← Real.rpow_natCast, ← Real.rpow_mul h1u]
    norm_num
    field_simp
    ring
  conv_rhs => rw [← hsq, Real.sqrt_sq hgnn]

private theorem shiftedCuspidalEdge_props (c : ℝ) :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun p => !₂[p 0 + c, p 1 ^ 2, p 1 ^ 3]
    let ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun p => !₂[0, (-3 * p 1) / √(9 * p 1 ^ 2 + 4), 2 / √(9 * p 1 ^ 2 + 4)]
    IsFrontal Set.univ f ∧
      IsGaussMap Set.univ f ν ∧
      heightFunction f ν = (fun p => -(p 1 ^ 3) / √(9 * p 1 ^ 2 + 4)) ∧
      ¬ IsPseudoRegularFrontal Set.univ f := by
  intro f ν
  have hx : AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0) Set.univ := fun p _ => by
    simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).analyticAt p
  have hy : AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 1) Set.univ := fun p _ => by
    simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).analyticAt p
  have hf_an : AnalyticOnNhd ℝ f Set.univ :=
    analyticOnNhd_vec3 (hx.add analyticOnNhd_const) (hy.pow 2) (hy.pow 3)
  have hE_pos : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < 9 * p 1 ^ 2 + 4 := fun p => by positivity
  have hs_an : AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ (Fin 2) => √(9 * p 1 ^ 2 + 4))
      Set.univ :=
    fun p _ => AnalyticAt.comp (analyticAt_real_sqrt (hE_pos p))
      (((analyticOnNhd_const.mul (hy.pow 2)).add analyticOnNhd_const) p trivial)
  have hs_ne : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      √(9 * p 1 ^ 2 + 4) ≠ 0 := fun p _ => (Real.sqrt_pos.mpr (hE_pos p)).ne'
  have hν_an : AnalyticOnNhd ℝ ν Set.univ :=
    analyticOnNhd_vec3 analyticOnNhd_const
      ((analyticOnNhd_const.mul hy).div hs_an hs_ne)
      (analyticOnNhd_const.div hs_an hs_ne)
  have hf_deriv : ∀ p v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ f p v = !₂[v 0, 2 * p 1 * v 1, 3 * p 1 ^ 2 * v 1] := by
    intro p v
    have hx₀ : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p := by
      simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hy₀ : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
      simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    let g₀' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let g₁' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let g₂' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (3 * p 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q 0 + c) g₀' p := hx₀.add_const c
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q 1 ^ 2) g₁' p := by
      simpa [g₁'] using hy₀.pow 2
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q 1 ^ 3) g₂' p := by
      simpa [g₂'] using hy₀.pow 3
    have hpi : HasFDerivAt (fun q => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun j : Fin 3 => ![q 0 + c, q 1 ^ 2, q 1 ^ 3] j))
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun j : Fin 3 => Fin.cases g₀' (Fin.cases g₁' (fun _ => g₂')) j))
        p := by
      refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp p
        (hasFDerivAt_pi.mpr fun j => ?_)
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    have hfeq : f = fun q => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun j : Fin 3 => ![q 0 + c, q 1 ^ 2, q 1 ^ 3] j) := rfl
    rw [hfeq, hpi.fderiv]
    ext j
    fin_cases j
    · change g₀' v = v 0; rfl
    · change g₁' v = 2 * p 1 * v 1; simp [g₁']
    · change g₂' v = 3 * p 1 ^ 2 * v 1; simp [g₂']
  have hgauss : IsGaussMap Set.univ f ν := by
    rw [isGaussMap_iff]
    refine ⟨hν_an, fun p _ => norm_eq_one_of_inner_sq ?_, fun p _ v => ?_⟩
    · rw [Fin.sum_univ_three]
      simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        div_pow, Real.sq_sqrt (hE_pos p).le]
      field_simp
      ring
    · rw [hf_deriv, inner_eq_sum, Fin.sum_univ_three]
      simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  have ha_eq : heightFunction f ν = fun p => -(p 1 ^ 3) / √(9 * p 1 ^ 2 + 4) := by
    ext p
    rw [heightFunction_apply, inner_eq_sum, Fin.sum_univ_three]
    simp only [f, ν, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hnot_prf : ¬ IsPseudoRegularFrontal Set.univ f := by
    rw [isPseudoRegularFrontal_iff]
    rintro ⟨ν₀, hprf⟩
    rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff] at hprf
    rcases hprf with ⟨_, _, ⟨hν₀_an, hν₀_norm, horth₀⟩, hdense₀⟩
    have hp₀ : !₂[(0 : ℝ), (1 : ℝ)] ∈ regularSet Set.univ f := by
      rw [mem_regularSet_iff]
      refine ⟨trivial, (injective_iff_map_eq_zero _).mpr fun v hv => ?_⟩
      rw [hf_deriv] at hv
      have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
      have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
      have hv1 : v 1 = 0 := by linarith
      ext i
      fin_cases i
      · exact h0
      · exact hv1
    have hreg_eq : ∀ q : EuclideanSpace ℝ (Fin 2), q ∈ regularSet Set.univ f ↔ q 1 ≠ 0 := by
      intro q
      rw [mem_regularSet_iff]
      refine ⟨fun ⟨_, hinj⟩ hq1 => ?_, fun hq1 => ⟨trivial, ?_⟩⟩
      · have hv : fderiv ℝ f q (EuclideanSpace.single 1 1) = 0 := by
          rw [hf_deriv]; ext j; fin_cases j <;> simp [hq1]
        have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1)
          (hinj (hv.trans (map_zero _).symm))
        simp at hc
      · rw [injective_iff_map_eq_zero]
        intro v hv
        rw [hf_deriv] at hv
        have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
        have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hv
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
        have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hq1)
        ext i
        fin_cases i <;> [exact h0; exact hv1]
    have hconst_line : ∀ q : EuclideanSpace ℝ (Fin 2), q ∈ regularSet Set.univ f →
        ∀ t : ℝ, ν₀ !₂[t, q 1] = ν₀ !₂[0, q 1] := by
      intro q hq t
      have hq1 : q 1 ≠ 0 := (hreg_eq q).mp hq
      have hmem_line : ∀ s : ℝ, !₂[s, q 1] ∈ regularSet Set.univ f := fun s =>
        (hreg_eq _).mpr hq1
      have hline_cont : Continuous fun s : ℝ => ν₀ !₂[s, q 1] := by
        rw [continuous_iff_continuousAt]
        intro s
        have hpath : Continuous fun u : ℝ => !₂[u, q 1] :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
            (continuous_pi fun i => by
              fin_cases i <;> [exact continuous_id; exact continuous_const])
        exact ContinuousAt.comp (hν₀_an !₂[s, q 1] (hmem_line s)).continuousAt hpath.continuousAt
      have h0_eq : ∀ s : ℝ, ν₀ !₂[s, q 1] 0 = 0 := fun s => by
        have ho := horth₀ !₂[s, q 1] (hmem_line s) (EuclideanSpace.single 0 1)
        rw [hf_deriv, inner_eq_sum, Fin.sum_univ_three] at ho
        simpa using ho
      have h1_eq : ∀ s : ℝ, ν₀ !₂[s, q 1] 1 = -(3 / 2 : ℝ) * q 1 * ν₀ !₂[s, q 1] 2 := fun s => by
        have ho := horth₀ !₂[s, q 1] (hmem_line s) (EuclideanSpace.single 1 1)
        rw [hf_deriv, inner_eq_sum, Fin.sum_univ_three] at ho
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one] at ho
        have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
        simp only [h01, ↓reduceIte, zero_mul, zero_add] at ho
        have hsum : q 1 * (2 * ν₀ !₂[s, q 1] 1 + 3 * q 1 * ν₀ !₂[s, q 1] 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp hsum).resolve_left hq1]
      have hsq : ∀ s : ℝ, (ν₀ !₂[s, q 1] 2) ^ 2 = (2 / √(9 * q 1 ^ 2 + 4)) ^ 2 := fun s => by
        have hnorm : ∑ k : Fin 3, (ν₀ !₂[s, q 1] k) ^ 2 = 1 := by
          rw [← EuclideanSpace.real_norm_sq_eq, hν₀_norm !₂[s, q 1] (hmem_line s), one_pow]
        rw [Fin.sum_univ_three, h0_eq s, h1_eq s] at hnorm
        have hpos : 0 < 9 * q 1 ^ 2 + 4 := by positivity
        have hcomb : (9 * q 1 ^ 2 + 4) * (ν₀ !₂[s, q 1] 2) ^ 2 = 4 := by linarith
        rw [div_pow, Real.sq_sqrt hpos.le]
        field_simp
        linarith
      have hc2 : Continuous fun s : ℝ => ν₀ !₂[s, q 1] 2 :=
        (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp hline_cont
      have hc_val : (2 / √(9 * q 1 ^ 2 + 4)) ≠ 0 :=
        div_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
      have h2_eq : ν₀ !₂[t, q 1] 2 = ν₀ !₂[0, q 1] 2 := by
        by_contra hne
        have ht := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq t)
        have h0 := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq 0)
        have hpos_v : 0 < 2 / √(9 * q 1 ^ 2 + 4) := by positivity
        have h0_mem : (0 : ℝ) ∈ uIcc (ν₀ !₂[0, q 1] 2) (ν₀ !₂[t, q 1] 2) := by
          rcases h0 with h0 | h0 <;> rcases ht with ht | ht
          · exact absurd (ht.trans h0.symm) hne
          · rw [h0, ht, Set.mem_uIcc]; exact Or.inr ⟨by linarith, by linarith⟩
          · rw [h0, ht, Set.mem_uIcc]; exact Or.inl ⟨by linarith, by linarith⟩
          · exact absurd (ht.trans h0.symm) hne
        obtain ⟨u, _, hu⟩ := intermediate_value_uIcc hc2.continuousOn h0_mem
        have hz : (0 : ℝ) = (2 / √(9 * q 1 ^ 2 + 4)) ^ 2 := by simpa [hu] using hsq u
        exact hc_val (sq_eq_zero_iff.mp hz.symm)
      ext k
      fin_cases k <;> simp [h0_eq, h1_eq, h2_eq]
    have hreg_ν_empty : regularSet (regularSet Set.univ f) ν₀ = ∅ := by
      ext q
      simp only [mem_regularSet_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hq_raw, hinj⟩
      have hq : q ∈ regularSet Set.univ f := mem_regularSet_iff.mpr hq_raw
      have hline : HasDerivAt (fun s : ℝ => !₂[s, q 1])
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (q 0) := by
        have heq : (fun s : ℝ => !₂[s, q 1]) =
            fun s : ℝ => s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + !₂[0, q 1] := by
          ext s i; fin_cases i <;> simp
        rw [heq]
        simpa using ((hasDerivAt_id (q 0)).smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const !₂[0, q 1]
      have hqeq : !₂[q 0, q 1] = q := by ext i; fin_cases i <;> rfl
      have hν_diff : DifferentiableAt ℝ ν₀ q := (hν₀_an q hq).differentiableAt
      have hd : HasDerivAt (fun s : ℝ => ν₀ !₂[s, q 1])
          (fderiv ℝ ν₀ q (EuclideanSpace.single 0 1)) (q 0) := by
        rw [← hqeq] at hν_diff ⊢
        simpa [Function.comp_def] using hν_diff.hasFDerivAt.comp_hasDerivAt (q 0) hline
      have hc : HasDerivAt (fun s : ℝ => ν₀ !₂[s, q 1]) 0 (q 0) :=
        (hasDerivAt_const (q 0) (ν₀ !₂[0, q 1])).congr_of_eventuallyEq
          (Eventually.of_forall (hconst_line q hq))
      have hd0 : fderiv ℝ ν₀ q (EuclideanSpace.single 0 1) = 0 := hd.unique hc
      have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        (hinj (hd0.trans (map_zero _).symm))
      simp at hcoord
    rw [hreg_ν_empty, closure_empty] at hdense₀
    exact hdense₀ hp₀
  rw [isFrontal_iff]
  exact ⟨⟨hf_an, ν, hgauss⟩, hgauss, ha_eq, hnot_prf⟩

/-- **Section 3 Remark (non-uniqueness for non-PRF frontals)**
(`_23022026_recovery.tex:1027-1043`): the parallel cuspidal edges `f₁(x, y) = (x, y^2, y^3)` and
`f₂(x, y) = (x + 1, y^2, y^3)` are both frontals on `ℝ^2` (and neither is a pseudo regular
frontal) sharing the same Gauss map and height function, yet `f₁ ≠ f₂`. -/
theorem remark_nonunique_recovery_non_prf :
    let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun p => !₂[p 0, p 1 ^ 2, p 1 ^ 3]
    let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun p => !₂[p 0 + 1, p 1 ^ 2, p 1 ^ 3]
    let ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun p => !₂[0, (-3 * p 1) / √(9 * p 1 ^ 2 + 4), 2 / √(9 * p 1 ^ 2 + 4)]
    let a : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p => -(p 1 ^ 3) / √(9 * p 1 ^ 2 + 4)
    IsFrontal Set.univ f₁ ∧ IsFrontal Set.univ f₂ ∧
      IsGaussMap Set.univ f₁ ν ∧ IsGaussMap Set.univ f₂ ν ∧
      heightFunction f₁ ν = a ∧ heightFunction f₂ ν = a ∧
      ¬ IsPseudoRegularFrontal Set.univ f₁ ∧ ¬ IsPseudoRegularFrontal Set.univ f₂ ∧
      f₁ ≠ f₂ := by
  have h1 := shiftedCuspidalEdge_props 0
  have h2 := shiftedCuspidalEdge_props 1
  simp only [add_zero] at h1
  refine ⟨h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2, ?_⟩
  intro heq
  have h0 := congr_arg (fun g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) => g 0 0) heq
  simp at h0

end Note1AndRemark

end Papers.arxiv_2602_19924

end
end
