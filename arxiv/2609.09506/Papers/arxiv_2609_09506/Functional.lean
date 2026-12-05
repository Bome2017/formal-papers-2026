module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Akil Narayan, John Turnage,
   "Constructive Tchakaloff results and well-conditioned quadrature through randomized least
   squares", arXiv:2609.09506, https://arxiv.org/abs/2609.09506. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09506.Setup

import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Riesz Representers, Conjugation Closure, Real Structure, and Nonnegative Pairs

This module formalizes the functional setup of Section 2 (`sssec:preliminaries-L`,
`\label{sec:preliminaries}` lines 758–828), `thm:l2-tchakaloff-conjugate`'s conjugate closure, and
Appendix B (`lem:integral-representer`, `lem:real-preserving-representer`) of Filip Bělík, Akil
Narayan, and John Turnage, *"Constructive Tchakaloff results and well-conditioned quadrature through
randomized least squares"* (`arXiv:2609.09506`).

## Main declarations

- `momentVector`, `rieszRep`, `rieszRep_mem`, `rieszRep_eval`, `rieszRep_pairing`,
  `rieszRep_unique`.
- `funcOpNorm`, `funcOpNorm_eq_norm_momentVector`, `funcOpNorm_eq_l2Norm_rieszRep`,
  `norm_functional_le_funcOpNorm_mul`, `norm_rieszRep_eval_le`, `funcOpNorm_eq_zero_iff`.
- `rieszRepInf`, `rieszRepInf_nonneg`, `rieszRepInf_mul_le_norm`,
  `integralFunctional`, `rieszRep_integralFunctional_eq_one` (`lem:integral-representer`).
- `IsConjClosed`, `realPartSubmodule`, `realValuedSubmodule`, `realPartEquivRealValued`,
  `finrank_real_trialSubmodule`, `finrank_realPartSubmodule`, `finrank_realValuedSubmodule`,
  `exists_real_orthonormal_basis`.
- `IsRealPreserving` (`def:real-preserving`),
  `isRealPreserving_iff_rieszRep_im_eq_zero` (`lem:real-preserving-representer`),
  `IsNonnegPair` (`def:strictly-positive-pair`), `IsNonnegPair.ae_nonneg_re`.
- `conjSubmodule`, `conjClosureSubmodule`, `conjClosureSubmodule_isConjClosed`,
  `finrank_conjClosureSubmodule_le`, `exists_conjClosure_orthonormal_basis`.

## Source correspondence

- `preliminaries.tex` (`\label{eq:moment-vector}`–
  `\label{eq:L-integral}`, `\label{eq:VR-def}`–`\label{def:strictly-positive-pair}`).
- `lemmas.tex`.

## Formalization Notes

None for the declarations in this file.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09506

open MeasureTheory Complex
open scoped InnerProductSpace BigOperators

/-! ### 1. Pointwise Moment Vectors, Representers, and Conjugation Subspaces -/

section PointwiseFunctionals

variable {D : Type*}

/-- Moment vector `ℓ_n = L(φ_n)` (`eq:moment-vector`). -/
def momentVector {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) : Fin N → ℂ :=
  fun n ↦ Lfn ⟨φ n, basis_mem_trialSubmodule φ n⟩

lemma momentVector_def {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    momentVector φ Lfn = fun n ↦ Lfn ⟨φ n, basis_mem_trialSubmodule φ n⟩ := by rfl

/-- The `L²_μ`-Riesz representer `L(x) = ∑ star(ℓ_n) φ_n(x)` on `V` (`eq:L-def`). -/
def rieszRep {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) : D → ℂ :=
  ∑ n : Fin N, star (momentVector φ Lfn n) • φ n

lemma rieszRep_def {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    rieszRep φ Lfn = ∑ n : Fin N, star (momentVector φ Lfn n) • φ n := by rfl

lemma rieszRep_mem {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    rieszRep φ Lfn ∈ trialSubmodule φ := by
  rw [rieszRep_def]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (basis_mem_trialSubmodule φ n)

lemma rieszRep_eval {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (x : D) :
    rieszRep φ Lfn x = ∑ n : Fin N, star (momentVector φ Lfn n) * φ n x := by
  rw [rieszRep_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Closure of `V ⊆ D → ℂ` under pointwise complex conjugation (`preliminaries.tex:762-767`). -/
def IsConjClosed (V : Submodule ℂ (D → ℂ)) : Prop :=
  ∀ v ∈ V, (fun x ↦ star (v x)) ∈ V

lemma isConjClosed_def (V : Submodule ℂ (D → ℂ)) :
    IsConjClosed V = (∀ v ∈ V, (fun x ↦ star (v x)) ∈ V) := by rfl

/-- The real subspace `V_ℝ = {v ∈ V : v = star ∘ v}` (`eq:VR-def`). -/
def realPartSubmodule (V : Submodule ℂ (D → ℂ)) : Submodule ℝ (D → ℂ) where
  carrier := { v | v ∈ V ∧ ∀ x, v x = star (v x) }
  zero_mem' := ⟨V.zero_mem, fun _ ↦ by simp⟩
  add_mem' {a b} ha hb := ⟨V.add_mem ha.1 hb.1, fun x ↦ by
    simp only [Pi.add_apply, star_add]
    rw [← ha.2 x, ← hb.2 x]⟩
  smul_mem' r a ha := ⟨V.smul_mem (r : ℂ) ha.1, fun x ↦ by
    simp only [Pi.smul_apply, Complex.real_smul, star_mul]
    rw [← ha.2 x, Complex.star_def, Complex.conj_ofReal, mul_comm]⟩

@[simp]
lemma mem_realPartSubmodule_iff (V : Submodule ℂ (D → ℂ)) {v : D → ℂ} :
    v ∈ realPartSubmodule V ↔ v ∈ V ∧ ∀ x, v x = star (v x) := Iff.rfl

/-- Real-valued functions `f : D → ℝ` whose complex embedding lies in `V`. -/
def realValuedSubmodule (V : Submodule ℂ (D → ℂ)) : Submodule ℝ (D → ℝ) where
  carrier := { f | (fun x ↦ (f x : ℂ)) ∈ V }
  zero_mem' := by
    have h0 : (fun _ : D ↦ ((0 : ℝ) : ℂ)) = 0 := by ext; simp
    change (fun _ : D ↦ ((0 : ℝ) : ℂ)) ∈ V
    rw [h0]
    exact V.zero_mem
  add_mem' {a b} ha hb := by
    have hadd : (fun x ↦ ((a x + b x : ℝ) : ℂ)) =
        (fun x ↦ (a x : ℂ)) + (fun x ↦ (b x : ℂ)) := by
      ext x; simp
    change (fun x ↦ ((a x + b x : ℝ) : ℂ)) ∈ V
    rw [hadd]
    exact V.add_mem ha hb
  smul_mem' r f hf := by
    have hsm : (fun x ↦ (((r • f) x : ℝ) : ℂ)) = (r : ℂ) • (fun x ↦ (f x : ℂ)) := by
      ext x; simp
    change (fun x ↦ (((r • f) x : ℝ) : ℂ)) ∈ V
    rw [hsm]
    exact V.smul_mem (r : ℂ) hf

@[simp]
lemma mem_realValuedSubmodule_iff (V : Submodule ℂ (D → ℂ)) {f : D → ℝ} :
    f ∈ realValuedSubmodule V ↔ (fun x ↦ (f x : ℂ)) ∈ V := Iff.rfl

/-- Canonical `ℝ`-linear equivalence `V_ℝ ≃ₗ[ℝ] realValuedSubmodule V`. -/
def realPartEquivRealValued (V : Submodule ℂ (D → ℂ)) :
    realPartSubmodule V ≃ₗ[ℝ] realValuedSubmodule V where
  toFun v := ⟨fun x ↦ (v.1 x).re, by
    have hv := (mem_realPartSubmodule_iff V).mp v.2
    have him : ∀ x, (v.1 x).im = 0 := fun x ↦ by
      have h := congrArg Complex.im (hv.2 x)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    have heq : (fun x ↦ ((v.1 x).re : ℂ)) = v.1 := funext fun x ↦ by
      apply Complex.ext <;> simp [him x]
    rw [mem_realValuedSubmodule_iff, heq]
    exact hv.1⟩
  invFun f := ⟨fun x ↦ (f.1 x : ℂ), f.2, fun x ↦ by simp⟩
  left_inv v := by
    ext x
    have hv := (mem_realPartSubmodule_iff V).mp v.2
    have him : (v.1 x).im = 0 := by
      have h := congrArg Complex.im (hv.2 x)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    apply Complex.ext <;> simp [him]
  right_inv f := by ext x; simp
  map_add' u v := by ext x; simp
  map_smul' r v := by ext x; simp

/-- Real-preserving condition (`def:real-preserving`): `V` is conjugate-closed and
`L(v) ∈ ℝ` for all `v ∈ V_ℝ`. -/
def IsRealPreserving {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) : Prop :=
  IsConjClosed (trialSubmodule φ) ∧
    ∀ v : realPartSubmodule (trialSubmodule φ),
      (Lfn ⟨v.1, ((mem_realPartSubmodule_iff _).mp v.2).1⟩).im = 0

lemma isRealPreserving_def {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    IsRealPreserving φ Lfn =
      (IsConjClosed (trialSubmodule φ) ∧
        ∀ v : realPartSubmodule (trialSubmodule φ),
          (Lfn ⟨v.1, ((mem_realPartSubmodule_iff _).mp v.2).1⟩).im = 0) := by rfl

/-- Pointwise conjugate submodule `\overline V = {w | star ∘ w ∈ V}`. -/
def conjSubmodule (V : Submodule ℂ (D → ℂ)) : Submodule ℂ (D → ℂ) where
  carrier := { w | (fun x ↦ star (w x)) ∈ V }
  zero_mem' := by
    have h0 : (fun _ : D ↦ star (0 : ℂ)) = 0 := by ext; simp
    change (fun _ : D ↦ star (0 : ℂ)) ∈ V
    rw [h0]
    exact V.zero_mem
  add_mem' {a b} ha hb := by
    have hadd : (fun x ↦ star ((a + b) x)) =
        (fun x ↦ star (a x)) + (fun x ↦ star (b x)) := by
      ext x; simp
    change (fun x ↦ star ((a + b) x)) ∈ V
    rw [hadd]
    exact V.add_mem ha hb
  smul_mem' c w hw := by
    have hsm : (fun x ↦ star ((c • w) x)) = star c • (fun x ↦ star (w x)) := by
      ext x; simp [star_mul, mul_comm]
    change (fun x ↦ star ((c • w) x)) ∈ V
    rw [hsm]
    exact V.smul_mem (star c) hw

@[simp]
lemma mem_conjSubmodule_iff (V : Submodule ℂ (D → ℂ)) {w : D → ℂ} :
    w ∈ conjSubmodule V ↔ (fun x ↦ star (w x)) ∈ V := Iff.rfl

/-- Conjugate closure `\widetilde V = span {V, \overline V}` (`thm:l2-tchakaloff-conjugate`). -/
def conjClosureSubmodule (V : Submodule ℂ (D → ℂ)) : Submodule ℂ (D → ℂ) :=
  V ⊔ conjSubmodule V

lemma conjClosureSubmodule_def (V : Submodule ℂ (D → ℂ)) :
    conjClosureSubmodule V = V ⊔ conjSubmodule V := by rfl

lemma le_conjClosureSubmodule (V : Submodule ℂ (D → ℂ)) : V ≤ conjClosureSubmodule V :=
  le_sup_left

theorem conjClosureSubmodule_isConjClosed (V : Submodule ℂ (D → ℂ)) :
    IsConjClosed (conjClosureSubmodule V) := by
  intro v hv
  rw [conjClosureSubmodule_def, Submodule.mem_sup] at hv
  obtain ⟨u, hu, w, hw, rfl⟩ := hv
  rw [conjClosureSubmodule_def, Submodule.mem_sup]
  refine ⟨fun x ↦ star (w x), (mem_conjSubmodule_iff V).mp hw,
    fun x ↦ star (u x), ?_, by ext x; simp [add_comm]⟩
  rw [mem_conjSubmodule_iff]
  simpa only [star_star] using hu

/-- Pointwise decomposition of `v ∈ V` into real and imaginary parts in `V_ℝ` when `V` is
conjugate-closed (`preliminaries.tex:776-783`). -/
lemma conjClosed_real_im_parts {V : Submodule ℂ (D → ℂ)} (hV : IsConjClosed V) {v : D → ℂ}
    (hv : v ∈ V) :
    (fun x ↦ ((v x).re : ℂ)) ∈ realPartSubmodule V ∧
      (fun x ↦ ((v x).im : ℂ)) ∈ realPartSubmodule V := by
  have hvc : (fun x ↦ star (v x)) ∈ V := hV v hv
  refine ⟨⟨?_, fun x ↦ by simp⟩, ⟨?_, fun x ↦ by simp⟩⟩
  · have hsum : (2 : ℂ)⁻¹ • (v + fun x ↦ star (v x)) ∈ V :=
      V.smul_mem _ (V.add_mem hv hvc)
    have heq : (2 : ℂ)⁻¹ • (v + fun x ↦ star (v x)) = fun x ↦ ((v x).re : ℂ) := by
      ext x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.star_def]
      apply Complex.ext
      · simp; ring
      · simp
    rwa [← heq]
  · have hdiff : (2 * Complex.I)⁻¹ • (v - fun x ↦ star (v x)) ∈ V :=
      V.smul_mem _ (V.sub_mem hv hvc)
    have heq : (2 * Complex.I)⁻¹ • (v - fun x ↦ star (v x)) = fun x ↦ ((v x).im : ℂ) := by
      ext x
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.star_def]
      apply Complex.ext
      · simp; ring
      · simp
    rwa [← heq]

/-- `ℝ`-linear decomposition `V ≃ₗ[ℝ] V_ℝ × V_ℝ` when `V` is conjugate-closed. -/
def conjClosedEquivProdRealPart {V : Submodule ℂ (D → ℂ)} (hV : IsConjClosed V) :
    V ≃ₗ[ℝ] realPartSubmodule V × realPartSubmodule V where
  toFun v :=
    (⟨fun x ↦ ((v.1 x).re : ℂ), (conjClosed_real_im_parts hV v.2).1⟩,
     ⟨fun x ↦ ((v.1 x).im : ℂ), (conjClosed_real_im_parts hV v.2).2⟩)
  invFun p := ⟨p.1.1 + Complex.I • p.2.1,
    V.add_mem ((mem_realPartSubmodule_iff V).mp p.1.2).1
      (V.smul_mem Complex.I ((mem_realPartSubmodule_iff V).mp p.2.2).1)⟩
  left_inv v := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp
  right_inv p := by
    have him : ∀ (q : realPartSubmodule V) x, (q.1 x).im = 0 := fun q x ↦ by
      have h := congrArg Complex.im (((mem_realPartSubmodule_iff V).mp q.2).2 x)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    apply Prod.ext <;> ext x <;> apply Complex.ext <;> simp [him _ x]
  map_add' u v := by ext x <;> simp
  map_smul' r v := by ext x <;> simp

end PointwiseFunctionals

/-! ### 2. Riesz Pairing, Operator Norm, Integral Representer, and Real Orthonormal Basis -/

section RieszAndRealStructure

variable {D : Type*} [MeasurableSpace D]

private lemma integral_complex_ofReal {μ : Measure D} (f : D → ℝ) :
    ∫ x, ((f x : ℝ) : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal (𝕜 := ℂ)

/-- Riesz representation identity `L(v) = ∫ star(L x) * v x ∂μ` (`eq:L-integral`). -/
theorem rieszRep_pairing {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (v : trialSubmodule φ) :
    ∫ x, star (rieszRep φ Lfn x) * v.1 x ∂μ = Lfn v := by
  have hv_mem : v.1 ∈ Submodule.span ℂ (Set.range φ) := by
    rw [← trialSubmodule_def]
    exact v.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  obtain ⟨c, hc⟩ := hv_mem
  have hv_eq : v = ∑ n : Fin N, c n • ⟨φ n, basis_mem_trialSubmodule φ n⟩ := by
    ext x
    rw [← hc]
    simp only [SetLike.val_smul, Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, smul_eq_mul]
  have hint : ∀ i j : Fin N,
      Integrable (fun x ↦ (momentVector φ Lfn i * c j) * (star (φ i x) * φ j x)) μ :=
    fun i j ↦ (trialSubmodule_integrable_conj_mul hφ (basis_mem_trialSubmodule φ i)
      (basis_mem_trialSubmodule φ j)).const_mul _
  have hfun : (fun x ↦ star (rieszRep φ Lfn x) * v.1 x) =
      fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
        (momentVector φ Lfn i * c j) * (star (φ i x) * φ j x) := by
    ext x
    rw [rieszRep_eval, ← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul, star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  have hsum : ∑ i : Fin N, ∫ x, ∑ j : Fin N,
      (momentVector φ Lfn i * c j) * (star (φ i x) * φ j x) ∂μ =
      ∑ i : Fin N, momentVector φ Lfn i * c i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    have hterm : ∀ j : Fin N,
        ∫ x, (momentVector φ Lfn i * c j) * (star (φ i x) * φ j x) ∂μ =
          if i = j then momentVector φ Lfn i * c i else 0 := fun j ↦ by
      rw [integral_const_mul, hφ.integral_conj_mul i j]
      split_ifs with hij <;> simp [hij]
    simp_rw [hterm]
    simp
  rw [hsum, hv_eq, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, smul_eq_mul, momentVector_def, mul_comm]

/-- Basis-independence / uniqueness of the `L²_μ`-Riesz representer in `V`. -/
theorem rieszRep_unique {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    {L₁ L₂ : D → ℂ} (h₁ : L₁ ∈ trialSubmodule φ) (h₂ : L₂ ∈ trialSubmodule φ)
    (hpair : ∀ v : trialSubmodule φ,
      ∫ x, star (L₁ x) * v.1 x ∂μ = ∫ x, star (L₂ x) * v.1 x ∂μ) : L₁ = L₂ := by
  have hdiff_mem : L₁ - L₂ ∈ trialSubmodule φ := (trialSubmodule φ).sub_mem h₁ h₂
  have hpair_diff := hpair ⟨L₁ - L₂, hdiff_mem⟩
  have hint1 : Integrable (fun x ↦ star (L₁ x) * (L₁ x - L₂ x)) μ :=
    trialSubmodule_integrable_conj_mul hφ h₁ hdiff_mem
  have hint2 : Integrable (fun x ↦ star (L₂ x) * (L₁ x - L₂ x)) μ :=
    trialSubmodule_integrable_conj_mul hφ h₂ hdiff_mem
  have hzero_c : ∫ x, star ((L₁ - L₂) x) * (L₁ - L₂) x ∂μ = 0 := by
    have hfun : (fun x ↦ star ((L₁ - L₂) x) * (L₁ - L₂) x) =
        fun x ↦ star (L₁ x) * (L₁ x - L₂ x) - star (L₂ x) * (L₁ x - L₂ x) := by
      ext x; simp [sub_mul]
    rw [hfun, integral_sub hint1 hint2, sub_eq_zero]
    exact hpair_diff
  have hzero_r : ∫ x, ‖(L₁ - L₂) x‖ ^ 2 ∂μ = 0 := by
    have hfun : (fun x ↦ ((‖(L₁ - L₂) x‖ ^ 2 : ℝ) : ℂ)) =
        fun x ↦ star ((L₁ - L₂) x) * (L₁ - L₂) x := by
      ext x; push_cast; rw [← Complex.conj_mul', Complex.star_def]
    have hC : ((∫ x, ‖(L₁ - L₂) x‖ ^ 2 ∂μ : ℝ) : ℂ) = 0 := by
      rw [show ((∫ x, ‖(L₁ - L₂) x‖ ^ 2 ∂μ : ℝ) : ℂ) =
          ∫ x, ((‖(L₁ - L₂) x‖ ^ 2 : ℝ) : ℂ) ∂μ from
        (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun x ↦ ‖(L₁ - L₂) x‖ ^ 2)).symm,
        hfun, hzero_c]
    exact Complex.ofReal_injective hC
  exact sub_eq_zero.mp (eq_zero_of_integral_norm_sq_eq_zero hφ hdiff_mem hzero_r)

/-- Dual operator norm `‖L‖_{V*} = sup { |L(v)| / ‖v‖_{L²_μ} : v ∈ V \ {0} }` (`eq:L-integral`). -/
def funcOpNorm (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) : ℝ :=
  sSup { r : ℝ | ∃ v : trialSubmodule φ,
    v.1 ≠ 0 ∧ r = ‖Lfn v‖ / Real.sqrt (∫ x, ‖v.1 x‖ ^ 2 ∂μ) }

lemma funcOpNorm_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    funcOpNorm μ φ Lfn = sSup { r : ℝ | ∃ v : trialSubmodule φ,
      v.1 ≠ 0 ∧ r = ‖Lfn v‖ / Real.sqrt (∫ x, ‖v.1 x‖ ^ 2 ∂μ) } := by rfl

private lemma norm_functional_le_moment_norm {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (v : trialSubmodule φ) :
    ‖Lfn v‖ ≤ Real.sqrt (∑ n : Fin N, ‖momentVector φ Lfn n‖ ^ 2) *
      Real.sqrt (∫ x, ‖v.1 x‖ ^ 2 ∂μ) := by
  have heq := eq_sum_integral_conj_mul_of_mem hφ v.2
  set c : Fin N → ℂ := fun n ↦ ∫ x, star (φ n x) * v.1 x ∂μ
  have hparseval : ∫ x, ‖v.1 x‖ ^ 2 ∂μ = ∑ n : Fin N, ‖c n‖ ^ 2 := by
    have h1 := integral_norm_sq_eq_sum_sq hφ c
    rwa [← heq] at h1
  have hv_sum : v = ∑ n : Fin N, c n • ⟨φ n, basis_mem_trialSubmodule φ n⟩ := by
    ext x
    have heqx := congrFun heq x
    simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using heqx
  have hL_eval : Lfn v = ∑ n : Fin N, momentVector φ Lfn n * c n := by
    conv_lhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul, momentVector_def, mul_comm]
  rw [hL_eval, hparseval, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  calc
    ‖∑ n : Fin N, momentVector φ Lfn n * c n‖ ^ 2
        ≤ (∑ n : Fin N, ‖momentVector φ Lfn n‖ * ‖c n‖) ^ 2 := by
          gcongr
          simpa only [norm_mul] using
            norm_sum_le Finset.univ (fun n : Fin N ↦ momentVector φ Lfn n * c n)
    _ ≤ (∑ n : Fin N, ‖momentVector φ Lfn n‖ ^ 2) * (∑ n : Fin N, ‖c n‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Equality `‖L‖_{V*} = ‖ℓ‖_2` (`eq:L-integral`). -/
theorem funcOpNorm_eq_norm_momentVector {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    funcOpNorm μ φ Lfn = Real.sqrt (∑ n : Fin N, ‖momentVector φ Lfn n‖ ^ 2) := by
  rw [funcOpNorm_def]
  set ell_norm := Real.sqrt (∑ n : Fin N, ‖momentVector φ Lfn n‖ ^ 2)
  set S : Set ℝ := { r : ℝ | ∃ v : trialSubmodule φ,
    v.1 ≠ 0 ∧ r = ‖Lfn v‖ / Real.sqrt (∫ x, ‖v.1 x‖ ^ 2 ∂μ) }
  have hle : ∀ r ∈ S, r ≤ ell_norm := by
    rintro _ ⟨v, hv_ne, rfl⟩
    have hv_int_pos : 0 < ∫ x, ‖v.1 x‖ ^ 2 ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
      exact hv_ne (eq_zero_of_integral_norm_sq_eq_zero hφ v.2 h0.symm)
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hv_int_pos)).mpr
      (norm_functional_le_moment_norm hφ Lfn v)
  by_cases hS : S.Nonempty
  · refine le_antisymm (csSup_le hS hle) ?_
    by_cases h0 : ell_norm = 0
    · rw [h0]
      obtain ⟨r, v, hv_ne, rfl⟩ := hS
      exact (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans
        (le_csSup ⟨ell_norm, hle⟩ ⟨v, hv_ne, rfl⟩)
    · have hell_pos : 0 < ell_norm :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hl_int : ∫ x, ‖rieszRep φ Lfn x‖ ^ 2 ∂μ = ∑ n : Fin N, ‖momentVector φ Lfn n‖ ^ 2 := by
        rw [rieszRep_def]
        simpa using integral_norm_sq_eq_sum_sq hφ (fun n ↦ star (momentVector φ Lfn n))
      have hl_ne : rieszRep φ Lfn ≠ 0 := fun h0' ↦ by
        rw [h0'] at hl_int
        simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, integral_zero] at hl_int
        have : ell_norm = 0 := by simp [ell_norm, ← hl_int]
        exact h0 this
      have hl_val : Lfn ⟨rieszRep φ Lfn, rieszRep_mem φ Lfn⟩ =
          ((∑ n : Fin N, ‖momentVector φ Lfn n‖ ^ 2 : ℝ) : ℂ) := by
        rw [← rieszRep_pairing hφ Lfn ⟨rieszRep φ Lfn, rieszRep_mem φ Lfn⟩]
        have hfun : (fun x ↦ star (rieszRep φ Lfn x) * rieszRep φ Lfn x) =
            fun x ↦ ((‖rieszRep φ Lfn x‖ ^ 2 : ℝ) : ℂ) := by
          ext x; push_cast; rw [← Complex.conj_mul', Complex.star_def]
        rw [hfun, integral_complex_ofReal, hl_int]
      have hl_norm : ‖Lfn ⟨rieszRep φ Lfn, rieszRep_mem φ Lfn⟩‖ = ell_norm ^ 2 := by
        rw [hl_val, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hsqrt_int : Real.sqrt (∫ x, ‖rieszRep φ Lfn x‖ ^ 2 ∂μ) = ell_norm := by
        rw [hl_int]
      have hmem : ell_norm ∈ S := ⟨⟨rieszRep φ Lfn, rieszRep_mem φ Lfn⟩, hl_ne, by
        rw [hl_norm, hsqrt_int, sq, mul_div_cancel_right₀ _ hell_pos.ne']⟩
      exact le_csSup ⟨ell_norm, hle⟩ hmem
  · have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have hN0 : N = 0 := by
      by_contra hNp
      obtain ⟨n⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hNp)
      have hφ_ne : φ n ≠ 0 := fun h0 ↦ by
        have hi := hφ.integral_conj_mul n n
        simp [h0] at hi
      have hmem : (‖Lfn ⟨φ n, basis_mem_trialSubmodule φ n⟩‖ /
          Real.sqrt (∫ x, ‖φ n x‖ ^ 2 ∂μ)) ∈ S :=
        ⟨⟨φ n, basis_mem_trialSubmodule φ n⟩, hφ_ne, rfl⟩
      rw [hSe] at hmem
      exact hmem
    subst hN0
    simp [hSe, ell_norm]

/-- Equality `‖L‖_{V*} = ‖L‖_{L²_μ}` (`eq:L-integral`). -/
theorem funcOpNorm_eq_l2Norm_rieszRep {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    funcOpNorm μ φ Lfn = Real.sqrt (∫ x, ‖rieszRep φ Lfn x‖ ^ 2 ∂μ) := by
  rw [funcOpNorm_eq_norm_momentVector hφ, rieszRep_def]
  congr 1
  simpa using (integral_norm_sq_eq_sum_sq hφ (fun n ↦ star (momentVector φ Lfn n))).symm

lemma funcOpNorm_nonneg {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    0 ≤ funcOpNorm μ φ Lfn := by
  rw [funcOpNorm_eq_norm_momentVector hφ]
  exact Real.sqrt_nonneg _

theorem norm_functional_le_funcOpNorm_mul {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (v : trialSubmodule φ) :
    ‖Lfn v‖ ≤ funcOpNorm μ φ Lfn * Real.sqrt (∫ x, ‖v.1 x‖ ^ 2 ∂μ) := by
  rw [funcOpNorm_eq_norm_momentVector hφ]
  exact norm_functional_le_moment_norm hφ Lfn v

/-- Pointwise bound `|L(x)| ≤ ‖L‖_{V*} * √k(x)` (`preliminaries.tex:449`). -/
theorem norm_rieszRep_eval_le {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (x : D) :
    ‖rieszRep φ Lfn x‖ ≤ funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) := by
  have hsq := norm_eval_sq_le_christoffel_mul_integral hφ (rieszRep_mem φ Lfn) x
  have heq : Real.sqrt (christoffel φ x * ∫ y, ‖rieszRep φ Lfn y‖ ^ 2 ∂μ) =
      funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x) := by
    rw [Real.sqrt_mul (christoffel_nonneg φ x), ← funcOpNorm_eq_l2Norm_rieszRep hφ Lfn, mul_comm]
  rw [← heq]
  exact Real.le_sqrt_of_sq_le hsq

theorem funcOpNorm_eq_zero_iff {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    funcOpNorm μ φ Lfn = 0 ↔ Lfn = 0 := by
  constructor
  · intro h0
    ext v
    have hnorm := norm_functional_le_funcOpNorm_mul hφ Lfn v
    rw [h0, zero_mul] at hnorm
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  · rintro rfl
    rw [funcOpNorm_eq_norm_momentVector hφ]
    simp [momentVector_def]

/-- Lower bound quantity `L_inf = inf_{x ∈ D} |L(x)| / ‖L‖_{V*}` (`eq:Linf`). -/
def rieszRepInf (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) : ℝ :=
  sInf (Set.range fun x : D ↦ ‖rieszRep φ Lfn x‖ / funcOpNorm μ φ Lfn)

lemma rieszRepInf_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    rieszRepInf μ φ Lfn =
      sInf (Set.range fun x : D ↦ ‖rieszRep φ Lfn x‖ / funcOpNorm μ φ Lfn) := by rfl

lemma rieszRepInf_nonneg [Nonempty D] {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    0 ≤ rieszRepInf μ φ Lfn := by
  rw [rieszRepInf_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact div_nonneg (norm_nonneg _) (funcOpNorm_nonneg hφ Lfn)

theorem rieszRepInf_mul_le_norm {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (x : D) :
    rieszRepInf μ φ Lfn * funcOpNorm μ φ Lfn ≤ ‖rieszRep φ Lfn x‖ := by
  by_cases hL : funcOpNorm μ φ Lfn = 0
  · simp [hL]
  · have hpos : 0 < funcOpNorm μ φ Lfn := lt_of_le_of_ne (funcOpNorm_nonneg hφ Lfn) (Ne.symm hL)
    rw [← le_div_iff₀ hpos, rieszRepInf_def]
    exact csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact div_nonneg (norm_nonneg _) hpos.le⟩ ⟨x, rfl⟩

/-- The integral functional `v ↦ ∫ v dμ` on `V` when all elements of `V` are `μ`-integrable. -/
def integralFunctional (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (hint : ∀ v ∈ trialSubmodule φ, Integrable v μ) : trialSubmodule φ →ₗ[ℂ] ℂ where
  toFun v := ∫ x, v.1 x ∂μ
  map_add' u v := integral_add (hint u.1 u.2) (hint v.1 v.2)
  map_smul' c v := by
    simpa [Pi.smul_apply, smul_eq_mul] using integral_const_mul c v.1

lemma integralFunctional_apply (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (hint : ∀ v ∈ trialSubmodule φ, Integrable v μ) (v : trialSubmodule φ) :
    integralFunctional μ φ hint v = ∫ x, v.1 x ∂μ := by rfl

/-- When `μ` is a probability measure and `1 ∈ V`, every `v ∈ V` is integrable and the Riesz
representer of `v ↦ ∫ v dμ` is `L ≡ 1` with `‖L‖_{V*} = 1` and `L_inf = 1`
(`lem:integral-representer`). -/
theorem rieszRep_integralFunctional_eq_one {μ : Measure D} [IsProbabilityMeasure μ]
    {N : ℕ} {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    (h1 : (fun _ : D ↦ (1 : ℂ)) ∈ trialSubmodule φ) :
    ∃ hint : (∀ v ∈ trialSubmodule φ, Integrable v μ),
      rieszRep φ (integralFunctional μ φ hint) = (fun _ : D ↦ (1 : ℂ)) ∧
      funcOpNorm μ φ (integralFunctional μ φ hint) = 1 ∧
      (∀ _ : Nonempty D, rieszRepInf μ φ (integralFunctional μ φ hint) = 1) := by
  have hint : ∀ v ∈ trialSubmodule φ, Integrable v μ := fun v hv ↦
    memLp_one_iff_integrable.mp ((trialSubmodule_memLp hφ hv).mono_exponent (by norm_num))
  refine ⟨hint, ?_⟩
  set Lfn := integralFunctional μ φ hint
  have hL_eq : rieszRep φ Lfn = fun _ : D ↦ (1 : ℂ) := by
    refine rieszRep_unique hφ (rieszRep_mem φ Lfn) h1 fun v ↦ ?_
    rw [rieszRep_pairing hφ Lfn v, integralFunctional_apply]
    simp
  have hnorm_eq : funcOpNorm μ φ Lfn = 1 := by
    rw [funcOpNorm_eq_l2Norm_rieszRep hφ Lfn, hL_eq]
    simp
  refine ⟨hL_eq, hnorm_eq, fun _ ↦ ?_⟩
  rw [rieszRepInf_def, hL_eq, hnorm_eq]
  simp [Set.range_const]

/-! ### 3. Real Orthonormal Bases, Real-Preserving Functionals, and Nonnegative Pairs -/

@[instance_reducible]
private noncomputable def realValuedInnerCore {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) :
    InnerProductSpace.Core ℝ (realValuedSubmodule (trialSubmodule φ)) where
  inner u v := ∫ x, u.1 x * v.1 x ∂μ
  conj_inner_symm u v := by simp only [mul_comm, starRingEnd_apply, star_trivial]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact integral_nonneg fun x ↦ mul_self_nonneg _
  definite u hu := by
    ext x
    have hc_mem : (fun y ↦ (u.1 y : ℂ)) ∈ trialSubmodule φ := u.2
    have hsq : ∫ y, ‖(u.1 y : ℂ)‖ ^ 2 ∂μ = 0 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← sq] using
        (by simpa [sq] using hu : ∫ y, u.1 y * u.1 y ∂μ = 0)
    have h0 := eq_zero_of_integral_norm_sq_eq_zero hφ hc_mem hsq
    exact Complex.ofReal_injective (congrFun h0 x)
  add_left u v w := by
    have hu : Integrable (fun x ↦ u.1 x * w.1 x) μ := by
      have hc := trialSubmodule_integrable_conj_mul hφ u.2 w.2
      have hre : (fun x ↦ u.1 x * w.1 x) = fun x ↦ (star (u.1 x : ℂ) * (w.1 x : ℂ)).re := by
        ext x; simp
      rw [hre]; exact hc.re
    have hv : Integrable (fun x ↦ v.1 x * w.1 x) μ := by
      have hc := trialSubmodule_integrable_conj_mul hφ v.2 w.2
      have hre : (fun x ↦ v.1 x * w.1 x) = fun x ↦ (star (v.1 x : ℂ) * (w.1 x : ℂ)).re := by
        ext x; simp
      rw [hre]; exact hc.re
    simpa only [Submodule.coe_add, Pi.add_apply, add_mul] using integral_add hu hv
  smul_left u v r := by
    simpa only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, starRingEnd_apply,
      star_trivial] using integral_const_mul r (fun x ↦ u.1 x * v.1 x)

/-- Real dimension `dim_ℝ V = 2 N` when `φ : Fin N → D → ℂ` is `L²_μ`-orthonormal. -/
theorem finrank_real_trialSubmodule {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) : Module.finrank ℝ (trialSubmodule φ) = 2 * N := by
  have hmul := Module.finrank_mul_finrank ℝ ℂ (trialSubmodule φ)
  rw [Complex.finrank_real_complex, finrank_trialSubmodule hφ] at hmul
  exact hmul.symm

/-- Real dimension `dim_ℝ V_ℝ = N` when `V` is closed under conjugation
(`preliminaries.tex:784-789`). -/
theorem finrank_realPartSubmodule {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (hconj : IsConjClosed (trialSubmodule φ)) :
    Module.finrank ℝ (realPartSubmodule (trialSubmodule φ)) = N := by
  have hfin_c : FiniteDimensional ℂ (trialSubmodule φ) := by
    have hb := Module.Basis.span (linearIndependent_of_isL2Orthonormal hφ)
    rw [trialSubmodule_def]
    exact Module.Finite.of_basis hb
  have hfin_r : FiniteDimensional ℝ (trialSubmodule φ) :=
    Module.Finite.trans ℂ (trialSubmodule φ)
  have hfin_prod : FiniteDimensional ℝ
      (realPartSubmodule (trialSubmodule φ) × realPartSubmodule (trialSubmodule φ)) :=
    Module.Finite.equiv (conjClosedEquivProdRealPart hconj)
  have hfin_vr : FiniteDimensional ℝ (realPartSubmodule (trialSubmodule φ)) :=
    Module.Finite.of_surjective (LinearMap.fst ℝ (realPartSubmodule (trialSubmodule φ))
      (realPartSubmodule (trialSubmodule φ))) Prod.fst_surjective
  have hrank := (conjClosedEquivProdRealPart hconj).finrank_eq
  rw [finrank_real_trialSubmodule hφ, Module.finrank_prod] at hrank
  omega

/-- Real dimension `dim_ℝ (realValuedSubmodule V) = N` when `V` is closed under conjugation. -/
theorem finrank_realValuedSubmodule {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (hconj : IsConjClosed (trialSubmodule φ)) :
    Module.finrank ℝ (realValuedSubmodule (trialSubmodule φ)) = N :=
  (realPartEquivRealValued (trialSubmodule φ)).finrank_eq.symm.trans
    (finrank_realPartSubmodule hφ hconj)

/-- Existence of a real-valued `L²_μ`-orthonormal basis `ψ : Fin N → D → ℝ` spanning `V` over `ℂ`
and `V_ℝ` over `ℝ` when `V` is conjugate-closed (`preliminaries.tex:790-791`). -/
theorem exists_real_orthonormal_basis {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (hconj : IsConjClosed (trialSubmodule φ)) :
    ∃ ψ : Fin N → D → ℝ,
      (∀ n, Measurable (ψ n)) ∧
      (∀ n, MemLp (ψ n) 2 μ) ∧
      (∀ i j : Fin N, ∫ x, ψ i x * ψ j x ∂μ = if i = j then 1 else 0) ∧
      IsL2Orthonormal μ (fun n x ↦ (ψ n x : ℂ)) ∧
      trialSubmodule (fun n x ↦ (ψ n x : ℂ)) = trialSubmodule φ ∧
      Submodule.span ℝ (Set.range ψ) = realValuedSubmodule (trialSubmodule φ) := by
  let VR := realValuedSubmodule (trialSubmodule φ)
  have hfin_c : FiniteDimensional ℂ (trialSubmodule φ) := by
    have hb := Module.Basis.span (linearIndependent_of_isL2Orthonormal hφ)
    rw [trialSubmodule_def]
    exact Module.Finite.of_basis hb
  have hfin_vr : FiniteDimensional ℝ VR := by
    have hfin_rp : FiniteDimensional ℝ (realPartSubmodule (trialSubmodule φ)) := by
      have hfin_r : FiniteDimensional ℝ (trialSubmodule φ) :=
        Module.Finite.trans ℂ (trialSubmodule φ)
      have hfin_prod : FiniteDimensional ℝ
          (realPartSubmodule (trialSubmodule φ) × realPartSubmodule (trialSubmodule φ)) :=
        Module.Finite.equiv (conjClosedEquivProdRealPart hconj)
      exact Module.Finite.of_surjective (LinearMap.fst ℝ (realPartSubmodule (trialSubmodule φ))
        (realPartSubmodule (trialSubmodule φ))) Prod.fst_surjective
    exact Module.Finite.equiv (realPartEquivRealValued (trialSubmodule φ))
  let : NormedAddCommGroup VR := (realValuedInnerCore hφ).toNormedAddCommGroup
  let : InnerProductSpace ℝ VR := InnerProductSpace.ofCore (realValuedInnerCore hφ).toCore
  let b := (stdOrthonormalBasis ℝ VR).reindex (finCongr (finrank_realValuedSubmodule hφ hconj))
  let ψ : Fin N → D → ℝ := fun n x ↦ (b n).1 x
  have hmeas_c : ∀ n, Measurable (fun x ↦ (ψ n x : ℂ)) := fun n ↦
    trialSubmodule_measurable hφ (b n).2
  have hmem_c : ∀ n, MemLp (fun x ↦ (ψ n x : ℂ)) 2 μ := fun n ↦
    trialSubmodule_memLp hφ (b n).2
  have hmeas_r : ∀ n, Measurable (ψ n) := fun n ↦
    Complex.continuous_re.measurable.comp (hmeas_c n)
  have hmem_r : ∀ n, MemLp (ψ n) 2 μ := fun n ↦
    (hmem_c n).mono (hmeas_r n).aestronglyMeasurable (ae_of_all _ fun x ↦ by simp)
  have horth_r : ∀ i j : Fin N, ∫ x, ψ i x * ψ j x ∂μ = if i = j then 1 else 0 := fun i j ↦ by
    have hbo := b.orthonormal
    rw [orthonormal_iff_ite] at hbo
    exact hbo i j
  have horth_c : IsL2Orthonormal μ (fun n x ↦ (ψ n x : ℂ)) := by
    rw [isL2Orthonormal_def]
    refine ⟨hmeas_c, hmem_c, fun i j ↦ ?_⟩
    have hfun : (fun x ↦ star (ψ i x : ℂ) * (ψ j x : ℂ)) =
        fun x ↦ ((ψ i x * ψ j x : ℝ) : ℂ) := by
      ext x; simp
    rw [hfun, integral_complex_ofReal, horth_r i j]
    split_ifs <;> simp
  have hspan_c : trialSubmodule (fun n x ↦ (ψ n x : ℂ)) = trialSubmodule φ := by
    have hle : trialSubmodule (fun n x ↦ (ψ n x : ℂ)) ≤ trialSubmodule φ := by
      rw [trialSubmodule_def, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact (b n).2
    exact Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_trialSubmodule horth_c).trans (finrank_trialSubmodule hφ).symm)
  have hspan_r : Submodule.span ℝ (Set.range ψ) = VR := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact (b n).2
    · intro f hf
      have hmem_top : (⟨f, hf⟩ : VR) ∈ Submodule.span ℝ (Set.range (fun n : Fin N ↦ b n)) := by
        rw [← b.coe_toBasis, b.toBasis.span_eq]
        trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem_top ⊢
      obtain ⟨c, hc⟩ := hmem_top
      refine ⟨c, ?_⟩
      ext x
      have hcx := congrArg (fun u : VR ↦ u.1 x) hc
      simpa only [Finset.sum_apply, Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, ψ] using hcx
  exact ⟨ψ, hmeas_r, hmem_r, horth_r, horth_c, hspan_c, hspan_r⟩

/-- Equivalence between real-preservation of `L` and real-valuedness of its Riesz representer `L`
when `V` is conjugate-closed (`lem:real-preserving-representer`). -/
theorem isRealPreserving_iff_rieszRep_im_eq_zero {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (hconj : IsConjClosed (trialSubmodule φ))
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    IsRealPreserving φ Lfn ↔ ∀ x : D, (rieszRep φ Lfn x).im = 0 := by
  constructor
  · intro hpres
    set L := rieszRep φ Lfn
    have hparts := conjClosed_real_im_parts hconj (rieszRep_mem φ Lfn)
    set b : D → ℂ := fun x ↦ ((L x).im : ℂ)
    have hb_mem : b ∈ realPartSubmodule (trialSubmodule φ) := hparts.2
    have hLb_im : (Lfn ⟨b, hb_mem.1⟩).im = 0 := hpres.2 ⟨b, hb_mem⟩
    have hpair := rieszRep_pairing hφ Lfn ⟨b, hb_mem.1⟩
    have hfun : (fun x ↦ star (L x) * b x) =
        fun x ↦ (((L x).re * (L x).im : ℝ) : ℂ) -
          Complex.I * (((L x).im * (L x).im : ℝ) : ℂ) := by
      ext x
      simp only [b, Complex.star_def]
      apply Complex.ext <;> simp
    have hint1 : Integrable (fun x ↦ ((L x).re * (L x).im : ℝ)) μ := by
      have hc := trialSubmodule_integrable_conj_mul hφ (rieszRep_mem φ Lfn) hb_mem.1
      have hre : (fun x ↦ (L x).re * (L x).im) = fun x ↦ (star (L x) * b x).re := by
        ext x; simp [b]
      rw [hre]; exact hc.re
    have hint2 : Integrable (fun x ↦ ((L x).im * (L x).im : ℝ)) μ := by
      have hc := trialSubmodule_integrable_conj_mul hφ hb_mem.1 hb_mem.1
      have hre : (fun x ↦ (L x).im * (L x).im) = fun x ↦ (star (b x) * b x).re := by
        ext x; simp [b]
      rw [hre]; exact hc.re
    have hpair_eval : Lfn ⟨b, hb_mem.1⟩ =
        ((∫ x, (L x).re * (L x).im ∂μ : ℝ) : ℂ) -
          Complex.I * ((∫ x, (L x).im * (L x).im ∂μ : ℝ) : ℂ) := by
      have hint_re : Integrable (fun x ↦ (((L x).re * (L x).im : ℝ) : ℂ)) μ := hint1.ofReal
      have hint_im : Integrable (fun x ↦ Complex.I * (((L x).im * (L x).im : ℝ) : ℂ)) μ :=
        (hint2.ofReal).const_mul Complex.I
      rw [← hpair, hfun, integral_sub hint_re hint_im, integral_complex_ofReal,
        integral_const_mul, integral_complex_ofReal]
    have him_int : ∫ x, (L x).im * (L x).im ∂μ = 0 := by
      have h := congrArg Complex.im hpair_eval
      simp only [hLb_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_sub] at h
      linarith
    have hnorm_sq : ∫ x, ‖b x‖ ^ 2 ∂μ = 0 := by
      simpa only [b, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← sq] using
        (by simpa [sq] using him_int)
    have hb0 := eq_zero_of_integral_norm_sq_eq_zero hφ hb_mem.1 hnorm_sq
    intro x
    exact congrFun hb0 x |> fun h ↦ by simpa [b] using h
  · intro him
    refine ⟨hconj, fun v ↦ ?_⟩
    rw [← rieszRep_pairing hφ Lfn ⟨v.1, v.2.1⟩]
    have hv_im : ∀ x, (v.1 x).im = 0 := fun x ↦ by
      have h := congrArg Complex.im (v.2.2 x)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    have hfun : (fun x ↦ star (rieszRep φ Lfn x) * v.1 x) =
        fun x ↦ (((rieszRep φ Lfn x).re * (v.1 x).re : ℝ) : ℂ) := by
      ext x
      apply Complex.ext <;> simp [him x, hv_im x]
    rw [hfun, integral_complex_ofReal, Complex.ofReal_im]

theorem isRealPreserving_iff_ae_rieszRep_im_eq_zero {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (hconj : IsConjClosed (trialSubmodule φ))
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    IsRealPreserving φ Lfn ↔ ∀ᵐ x ∂μ, (rieszRep φ Lfn x).im = 0 := by
  constructor
  · intro h
    exact ae_of_all _ ((isRealPreserving_iff_rieszRep_im_eq_zero hφ hconj Lfn).mp h)
  · intro hae
    refine ⟨hconj, fun v ↦ ?_⟩
    rw [← rieszRep_pairing hφ Lfn ⟨v.1, v.2.1⟩]
    have hv_im : ∀ x, (v.1 x).im = 0 := fun x ↦ by
      have h := congrArg Complex.im (v.2.2 x)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    have hae_eq : (fun x ↦ star (rieszRep φ Lfn x) * v.1 x) =ᵐ[μ]
        fun x ↦ (((rieszRep φ Lfn x).re * (v.1 x).re : ℝ) : ℂ) := by
      filter_upwards [hae] with x hx
      apply Complex.ext <;> simp [hx, hv_im x]
    rw [integral_congr_ae hae_eq, integral_complex_ofReal, Complex.ofReal_im]

/-- Nonnegative pair `(V, L)` (`def:strictly-positive-pair`): `V` is conjugate-closed, `L` is
real-preserving, and the Riesz representer admits a pointwise `μ`-a.e. nonnegative real
representative `L̃ ≥ 0`. -/
def IsNonnegPair (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) : Prop :=
  IsRealPreserving φ Lfn ∧
    ∃ Ltilde : D → ℝ, (∀ x, 0 ≤ Ltilde x) ∧ (∀ᵐ x ∂μ, (Ltilde x : ℂ) = rieszRep φ Lfn x)

lemma isNonnegPair_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) :
    IsNonnegPair μ φ Lfn =
      (IsRealPreserving φ Lfn ∧
        ∃ Ltilde : D → ℝ, (∀ x, 0 ≤ Ltilde x) ∧
          (∀ᵐ x ∂μ, (Ltilde x : ℂ) = rieszRep φ Lfn x)) := by rfl

lemma IsNonnegPair.isRealPreserving {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (h : IsNonnegPair μ φ Lfn) :
    IsRealPreserving φ Lfn := h.1

theorem IsNonnegPair.ae_nonneg_re {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (h : IsNonnegPair μ φ Lfn) :
    ∀ᵐ x ∂μ, (rieszRep φ Lfn x).im = 0 ∧ 0 ≤ (rieszRep φ Lfn x).re := by
  obtain ⟨Ltilde, hnn, hae⟩ := h.2
  filter_upwards [hae] with x hx
  have h1 := congrArg Complex.im hx
  have h2 := congrArg Complex.re hx
  simp only [Complex.ofReal_im, Complex.ofReal_re] at h1 h2
  exact ⟨h1.symm, h2 ▸ hnn x⟩

/-- Upper bound `dim_ℂ (conjClosureSubmodule V) ≤ 2 N`. -/
theorem finrank_conjClosureSubmodule_le {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) :
    Module.finrank ℂ (conjClosureSubmodule (trialSubmodule φ)) ≤ 2 * N := by
  have hfin_v : FiniteDimensional ℂ (trialSubmodule φ) := by
    have hb := Module.Basis.span (linearIndependent_of_isL2Orthonormal hφ)
    rw [trialSubmodule_def]
    exact Module.Finite.of_basis hb
  have hconj_le : conjSubmodule (trialSubmodule φ) ≤
      Submodule.span ℂ (Set.range fun n : Fin N ↦ fun x ↦ star (φ n x)) := by
    intro w hw
    rw [mem_conjSubmodule_iff, trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, hc⟩ := hw
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun n ↦ star (c n), ?_⟩
    ext x
    have hcx := congrFun hc x
    have hstar := congrArg star hcx
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_star] using hstar
  have hfin_span : FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun n : Fin N ↦ fun x ↦ star (φ n x))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hfin_c : FiniteDimensional ℂ (conjSubmodule (trialSubmodule φ)) :=
    Submodule.finiteDimensional_of_le hconj_le
  have hrank_c : Module.finrank ℂ (conjSubmodule (trialSubmodule φ)) ≤ N := by
    let Smap : (Fin N → ℂ) →ₗ[ℂ] (D → ℂ) :=
      { toFun c := ∑ n : Fin N, c n • (fun x ↦ star (φ n x))
        map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
        map_smul' c x := by simp [mul_smul, Finset.smul_sum] }
    have hrange : LinearMap.range Smap =
        Submodule.span ℂ (Set.range fun n : Fin N ↦ fun x ↦ star (φ n x)) := by
      ext v
      simp [Smap, Submodule.mem_span_range_iff_exists_fun]
    calc
      Module.finrank ℂ (conjSubmodule (trialSubmodule φ))
          ≤ Module.finrank ℂ (LinearMap.range Smap) := by
            rw [hrange]; exact Submodule.finrank_mono hconj_le
      _ ≤ Module.finrank ℂ (Fin N → ℂ) := Smap.finrank_range_le
      _ = N := by simp
  rw [conjClosureSubmodule_def]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (trialSubmodule φ)
    (conjSubmodule (trialSubmodule φ))
  have hle : Module.finrank ℂ ↥(trialSubmodule φ ⊔ conjSubmodule (trialSubmodule φ)) ≤
      Module.finrank ℂ (trialSubmodule φ) +
        Module.finrank ℂ (conjSubmodule (trialSubmodule φ)) := by omega
  calc
    Module.finrank ℂ ↥(trialSubmodule φ ⊔ conjSubmodule (trialSubmodule φ))
        ≤ Module.finrank ℂ (trialSubmodule φ) +
            Module.finrank ℂ (conjSubmodule (trialSubmodule φ)) := hle
    _ ≤ N + N := by rw [finrank_trialSubmodule hφ]; exact Nat.add_le_add_left hrank_c N
    _ = 2 * N := by omega

private lemma coeFn_finset_sum_ae {μ : Measure D} {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : D → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : D → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    simpa [Finset.sum_empty] using hx
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert has]

/-- Existence of an `L²_μ`-orthonormal basis `φ̃ : Fin P → D → ℂ` for the `L²_μ` closure of
`V ⊔ \overline V` with `P ≤ 2 N`, agreeing `μ`-a.e. with `V` and `\overline V` (and equal to
`conjClosureSubmodule V` pointwise when the pointwise null kernel is trivial). -/
theorem exists_conjClosure_orthonormal_basis {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) :
    ∃ (P : ℕ) (φtilde : Fin P → D → ℂ),
      P ≤ 2 * N ∧
      IsL2Orthonormal μ φtilde ∧
      (∀ p, φtilde p ∈ conjClosureSubmodule (trialSubmodule φ)) ∧
      (∀ v ∈ conjClosureSubmodule (trialSubmodule φ),
        ∃ w ∈ trialSubmodule φtilde, v =ᵐ[μ] w) := by
  let genF : Fin N → Lp ℂ 2 μ := fun n ↦ (hφ.memLp n).toLp (φ n)
  let hmeas_conj : ∀ n : Fin N, Measurable (fun x ↦ star (φ n x)) := fun n ↦
    continuous_star.measurable.comp (hφ.measurable n)
  let hmem_conj : ∀ n : Fin N, MemLp (fun x ↦ star (φ n x)) 2 μ := fun n ↦
    (hφ.memLp n).star
  let genC : Fin N → Lp ℂ 2 μ := fun n ↦ (hmem_conj n).toLp (fun x ↦ star (φ n x))
  let T : (Fin N → ℂ) × (Fin N → ℂ) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun cd := ∑ n : Fin N, cd.1 n • genF n + ∑ n : Fin N, cd.2 n • genC n
      map_add' x y := by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' c x := by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, smul_add, RingHom.id_apply] }
  let S : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range T
  have hfin_dom : FiniteDimensional ℂ ((Fin N → ℂ) × (Fin N → ℂ)) := inferInstance
  have hfin_S : FiniteDimensional ℂ S := LinearMap.finiteDimensional_range T
  set P : ℕ := Module.finrank ℂ S
  have hP_le : P ≤ 2 * N := by
    calc
      Module.finrank ℂ S ≤ Module.finrank ℂ ((Fin N → ℂ) × (Fin N → ℂ)) := T.finrank_range_le
      _ = N + N := by simp [Module.finrank_prod]
      _ = 2 * N := by omega
  let b := (stdOrthonormalBasis ℂ S).reindex (finCongr rfl)
  let cd : Fin P → (Fin N → ℂ) × (Fin N → ℂ) := fun p ↦
    Classical.choose (show (b p).1 ∈ LinearMap.range T from (b p).2)
  have hcd : ∀ p : Fin P, T (cd p) = (b p).1 := fun p ↦
    Classical.choose_spec (show (b p).1 ∈ LinearMap.range T from (b p).2)
  let evalCd : (Fin N → ℂ) × (Fin N → ℂ) → D → ℂ := fun pcd ↦
    ∑ n : Fin N, pcd.1 n • φ n + ∑ n : Fin N, pcd.2 n • (fun x ↦ star (φ n x))
  have heval_meas : ∀ pcd, Measurable (evalCd pcd) := fun pcd ↦ by
    have h1 : (∑ n : Fin N, pcd.1 n • φ n) = fun x ↦ ∑ n : Fin N, pcd.1 n * φ n x := by
      ext x; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : (∑ n : Fin N, pcd.2 n • (fun x ↦ star (φ n x))) =
        fun x ↦ ∑ n : Fin N, pcd.2 n * star (φ n x) := by
      ext x; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change Measurable
      ((∑ n : Fin N, pcd.1 n • φ n) + ∑ n : Fin N, pcd.2 n • (fun x ↦ star (φ n x)))
    rw [h1, h2]
    exact (Finset.measurable_fun_sum _ fun n _ ↦ measurable_const.mul (hφ.measurable n)).add
      (Finset.measurable_fun_sum _ fun n _ ↦ measurable_const.mul (hmeas_conj n))
  have heval_memLp : ∀ pcd, MemLp (evalCd pcd) 2 μ := fun pcd ↦
    (memLp_finsetSum' _ fun n _ ↦ (hφ.memLp n).const_smul (pcd.1 n)).add
      (memLp_finsetSum' _ fun n _ ↦ (hmem_conj n).const_smul (pcd.2 n))
  have hT_eq_toLp : ∀ pcd, T pcd = (heval_memLp pcd).toLp (evalCd pcd) := fun pcd ↦ by
    refine Lp.ext_iff.mpr ?_
    have hsum1 : (∑ n : Fin N, pcd.1 n • genF n : Lp ℂ 2 μ) =ᵐ[μ]
        fun x ↦ ∑ n : Fin N, pcd.1 n * φ n x := by
      have hae_term : ∀ n : Fin N,
          ((pcd.1 n • genF n : Lp ℂ 2 μ) : D → ℂ) =ᵐ[μ] fun x ↦ pcd.1 n * φ n x := by
        intro n
        filter_upwards [Lp.coeFn_smul (pcd.1 n) (genF n), (hφ.memLp n).coeFn_toLp] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      have hae_fin := coeFn_finset_sum_ae (Finset.univ : Finset (Fin N))
        (fun n ↦ pcd.1 n • genF n)
      filter_upwards [hae_fin, ae_all_iff.mpr hae_term] with x hxs hxt
      rw [hxs]
      exact Finset.sum_congr rfl fun n _ ↦ hxt n
    have hsum2 : (∑ n : Fin N, pcd.2 n • genC n : Lp ℂ 2 μ) =ᵐ[μ]
        fun x ↦ ∑ n : Fin N, pcd.2 n * star (φ n x) := by
      have hae_term : ∀ n : Fin N,
          ((pcd.2 n • genC n : Lp ℂ 2 μ) : D → ℂ) =ᵐ[μ] fun x ↦ pcd.2 n * star (φ n x) := by
        intro n
        filter_upwards [Lp.coeFn_smul (pcd.2 n) (genC n),
          (hmem_conj n).coeFn_toLp] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      have hae_fin := coeFn_finset_sum_ae (Finset.univ : Finset (Fin N))
        (fun n ↦ pcd.2 n • genC n)
      filter_upwards [hae_fin, ae_all_iff.mpr hae_term] with x hxs hxt
      rw [hxs]
      exact Finset.sum_congr rfl fun n _ ↦ hxt n
    filter_upwards [Lp.coeFn_add (∑ n : Fin N, pcd.1 n • genF n)
      (∑ n : Fin N, pcd.2 n • genC n), hsum1, hsum2,
      (heval_memLp pcd).coeFn_toLp] with x hadd hx1 hx2 hto
    change ((T pcd : Lp ℂ 2 μ) : D → ℂ) x =
      (((heval_memLp pcd).toLp (evalCd pcd) : Lp ℂ 2 μ) : D → ℂ) x
    rw [hto]
    have hTcoe : ((T pcd : Lp ℂ 2 μ) : D → ℂ) x =
        ((∑ n : Fin N, pcd.1 n • genF n : Lp ℂ 2 μ) : D → ℂ) x +
          ((∑ n : Fin N, pcd.2 n • genC n : Lp ℂ 2 μ) : D → ℂ) x := hadd
    rw [hTcoe, hx1, hx2]
    simp [evalCd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let φtilde : Fin P → D → ℂ := fun p ↦ evalCd (cd p)
  have hφt_toLp : ∀ p : Fin P, (heval_memLp (cd p)).toLp (φtilde p) = (b p).1 := fun p ↦
    (hT_eq_toLp (cd p)).symm.trans (hcd p)
  have hφt_orth : IsL2Orthonormal μ φtilde := by
    rw [isL2Orthonormal_def]
    refine ⟨fun p ↦ heval_meas (cd p), fun p ↦ heval_memLp (cd p), fun i j ↦ ?_⟩
    have hae : (fun x ↦ star (φtilde i x) * φtilde j x) =ᵐ[μ]
        fun x ↦ inner ℂ ((b i).1 x) ((b j).1 x) := by
      have hi := (heval_memLp (cd i)).coeFn_toLp
      have hj := (heval_memLp (cd j)).coeFn_toLp
      rw [hφt_toLp i] at hi
      rw [hφt_toLp j] at hj
      filter_upwards [hi, hj] with x hix hjx
      rw [hix, hjx, RCLike.inner_apply, mul_comm, Complex.star_def]
    rw [integral_congr_ae hae, ← L2.inner_def]
    have hbo := b.orthonormal
    rw [orthonormal_iff_ite] at hbo
    exact hbo i j
  have hφt_mem : ∀ p, φtilde p ∈ conjClosureSubmodule (trialSubmodule φ) := fun p ↦ by
    rw [conjClosureSubmodule_def, Submodule.mem_sup]
    refine ⟨∑ n : Fin N, (cd p).1 n • φ n,
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (basis_mem_trialSubmodule φ n),
      ∑ n : Fin N, (cd p).2 n • (fun x ↦ star (φ n x)),
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_, rfl⟩
    rw [mem_conjSubmodule_iff]
    simpa only [star_star] using basis_mem_trialSubmodule φ n
  have hφt_ae : ∀ v ∈ conjClosureSubmodule (trialSubmodule φ),
      ∃ w ∈ trialSubmodule φtilde, v =ᵐ[μ] w := by
    intro v hv
    rw [conjClosureSubmodule_def, Submodule.mem_sup] at hv
    obtain ⟨u, hu, z, hz, rfl⟩ := hv
    rw [trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [mem_conjSubmodule_iff, trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨d, hd⟩ := hz
    have hz_eq : z = ∑ n : Fin N, star (d n) • (fun x ↦ star (φ n x)) := by
      ext x
      have hdx := congrArg star (congrFun hd x)
      refine Eq.symm ?_
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_star] using hdx
    have hv_eq : (∑ n : Fin N, c n • φ n) + z = evalCd (c, fun n ↦ star (d n)) := by
      simp [evalCd, hz_eq]
    rw [hv_eq]
    set pcd := (c, fun n ↦ star (d n))
    have hT_mem : T pcd ∈ S := ⟨pcd, rfl⟩
    let vS : S := ⟨T pcd, hT_mem⟩
    have hvS_eq : vS = ∑ p : Fin P, b.toBasis.repr vS p • b p := (b.toBasis.sum_repr vS).symm
    let α : Fin P → ℂ := fun p ↦ b.toBasis.repr vS p
    refine ⟨∑ p : Fin P, α p • φtilde p,
      Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (basis_mem_trialSubmodule φtilde p), ?_⟩
    have hL2_eq : (heval_memLp pcd).toLp (evalCd pcd) = ∑ p : Fin P, α p • (b p).1 := by
      rw [← hT_eq_toLp pcd]
      have hcoe := congrArg (fun u : S ↦ (u : Lp ℂ 2 μ)) hvS_eq
      simpa [vS, α] using hcoe
    have hae_rhs : (∑ p : Fin P, α p • (b p).1 : Lp ℂ 2 μ) =ᵐ[μ]
        fun x ↦ ∑ p : Fin P, α p * φtilde p x := by
      have hae_term : ∀ p : Fin P,
          ((α p • (b p).1 : Lp ℂ 2 μ) : D → ℂ) =ᵐ[μ] fun x ↦ α p * φtilde p x := by
        intro p
        have hp := (heval_memLp (cd p)).coeFn_toLp
        rw [hφt_toLp p] at hp
        filter_upwards [Lp.coeFn_smul (α p) (b p).1, hp] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      have hae_fin := coeFn_finset_sum_ae (Finset.univ : Finset (Fin P))
        (fun p ↦ α p • (b p).1)
      filter_upwards [hae_fin, ae_all_iff.mpr hae_term] with x hxs hxt
      rw [hxs]
      exact Finset.sum_congr rfl fun p _ ↦ hxt p
    filter_upwards [(heval_memLp pcd).coeFn_toLp, hae_rhs] with x hlhs hrhs
    have hlhs' := hlhs
    rw [hL2_eq] at hlhs'
    rw [← hlhs', hrhs]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨P, φtilde, hP_le, hφt_orth, hφt_mem, hφt_ae⟩

/-- When `conjClosureSubmodule (trialSubmodule φ)` has trivial `μ`-a.e.-zero kernel, the
orthonormal basis `φtilde` spans `conjClosureSubmodule (trialSubmodule φ)` pointwise and
satisfies `P = dim_ℂ (conjClosureSubmodule V) ≤ 2 N` (`thm:l2-tchakaloff-conjugate`). -/
theorem exists_conjClosure_orthonormal_basis_eq {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ)
    (hnull : ∀ v ∈ conjClosureSubmodule (trialSubmodule φ), (∀ᵐ x ∂μ, v x = 0) → v = 0) :
    ∃ (P : ℕ) (φtilde : Fin P → D → ℂ),
      P = Module.finrank ℂ (conjClosureSubmodule (trialSubmodule φ)) ∧
      P ≤ 2 * N ∧
      IsL2Orthonormal μ φtilde ∧
      trialSubmodule φtilde = conjClosureSubmodule (trialSubmodule φ) := by
  obtain ⟨P, φtilde, hP_le, hφt_orth, hφt_mem, hφt_ae⟩ :=
    exists_conjClosure_orthonormal_basis hφ
  have hle : trialSubmodule φtilde ≤ conjClosureSubmodule (trialSubmodule φ) := by
    rw [trialSubmodule_def, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact hφt_mem p
  have hge : conjClosureSubmodule (trialSubmodule φ) ≤ trialSubmodule φtilde := by
    intro v hv
    obtain ⟨w, hw, hae⟩ := hφt_ae v hv
    have hdiff_mem : v - w ∈ conjClosureSubmodule (trialSubmodule φ) :=
      (conjClosureSubmodule (trialSubmodule φ)).sub_mem hv (hle hw)
    have hdiff_ae : ∀ᵐ x ∂μ, (v - w) x = 0 := by
      filter_upwards [hae] with x hx
      simp [hx]
    have hdiff0 : v - w = 0 := hnull (v - w) hdiff_mem hdiff_ae
    rw [sub_eq_zero.mp hdiff0]
    exact hw
  have heq : trialSubmodule φtilde = conjClosureSubmodule (trialSubmodule φ) :=
    le_antisymm hle hge
  have hPrank : P = Module.finrank ℂ (conjClosureSubmodule (trialSubmodule φ)) := by
    rw [← heq]
    exact (finrank_trialSubmodule hφt_orth).symm
  exact ⟨P, φtilde, hPrank, hP_le, hφt_orth, heq⟩

end RieszAndRealStructure

end Papers.arxiv_2609_09506

end
