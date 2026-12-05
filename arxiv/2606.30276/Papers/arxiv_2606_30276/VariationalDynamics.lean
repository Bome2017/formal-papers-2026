module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elana F Todd-Miller, Eva-Maria Graefe,
   "Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer",
   arXiv:2606.30276 (v2), https://arxiv.org/abs/2606.30276v2, DOI:
   https://doi.org/10.1088/1751-8121/aea277. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30276.CoherentExpectations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dirac-Frenkel Variational Principle and SCS-TDVP Equations

Formalizes Section 2.2 (lines 137–176) and Appendix C (`\label{sec-appendix-TDVP}`,
lines 667–741) of *Action on the Sphere: An Interfering Mean-Field Propagator for the
Bose-Hubbard Dimer* (`arXiv:2606.30276v2`, `RESUMBIT.tex`):

* Real-time chain rule for $\mathrm{SU}(2)$ coherent-state ansätze (`hasDerivAt_coherentAnsatz`,
  line 717), Dirac–Frenkel variational condition `IsDiracFrenkelAt`
  (`\label{DFV}`, lines 679–703), equivalence with stereographic SCS-TDVP equations
  (`isDiracFrenkelAt_iff_tdvp`, lines 151–152 `\label{muEOM}`;
  Appendix C, lines 721, 739–740 `\label{cdotequation}`), Wirtinger form
  `tdvp_c_deriv_eq_wirtinger` (`\label{cEOMwithderiv}`,
  line 160), and formalization-note counterexamples (`cEOMwithzeta_sign_counterexample`,
  `deltamucoeff_typo_counterexample`; see `README.md` `## Formalization Notes`).
* Canonical spherical coordinates $(z, \phi)$ on $(-1, 1) \times \mathbb{R}$
  (`sphere_tdvp_iff_zeta_tdvp`, `\label{phiEOM}`–`\label{cEOM}`, lines 164–166) and classical
  action integrals `classicalActionSphere` and `classicalActionStereo`
  (`classicalActionStereo_eq_classicalActionSphere`, `tdvp_action_phase_solves_cEOM`, lines 170,
  174–175, noting the `r'`/`t'` typo at line 174).

All results hold under standard Lean axioms.
-/

public section

noncomputable section

open ComplexConjugate
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2606_30276

/-! ### 1. Dirac-Frenkel Variational Principle and SCS-TDVP Equations -/

private lemma one_add_norm_sq_ne_zero (ζ : ℂ) : (1 + (‖ζ‖ : ℂ) ^ 2) ≠ 0 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma ofReal_norm_sq (ζ : ℂ) : (‖ζ‖ : ℂ) ^ 2 = ζ * star ζ := by
  rw [← Complex.mul_conj', Complex.star_def]

private lemma star_one_add_norm_sq (ζ : ℂ) :
    star (1 + (‖ζ‖ : ℂ) ^ 2) = 1 + (‖ζ‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.star_def,
    Complex.conj_ofReal]

private lemma hasDerivAt_comp_wirtinger {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {ζ : ℝ → ℂ} {ζ' : ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f (ζ t))
    (hζ : HasDerivAt ζ ζ' t) :
    HasDerivAt (fun s ↦ f (ζ s))
      (ζ' • TauCeti.wirtingerDeriv f (ζ t) 1 +
        star ζ' • TauCeti.conjWirtingerDeriv f (ζ t) 1) t := by
  refine (hf.hasFDerivAt.comp_hasDerivAt t hζ).congr_deriv ?_
  simpa only [Complex.star_def] using
    TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) (ζ t) ζ'

private lemma wirtingerDeriv_coherentExp_Jplus (N : ℕ) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (coherentExp N (Jplus N)) ζ 1 =
      (N : ℂ) / (1 + (‖ζ‖ : ℂ) ^ 2) ^ 2 := by
  have hsq : HasFDerivAt (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) (2 • innerSL ℝ ζ) ζ := by
    simpa using (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt.const_add (1 : ℝ)
  have hf : HasFDerivAt (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        ((-1 * (1 + ‖ζ‖ ^ 2) ^ ((-1 : ℝ) - 1)) • (2 • innerSL ℝ ζ))) ζ := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp ζ
        (hsq.rpow_const (p := (-1 : ℝ)) (Or.inl (by positivity)))
  have hw_inv : TauCeti.wirtingerDeriv (fun z : ℂ ↦ (1 + (‖z‖ : ℂ) ^ 2)⁻¹) ζ 1 =
      -(star ζ) / (1 + (‖ζ‖ : ℂ) ^ 2) ^ 2 := by
    have heq : (fun z : ℂ ↦ (1 + (‖z‖ : ℂ) ^ 2)⁻¹) =
        fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) :=
      funext fun z ↦ by rw [Real.rpow_neg_one]; push_cast; rfl
    rw [heq, TauCeti.wirtingerDeriv_apply, hf.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
    have hid : (2 : ℂ)⁻¹ * ((2 : ℂ) * (⟪ζ, (1 : ℂ)⟫_ℝ : ℂ) -
        Complex.I * ((2 : ℂ) * (⟪ζ, Complex.I⟫_ℝ : ℂ))) = star ζ := by
      apply Complex.ext <;> simp [Complex.inner]
    rw [show (1 + ‖ζ‖ ^ 2) ^ ((-1 : ℝ) - 1) = ((1 + ‖ζ‖ ^ 2) ^ 2)⁻¹ from by
      rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]]
    rw [← hid]; push_cast; ring
  have hd_inv : DifferentiableAt ℝ (fun z : ℂ ↦ (1 + (‖z‖ : ℂ) ^ 2)⁻¹) ζ := by
    rw [show (fun z : ℂ ↦ (1 + (‖z‖ : ℂ) ^ 2)⁻¹) =
      fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) from
      funext fun z ↦ by rw [Real.rpow_neg_one]; push_cast; rfl]
    exact hf.differentiableAt
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (N : ℂ) * z) ζ :=
    ((hasDerivAt_id' ζ).const_mul (N : ℂ)).differentiableAt
  have hw1 : TauCeti.wirtingerDeriv (fun z : ℂ ↦ (N : ℂ) * z) ζ 1 = (N : ℂ) := by
    rw [hd1.wirtingerDeriv_eq_fderiv, ((hasDerivAt_id' ζ).const_mul (N : ℂ)).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, mul_one]
  have hfun : coherentExp N (Jplus N) = fun z : ℂ ↦ ((N : ℂ) * z) * (1 + (‖z‖ : ℂ) ^ 2)⁻¹ :=
    funext fun z ↦ by rw [coherentExp_Jplus, div_eq_mul_inv]
  have hsmul := TauCeti.wirtingerDeriv_smul_apply (hd1.restrictScalars ℝ) hd_inv 1
  simp only [smul_eq_mul] at hsmul
  rw [hfun, hsmul, hw1, hw_inv]
  field_simp [one_add_norm_sq_ne_zero ζ]; rw [ofReal_norm_sq]; ring

private lemma conjWirtingerDeriv_coherentExp_Jminus (N : ℕ) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (coherentExp N (Jminus N)) ζ 1 =
      (N : ℂ) / (1 + (‖ζ‖ : ℂ) ^ 2) ^ 2 := by
  have hstar : coherentExp N (Jminus N) = fun z : ℂ ↦ star (coherentExp N (Jplus N) z) :=
    funext fun z ↦ by rw [← Jplus_adjoint N, coherentExp_adjoint_eq_star]
  have hf : fderiv ℝ (fun z : ℂ ↦ star (coherentExp N (Jplus N) z)) ζ =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (coherentExp N (Jplus N)) ζ) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp ζ
      (differentiableAt_coherentExp N (Jplus N) ζ).hasFDerivAt).fderiv
  have hc : TauCeti.conjWirtingerDeriv (coherentExp N (Jminus N)) ζ 1 =
      star (TauCeti.wirtingerDeriv (coherentExp N (Jplus N)) ζ 1) := by
    rw [hstar, TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hf]
    apply Complex.ext <;> simp
  rw [hc, wirtingerDeriv_coherentExp_Jplus, Complex.star_def, map_div₀, map_pow, map_natCast,
    ← Complex.star_def, star_one_add_norm_sq]

private lemma coherentExp_Jplus_comp_Jminus {N : ℕ} (hN : 1 ≤ N) (ζ : ℂ) :
    coherentExp N (Jplus N ∘L Jminus N) ζ =
      ((N : ℂ) ^ 2 * (‖ζ‖ : ℂ) ^ 2 + (N : ℂ)) / (1 + (‖ζ‖ : ℂ) ^ 2) ^ 2 := by
  rw [coherentExp_Jplus_comp hN (Jminus N) ζ, coherentExp_Jplus, coherentExp_Jminus,
    wirtingerDeriv_coherentExp_Jplus, conjWirtingerDeriv_coherentExp_Jminus]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ]
  rw [ofReal_norm_sq]; ring

/-- Time derivative of the $\mathrm{SU}(2)$ coherent-state ansatz
$|\psi(t)\rangle = c(t) |\zeta(t)\rangle$ (`RESUMBIT.tex`, Appendix C, line 717). -/
theorem hasDerivAt_coherentAnsatz (N : ℕ) {c ζ : ℝ → ℂ} {c' ζ' : ℂ} {t : ℝ}
    (hc : HasDerivAt c c' t) (hζ : HasDerivAt ζ ζ' t) :
    HasDerivAt (fun s ↦ c s • coherentState N (ζ s))
      ((c' - ((N : ℂ) / 2) * c t / (1 + (‖ζ t‖ : ℂ) ^ 2) *
          (star (ζ t) * ζ' + ζ t * star ζ')) • coherentState N (ζ t) +
        (c t * ζ') • Jminus N (coherentState N (ζ t))) t := by
  refine (hc.smul (hasDerivAt_comp_wirtinger
    (differentiableAt_coherentState N (ζ t)) hζ)).congr_deriv ?_
  rw [wirtingerDeriv_coherentState, conjWirtingerDeriv_coherentState]
  simp only [smul_add, smul_smul, sub_smul]
  match_scalars <;> ring

/-- Dirac–Frenkel variational condition at time $t$ for the ansatz $|\psi(t)\rangle =
c(t)|\zeta(t)\rangle$ (`RESUMBIT.tex`, Appendix C, lines 679–703). -/
def IsDiracFrenkelAt (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (c ζ : ℝ → ℂ) (t : ℝ) : Prop :=
  ∀ δψ ∈ Submodule.span ℂ
      {coherentState N (ζ t), TauCeti.wirtingerDeriv (coherentState N) (ζ t) 1},
    Complex.I * ⟪δψ, deriv (fun s ↦ c s • coherentState N (ζ s)) t⟫_ℂ =
      ⟪δψ, H (c t • coherentState N (ζ t))⟫_ℂ

theorem IsDiracFrenkelAt_def (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (c ζ : ℝ → ℂ) (t : ℝ) :
    IsDiracFrenkelAt N H c ζ t =
      (∀ δψ ∈ Submodule.span ℂ
          {coherentState N (ζ t), TauCeti.wirtingerDeriv (coherentState N) (ζ t) 1},
        Complex.I * ⟪δψ, deriv (fun s ↦ c s • coherentState N (ζ s)) t⟫_ℂ =
          ⟪δψ, H (c t • coherentState N (ζ t))⟫_ℂ) := by
  unfold IsDiracFrenkelAt; rfl

@[simp] theorem isDiracFrenkelAt_iff (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (c ζ : ℝ → ℂ) (t : ℝ) :
    IsDiracFrenkelAt N H c ζ t ↔
      ∀ δψ ∈ Submodule.span ℂ
          {coherentState N (ζ t), TauCeti.wirtingerDeriv (coherentState N) (ζ t) 1},
        Complex.I * ⟪δψ, deriv (fun s ↦ c s • coherentState N (ζ s)) t⟫_ℂ =
          ⟪δψ, H (c t • coherentState N (ζ t))⟫_ℂ := by
  rw [IsDiracFrenkelAt_def]

private lemma isDiracFrenkelAt_iff_generators (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (c ζ : ℝ → ℂ) (t : ℝ) :
    IsDiracFrenkelAt N H c ζ t ↔
      (Complex.I * ⟪coherentState N (ζ t),
          deriv (fun s ↦ c s • coherentState N (ζ s)) t⟫_ℂ =
        ⟪coherentState N (ζ t), H (c t • coherentState N (ζ t))⟫_ℂ) ∧
      (Complex.I * ⟪Jminus N (coherentState N (ζ t)),
          deriv (fun s ↦ c s • coherentState N (ζ s)) t⟫_ℂ =
        ⟪Jminus N (coherentState N (ζ t)), H (c t • coherentState N (ζ t))⟫_ℂ) := by
  let ψ' := deriv (fun s ↦ c s • coherentState N (ζ s)) t
  let Hψ := H (c t • coherentState N (ζ t))
  let α : ℂ := -((N : ℂ) / 2) * star (ζ t) / (1 + (‖ζ t‖ : ℂ) ^ 2)
  have hwir := wirtingerDeriv_coherentState N (ζ t)
  have hsub : ∀ (a : ℂ) {x y : SpinSpace N},
      Complex.I * ⟪x, ψ'⟫_ℂ = ⟪x, Hψ⟫_ℂ → Complex.I * ⟪y, ψ'⟫_ℂ = ⟪y, Hψ⟫_ℂ →
      Complex.I * ⟪a • x + y, ψ'⟫_ℂ = ⟪a • x + y, Hψ⟫_ℂ := fun a x y hx hy ↦ by
    simp only [inner_add_left, inner_smul_left, mul_add,
      mul_left_comm Complex.I (starRingEnd ℂ a), hx, hy]
  constructor
  · intro hdf
    have h1 := hdf _ (Submodule.subset_span (Set.mem_insert _ _))
    have h2 := hdf _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    refine ⟨h1, ?_⟩
    rw [hwir] at h2
    have hneg := hsub (-α) h1 h2
    rwa [neg_smul, neg_add_cancel_left] at hneg
  · rw [isDiracFrenkelAt_iff]
    rintro ⟨h1, h2⟩ δψ hmem
    have h2' : Complex.I * ⟪TauCeti.wirtingerDeriv (coherentState N) (ζ t) 1, ψ'⟫_ℂ =
        ⟪TauCeti.wirtingerDeriv (coherentState N) (ζ t) 1, Hψ⟫_ℂ := by
      rw [hwir]; exact hsub α h1 h2
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hmem
    · intro x hx; rcases hx with rfl | rfl <;> assumption
    · intro x y _ _ hx hy; simp only [inner_add_left, mul_add, hx, hy]
    · intro a x _ hx; simp only [inner_smul_left, mul_left_comm Complex.I, hx]

/-- Equivalence between `IsDiracFrenkelAt` and the stereographic SCS-TDVP equations
(`RESUMBIT.tex`, lines 151–152 `\label{muEOM}`; Appendix C, lines 721,
739–740 `\label{cdotequation}`), using the
verified sign from `\label{cdotequation}`. -/
theorem isDiracFrenkelAt_iff_tdvp {N : ℕ} (hN : 1 ≤ N) (H : SpinSpace N →L[ℂ] SpinSpace N)
    {c ζ : ℝ → ℂ} {t : ℝ} (hc0 : c t ≠ 0) (hc : DifferentiableAt ℝ c t)
    (hζ : DifferentiableAt ℝ ζ t) :
    IsDiracFrenkelAt N H c ζ t ↔
      (Complex.I * deriv ζ t =
          ((1 + (‖ζ t‖ : ℂ) ^ 2) ^ 2 / (N : ℂ)) *
            TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1) ∧
        (Complex.I * deriv c t =
          c t * coherentExp N H (ζ t) +
            Complex.I * c t * ((N : ℂ) / 2) / (1 + (‖ζ t‖ : ℂ) ^ 2) *
              (ζ t * star (deriv ζ t) - star (ζ t) * deriv ζ t)) := by
  have hdψ := (hasDerivAt_coherentAnsatz N hc.hasDerivAt hζ.hasDerivAt).deriv
  set c' := deriv c t; set ζ' := deriv ζ t; set z := ζ t
  have hden : 1 + (‖z‖ : ℂ) ^ 2 ≠ 0 := one_add_norm_sq_ne_zero z
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden' : 1 + z * star z ≠ 0 := by rw [← ofReal_norm_sq]; exact hden
  rw [isDiracFrenkelAt_iff_generators, hdψ]
  have hgen1 :
      (Complex.I * ⟪coherentState N z,
          (c' - ((N : ℂ) / 2) * c t / (1 + (‖z‖ : ℂ) ^ 2) *
              (star z * ζ' + z * star ζ')) • coherentState N z +
            (c t * ζ') • Jminus N (coherentState N z)⟫_ℂ =
        ⟪coherentState N z, H (c t • coherentState N z)⟫_ℂ) ↔
      (Complex.I * c' = c t * coherentExp N H z +
        Complex.I * c t * ((N : ℂ) / 2) / (1 + (‖z‖ : ℂ) ^ 2) * (z * star ζ' - star z * ζ')) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_coherentState_self,
      ← coherentExp_apply, coherentExp_Jminus, map_smul, inner_smul_right, ← coherentExp_apply]
    have hcalc : Complex.I *
        ((c' - ((N : ℂ) / 2) * c t / (1 + (‖z‖ : ℂ) ^ 2) * (star z * ζ' + z * star ζ')) * 1 +
          (c t * ζ') * ((N : ℂ) * star z / (1 + (‖z‖ : ℂ) ^ 2))) =
        Complex.I * c' - Complex.I * c t * ((N : ℂ) / 2) / (1 + (‖z‖ : ℂ) ^ 2) *
          (z * star ζ' - star z * ζ') := by field_simp [hden]; ring
    rw [hcalc, sub_eq_iff_eq_add]
  have hi1 : ⟪Jminus N (coherentState N z), coherentState N z⟫_ℂ =
      (N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2) := by
    rw [← Jplus_adjoint N, ContinuousLinearMap.adjoint_inner_left, ← coherentExp_apply,
      coherentExp_Jplus]
  have hi2 : ⟪Jminus N (coherentState N z), Jminus N (coherentState N z)⟫_ℂ =
      ((N : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 + (N : ℂ)) / (1 + (‖z‖ : ℂ) ^ 2) ^ 2 := by
    nth_rw 1 [← Jplus_adjoint N]
    rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      ← coherentExp_apply, coherentExp_Jplus_comp_Jminus hN z]
  have hi3 : ⟪Jminus N (coherentState N z), H (c t • coherentState N z)⟫_ℂ =
      c t * ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2) * coherentExp N H z +
        TauCeti.conjWirtingerDeriv (coherentExp N H) z 1) := by
    rw [map_smul, inner_smul_right, ← Jplus_adjoint N, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.comp_apply, ← coherentExp_apply, coherentExp_Jplus_comp hN H z,
      coherentExp_Jplus, wirtingerDeriv_coherentExp_Jplus]
    field_simp [hN0, hden]
  have hgen2 :
      (Complex.I * ⟪Jminus N (coherentState N z),
          (c' - ((N : ℂ) / 2) * c t / (1 + (‖z‖ : ℂ) ^ 2) *
              (star z * ζ' + z * star ζ')) • coherentState N z +
            (c t * ζ') • Jminus N (coherentState N z)⟫_ℂ =
        ⟪Jminus N (coherentState N z), H (c t • coherentState N z)⟫_ℂ) ↔
      (Complex.I * c' * ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2)) -
          Complex.I * c t * ((N : ℂ) ^ 2 / 2 * z) / (1 + (‖z‖ : ℂ) ^ 2) ^ 2 *
            (star z * ζ' + z * star ζ') +
          Complex.I * c t * ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2)) *
            ((N : ℂ) * star z / (1 + (‖z‖ : ℂ) ^ 2)) * ζ' +
          Complex.I * c t * (N : ℂ) / (1 + (‖z‖ : ℂ) ^ 2) ^ 2 * ζ' =
        c t * ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2)) * coherentExp N H z +
          c t * TauCeti.conjWirtingerDeriv (coherentExp N H) z 1) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hi1, hi2, hi3]
    have hL : Complex.I *
        ((c' - ((N : ℂ) / 2) * c t / (1 + (‖z‖ : ℂ) ^ 2) * (star z * ζ' + z * star ζ')) *
            ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2)) +
          (c t * ζ') * (((N : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 + (N : ℂ)) / (1 + (‖z‖ : ℂ) ^ 2) ^ 2)) =
        Complex.I * c' * ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2)) -
          Complex.I * c t * ((N : ℂ) ^ 2 / 2 * z) / (1 + (‖z‖ : ℂ) ^ 2) ^ 2 *
            (star z * ζ' + z * star ζ') +
          Complex.I * c t * ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2)) *
            ((N : ℂ) * star z / (1 + (‖z‖ : ℂ) ^ 2)) * ζ' +
          Complex.I * c t * (N : ℂ) / (1 + (‖z‖ : ℂ) ^ 2) ^ 2 * ζ' := by
      field_simp [hden]; rw [ofReal_norm_sq]; ring
    have hR : c t * ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2) * coherentExp N H z +
          TauCeti.conjWirtingerDeriv (coherentExp N H) z 1) =
        c t * ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2)) * coherentExp N H z +
          c t * TauCeti.conjWirtingerDeriv (coherentExp N H) z 1 := by ring
    rw [hL, hR]
  rw [hgen1, hgen2]
  constructor
  · rintro ⟨hcEq, h2Eq⟩
    refine ⟨?_, hcEq⟩
    rw [hcEq] at h2Eq
    have hsimp : c t * ((N : ℂ) * ζ' / (1 + (‖z‖ : ℂ) ^ 2) ^ 2 * Complex.I) =
        c t * TauCeti.conjWirtingerDeriv (coherentExp N H) z 1 := by
      have hsub := congrArg (· - c t * ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2)) * coherentExp N H z)
        h2Eq
      convert hsub using 1 <;> (rw [ofReal_norm_sq]; field_simp [hden']; ring)
    have hcancel := mul_left_cancel₀ hc0 hsimp
    field_simp [hN0, hden] at hcancel ⊢; linear_combination hcancel
  · rintro ⟨hζEq, hcEq⟩
    refine ⟨hcEq, ?_⟩
    rw [hcEq]
    have hcancel : Complex.I * ((N : ℂ) * ζ' / (1 + (‖z‖ : ℂ) ^ 2) ^ 2) =
        TauCeti.conjWirtingerDeriv (coherentExp N H) z 1 := by
      have hm := congrArg ((N : ℂ) / (1 + (‖z‖ : ℂ) ^ 2) ^ 2 * ·) hζEq
      convert hm using 1
      · ring
      · field_simp [hN0, hden]
    have hm2 := congrArg (c t * ·) hcancel
    convert congrArg (· + c t * ((N : ℂ) * z / (1 + (‖z‖ : ℂ) ^ 2)) * coherentExp N H z)
      hm2 using 1 <;> (rw [ofReal_norm_sq]; field_simp [hden']; ring)

/-- Alternative Wirtinger-derivative equation for $\dot{c}$ when $\hat{H}^\dagger = \hat{H}$
(`RESUMBIT.tex`, line 160). -/
theorem tdvp_c_deriv_eq_wirtinger {N : ℕ} (hN : 1 ≤ N) {H : SpinSpace N →L[ℂ] SpinSpace N}
    (hH : H.adjoint = H) {c ζ : ℝ → ℂ} {t : ℝ}
    (hζ : Complex.I * deriv ζ t =
      ((1 + (‖ζ t‖ : ℂ) ^ 2) ^ 2 / (N : ℂ)) *
        TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1)
    (hc : Complex.I * deriv c t =
      c t * coherentExp N H (ζ t) +
        Complex.I * c t * ((N : ℂ) / 2) / (1 + (‖ζ t‖ : ℂ) ^ 2) *
          (ζ t * star (deriv ζ t) - star (ζ t) * deriv ζ t)) :
    Complex.I * deriv c t =
      c t * (coherentExp N H (ζ t) -
        ((1 + (‖ζ t‖ : ℂ) ^ 2) / 2) *
          (ζ t * TauCeti.wirtingerDeriv (coherentExp N H) (ζ t) 1 +
            star (ζ t) * TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1)) := by
  have hreal : coherentExp N H = fun z ↦ (((coherentExp N H z).re : ℝ) : ℂ) :=
    funext fun z ↦ Complex.ext rfl (by
      simp only [Complex.ofReal_im]
      exact coherentExp_im_eq_zero_of_adjoint_eq hH z)
  have hconj : star (TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1) =
      TauCeti.wirtingerDeriv (coherentExp N H) (ζ t) 1 := by
    rw [hreal, TauCeti.conjWirtingerDeriv_ofReal_comp_apply, Complex.star_def,
      starRingEnd_self_apply]
  have hst : Complex.I * star (deriv ζ t) =
      -((1 + (‖ζ t‖ : ℂ) ^ 2) ^ 2 / (N : ℂ)) *
        TauCeti.wirtingerDeriv (coherentExp N H) (ζ t) 1 := by
    have hs := congrArg star hζ
    simp only [star_mul, star_div₀, star_pow, star_natCast, star_one_add_norm_sq] at hs
    rw [Complex.star_def, Complex.conj_I, ← Complex.star_def, hconj] at hs
    linear_combination -hs
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : 1 + (‖ζ t‖ : ℂ) ^ 2 ≠ 0 := one_add_norm_sq_ne_zero (ζ t)
  rw [hc]
  have hmid : Complex.I * (ζ t * star (deriv ζ t) - star (ζ t) * deriv ζ t) =
      ζ t * (Complex.I * star (deriv ζ t)) - star (ζ t) * (Complex.I * deriv ζ t) := by ring
  calc c t * coherentExp N H (ζ t) +
        Complex.I * c t * ((N : ℂ) / 2) / (1 + (‖ζ t‖ : ℂ) ^ 2) *
          (ζ t * star (deriv ζ t) - star (ζ t) * deriv ζ t)
      = c t * coherentExp N H (ζ t) + c t * ((N : ℂ) / 2) / (1 + (‖ζ t‖ : ℂ) ^ 2) *
          (Complex.I * (ζ t * star (deriv ζ t) - star (ζ t) * deriv ζ t)) := by ring
    _ = _ := by rw [hmid, hst, hζ]; field_simp [hN0, hden]; ring

/-- Formalization note counterexample (`RESUMBIT.tex:152, 721, 740`; see `README.md`
`## Formalization Notes`): for $N = 2$, $\hat{H} = 2\hat{J}_z$, $c(t) = e^{-2\mathrm{i} t}$,
$\zeta(t) = e^{2\mathrm{i} t}$, exact Schrödinger evolution and `\label{cdotequation}` (line 721)
hold at $t = 0$, whereas the sign-flipped `\label{cEOMwithzeta}` (line 152) and
`\label{cEOMwithzeta-app}` (line 740) yield $-2 \neq 2$. -/
theorem cEOMwithzeta_sign_counterexample :
    let H : SpinSpace 2 →L[ℂ] SpinSpace 2 := (2 : ℂ) • Jz 2
    let ζ : ℝ → ℂ := fun t ↦ Complex.exp (2 * Complex.I * (t : ℂ))
    let c : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Complex.I * (t : ℂ))
    (Complex.I • deriv (fun s ↦ c s • coherentState 2 (ζ s)) 0 =
        H (c 0 • coherentState 2 (ζ 0))) ∧
      IsDiracFrenkelAt 2 H c ζ 0 ∧
      (Complex.I * deriv c 0 =
        c 0 * coherentExp 2 H (ζ 0) +
          Complex.I * c 0 * ((2 : ℂ) / 2) / (1 + (‖ζ 0‖ : ℂ) ^ 2) *
            (ζ 0 * star (deriv ζ 0) - star (ζ 0) * deriv ζ 0)) ∧
      (Complex.I * deriv c 0 ≠
        c 0 * (coherentExp 2 H (ζ 0) +
          Complex.I * ((2 : ℂ) / 2) / (1 + (‖ζ 0‖ : ℂ) ^ 2) *
            (star (ζ 0) * deriv ζ 0 - ζ 0 * star (deriv ζ 0)))) := by
  intro H ζ c
  have hζd : HasDerivAt ζ (2 * Complex.I) 0 := by
    have h1 := ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))).const_mul
      (2 * Complex.I)).cexp
    convert h1 using 1 <;> simp [ζ]
  have hcd : HasDerivAt c (-2 * Complex.I) 0 := by
    have h1 := ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))).const_mul
      (-2 * Complex.I)).cexp
    convert h1 using 1 <;> simp [c]
  have hc0 : c 0 = 1 := by simp [c]
  have hζ0 : ζ 0 = 1 := by simp [ζ]
  have hans := (hasDerivAt_coherentAnsatz 2 hcd hζd).deriv
  rw [hc0, hζ0] at hans
  have hschr : Complex.I • deriv (fun s ↦ c s • coherentState 2 (ζ s)) 0 =
      H (c 0 • coherentState 2 (ζ 0)) := by
    rw [hans, hc0, hζ0, one_smul]
    simp only [H, smul_apply, Jz_coherentState, norm_one, one_pow, Complex.ofReal_one, star_one,
      one_mul, map_mul, Complex.star_def, Complex.conj_ofNat, Complex.conj_I]
    match_scalars <;> (ring_nf; norm_num [Complex.I_sq])
  have hdf : IsDiracFrenkelAt 2 H c ζ 0 := by
    rw [isDiracFrenkelAt_iff]
    intro δψ _
    simpa only [inner_smul_right] using congrArg (fun v ↦ ⟪δψ, v⟫_ℂ) hschr
  have htdvp := (isDiracFrenkelAt_iff_tdvp (by norm_num) H (by rw [hc0]; norm_num)
    hcd.differentiableAt hζd.differentiableAt).mp hdf
  refine ⟨hschr, hdf, htdvp.2, ?_⟩
  have hexp : coherentExp 2 H 1 = 0 := by
    dsimp only [H]; rw [coherentExp_smul, coherentExp_Jz]; norm_num
  rw [hcd.deriv, hζd.deriv, hc0, hζ0, hexp]
  intro heq
  have him := congrArg Complex.re heq
  norm_num [Complex.I_sq] at him

/-- Formalization note counterexample (`RESUMBIT.tex:727`; see `README.md`
`## Formalization Notes`): $\zeta \dot{\zeta}^* + \zeta \dot{\zeta}^*$ differs from
$\zeta^* \dot{\zeta} + \zeta \dot{\zeta}^*$ at $\zeta = 1, \dot{\zeta} = \mathrm{i}$. -/
theorem deltamucoeff_typo_counterexample :
    let ζ : ℂ := 1
    let ζdot : ℂ := Complex.I
    ζ * star ζdot + ζ * star ζdot ≠ star ζ * ζdot + ζ * star ζdot := by
  intro ζ ζdot h
  have him := congrArg Complex.im h
  simp [ζ, ζdot] at him

/-! ### 2. Canonical $(z, \phi)$ Coordinates and Classical Action -/

private lemma hasDerivAt_stereoFromSphere {z φ : ℝ → ℝ} {z' φ' t : ℝ}
    (hz : HasDerivAt z z' t) (hφ : HasDerivAt φ φ' t) (hz_mem : z t ∈ Set.Ioo (-1 : ℝ) 1) :
    let ζ : ℝ → ℂ := fun s ↦
      ((Real.sqrt ((1 - z s) / (1 + z s)) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ s : ℂ))
    HasDerivAt ζ (ζ t * (((-z' / (1 - z t ^ 2) : ℝ) : ℂ) + Complex.I * (φ' : ℂ))) t := by
  intro ζ
  have hz1 : 0 < 1 + z t := by linarith [hz_mem.1]
  have hz2 : 0 < 1 - z t := by linarith [hz_mem.2]
  have hq : 0 < (1 - z t) / (1 + z t) := div_pos hz2 hz1
  let r : ℝ := Real.sqrt ((1 - z t) / (1 + z t))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq
  have hr_sq : r ^ 2 = (1 - z t) / (1 + z t) := Real.sq_sqrt hq.le
  have h1mz2 : 1 - z t ^ 2 ≠ 0 := by nlinarith [hz_mem.1, hz_mem.2]
  have hratio : HasDerivAt (fun s ↦ (1 - z s) / (1 + z s)) ((-2 * z') / (1 + z t) ^ 2) t := by
    refine (((hasDerivAt_const t (1 : ℝ)).sub hz).div ((hasDerivAt_const t (1 : ℝ)).add hz)
      hz1.ne').congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply]; field_simp [hz1.ne']; ring
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt ((1 - z s) / (1 + z s)))
      (r * (-z' / (1 - z t ^ 2))) t := by
    refine (hratio.sqrt hq.ne').congr_deriv ?_
    have hr_inv : 1 / (r * (1 + z t) ^ 2) = r / (1 - z t ^ 2) := by
      rw [div_eq_div_iff (mul_ne_zero hr_pos.ne' (pow_ne_zero 2 hz1.ne')) h1mz2]
      calc 1 * (1 - z t ^ 2) = (1 + z t) * (1 - z t) := by ring
        _ = (1 + z t) ^ 2 * ((1 - z t) / (1 + z t)) := by field_simp [hz1.ne']
        _ = (1 + z t) ^ 2 * (r * r) := by rw [← sq, hr_sq]
        _ = r * (r * (1 + z t) ^ 2) := by ring
    calc (-2 * z') / (1 + z t) ^ 2 / (2 * r)
        = -(z' * (1 / (r * (1 + z t) ^ 2))) := by field_simp [hr_pos.ne', hz1.ne']
      _ = r * (-z' / (1 - z t ^ 2)) := by rw [hr_inv]; ring
  have hsqrtC : HasDerivAt (fun s ↦ ((Real.sqrt ((1 - z s) / (1 + z s)) : ℝ) : ℂ))
      ((r : ℂ) * ((-z' / (1 - z t ^ 2) : ℝ) : ℂ)) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsqrt
  have hφC : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (φ s : ℂ)))
      ((Complex.I * (φ' : ℂ)) * Complex.exp (Complex.I * (φ t : ℂ))) t :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hφ).const_mul Complex.I).cexp.congr_deriv
      (by simp only [Function.comp_def, Complex.ofRealCLM_apply]; ring)
  refine (hsqrtC.mul hφC).congr_deriv ?_
  dsimp only [ζ, r]; push_cast; ring

private lemma deriv_sphereCoherentExp_re {N : ℕ} {H : SpinSpace N →L[ℂ] SpinSpace N}
    (hH : H.adjoint = H) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    let ζ : ℂ := ((Real.sqrt ((1 - z) / (1 + z)) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    (((deriv (fun w ↦ (sphereCoherentExp N H w φ).re) z : ℝ) : ℂ) =
        -(ζ * TauCeti.wirtingerDeriv (coherentExp N H) ζ 1 +
            star ζ * TauCeti.conjWirtingerDeriv (coherentExp N H) ζ 1) /
          ((1 - z ^ 2 : ℝ) : ℂ)) ∧
      (((deriv (fun ψ ↦ (sphereCoherentExp N H z ψ).re) φ : ℝ) : ℂ) =
        Complex.I * (ζ * TauCeti.wirtingerDeriv (coherentExp N H) ζ 1 -
          star ζ * TauCeti.conjWirtingerDeriv (coherentExp N H) ζ 1)) := by
  intro ζ
  have hz_ioc : z ∈ Set.Ioc (-1 : ℝ) 1 := ⟨hz.1, hz.2.le⟩
  have h1mz2 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  have hreal : ∀ u : ℂ, ((coherentExp N H u).re : ℂ) = coherentExp N H u := fun u ↦
    Complex.ext rfl (by
      simp only [Complex.ofReal_im]
      exact (coherentExp_im_eq_zero_of_adjoint_eq hH u).symm)
  let η₁ : ℝ → ℂ := fun w ↦
    ((Real.sqrt ((1 - w) / (1 + w)) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have hη₁ : HasDerivAt η₁ (ζ * ((-1 / (1 - z ^ 2) : ℝ) : ℂ)) z :=
    (hasDerivAt_stereoFromSphere (hasDerivAt_id z) (hasDerivAt_const z φ) hz).congr_deriv
      (by simp [ζ])
  have hd_wC := hasDerivAt_comp_wirtinger (differentiableAt_coherentExp N H (η₁ z)) hη₁
  have hη₁z : η₁ z = ζ := rfl
  rw [hη₁z] at hd_wC
  have hev_z : (fun w ↦ ((sphereCoherentExp N H w φ).re : ℂ)) =ᶠ[𝓝 z]
      (fun w ↦ coherentExp N H (η₁ w)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    rw [← hreal (η₁ w), sphereCoherentExp_apply,
      sphereCoherentState_eq_coherentState N ⟨hw.1, hw.2.le⟩ φ, coherentExp_apply]
  have hd_sph_z : HasDerivAt (fun w ↦ (sphereCoherentExp N H w φ).re)
      (deriv (fun w ↦ (sphereCoherentExp N H w φ).re) z) z :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hd_wC).congr_of_eventuallyEq
      (hev_z.mono fun w hw ↦ by
        simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
          congrArg Complex.re hw)).differentiableAt.hasDerivAt
  have hz_deriv : ((deriv (fun w ↦ (sphereCoherentExp N H w φ).re) z : ℝ) : ℂ) =
      -(ζ * TauCeti.wirtingerDeriv (coherentExp N H) ζ 1 +
          star ζ * TauCeti.conjWirtingerDeriv (coherentExp N H) ζ 1) /
        ((1 - z ^ 2 : ℝ) : ℂ) := by
    have heq := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hd_sph_z).unique
      (hd_wC.congr_of_eventuallyEq hev_z)
    simp only [Complex.ofRealCLM_apply, star_mul, Complex.star_def, Complex.conj_ofReal] at heq
    simp only [← Complex.star_def] at heq
    rw [heq]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr h1mz2]; ring
  let η₂ : ℝ → ℂ := fun ψ ↦
    ((Real.sqrt ((1 - z) / (1 + z)) : ℝ) : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))
  have hη₂ : HasDerivAt η₂ (ζ * Complex.I) φ :=
    (hasDerivAt_stereoFromSphere (hasDerivAt_const φ z) (hasDerivAt_id φ) hz).congr_deriv
      (by simp [ζ])
  have hd_φC := hasDerivAt_comp_wirtinger (differentiableAt_coherentExp N H (η₂ φ)) hη₂
  have hη₂φ : η₂ φ = ζ := rfl
  rw [hη₂φ] at hd_φC
  have hfun_φ : (fun ψ ↦ ((sphereCoherentExp N H z ψ).re : ℂ)) =
      fun ψ ↦ coherentExp N H (η₂ ψ) := funext fun ψ ↦ by
    rw [← hreal (η₂ ψ), sphereCoherentExp_apply,
      sphereCoherentState_eq_coherentState N hz_ioc ψ, coherentExp_apply]
  have hd_sph_φ : HasDerivAt (fun ψ ↦ (sphereCoherentExp N H z ψ).re)
      (deriv (fun ψ ↦ (sphereCoherentExp N H z ψ).re) φ) φ := by
    have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ hd_φC
    have hfun_re : (fun ψ ↦ (coherentExp N H (η₂ ψ)).re) =
        fun ψ ↦ (sphereCoherentExp N H z ψ).re := funext fun ψ ↦ by
      simpa only [Complex.ofReal_re] using (congrArg Complex.re (congrFun hfun_φ ψ)).symm
    simpa only [Function.comp_def, Complex.reCLM_apply, hfun_re] using
      hd_re.differentiableAt.hasDerivAt
  have hφ_deriv : ((deriv (fun ψ ↦ (sphereCoherentExp N H z ψ).re) φ : ℝ) : ℂ) =
      Complex.I * (ζ * TauCeti.wirtingerDeriv (coherentExp N H) ζ 1 -
        star ζ * TauCeti.conjWirtingerDeriv (coherentExp N H) ζ 1) := by
    have hc1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ hd_sph_φ
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at hc1
    rw [hfun_φ] at hc1
    have heq := hc1.unique hd_φC
    simp only [star_mul, Complex.star_def, Complex.conj_I] at heq
    simp only [← Complex.star_def] at heq
    rw [heq]; ring
  exact ⟨hz_deriv, hφ_deriv⟩

/-- Equivalence between `IsDiracFrenkelAt` in stereographic coordinates and the canonical
spherical $(z, \phi, c)$ SCS-TDVP equations (`RESUMBIT.tex`, lines 164–166,
`\label{phiEOM}`–`\label{cEOM}`) on $z(t) \in (-1, 1)$. -/
theorem sphere_tdvp_iff_zeta_tdvp {N : ℕ} (hN : 1 ≤ N) {H : SpinSpace N →L[ℂ] SpinSpace N}
    (hH : H.adjoint = H) {z φ : ℝ → ℝ} {c : ℝ → ℂ} {z' φ' : ℝ} {c' : ℂ} {t : ℝ}
    (hz : HasDerivAt z z' t) (hφ : HasDerivAt φ φ' t) (hc : HasDerivAt c c' t)
    (hz_mem : z t ∈ Set.Ioo (-1 : ℝ) 1) (hc0 : c t ≠ 0) :
    let ζ : ℝ → ℂ := fun s ↦
      ((Real.sqrt ((1 - z s) / (1 + z s)) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ s : ℂ))
    IsDiracFrenkelAt N H c ζ t ↔
      (φ' = (1 / spinVal N) * deriv (fun w ↦ (sphereCoherentExp N H w (φ t)).re) (z t)) ∧
      (z' = -(1 / spinVal N) * deriv (fun ψ ↦ (sphereCoherentExp N H (z t) ψ).re) (φ t)) ∧
      (Complex.I * c' =
        c t * (sphereCoherentExp N H (z t) (φ t) +
          (((1 - z t) * deriv (fun w ↦ (sphereCoherentExp N H w (φ t)).re) (z t) : ℝ) : ℂ))) := by
  intro ζ
  have hζ := hasDerivAt_stereoFromSphere hz hφ hz_mem
  rw [isDiracFrenkelAt_iff_tdvp hN H hc0 hc.differentiableAt hζ.differentiableAt, hζ.deriv,
    hc.deriv]
  have hz1 : 0 < 1 + z t := by linarith [hz_mem.1]
  have hz2 : 0 < 1 - z t := by linarith [hz_mem.2]
  have h1mz2 : 1 - z t ^ 2 ≠ 0 := by nlinarith [hz_mem.1, hz_mem.2]
  have hz1C : (1 + (z t : ℂ)) ≠ 0 := by exact_mod_cast hz1.ne'
  have hz2C : (1 - (z t : ℂ)) ≠ 0 := by exact_mod_cast hz2.ne'
  have hnorm_sq : (‖ζ t‖ : ℂ) ^ 2 = (((1 - z t) / (1 + z t) : ℝ) : ℂ) := by
    have hnorm : ‖ζ t‖ = Real.sqrt ((1 - z t) / (1 + z t)) := by
      simp only [ζ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      exact abs_of_nonneg (Real.sqrt_nonneg _)
    rw [← Complex.ofReal_pow, hnorm, Real.sq_sqrt (div_nonneg hz2.le hz1.le)]
  have hζ0 : ζ t ≠ 0 := by
    intro h0; have hns := hnorm_sq
    rw [h0, norm_zero, ← Complex.ofReal_pow, zero_pow two_ne_zero] at hns
    exact (div_pos hz2 hz1).ne' (Complex.ofReal_eq_zero.mp hns.symm)
  have hden : 1 + (‖ζ t‖ : ℂ) ^ 2 = ((2 / (1 + z t) : ℝ) : ℂ) := by
    rw [hnorm_sq]; push_cast; field_simp [hz1C]; ring
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj0 : spinVal N ≠ 0 := by rw [spinVal_apply]; positivity
  obtain ⟨hdz, hdφ⟩ := deriv_sphereCoherentExp_re hH hz_mem (φ t)
  set dzR := deriv (fun w ↦ (sphereCoherentExp N H w (φ t)).re) (z t)
  set dφR := deriv (fun ψ ↦ (sphereCoherentExp N H (z t) ψ).re) (φ t)
  have hcomb : 2 * star (ζ t) * TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1 =
      -(((1 - z t ^ 2 : ℝ) : ℂ)) * (dzR : ℂ) + Complex.I * (dφR : ℂ) := by
    symm
    calc -(((1 - z t ^ 2 : ℝ) : ℂ)) * (dzR : ℂ) + Complex.I * (dφR : ℂ)
        = -(((1 - z t ^ 2 : ℝ) : ℂ)) *
            (-(ζ t * TauCeti.wirtingerDeriv (coherentExp N H) (ζ t) 1 +
              star (ζ t) * TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1) /
            ((1 - z t ^ 2 : ℝ) : ℂ)) +
          Complex.I * (Complex.I * (ζ t * TauCeti.wirtingerDeriv (coherentExp N H) (ζ t) 1 -
            star (ζ t) * TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1)) := by
          rw [hdz, hdφ]
      _ = _ := by
          set A := ζ t * TauCeti.wirtingerDeriv (coherentExp N H) (ζ t) 1
          set B := star (ζ t) * TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1
          have hden_ne : (((1 - z t ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mz2
          field_simp [hden_ne]; rw [Complex.I_sq]; ring
  have hzs1 : ζ t * star (ζ t) = (‖ζ t‖ : ℂ) ^ 2 := (ofReal_norm_sq _).symm
  have hzs2 : star (ζ t) * ζ t = (‖ζ t‖ : ℂ) ^ 2 := by rw [mul_comm, ← ofReal_norm_sq]
  have hζ_eq : (Complex.I * (ζ t * (((-z' / (1 - z t ^ 2) : ℝ) : ℂ) + Complex.I * (φ' : ℂ))) =
        ((1 + (‖ζ t‖ : ℂ) ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1) ↔
      (φ' = (1 / spinVal N) * dzR ∧ z' = -(1 / spinVal N) * dφR) := by
    have hm : _ ↔ (star (ζ t) * (Complex.I * (ζ t * (((-z' / (1 - z t ^ 2) : ℝ) : ℂ) +
            Complex.I * (φ' : ℂ)))) =
          star (ζ t) * (((1 + (‖ζ t‖ : ℂ) ^ 2) ^ 2 / (N : ℂ)) *
            TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1)) :=
      ⟨fun h ↦ congrArg (star (ζ t) * ·) h, fun h ↦ mul_left_cancel₀ (star_ne_zero.mpr hζ0) h⟩
    rw [hm]
    have hL : star (ζ t) * (Complex.I * (ζ t * (((-z' / (1 - z t ^ 2) : ℝ) : ℂ) +
        Complex.I * (φ' : ℂ)))) =
        (((1 - z t) / (1 + z t) : ℝ) : ℂ) *
          (-(φ' : ℂ) - Complex.I * ((z' / (1 - z t ^ 2) : ℝ) : ℂ)) := by
      calc _ = (star (ζ t) * ζ t) *
              (Complex.I * (((-z' / (1 - z t ^ 2) : ℝ) : ℂ) + Complex.I * (φ' : ℂ))) := by ring
        _ = _ := by rw [hzs2, hnorm_sq]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    have hR : star (ζ t) * (((1 + (‖ζ t‖ : ℂ) ^ 2) ^ 2 / (N : ℂ)) *
        TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1) =
        (((1 - z t) / (1 + z t) : ℝ) : ℂ) *
          (-(((1 / spinVal N) * dzR : ℝ) : ℂ) +
            Complex.I * ((((1 / spinVal N) * dφR) / (1 - z t ^ 2) : ℝ) : ℂ)) := by
      have hsub : star (ζ t) * TauCeti.conjWirtingerDeriv (coherentExp N H) (ζ t) 1 =
          (-(((1 - z t ^ 2 : ℝ) : ℂ)) * (dzR : ℂ) + Complex.I * (dφR : ℂ)) / 2 := by
        linear_combination hcomb / 2
      have h1mz2C : 1 - (z t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1mz2
      rw [mul_left_comm (star (ζ t)), hsub, hden, spinVal_apply]; push_cast
      field_simp [hN0, hz1C, hz2C, h1mz2C]; ring
    rw [hL, hR]
    have hratio_ne : (((1 - z t) / (1 + z t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hz2 hz1).ne'
    have hC_iff :
        (-(φ' : ℂ) - Complex.I * ((z' / (1 - z t ^ 2) : ℝ) : ℂ) =
          -(((1 / spinVal N) * dzR : ℝ) : ℂ) +
            Complex.I * ((((1 / spinVal N) * dφR) / (1 - z t ^ 2) : ℝ) : ℂ)) ↔
        (φ' = (1 / spinVal N) * dzR ∧ z' = -(1 / spinVal N) * dφR) := by
      rw [Complex.ext_iff]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.add_re,
        Complex.sub_im, Complex.neg_im, Complex.mul_im, one_mul, zero_add, Complex.add_im]
      constructor
      · rintro ⟨hre, him⟩
        refine ⟨by linarith, (div_left_inj₀ h1mz2).mp (by rw [neg_mul, neg_div]; linarith)⟩
      · rintro ⟨h1, h2⟩; refine ⟨by linarith, ?_⟩; rw [h2]; ring
    exact ⟨fun h ↦ hC_iff.mp (mul_left_cancel₀ hratio_ne h),
      fun h ↦ congrArg ((((1 - z t) / (1 + z t) : ℝ) : ℂ) * ·) (hC_iff.mpr h)⟩
  have hbra_eq :
      Complex.I * c t * ((N : ℂ) / 2) / (1 + (‖ζ t‖ : ℂ) ^ 2) *
          (ζ t * star (ζ t * (((-z' / (1 - z t ^ 2) : ℝ) : ℂ) + Complex.I * (φ' : ℂ))) -
            star (ζ t) * (ζ t * (((-z' / (1 - z t ^ 2) : ℝ) : ℂ) + Complex.I * (φ' : ℂ)))) =
        c t * ((spinVal N * (1 - z t) * φ' : ℝ) : ℂ) := by
    have hdiff_ζ : ζ t * star (ζ t * (((-z' / (1 - z t ^ 2) : ℝ) : ℂ) +
          Complex.I * (φ' : ℂ))) -
        star (ζ t) * (ζ t * (((-z' / (1 - z t ^ 2) : ℝ) : ℂ) + Complex.I * (φ' : ℂ))) =
        -2 * Complex.I * (φ' : ℂ) * (‖ζ t‖ : ℂ) ^ 2 := by
      simp only [star_mul, star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      simp only [← Complex.star_def]
      calc _ = (ζ t * star (ζ t)) *
              ((((-z' / (1 - z t ^ 2) : ℝ) : ℂ) - Complex.I * (φ' : ℂ))) -
            (star (ζ t) * ζ t) *
              ((((-z' / (1 - z t ^ 2) : ℝ) : ℂ) + Complex.I * (φ' : ℂ))) := by ring
        _ = _ := by rw [hzs1, hzs2]; ring
    rw [hdiff_ζ, hden, hnorm_sq, spinVal_apply]; push_cast
    field_simp [hz1C]; rw [Complex.I_sq]; ring
  have hexp_eq : coherentExp N H (ζ t) = sphereCoherentExp N H (z t) (φ t) := by
    rw [sphereCoherentExp_apply, sphereCoherentState_eq_coherentState N ⟨hz_mem.1, hz_mem.2.le⟩
      (φ t), coherentExp_apply]
  rw [hζ_eq, hbra_eq, hexp_eq]
  have hsp : spinVal N * (1 - z t) * ((1 / spinVal N) * dzR) = (1 - z t) * dzR := by
    field_simp [hj0]
  constructor
  · rintro ⟨⟨h1, h2⟩, hcEq⟩; refine ⟨h1, h2, ?_⟩; rw [hcEq, h1, hsp, mul_add]
  · rintro ⟨h1, h2, hcEq⟩; refine ⟨⟨h1, h2⟩, ?_⟩; rw [hcEq, h1, hsp, mul_add]

/-- Classical action integral in canonical spherical coordinates $(z, \phi)$
(`RESUMBIT.tex`, line 175). -/
def classicalActionSphere (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (z φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    spinVal N * deriv φ s * (z s - 1) - (sphereCoherentExp N H (z s) (φ s)).re

theorem classicalActionSphere_def (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (z φ : ℝ → ℝ) (t : ℝ) :
    classicalActionSphere N H z φ t =
      ∫ s in (0 : ℝ)..t,
        spinVal N * deriv φ s * (z s - 1) - (sphereCoherentExp N H (z s) (φ s)).re := by
  unfold classicalActionSphere; rfl

@[simp] theorem classicalActionSphere_apply (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (z φ : ℝ → ℝ) (t : ℝ) :
    classicalActionSphere N H z φ t =
      ∫ s in (0 : ℝ)..t,
        spinVal N * deriv φ s * (z s - 1) - (sphereCoherentExp N H (z s) (φ s)).re :=
  classicalActionSphere_def N H z φ t

/-- Classical action integral in stereographic coordinate $\zeta$ (`RESUMBIT.tex`, line 174,
using $\dot{\zeta}^*(t')$ in place of $\dot{\zeta}^*(r')$). -/
def classicalActionStereo (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (ζ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t,
    Complex.I * (spinVal N : ℂ) / (1 + (‖ζ s‖ : ℂ) ^ 2) *
      (star (ζ s) * deriv ζ s - ζ s * star (deriv ζ s)) - coherentExp N H (ζ s)

theorem classicalActionStereo_def (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (ζ : ℝ → ℂ) (t : ℝ) :
    classicalActionStereo N H ζ t =
      ∫ s in (0 : ℝ)..t,
        Complex.I * (spinVal N : ℂ) / (1 + (‖ζ s‖ : ℂ) ^ 2) *
          (star (ζ s) * deriv ζ s - ζ s * star (deriv ζ s)) - coherentExp N H (ζ s) := by
  unfold classicalActionStereo; rfl

@[simp] theorem classicalActionStereo_apply (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N)
    (ζ : ℝ → ℂ) (t : ℝ) :
    classicalActionStereo N H ζ t =
      ∫ s in (0 : ℝ)..t,
        Complex.I * (spinVal N : ℂ) / (1 + (‖ζ s‖ : ℂ) ^ 2) *
          (star (ζ s) * deriv ζ s - ζ s * star (deriv ζ s)) - coherentExp N H (ζ s) :=
  classicalActionStereo_def N H ζ t

/-- Equality of the stereographic and spherical classical action integrals on $(-1, 1)$
(`RESUMBIT.tex`, lines 174–175, modulo the `r'`/`t'` misprint at line 174). -/
theorem classicalActionStereo_eq_classicalActionSphere {N : ℕ}
    {H : SpinSpace N →L[ℂ] SpinSpace N} (hH : H.adjoint = H) {z φ : ℝ → ℝ} {t : ℝ}
    (hreg : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      z s ∈ Set.Ioo (-1 : ℝ) 1 ∧ DifferentiableAt ℝ z s ∧ DifferentiableAt ℝ φ s) :
    classicalActionStereo N H
        (fun s ↦ ((Real.sqrt ((1 - z s) / (1 + z s)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (φ s : ℂ))) t =
      ((classicalActionSphere N H z φ t : ℝ) : ℂ) := by
  rw [classicalActionStereo_apply, classicalActionSphere_apply, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  obtain ⟨hzs, hzd, hφd⟩ := hreg s hs
  let ζ : ℝ → ℂ := fun u ↦
    ((Real.sqrt ((1 - z u) / (1 + z u)) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ u : ℂ))
  have hζ := hasDerivAt_stereoFromSphere hzd.hasDerivAt hφd.hasDerivAt hzs
  have hz1 : 0 < 1 + z s := by linarith [hzs.1]
  have hz2 : 0 < 1 - z s := by linarith [hzs.2]
  have hz1C : (1 + (z s : ℂ)) ≠ 0 := by exact_mod_cast hz1.ne'
  have hnorm_sq : (‖ζ s‖ : ℂ) ^ 2 = (((1 - z s) / (1 + z s) : ℝ) : ℂ) := by
    have hnorm : ‖ζ s‖ = Real.sqrt ((1 - z s) / (1 + z s)) := by
      simp only [ζ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      exact abs_of_nonneg (Real.sqrt_nonneg _)
    rw [← Complex.ofReal_pow, hnorm, Real.sq_sqrt (div_nonneg hz2.le hz1.le)]
  have hden : 1 + (‖ζ s‖ : ℂ) ^ 2 = ((2 / (1 + z s) : ℝ) : ℂ) := by
    rw [hnorm_sq]; push_cast; field_simp [hz1C]; ring
  have hreal : ((sphereCoherentExp N H (z s) (φ s)).re : ℂ) = coherentExp N H (ζ s) := by
    have hc : ((sphereCoherentExp N H (z s) (φ s)).re : ℂ) =
        sphereCoherentExp N H (z s) (φ s) :=
      Complex.ext rfl (by
        simp only [Complex.ofReal_im]
        exact (sphereCoherentExp_im_eq_zero_of_adjoint_eq hH (z s) (φ s)).symm)
    rw [hc, sphereCoherentExp_apply,
      sphereCoherentState_eq_coherentState N ⟨hzs.1, hzs.2.le⟩ (φ s), coherentExp_apply]
  change Complex.I * (spinVal N : ℂ) / (1 + (‖ζ s‖ : ℂ) ^ 2) *
      (star (ζ s) * deriv ζ s - ζ s * star (deriv ζ s)) - coherentExp N H (ζ s) = _
  have hzs1 : ζ s * star (ζ s) = (‖ζ s‖ : ℂ) ^ 2 := (ofReal_norm_sq _).symm
  have hzs2 : star (ζ s) * ζ s = (‖ζ s‖ : ℂ) ^ 2 := by rw [mul_comm, ← ofReal_norm_sq]
  have hsub : star (ζ s) * deriv ζ s - ζ s * star (deriv ζ s) =
      2 * Complex.I * ((deriv φ s : ℝ) : ℂ) * (‖ζ s‖ : ℂ) ^ 2 := by
    rw [hζ.deriv]
    change star (ζ s) * (ζ s * (((-deriv z s / (1 - z s ^ 2) : ℝ) : ℂ) +
          Complex.I * ((deriv φ s : ℝ) : ℂ))) -
        ζ s * star (ζ s * (((-deriv z s / (1 - z s ^ 2) : ℝ) : ℂ) +
          Complex.I * ((deriv φ s : ℝ) : ℂ))) = _
    have hconj : star (((-deriv z s / (1 - z s ^ 2) : ℝ) : ℂ) +
          Complex.I * ((deriv φ s : ℝ) : ℂ)) =
        ((-deriv z s / (1 - z s ^ 2) : ℝ) : ℂ) - Complex.I * ((deriv φ s : ℝ) : ℂ) := by
      simp [Complex.conj_ofReal, Complex.conj_I]; ring
    rw [star_mul (ζ s), hconj]
    calc _ = (star (ζ s) * ζ s) *
            (((-deriv z s / (1 - z s ^ 2) : ℝ) : ℂ) +
              Complex.I * ((deriv φ s : ℝ) : ℂ)) -
          (ζ s * star (ζ s)) *
            (((-deriv z s / (1 - z s ^ 2) : ℝ) : ℂ) -
              Complex.I * ((deriv φ s : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hzs1, hzs2]; ring
  rw [hsub, ← hreal, hden, hnorm_sq]; push_cast; field_simp [hz1C]; rw [Complex.I_sq]; ring

private lemma continuous_finset_sum' {ι α M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_sphereCoherentExp (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N) :
    Continuous (fun p : ℝ × ℝ ↦ sphereCoherentExp N H p.1 p.2) := by
  have hc_st : Continuous (fun p : ℝ × ℝ ↦ sphereCoherentState N p.1 p.2) := by
    simp_rw [sphereCoherentState_def]
    have hsum : Continuous (fun p : ℝ × ℝ ↦
        ∑ k : Fin (N + 1),
          (((Real.sqrt (N.choose k.val : ℝ) *
              (max 0 (1 + p.1)) ^ ((N - k.val : ℝ) / 2) *
              (max 0 (1 - p.1)) ^ ((k.val : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (p.2 : ℂ) * (k.val : ℂ))) •
          spinBasis N k) := by
      refine continuous_finset_sum' (α := ℝ × ℝ) (M := SpinSpace N)
        (Finset.univ : Finset (Fin (N + 1))) fun k _ ↦ ?_
      have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
      have hp1 : 0 ≤ ((N : ℝ) - (k.val : ℝ)) / 2 := by
        have : (k.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk_le; linarith
      have hc1 : Continuous (fun p : ℝ × ℝ ↦ (max 0 (1 + p.1)) ^ ((N - k.val : ℝ) / 2)) :=
        (continuous_const.max (continuous_const.add continuous_fst)).rpow_const fun _ ↦ Or.inr hp1
      have hc2 : Continuous (fun p : ℝ × ℝ ↦ (max 0 (1 - p.1)) ^ ((k.val : ℝ) / 2)) :=
        (continuous_const.max (continuous_const.sub continuous_fst)).rpow_const
          fun _ ↦ Or.inr (by positivity)
      have hcexp : Continuous (fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (p.2 : ℂ) * (k.val : ℂ))) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            continuous_const)
      exact ((Complex.continuous_ofReal.comp ((continuous_const.mul hc1).mul hc2)).mul
        hcexp).smul continuous_const
    exact hsum.const_smul (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ)
  simp_rw [sphereCoherentExp_apply]
  exact hc_st.inner (H.continuous.comp hc_st)

/-- The action phase ansatz $c(t) = c_0 e^{\mathrm{i} S(t)}$ (`RESUMBIT.tex`, line 170)
solves `\label{cEOM}` (`RESUMBIT.tex`, line 166) whenever $\phi$ solves `\label{phiEOM}`
(`RESUMBIT.tex`, line 164). -/
theorem tdvp_action_phase_solves_cEOM {N : ℕ} (hN : 1 ≤ N)
    {H : SpinSpace N →L[ℂ] SpinSpace N} (hH : H.adjoint = H) {U : Set ℝ} (hU : IsOpen U)
    {z φ : ℝ → ℝ} {c₀ : ℂ} {t : ℝ} (huIcc : Set.uIcc (0 : ℝ) t ⊆ U)
    (hcont_z : ContinuousOn z U) (hcont_φ : ContinuousOn φ U)
    (hcont_dφ : ContinuousOn (deriv φ) U)
    {φ' : ℝ} (hφ : HasDerivAt φ φ' t)
    (hφEOM : φ' = (1 / spinVal N) * deriv (fun w ↦ (sphereCoherentExp N H w (φ t)).re) (z t)) :
    let c : ℝ → ℂ := fun s ↦ c₀ * Complex.exp (Complex.I * (classicalActionSphere N H z φ s : ℂ))
    HasDerivAt c (c t * (-Complex.I * (sphereCoherentExp N H (z t) (φ t) +
        (((1 - z t) * deriv (fun w ↦ (sphereCoherentExp N H w (φ t)).re) (z t) : ℝ) : ℂ)))) t ∧
      Complex.I * deriv c t =
        c t * (sphereCoherentExp N H (z t) (φ t) +
          (((1 - z t) * deriv (fun w ↦ (sphereCoherentExp N H w (φ t)).re) (z t) : ℝ) : ℂ)) := by
  intro c
  let f : ℝ → ℝ := fun s ↦
    spinVal N * deriv φ s * (z s - 1) - (sphereCoherentExp N H (z s) (φ s)).re
  have hcont_f : ContinuousOn f U :=
    ((continuousOn_const.mul hcont_dφ).mul (hcont_z.sub continuousOn_const)).sub
      (Complex.continuous_re.comp_continuousOn
        ((continuous_sphereCoherentExp N H).comp_continuousOn (hcont_z.prodMk hcont_φ)))
  have htU : t ∈ U := huIcc Set.right_mem_uIcc
  have hS : HasDerivAt (classicalActionSphere N H z φ) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hcont_f.mono huIcc).intervalIntegrable)
      (hcont_f.stronglyMeasurableAtFilter hU t htU) (hcont_f.continuousAt (hU.mem_nhds htU))
  have hSC : HasDerivAt (fun s ↦ Complex.I * (classicalActionSphere N H z φ s : ℂ))
      (Complex.I * (f t : ℂ)) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hS).const_mul Complex.I
  have hc_d : HasDerivAt c (c t * (Complex.I * (f t : ℂ))) t := by
    refine (hSC.cexp.const_mul c₀).congr_deriv ?_
    dsimp only [c]; ring
  have hj0 : (spinVal N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    rw [spinVal_apply]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero)
  have hreal : ((sphereCoherentExp N H (z t) (φ t)).re : ℂ) = sphereCoherentExp N H (z t) (φ t) :=
    Complex.ext rfl (by
      simp only [Complex.ofReal_im]
      exact (sphereCoherentExp_im_eq_zero_of_adjoint_eq hH (z t) (φ t)).symm)
  have hft : (f t : ℂ) = -(sphereCoherentExp N H (z t) (φ t) +
      (((1 - z t) * deriv (fun w ↦ (sphereCoherentExp N H w (φ t)).re) (z t) : ℝ) : ℂ)) := by
    dsimp only [f]; rw [hφ.deriv, hφEOM]; conv_rhs => rw [← hreal]
    push_cast; field_simp [hj0]; ring
  have hc_d' : HasDerivAt c (c t * (-Complex.I * (sphereCoherentExp N H (z t) (φ t) +
      (((1 - z t) * deriv (fun w ↦ (sphereCoherentExp N H w (φ t)).re) (z t) : ℝ) : ℂ)))) t :=
    hc_d.congr_deriv (by rw [hft]; ring)
  refine ⟨hc_d', ?_⟩
  rw [hc_d'.deriv, show Complex.I * (c t * (-Complex.I * (sphereCoherentExp N H (z t) (φ t) +
      (((1 - z t) * deriv (fun w ↦ (sphereCoherentExp N H w (φ t)).re) (z t) : ℝ) : ℂ)))) =
      (-(Complex.I ^ 2)) * c t * (sphereCoherentExp N H (z t) (φ t) +
      (((1 - z t) * deriv (fun w ↦ (sphereCoherentExp N H w (φ t)).re) (z t) : ℝ) : ℂ)) by ring,
    Complex.I_sq]; ring

end Papers.arxiv_2606_30276

end
