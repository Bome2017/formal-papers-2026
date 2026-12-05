module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Cid, Marcelo Veloso, "On isotropy
   group of locally finite derivations on $\mathbb{K}[X,Y]$", arXiv:2603.23709 (v1),
   https://arxiv.org/abs/2603.23709v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23709.LfaNormalForms

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Errata #3: Disproof of the Literal Section 4.2 LFA Classification Theorem

Section 4.2 (L755–778) of Luis Cid & Marcelo Veloso,
*On isotropy group of locally finite derivations on $\mathbb{K}[X,Y]$* (`arXiv:2603.23709v1`),
inside `Papers.arxiv_2603_23709`:

- `resonantShearCounterexample`: the root-of-unity resonant plane automorphism
  `(-X_0, X_1 + X_0^2 + X_0^4)`.
- `resonantShearCounterexample_isLocallyFinite`: `resonantShearCounterexample.IsLocallyFinite`.
- `resonantShearCounterexample_not_conj_literal` and `lfaClassification_literal_disproof`:
  formal standard-Lean-axioms disproof showing that `resonantShearCounterexample` is not
  conjugate in `Aut(ℂ[X_0, X_1])` to any of the four literal forms (1)–(4) listed in Section 4.2.
- `resonantShearCounterexample_not_mem_range_exp`: proves `resonantShearCounterexample` does
  not lie in the image of `Derivation.exp` on `LFD(ℂ[X_0, X_1])` (also refuting the claim at
  L773–778 / L845 that every locally finite plane automorphism is `exp(D)`).

## Main declarations

- `Papers.arxiv_2603_23709.resonantShearCounterexample`
- `Papers.arxiv_2603_23709.resonantShearCounterexample_isLocallyFinite`
- `Papers.arxiv_2603_23709.resonantShearCounterexample_not_conj_literal`
- `Papers.arxiv_2603_23709.lfaClassification_literal_disproof`
- `Papers.arxiv_2603_23709.resonantShearCounterexample_not_mem_range_exp`

## Formalization Notes

- **Errata #3 (Section 4.2 LFA classification theorem, L755–778)**: omits the root-of-unity
  resonant shear family `(ζ X_0, ζ^m X_1 + X_0^m g(X_0^d))` (`IsPrimitiveRoot ζ d`, `1 ≤ d`)
  and claims every `ψ ∈ LFA(ℂ[X_0, X_1])` is an exponential `exp(D)`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2603_23709

open MvPolynomial

section Helpers

private lemma algEquiv_ext_generators_err {K : Type*} [CommSemiring K]
    {φ ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K}
    (h0 : φ (X 0) = ψ (X 0)) (h1 : φ (X 1) = ψ (X 1)) :
    φ = ψ := by
  apply AlgEquiv.ext
  intro p
  change φ.toAlgHom p = ψ.toAlgHom p
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
  fin_cases i
  · exact h0
  · exact h1

private lemma commute_of_generators_err
    (S U : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (h0 : S (U (X 0)) = U (S (X 0))) (h1 : S (U (X 1)) = U (S (X 1))) :
    Commute S U :=
  algEquiv_ext_generators_err h0 h1

private noncomputable def unipDiffIdeal
    (ψ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) (hψ : ψ.IsLocallyFinite) :
    Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span (Set.range fun p ↦ (ψ.lfUnipotentPart hψ) p - p)

private lemma unipDiffIdeal_congr
    {σ₁ σ₂ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ}
    (h : σ₁ = σ₂) (h₁ : σ₁.IsLocallyFinite) (h₂ : σ₂.IsLocallyFinite) :
    unipDiffIdeal σ₁ h₁ = unipDiffIdeal σ₂ h₂ := by
  subst h; rfl

private lemma lfUnipotentPart_congr
    {σ₁ σ₂ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ}
    (h : σ₁ = σ₂) (h₁ : σ₁.IsLocallyFinite) (h₂ : σ₂.IsLocallyFinite) :
    σ₁.lfUnipotentPart h₁ = σ₂.lfUnipotentPart h₂ := by
  subst h; rfl

private lemma lfSemisimplePart_congr
    {σ₁ σ₂ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ}
    (h : σ₁ = σ₂) (h₁ : σ₁.IsLocallyFinite) (h₂ : σ₂.IsLocallyFinite) :
    σ₁.lfSemisimplePart h₁ = σ₂.lfSemisimplePart h₂ := by
  subst h; rfl

private lemma mem_unipDiffIdeal_conj
    (ψ φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) (hψ : ψ.IsLocallyFinite)
    (p : MvPolynomial (Fin 2) ℂ) :
    p ∈ unipDiffIdeal ψ hψ ↔
      φ p ∈ unipDiffIdeal (φ * ψ * φ⁻¹) ((AlgEquiv.isLocallyFinite_conj_iff ψ φ).mpr hψ) := by
  have hconj : ∀ (σ τ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
      (hσ : σ.IsLocallyFinite) {q : MvPolynomial (Fin 2) ℂ},
      q ∈ unipDiffIdeal σ hσ →
        τ q ∈ unipDiffIdeal (τ * σ * τ⁻¹) ((AlgEquiv.isLocallyFinite_conj_iff σ τ).mpr hσ) := by
    intro σ τ hσ q hq
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb) (fun r a _ ha ↦ by
      rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ (τ r) ha) hq
    rintro _ ⟨x, rfl⟩
    have hU := AlgEquiv.lfUnipotentPart_conj σ τ hσ
    have hsub : τ ((σ.lfUnipotentPart hσ) x - x) =
        ((τ * σ * τ⁻¹).lfUnipotentPart ((AlgEquiv.isLocallyFinite_conj_iff σ τ).mpr hσ)) (τ x) -
          τ x := by
      rw [map_sub, hU]
      change τ ((σ.lfUnipotentPart hσ) x) - τ x =
        τ ((σ.lfUnipotentPart hσ) ((τ⁻¹ * τ) x)) - τ x
      rw [inv_mul_cancel, AlgEquiv.one_apply]
    rw [hsub]
    exact Ideal.subset_span ⟨τ x, rfl⟩
  refine ⟨fun hp ↦ hconj ψ φ hψ hp, fun hp ↦ ?_⟩
  have hback := hconj (φ * ψ * φ⁻¹) φ⁻¹ ((AlgEquiv.isLocallyFinite_conj_iff ψ φ).mpr hψ) hp
  have heq : φ⁻¹ * (φ * ψ * φ⁻¹) * (φ⁻¹)⁻¹ = ψ := by rw [inv_inv]; group
  have hinv : φ⁻¹ (φ p) = p := by change (φ⁻¹ * φ) p = p; simp
  rw [hinv, unipDiffIdeal_congr heq _ hψ] at hback
  exact hback

private lemma X_zero_dvd_of_aeval_eq_zero {p : MvPolynomial (Fin 2) ℂ}
    (hp : MvPolynomial.aeval (R := ℂ) ![(0 : ℂ[X]), Polynomial.X] p = 0) :
    X (0 : Fin 2) ∣ p := by
  let Q := bivarEquiv ℂ p
  have hX_dvd_coeff : ∀ k : ℕ, Polynomial.X ∣ Q.coeff k := fun k ↦ by
    have hpi : MvPolynomial.aeval (R := ℂ) ![(0 : ℂ[X]), Polynomial.X] p =
        ∑ j ∈ Q.support, Polynomial.C ((Q.coeff j).coeff 0) * Polynomial.X ^ j := by
      have hp_eq : p = (bivarEquiv ℂ).symm Q := ((bivarEquiv ℂ).symm_apply_apply p).symm
      conv_lhs => rw [hp_eq, Q.as_sum_support_C_mul_X_pow, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [bivarEquiv_symm_C_mul_X_pow, map_mul, map_pow]
      have haev : MvPolynomial.aeval (R := ℂ) ![(0 : ℂ[X]), Polynomial.X]
          (Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) (Q.coeff j)) =
          Polynomial.C ((Q.coeff j).coeff 0) := by
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.algebraMap_eq]
      rw [haev, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hp] at hpi
    have hc := congrArg (fun r : ℂ[X] ↦ r.coeff k) hpi.symm
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
    simp only [Polynomial.coeff_C_mul_X_pow] at hc
    simp_rw [eq_comm (a := k)] at hc
    rw [Finset.sum_ite_eq'] at hc
    have hcoeff0 : (Q.coeff k).coeff 0 = 0 := by
      split_ifs at hc with hk
      · exact hc
      · rw [Polynomial.notMem_support_iff.mp hk, Polynomial.coeff_zero]
    exact Polynomial.X_dvd_iff.mpr hcoeff0
  obtain ⟨R, hR⟩ := (Polynomial.C_dvd_iff_dvd_coeff Polynomial.X Q).mpr hX_dvd_coeff
  refine ⟨(bivarEquiv ℂ).symm R, ?_⟩
  apply (bivarEquiv ℂ).injective
  rw [map_mul, bivarEquiv_X_zero, (bivarEquiv ℂ).apply_symm_apply]
  exact hR

private lemma X_one_dvd_of_aeval_eq_zero {p : MvPolynomial (Fin 2) ℂ}
    (hp : MvPolynomial.aeval (R := ℂ) ![Polynomial.X, (0 : ℂ[X])] p = 0) :
    X (1 : Fin 2) ∣ p := by
  let sw := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1
  have hpi : MvPolynomial.aeval (R := ℂ) ![(0 : ℂ[X]), Polynomial.X] (sw p) = 0 := by
    have hcomp : (MvPolynomial.aeval (R := ℂ) ![(0 : ℂ[X]), Polynomial.X]).comp sw.toAlgHom =
        MvPolynomial.aeval (R := ℂ) ![Polynomial.X, (0 : ℂ[X])] := by
      refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨by simp [sw], by simp [sw]⟩)
    simpa [← hcomp] using hp
  obtain ⟨q, hq⟩ := X_zero_dvd_of_aeval_eq_zero hpi
  refine ⟨sw q, ?_⟩
  have hsw_inv : sw⁻¹ = sw := MvPolynomial.swapAut_symm (R := ℂ) (0 : Fin 2) 1
  have hsw : sw (sw p) = p := by
    rw [← hsw_inv]
    exact sw.symm_apply_apply p
  calc p = sw (sw p) := hsw.symm
    _ = sw (X 0 * q) := by rw [hq]
    _ = X 1 * sw q := by rw [map_mul, MvPolynomial.swapAut_X_left]

end Helpers

/-! ### 1. Root-of-unity counterexample `(-X_0, X_1 + X_0^2 + X_0^4)` -/

section Counterexample

/-- Root-of-unity resonant counterexample `(-X_0, X_1 + X_0^2 + X_0^4)` to the compiled Section 4.2
LFA classification theorem (L755–778). -/
noncomputable def resonantShearCounterexample :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.diagAut (-1 : ℂˣ) (1 : ℂˣ) *
    shearAut (Polynomial.X ^ 2 + Polynomial.X ^ 4)

theorem resonantShearCounterexample_def :
    resonantShearCounterexample =
      MvPolynomial.diagAut (-1 : ℂˣ) (1 : ℂˣ) *
        shearAut (Polynomial.X ^ 2 + Polynomial.X ^ 4) := by
  rw [resonantShearCounterexample]

@[simp]
theorem resonantShearCounterexample_X_zero :
    resonantShearCounterexample (X 0) = -X 0 := by
  simp [resonantShearCounterexample]

@[simp]
theorem resonantShearCounterexample_X_one :
    resonantShearCounterexample (X 1) = X 1 + X 0 ^ 2 + X 0 ^ 4 := by
  simp only [resonantShearCounterexample, AlgEquiv.mul_apply, shearAut_X_one, map_add, map_pow,
    Polynomial.aeval_X, MvPolynomial.diagAut_X_one, MvPolynomial.diagAut_X_zero, Units.val_one,
    Units.val_neg, C_1, one_mul, map_neg, neg_mul]
  ring

private lemma resonantShearCounterexample_commute :
    Commute (MvPolynomial.diagAut (-1 : ℂˣ) (1 : ℂˣ))
      (shearAut (Polynomial.X ^ 2 + Polynomial.X ^ 4 : ℂ[X])) := by
  refine commute_of_generators_err _ _ (by simp) ?_
  simp only [shearAut_X_one, map_add, map_pow, Polynomial.aeval_X, MvPolynomial.diagAut_X_one,
    MvPolynomial.diagAut_X_zero, Units.val_one, Units.val_neg, C_1, one_mul, map_neg, neg_mul]
  ring

/-- `resonantShearCounterexample` is locally finite on `ℂ[X_0, X_1]`. -/
theorem resonantShearCounterexample_isLocallyFinite :
    resonantShearCounterexample.IsLocallyFinite := by
  have hS := (isSemisimple_diagAut (-1 : ℂˣ) 1).isLocallyFinite
  have hU := (isUnipotent_shearAut (Polynomial.X ^ 2 + Polynomial.X ^ 4 : ℂ[X])).isLocallyFinite
  rw [resonantShearCounterexample_def]
  exact hS.mul_of_commute hU resonantShearCounterexample_commute

private lemma resonantShearCounterexample_lfParts
    (hψ : resonantShearCounterexample.IsLocallyFinite) :
    resonantShearCounterexample.lfSemisimplePart hψ = MvPolynomial.diagAut (-1 : ℂˣ) (1 : ℂˣ) ∧
      resonantShearCounterexample.lfUnipotentPart hψ =
        shearAut (Polynomial.X ^ 2 + Polynomial.X ^ 4) := by
  have h := AlgEquiv.eq_lfSemisimplePart_and_lfUnipotentPart_of_isSemisimple hψ
    resonantShearCounterexample_def.symm (isSemisimple_diagAut (-1) 1)
    (isUnipotent_shearAut _) resonantShearCounterexample_commute
  exact ⟨h.1.symm, h.2.symm⟩

private lemma resonantShearCounterexample_ideal_props :
    let ψ := resonantShearCounterexample
    let hψ := resonantShearCounterexample_isLocallyFinite
    (X (0 : Fin 2) ^ 2 + X 0 ^ 4 ∈ unipDiffIdeal ψ hψ) ∧
    (∀ n : ℕ, (X (0 : Fin 2)) ^ n ∉ unipDiffIdeal ψ hψ) ∧
    (∀ n : ℕ, (1 + X (0 : Fin 2) ^ 2) ^ n ∉ unipDiffIdeal ψ hψ) := by
  intro ψ hψ
  have hU := (resonantShearCounterexample_lfParts hψ).2
  refine ⟨?_, ?_, ?_⟩
  · have hgen : (ψ.lfUnipotentPart hψ) (X 1) - X 1 = X 0 ^ 2 + X 0 ^ 4 := by
      rw [hU, shearAut_X_one]; simp
    rw [← hgen]
    exact Ideal.subset_span ⟨X 1, rfl⟩
  · intro n hn
    let ev : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval ![Complex.I, 0]
    have hev_zero : ∀ q ∈ unipDiffIdeal ψ hψ, ev q = 0 := fun q hq ↦ by
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
        (fun r a _ ha ↦ by simp [ha]) hq
      rintro _ ⟨x, rfl⟩
      rw [map_sub, sub_eq_zero, hU]
      have hcomp : ev.comp (shearAut (Polynomial.X ^ 2 + Polynomial.X ^ 4)).toAlgHom = ev := by
        refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨by simp [ev], ?_⟩)
        change ev (shearAut (Polynomial.X ^ 2 + Polynomial.X ^ 4) (X 1)) = ev (X 1)
        have hx0 : ev (X (0 : Fin 2)) = Complex.I := by simp [ev]
        have hip4 : Complex.I ^ 4 = 1 := by
          calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
            _ = 1 := by rw [Complex.I_sq]; norm_num
        simp only [shearAut_X_one, map_add, map_pow, Polynomial.aeval_X, hx0, Complex.I_sq, hip4]
        ring
      exact AlgHom.congr_fun hcomp x
    have hval := hev_zero _ hn
    simp only [map_pow, ev, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hval
    exact pow_ne_zero n Complex.I_ne_zero hval
  · intro n hn
    let ev : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval ![0, 0]
    have hev_zero : ∀ q ∈ unipDiffIdeal ψ hψ, ev q = 0 := fun q hq ↦ by
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
        (fun r a _ ha ↦ by simp [ha]) hq
      rintro _ ⟨x, rfl⟩
      rw [map_sub, sub_eq_zero, hU]
      have hcomp : ev.comp (shearAut (Polynomial.X ^ 2 + Polynomial.X ^ 4)).toAlgHom = ev := by
        refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨by simp [ev], by simp [ev]⟩)
      exact AlgHom.congr_fun hcomp x
    have hval := hev_zero _ hn
    simp only [map_pow, map_add, map_one, ev, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow] at hval
    exact one_ne_zero hval

end Counterexample

/-! ### 2. Disproof against the four compiled LFA normal forms -/

section DisproofClassification

private lemma not_conj_case1 (φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (f : ℂ[X]) (h0 : (φ * resonantShearCounterexample * φ⁻¹) (X 0) = X 0)
    (h1 : (φ * resonantShearCounterexample * φ⁻¹) (X 1) =
      X 1 + Polynomial.aeval (R := ℂ) (X 0) f) : False := by
  let ψ' := φ * resonantShearCounterexample * φ⁻¹
  have hψ := resonantShearCounterexample_isLocallyFinite
  have hψ' : ψ'.IsLocallyFinite :=
    (AlgEquiv.isLocallyFinite_conj_iff resonantShearCounterexample φ).mpr hψ
  have hψ'_eq : ψ' = shearAut f :=
    algEquiv_ext_generators_err (h0.trans (shearAut_X_zero f).symm)
      (h1.trans (shearAut_X_one f).symm)
  have hS1 : ψ'.lfSemisimplePart hψ' = 1 := by
    have hU : ψ'.IsUnipotent := hψ'_eq ▸ isUnipotent_shearAut f
    have hparts := AlgEquiv.eq_lfSemisimplePart_and_lfUnipotentPart_of_isSemisimple hψ'
      (one_mul ψ') isSemisimple_one_plane hU (Commute.one_left ψ')
    exact hparts.1.symm
  have hconjS : ψ'.lfSemisimplePart hψ' =
      φ * resonantShearCounterexample.lfSemisimplePart hψ * φ⁻¹ :=
    AlgEquiv.lfSemisimplePart_conj resonantShearCounterexample φ hψ
  rw [hS1, (resonantShearCounterexample_lfParts hψ).1] at hconjS
  have hx := congrArg (fun τ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ ↦
    τ (φ (X 0))) hconjS
  have hrhs : (φ * MvPolynomial.diagAut (-1 : ℂˣ) (1 : ℂˣ) * φ⁻¹) (φ (X 0)) = φ (-X 0) := by
    change φ (MvPolynomial.diagAut (-1 : ℂˣ) (1 : ℂˣ) ((φ⁻¹ * φ) (X 0))) = _
    rw [inv_mul_cancel, AlgEquiv.one_apply, MvPolynomial.diagAut_X_zero, Units.val_neg,
      Units.val_one, map_neg, C_1, neg_mul, one_mul]
  change φ (X 0) = _ at hx
  rw [hrhs] at hx
  have hneg : X (0 : Fin 2) = -X (0 : Fin 2) := φ.injective hx
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 1)) hneg
  rw [show (-X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) = C (-1 : ℂ) * X 0 by
    rw [map_neg, C_1, neg_one_mul], coeff_C_mul, coeff_X] at hc
  simp only [↓reduceIte, mul_one] at hc
  norm_num at hc

private lemma not_conj_case2 (φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (h0 : (φ * resonantShearCounterexample * φ⁻¹) (X 0) = X 0 + 1) : False := by
  let ev₀ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval ![0, 0]
  have hev_ψ : ∀ p : MvPolynomial (Fin 2) ℂ, ev₀ (resonantShearCounterexample p) = ev₀ p :=
    fun p ↦ by
      have hcomp : ev₀.comp resonantShearCounterexample.toAlgHom = ev₀ :=
        MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨by simp [ev₀], by simp [ev₀]⟩)
      exact AlgHom.congr_fun hcomp p
  have hfix := hev_ψ (φ⁻¹ (X 0))
  have hψ'_ev : ev₀ (φ⁻¹ ((φ * resonantShearCounterexample * φ⁻¹) (X 0))) = ev₀ (φ⁻¹ (X 0)) := by
    change ev₀ ((φ⁻¹ * (φ * resonantShearCounterexample * φ⁻¹)) (X 0)) = ev₀ (φ⁻¹ (X 0))
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hfix
  rw [h0] at hψ'_ev
  simp only [map_add, map_one] at hψ'_ev
  have h10 : (1 : ℂ) = 0 := by linear_combination hψ'_ev
  exact one_ne_zero h10

private lemma not_conj_case3 (φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (a : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (h0 : (φ * resonantShearCounterexample * φ⁻¹) (X 0) = C (Complex.exp a) * X 0)
    (h1 : (φ * resonantShearCounterexample * φ⁻¹) (X 1) =
      C (Complex.exp (a * (m : ℂ))) * X 1 +
        C (Complex.exp (a * (m : ℂ))) * X (0 : Fin 2) ^ m) : False := by
  let ψ' := φ * resonantShearCounterexample * φ⁻¹
  have hψ := resonantShearCounterexample_isLocallyFinite
  have hψ' : ψ'.IsLocallyFinite :=
    (AlgEquiv.isLocallyFinite_conj_iff resonantShearCounterexample φ).mpr hψ
  have hψ'_eq : ψ' = powerShearAut a m :=
    algEquiv_ext_generators_err (h0.trans (powerShearAut_X_zero a m).symm)
      (h1.trans (powerShearAut_X_one a m).symm)
  have hU₃ : ψ'.lfUnipotentPart hψ' = shearAut (Polynomial.X ^ m) := by
    have hψ'_lf : (powerShearAut a m).IsLocallyFinite := hψ'_eq ▸ hψ'
    have hp := (powerShearAut_lfParts a m).2 hψ'_lf
    have heq := lfUnipotentPart_congr hψ'_eq hψ' hψ'_lf
    exact heq.trans hp.2.1
  let π : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval ![(0 : ℂ[X]), Polynomial.X]
  have hπ_zero : ∀ q ∈ unipDiffIdeal ψ' hψ', π q = 0 := fun q hq ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
      (fun r x _ hx ↦ by simp [hx]) hq
    rintro _ ⟨x, rfl⟩
    rw [map_sub, sub_eq_zero, hU₃]
    have hcomp : π.comp (shearAut (Polynomial.X ^ m : ℂ[X])).toAlgHom = π := by
      refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨by simp [π], ?_⟩)
      change π (shearAut (Polynomial.X ^ m : ℂ[X]) (X 1)) = π (X 1)
      simp [π, zero_pow (by omega : m ≠ 0)]
    exact AlgHom.congr_fun hcomp x
  have hXm_mem : X (0 : Fin 2) ^ m ∈ unipDiffIdeal ψ' hψ' := by
    have hgen : (ψ'.lfUnipotentPart hψ') (X 1) - X 1 = X 0 ^ m := by
      rw [hU₃, shearAut_X_one]; simp
    rw [← hgen]
    exact Ideal.subset_span ⟨X 1, rfl⟩
  have hpow_mem : ∀ q : MvPolynomial (Fin 2) ℂ, π q = 0 → q ^ m ∈ unipDiffIdeal ψ' hψ' :=
    fun q hq ↦ by
      obtain ⟨r, hr⟩ := X_zero_dvd_of_aeval_eq_zero hq
      rw [hr, mul_pow]
      exact Ideal.mul_mem_right _ _ hXm_mem
  have hprops := resonantShearCounterexample_ideal_props
  have hsq : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) * (1 + X 0 ^ 2)) ^ 2 =
      (X 0 ^ 2 + X 0 ^ 4) * (1 + X 0 ^ 2) := by ring
  have hmem0 : (X (0 : Fin 2) * (1 + X (0 : Fin 2) ^ 2)) ^ 2 ∈
      unipDiffIdeal resonantShearCounterexample hψ := by
    rw [hsq]
    exact Ideal.mul_mem_right _ _ hprops.1
  have hmem2 : (φ (X (0 : Fin 2)) * φ (1 + X 0 ^ 2)) ^ 2 ∈ unipDiffIdeal ψ' hψ' := by
    rw [← map_mul, ← map_pow]
    exact (mem_unipDiffIdeal_conj resonantShearCounterexample φ hψ _).mp hmem0
  have hpi2 : (π (φ (X 0)) * π (φ (1 + X 0 ^ 2))) ^ 2 = 0 := by
    simpa only [map_pow, map_mul] using hπ_zero _ hmem2
  rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hpi2) with hfz | hgz
  · have hm0 : (X (0 : Fin 2)) ^ m ∈ unipDiffIdeal resonantShearCounterexample hψ := by
      rw [mem_unipDiffIdeal_conj resonantShearCounterexample φ hψ, map_pow]
      exact hpow_mem _ hfz
    exact hprops.2.1 m hm0
  · have hm0 : (1 + X (0 : Fin 2) ^ 2) ^ m ∈ unipDiffIdeal resonantShearCounterexample hψ := by
      rw [mem_unipDiffIdeal_conj resonantShearCounterexample φ hψ, map_pow]
      exact hpow_mem _ hgz
    exact hprops.2.2 m hm0

private lemma not_conj_diag {χ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ}
    {μ₁ μ₂ : ℂˣ}
    (hχ_eq : χ * resonantShearCounterexample * χ⁻¹ = MvPolynomial.diagAut μ₁ μ₂) : False := by
  have hψ := resonantShearCounterexample_isLocallyFinite
  have hχLF : (χ * resonantShearCounterexample * χ⁻¹).IsLocallyFinite :=
    (AlgEquiv.isLocallyFinite_conj_iff resonantShearCounterexample χ).mpr hψ
  have hU_one : (χ * resonantShearCounterexample * χ⁻¹).lfUnipotentPart hχLF = 1 := by
    have hss : (χ * resonantShearCounterexample * χ⁻¹).IsSemisimple :=
      hχ_eq ▸ isSemisimple_diagAut μ₁ μ₂
    have hparts := AlgEquiv.eq_lfSemisimplePart_and_lfUnipotentPart_of_isSemisimple hχLF
      (mul_one _) hss (fun x ↦ ⟨1, by simp⟩) (Commute.one_right _)
    exact hparts.2.symm
  have hbot : unipDiffIdeal (χ * resonantShearCounterexample * χ⁻¹) hχLF = ⊥ := by
    rw [unipDiffIdeal, eq_bot_iff, Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    simp [hU_one]
  have hmem : χ (X (0 : Fin 2) ^ 2 + X 0 ^ 4) ∈
      unipDiffIdeal (χ * resonantShearCounterexample * χ⁻¹) hχLF :=
    (mem_unipDiffIdeal_conj resonantShearCounterexample χ hψ _).mp
      resonantShearCounterexample_ideal_props.1
  rw [hbot, Ideal.mem_bot] at hmem
  have hz : (X (0 : Fin 2) ^ 2 + X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) = 0 :=
    χ.injective (hmem.trans (map_zero χ).symm)
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 2)) hz
  have hne : Finsupp.single (0 : Fin 2) 4 ≠ Finsupp.single 0 2 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  have hx2 : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 2) 1 := by
    rw [X_pow_eq_monomial]
  have hx4 : (X (0 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 4) 1 := by
    rw [X_pow_eq_monomial]
  simp [AddMonoidAlgebra.coeff_add, hx2, hx4, coeff_monomial, hne] at hc

private lemma not_conj_case4 (φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (a b c d : ℂ) (hdet : a * d - b * c ≠ 0)
    (h0 : (φ * resonantShearCounterexample * φ⁻¹) (X 0) = C a * X 0 + C b * X 1)
    (h1 : (φ * resonantShearCounterexample * φ⁻¹) (X 1) = C c * X 0 + C d * X 1) : False := by
  have hψ := resonantShearCounterexample_isLocallyFinite
  have hψ'_eq : φ * resonantShearCounterexample * φ⁻¹ = linearAut a b c d hdet :=
    algEquiv_ext_generators_err (h0.trans (linearAut_X_zero a b c d hdet).symm)
      (h1.trans (linearAut_X_one a b c d hdet).symm)
  obtain ⟨τ, ⟨μ₁, μ₂, _, hτ⟩ | ⟨μ, hτ⟩ | ⟨μ, hτ0, hτ1⟩⟩ :=
    linearAut_exists_conj_jordan a b c d hdet
  · refine not_conj_diag (χ := τ * φ) (μ₁ := μ₁) (μ₂ := μ₂) ?_
    have hmul : (τ * φ) * resonantShearCounterexample * (τ * φ)⁻¹ =
        τ * (φ * resonantShearCounterexample * φ⁻¹) * τ⁻¹ := by group
    rw [hmul, hψ'_eq, hτ]
  · refine not_conj_diag (χ := τ * φ) (μ₁ := μ) (μ₂ := μ) ?_
    have hmul : (τ * φ) * resonantShearCounterexample * (τ * φ)⁻¹ =
        τ * (φ * resonantShearCounterexample * φ⁻¹) * τ⁻¹ := by group
    rw [hmul, hψ'_eq, hτ]
  · let lam := Complex.log (μ : ℂ)
    have hlam : Complex.exp lam = (μ : ℂ) := Complex.exp_log μ.ne_zero
    let χ := τ * φ
    have hχ_eq : χ * resonantShearCounterexample * χ⁻¹ = jordanAut lam := by
      have hmul : χ * resonantShearCounterexample * χ⁻¹ =
          τ * (φ * resonantShearCounterexample * φ⁻¹) * τ⁻¹ := by simp only [χ]; group
      rw [hmul, hψ'_eq]
      exact algEquiv_ext_generators_err (by simp [hτ0, hlam]) (by simp [hτ1, hlam])
    have hχLF : (χ * resonantShearCounterexample * χ⁻¹).IsLocallyFinite :=
      (AlgEquiv.isLocallyFinite_conj_iff resonantShearCounterexample χ).mpr hψ
    let U₄ := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1 * shearAut Polynomial.X *
      (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)⁻¹
    have hU₄_eq : (χ * resonantShearCounterexample * χ⁻¹).lfUnipotentPart hχLF = U₄ := by
      have hχj_lf : (jordanAut lam).IsLocallyFinite := hχ_eq ▸ hχLF
      have hp := (jordanAut_lfParts lam).2 hχj_lf
      have heq := lfUnipotentPart_congr hχ_eq hχLF hχj_lf
      exact heq.trans hp.2.1
    let π : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval ![Polynomial.X, (0 : ℂ[X])]
    have hπ_zero : ∀ q ∈ unipDiffIdeal (χ * resonantShearCounterexample * χ⁻¹) hχLF,
        π q = 0 := fun q hq ↦ by
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
        (fun r x _ hx ↦ by simp [hx]) hq
      rintro _ ⟨x, rfl⟩
      rw [map_sub, sub_eq_zero, hU₄_eq]
      have hcomp : π.comp U₄.toAlgHom = π := by
        refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
          simp [π, U₄, MvPolynomial.swapAut_symm]
      exact AlgHom.congr_fun hcomp x
    have hX1_mem : X (1 : Fin 2) ∈
        unipDiffIdeal (χ * resonantShearCounterexample * χ⁻¹) hχLF := by
      have hgen :
          ((χ * resonantShearCounterexample * χ⁻¹).lfUnipotentPart hχLF) (X 0) - X 0 = X 1 := by
        rw [hU₄_eq]; simp [U₄, MvPolynomial.swapAut_symm]
      rw [← hgen]
      exact Ideal.subset_span ⟨X 0, rfl⟩
    have hmem_of_pi : ∀ q : MvPolynomial (Fin 2) ℂ, π q = 0 →
        q ∈ unipDiffIdeal (χ * resonantShearCounterexample * χ⁻¹) hχLF := fun q hq ↦ by
      obtain ⟨r, hr⟩ := X_one_dvd_of_aeval_eq_zero hq
      rw [hr]
      exact Ideal.mul_mem_right _ _ hX1_mem
    have hprops := resonantShearCounterexample_ideal_props
    have hsq : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) * (1 + X 0 ^ 2)) ^ 2 =
        (X 0 ^ 2 + X 0 ^ 4) * (1 + X 0 ^ 2) := by ring
    have hmem0 : (X (0 : Fin 2) * (1 + X (0 : Fin 2) ^ 2)) ^ 2 ∈
        unipDiffIdeal resonantShearCounterexample hψ := by
      rw [hsq]
      exact Ideal.mul_mem_right _ _ hprops.1
    have hmem2 : (χ (X (0 : Fin 2)) * χ (1 + X 0 ^ 2)) ^ 2 ∈
        unipDiffIdeal (χ * resonantShearCounterexample * χ⁻¹) hχLF := by
      rw [← map_mul, ← map_pow]
      exact (mem_unipDiffIdeal_conj resonantShearCounterexample χ hψ _).mp hmem0
    have hpi2 : (π (χ (X 0)) * π (χ (1 + X 0 ^ 2))) ^ 2 = 0 := by
      simpa only [map_pow, map_mul] using hπ_zero _ hmem2
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hpi2) with hfz | hgz
    · have h0' : X (0 : Fin 2) ∈ unipDiffIdeal resonantShearCounterexample hψ := by
        rw [mem_unipDiffIdeal_conj resonantShearCounterexample χ hψ]
        exact hmem_of_pi _ hfz
      exact hprops.2.1 1 (by simpa using h0')
    · have h0' : (1 + X (0 : Fin 2) ^ 2) ∈ unipDiffIdeal resonantShearCounterexample hψ := by
        rw [mem_unipDiffIdeal_conj resonantShearCounterexample χ hψ]
        exact hmem_of_pi _ hgz
      exact hprops.2.2 1 (by simpa using h0')

/-- `resonantShearCounterexample` is not conjugate in `Aut(ℂ[X_0, X_1])` to any of the four
normal forms claimed by the compiled Section 4.2 LFA classification theorem (L755–778). -/
theorem resonantShearCounterexample_not_conj_literal :
    ∀ φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
      let ψ' := φ * resonantShearCounterexample * φ⁻¹
      ¬ ((∃ f : ℂ[X], ψ' (X 0) = X 0 ∧ ψ' (X 1) = X 1 + Polynomial.aeval (R := ℂ) (X 0) f) ∨
         (∃ b : ℂ, ψ' (X 0) = X 0 + 1 ∧ ψ' (X 1) = C (Complex.exp b) * X 1) ∨
         (∃ (a : ℂ) (m : ℕ), 1 ≤ m ∧
            ψ' (X 0) = C (Complex.exp a) * X 0 ∧
            ψ' (X 1) = C (Complex.exp (a * (m : ℂ))) * X 1 +
              C (Complex.exp (a * (m : ℂ))) * X (0 : Fin 2) ^ m) ∨
         (∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
            ψ' (X 0) = C a * X 0 + C b * X 1 ∧
            ψ' (X 1) = C c * X 0 + C d * X 1)) := by
  intro φ ψ' hcases
  rcases hcases with ⟨f, h0, h1⟩ | ⟨b, h0, _⟩ | ⟨a, m, hm, h0, h1⟩ |
      ⟨a, b, c, d, hdet, h0, h1⟩
  · exact not_conj_case1 φ f h0 h1
  · exact not_conj_case2 φ h0
  · exact not_conj_case3 φ a m hm h0 h1
  · exact not_conj_case4 φ a b c d hdet h0 h1

/-- **Literal disproof of the compiled Section 4.2 LFA classification theorem (L755–778)**:
over `ℂ`, the claim that every `ψ ∈ LFA(ℂ[X_0, X_1])` conjugates to one of the four listed forms
is false because `resonantShearCounterexample` is omitted. -/
theorem lfaClassification_literal_disproof :
    ¬ (∀ ψ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ, ψ.IsLocallyFinite →
      ∃ φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
        let ψ' := φ * ψ * φ⁻¹
        (∃ f : ℂ[X], ψ' (X 0) = X 0 ∧ ψ' (X 1) = X 1 + Polynomial.aeval (R := ℂ) (X 0) f) ∨
        (∃ b : ℂ, ψ' (X 0) = X 0 + 1 ∧ ψ' (X 1) = C (Complex.exp b) * X 1) ∨
        (∃ (a : ℂ) (m : ℕ), 1 ≤ m ∧
           ψ' (X 0) = C (Complex.exp a) * X 0 ∧
           ψ' (X 1) = C (Complex.exp (a * (m : ℂ))) * X 1 +
             C (Complex.exp (a * (m : ℂ))) * X (0 : Fin 2) ^ m) ∨
        (∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
           ψ' (X 0) = C a * X 0 + C b * X 1 ∧
           ψ' (X 1) = C c * X 0 + C d * X 1)) := by
  intro hclaim
  obtain ⟨φ, hφ⟩ := hclaim resonantShearCounterexample resonantShearCounterexample_isLocallyFinite
  exact resonantShearCounterexample_not_conj_literal φ hφ

end DisproofClassification

/-! ### 3. Non-surjectivity of `Derivation.exp` onto `LFA(ℂ[X_0, X_1])` -/

section NonExponentialWitness

private lemma exp_lnd_eq_imp_eq
    {D₁ D₂ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)}
    (h₁ : D₁.IsLocallyNilpotent) (h₂ : D₂.IsLocallyNilpotent)
    (heq : D₁.exp h₁.isLocallyFinite = D₂.exp h₂.isLocallyFinite) :
    D₁ = D₂ := by
  let : Algebra ℚ (MvPolynomial (Fin 2) ℂ) :=
    RingHom.toAlgebra ((algebraMap ℂ (MvPolynomial (Fin 2) ℂ)).comp (algebraMap ℚ ℂ))
  refine MvPolynomial.derivation_ext fun i ↦ ?_
  let a : MvPolynomial (Fin 2) ℂ := X i
  obtain ⟨N₁, hN₁⟩ := h₁ a
  obtain ⟨N₂, hN₂⟩ := h₂ a
  let N := max N₁ N₂ + 2
  have ha₁ : (⇑D₁)^[N] a = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show N₁ ≤ N by omega)
    rw [hk, Nat.add_comm N₁, Function.iterate_add_apply, hN₁, iterate_map_zero]
  have ha₂ : (⇑D₂)^[N] a = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show N₂ ≤ N by omega)
    rw [hk, Nat.add_comm N₂, Function.iterate_add_apply, hN₂, iterate_map_zero]
  have hiter_smul : ∀ (D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))
      (n m : ℕ) (x : MvPolynomial (Fin 2) ℂ),
      (⇑((n : ℂ) • D))^[m] x = (n : ℂ) ^ m • (⇑D)^[m] x := fun D n m x ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, smul_apply, D.map_smul,
        smul_smul, pow_succ']
  let P : Polynomial (MvPolynomial (Fin 2) ℂ) :=
    ∑ j ∈ Finset.range N,
      Polynomial.C ((j.factorial : ℂ)⁻¹ • ((⇑D₁)^[j] a - (⇑D₂)^[j] a)) * Polynomial.X ^ j
  have hP_eval : ∀ n : ℕ, P.eval (n : MvPolynomial (Fin 2) ℂ) = 0 := fun n ↦ by
    have hn₁ : ((n : ℂ) • D₁).IsLocallyNilpotent := fun b ↦ by
      obtain ⟨k, hk⟩ := h₁ b
      exact ⟨k, by rw [hiter_smul, hk, smul_zero]⟩
    have hn₂ : ((n : ℂ) • D₂).IsLocallyNilpotent := fun b ↦ by
      obtain ⟨k, hk⟩ := h₂ b
      exact ⟨k, by rw [hiter_smul, hk, smul_zero]⟩
    have hsmul_eq : ((n : ℂ) • D₁).exp hn₁.isLocallyFinite =
        ((n : ℂ) • D₂).exp hn₂.isLocallyFinite := by
      rw [Derivation.exp_nsmul D₁ h₁.isLocallyFinite n,
        Derivation.exp_nsmul D₂ h₂.isLocallyFinite n, heq]
    have h1a := congrArg (fun τ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ ↦ τ a)
      hsmul_eq
    have hsum_fn : ∀ (D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))
        (hnD : ((n : ℂ) • D).IsLocallyNilpotent) (hN : (⇑D)^[N] a = 0),
        ((n : ℂ) • D).exp hnD.isLocallyFinite a =
          ∑ j ∈ Finset.range N, (j.factorial : ℂ)⁻¹ • ((n : ℂ) ^ j • (⇑D)^[j] a) := by
      intro D hnD hN
      have : IsScalarTower ℚ ℂ (MvPolynomial (Fin 2) ℂ) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      rw [Derivation.exp_eq_taylorExpAlgEquiv hnD,
        Derivation.taylorExpAlgEquiv_apply_eq_sum hnD (by rw [hiter_smul, hN, smul_zero])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hiter_smul, ← IsScalarTower.algebraMap_smul ℂ (j.factorial : ℚ)⁻¹]
      congr 1
      simp
    rw [hsum_fn D₁ hn₁ ha₁, hsum_fn D₂ hn₂ ha₂] at h1a
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    calc ∑ j ∈ Finset.range N,
          ((j.factorial : ℂ)⁻¹ • ((⇑D₁)^[j] a - (⇑D₂)^[j] a)) * (n : MvPolynomial (Fin 2) ℂ) ^ j
        = ∑ j ∈ Finset.range N,
            ((j.factorial : ℂ)⁻¹ • ((n : ℂ) ^ j • (⇑D₁)^[j] a) -
              (j.factorial : ℂ)⁻¹ • ((n : ℂ) ^ j • (⇑D₂)^[j] a)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Algebra.smul_def, mul_sub]
          have hpow_n : (n : MvPolynomial (Fin 2) ℂ) ^ j =
              algebraMap ℂ (MvPolynomial (Fin 2) ℂ) ((n : ℂ) ^ j) := by simp
          rw [hpow_n]
          ring
      _ = (∑ j ∈ Finset.range N, (j.factorial : ℂ)⁻¹ • ((n : ℂ) ^ j • (⇑D₁)^[j] a)) -
            (∑ j ∈ Finset.range N, (j.factorial : ℂ)⁻¹ • ((n : ℂ) ^ j • (⇑D₂)^[j] a)) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := by rw [h1a, sub_self]
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (by
    refine Set.Infinite.mono (fun x hx ↦ ?_)
      (Set.infinite_range_of_injective (Nat.cast_injective (R := MvPolynomial (Fin 2) ℂ)))
    rcases hx with ⟨n, rfl⟩
    exact hP_eval n)
  have hc1 := congrArg (fun q : Polynomial (MvPolynomial (Fin 2) ℂ) ↦ q.coeff 1) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc1
  simp_rw [eq_comm (a := (1 : ℕ))] at hc1
  rw [Finset.sum_ite_eq'] at hc1
  simp only [Finset.mem_range, show 1 < N by omega, ↓reduceIte, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul] at hc1
  exact sub_eq_zero.mp hc1

private lemma affine_X_zero_of_isLocallyFinite_pderiv_one_eq_zero
    {Ds : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)}
    (hDs : Ds.IsLocallyFinite) (hpd1 : pderiv (1 : Fin 2) (Ds (X 0)) = 0) :
    ∃ a b : ℂ, Ds (X 0) = C a * X 0 + C b := by
  obtain ⟨q, hq⟩ := (pderiv_one_eq_zero_iff (Ds (X 0))).mp hpd1
  let ι : ℂ[X] →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := Polynomial.aeval (R := ℂ) (X (0 : Fin 2))
  let π₀ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval ![Polynomial.X, (0 : ℂ[X])]
  have hπ₀_ι : ∀ r : ℂ[X], π₀ (ι r) = r := fun r ↦ by
    change π₀ (Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) r) = r
    rw [← Polynomial.aeval_algHom_apply]
    simp [π₀]
  have hDs_ι : ∀ r : ℂ[X], Ds (ι r) = ι (r.derivative * q) := fun r ↦ by
    rw [Derivation.map_aeval, hq, smul_eq_mul, map_mul, mul_comm]
  let D₀ : Derivation ℂ ℂ[X] ℂ[X] :=
    { toFun := fun r ↦ π₀ (Ds (ι r))
      map_add' := fun r s ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c r ↦ by rw [map_smul, Ds.map_smul, map_smul, RingHom.id_apply]
      map_one_eq_zero' := by simp
      leibniz' := fun r s ↦ by
        change π₀ (Ds (ι (r * s))) = r • π₀ (Ds (ι s)) + s • π₀ (Ds (ι r))
        rw [map_mul, Ds.leibniz, map_add]
        simp only [smul_eq_mul, map_mul, hπ₀_ι] }
  have hD₀_lf : D₀.IsLocallyFinite := by
    intro r
    have : Module.Finite ℂ (Ds.orbitSubmodule (ι r)) := hDs (ι r)
    have hsub : Ds.orbitSubmodule (ι r) ≤ LinearMap.range ι.toLinearMap := by
      rw [Derivation.orbitSubmodule_def, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hmem : ∃ s : ℂ[X], (⇑Ds)^[k] (ι r) = ι s := by
        induction k with
        | zero => exact ⟨r, rfl⟩
        | succ m ihm =>
          obtain ⟨s, hs⟩ := ihm
          rw [Function.iterate_succ_apply', hs, hDs_ι]
          exact ⟨_, rfl⟩
      obtain ⟨s, hs⟩ := hmem
      exact ⟨s, hs.symm⟩
    let V := (Ds.orbitSubmodule (ι r)).map π₀.toLinearMap
    refine Module.End.finite_orbitSubmodule_of_mem_stable (V := V) (fun y hy ↦ ?_)
      ⟨ι r, Ds.self_mem_orbitSubmodule (ι r), hπ₀_ι r⟩
    rcases hy with ⟨z, hz, rfl⟩
    obtain ⟨s, rfl⟩ := hsub hz
    refine ⟨Ds (ι s), Ds.map_mem_orbitSubmodule hz, ?_⟩
    change π₀ (Ds (ι s)) = D₀ (π₀ (ι s))
    rw [hπ₀_ι]
    rfl
  obtain ⟨a, b, hD₀⟩ := isLocallyFinite_derivation_eq_affine D₀ hD₀_lf
  have hq_lin : q = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    have hX := DFunLike.congr_fun hD₀ Polynomial.X
    have hD₀X : D₀ Polynomial.X = q := by
      change π₀ (Ds (ι Polynomial.X)) = q
      rw [Polynomial.aeval_X, hq, hπ₀_ι]
    rw [hD₀X] at hX
    simpa using hX
  refine ⟨a, b, ?_⟩
  rw [hq, hq_lin]
  simp

/-- `resonantShearCounterexample` does not belong to the image of `Derivation.exp` on
`LFD(ℂ[X_0, X_1])` (also refuting the claim in L773–778 / L845 that every `ψ ∈ LFA(ℂ[X_0, X_1])`
arises as `exp(D)`). -/
theorem resonantShearCounterexample_not_mem_range_exp :
    ¬ ∃ (D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))
        (hD : D.IsLocallyFinite), D.exp hD = resonantShearCounterexample := by
  rintro ⟨D, hD, hexp⟩
  have hψ := resonantShearCounterexample_isLocallyFinite
  let Ds := D.lfSemisimplePart hD
  let Dn := D.lfNilpotentPart hD
  have hDn_ln : Dn.IsLocallyNilpotent := D.isLocallyNilpotent_lfNilpotentPart hD
  have hDs_ss : Ds.IsLocallySemisimple := D.isLocallySemisimple_lfSemisimplePart hD
  let E : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
      (Polynomial.X ^ 2 + Polynomial.X ^ 4) • MvPolynomial.pderiv (1 : Fin 2)
  have hE_ln : E.IsLocallyNilpotent := isLocallyNilpotent_shearDeriv _
  have hDn_exp :
      Dn.exp hDn_ln.isLocallyFinite = shearAut (Polynomial.X ^ 2 + Polynomial.X ^ 4) := by
    have h1 := (Derivation.lfUnipotentPart_exp D hD).symm
    have h2 := (resonantShearCounterexample_lfParts hψ).2
    have heq := lfUnipotentPart_congr hexp (Derivation.isLocallyFinite_exp D hD) hψ
    exact h1.trans (heq.trans h2)
  have hE_exp : E.exp hE_ln.isLocallyFinite = shearAut (Polynomial.X ^ 2 + Polynomial.X ^ 4) :=
    shearAut_eq_exp _ _
  have hDn_eq : Dn = E := exp_lnd_eq_imp_eq hDn_ln hE_ln (hDn_exp.trans hE_exp.symm)
  have hcomm : ⁅Ds, E⁆ = 0 := hDn_eq ▸ D.lie_lfSemisimplePart_lfNilpotentPart hD
  have hcomm0 : E (Ds (X 0)) = Ds (E (X 0)) := by
    have h := congrArg (fun δ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) ↦
      δ (X 0)) hcomm
    rw [Derivation.commutator_apply, zero_apply, sub_eq_zero] at h
    exact h.symm
  have hE0 : E (X 0) = 0 := by
    simp [E, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rw [hE0, map_zero] at hcomm0
  have hpd1 : pderiv (1 : Fin 2) (Ds (X 0)) = 0 := by
    have hE_ne : (X (0 : Fin 2) ^ 2 + X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
      intro hz
      have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 2)) hz
      have hne : Finsupp.single (0 : Fin 2) 4 ≠ Finsupp.single 0 2 := fun h ↦ by
        have := DFunLike.congr_fun h 0; simp at this
      have hx2 : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 2) 1 :=
        by rw [X_pow_eq_monomial]
      have hx4 : (X (0 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 4) 1 :=
        by rw [X_pow_eq_monomial]
      simp [AddMonoidAlgebra.coeff_add, hx2, hx4, coeff_monomial, hne] at hc
    have hmul : (X (0 : Fin 2) ^ 2 + X 0 ^ 4) * pderiv (1 : Fin 2) (Ds (X 0)) = 0 := by
      simpa [E, smul_eq_mul] using hcomm0
    exact (mul_eq_zero.mp hmul).resolve_left hE_ne
  obtain ⟨a, b, hDsX0⟩ := affine_X_zero_of_isLocallyFinite_pderiv_one_eq_zero hDs_ss.1 hpd1
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, C_0, zero_mul, zero_add] at hDsX0
    let V : Submodule ℂ (MvPolynomial (Fin 2) ℂ) := Submodule.span ℂ {1, X (0 : Fin 2)}
    have : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.toFinite _)
    have hV : ∀ x ∈ V, Ds x ∈ V := fun x hx ↦ by
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
        rw [Ds.map_add]; exact Submodule.add_mem _ h1 h2) (fun r _ _ h1 ↦ by
        rw [Ds.map_smul]; exact Submodule.smul_mem _ r h1) hx
      rintro y (rfl | rfl)
      · rw [Ds.map_one_eq_zero]; exact Submodule.zero_mem _
      · rw [hDsX0, ← algebraMap_eq, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert 1 _))
    have hssV : Module.End.IsSemisimple (Ds.toLinearMap.restrict hV) := hDs_ss.2 V hV
    have hnilV : IsNilpotent (Ds.toLinearMap.restrict hV) := by
      refine ⟨2, ?_⟩
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change (Ds.toLinearMap ^ 2) x = 0
      have hsq : ∀ y ∈ V, (Ds.toLinearMap ^ 2) y = 0 := fun y hy ↦ by
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
          rw [map_add, h1, h2, add_zero]) (fun r _ _ h1 ↦ by
          rw [map_smul, h1, smul_zero]) hy
        rintro z (rfl | rfl)
        · simp [sq]
        · change Ds (Ds (X 0)) = 0
          rw [hDsX0, ← algebraMap_eq, Ds.map_algebraMap]
      exact hsq x hx
    have h0V : Ds.toLinearMap.restrict hV = 0 :=
      Module.End.eq_zero_of_isNilpotent_isSemisimple hnilV hssV
    have hDs0 : Ds (X 0) = 0 :=
      congrArg Subtype.val
        (LinearMap.congr_fun h0V ⟨X 0, Submodule.subset_span (by simp)⟩)
    have hDs_exp0 : Ds.exp hDs_ss.1 (X 0) = X 0 := by
      have hv : X (0 : Fin 2) ∈ Module.End.eigenspace Ds.toLinearMap (0 : ℂ) := by
        rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hDs0
      rw [Derivation.exp_apply_of_mem_eigenspace Ds hDs_ss.1 hv, Complex.exp_zero, one_smul]
    have hDs_S : Ds.exp hDs_ss.1 = MvPolynomial.diagAut (-1 : ℂˣ) (1 : ℂˣ) := by
      have h1 := (Derivation.lfSemisimplePart_exp D hD).symm
      have h2 := (resonantShearCounterexample_lfParts hψ).1
      have heq := lfSemisimplePart_congr hexp (Derivation.isLocallyFinite_exp D hD) hψ
      exact h1.trans (heq.trans h2)
    rw [hDs_S, MvPolynomial.diagAut_X_zero, Units.val_neg, Units.val_one, map_neg, C_1, neg_mul,
      one_mul] at hDs_exp0
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 1)) hDs_exp0
    rw [show (-X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) = C (-1 : ℂ) * X 0 by
      rw [map_neg, C_1, neg_one_mul], coeff_C_mul, coeff_X] at hc
    simp only [↓reduceIte, mul_one] at hc
    norm_num at hc
  have hcomm1 : E (Ds (X 1)) = Ds (E (X 1)) := by
    have h := congrArg (fun δ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) ↦
      δ (X 1)) hcomm
    rw [Derivation.commutator_apply, zero_apply, sub_eq_zero] at h
    exact h.symm
  have hE1 : E (X 1) = X 0 ^ 2 + X 0 ^ 4 := by simp [E, smul_eq_mul]
  have hDsE1 : Ds (E (X 1)) = (2 * X 0 + 4 * X 0 ^ 3) * (C a * X 0 + C b) := by
    rw [hE1, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, hDsX0]
    simp only [smul_eq_mul]
    ring
  have hEDs1 : E (Ds (X 1)) = (X 0 ^ 2 + X 0 ^ 4) * pderiv (1 : Fin 2) (Ds (X 1)) := by
    simp [E, smul_eq_mul]
  rw [hEDs1, hDsE1] at hcomm1
  let evp : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval ![Complex.I, 0]
  let evm : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval ![-Complex.I, 0]
  have hp_eq := congrArg evp hcomm1
  have hm_eq := congrArg evm hcomm1
  have hep_eq : evp (X (0 : Fin 2)) = Complex.I := by simp [evp]
  have hem_eq : evm (X (0 : Fin 2)) = -Complex.I := by simp [evm]
  have hevp_C : ∀ c : ℂ, evp (C c) = c := fun c ↦ by simp [evp]
  have hevm_C : ∀ c : ℂ, evm (C c) = c := fun c ↦ by simp [evm]
  have hip : Complex.I ^ 2 = -1 := Complex.I_sq
  have hip3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hip, neg_one_mul]
  have hip4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hip]; norm_num
  have hmip2 : (-Complex.I) ^ 2 = -1 := by
    calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
      _ = -1 := hip
  have hmip3 : (-Complex.I) ^ 3 = Complex.I := by
    calc (-Complex.I) ^ 3 = -(Complex.I ^ 3) := by ring
      _ = Complex.I := by rw [hip3, neg_neg]
  have hmip4 : (-Complex.I) ^ 4 = 1 := by
    calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hip]; norm_num
  simp only [map_mul, map_add, map_pow, map_ofNat, hevp_C, hep_eq, hip, hip3, hip4] at hp_eq
  simp only [map_mul, map_add, map_pow, map_ofNat, hevm_C, hem_eq, hmip2, hmip3, hmip4] at hm_eq
  have hzero_p : 2 * a - 2 * Complex.I * b = 0 := by linear_combination -hp_eq + 2 * a * hip
  have hzero_m : 2 * a + 2 * Complex.I * b = 0 := by linear_combination -hm_eq + 2 * a * hip
  have ha_zero : a = 0 := by
    have hsum : 4 * a = 0 := by linear_combination hzero_p + hzero_m
    exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  exact ha0 ha_zero

end NonExponentialWitness

end Papers.arxiv_2603_23709
