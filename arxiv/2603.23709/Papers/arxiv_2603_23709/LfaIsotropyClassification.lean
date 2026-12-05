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

public import Papers.arxiv_2603_23709.Preliminaries
public import Papers.arxiv_2603_23709.LfaNormalForms
public import Papers.arxiv_2603_23709.AutomorphismIsotropy

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Group

/-!
# Repaired Global Isotropy Classification for Locally Finite Plane Automorphisms

Section 4.2 (`Theorem \ref{th:IsotropyLFA}`, L788–856, global conjugated classification and
non-vacuity witnesses) of Luis Cid & Marcelo Veloso,
*On isotropy group of locally finite derivations on $\mathbb{K}[X,Y]$* (`arXiv:2603.23709v1`),
inside `Papers.arxiv_2603_23709`:

- `lfa_isotropySubgroup_classification_repaired`: every locally finite `ℂ`-algebra automorphism
  `ψ` of `ℂ[X_0, X_1]` conjugates by some `φ` to a canonical normal form with sharp isotropy
  characterization across all seven normal-form branches (including root-of-unity resonant shears,
  non-resonant and resonant shift-scaling, power shears, diagonalizable, scalar, and Jordan
  automorphisms).
- `thIsotropyLFA_nonvacuity_witnesses`: joint explicit non-vacuity witness showing the standing and
  non-resonance hypotheses across the continuous/non-root branches hold simultaneously.

## Main declarations

- `Papers.arxiv_2603_23709.lfa_isotropySubgroup_classification_repaired`
- `Papers.arxiv_2603_23709.thIsotropyLFA_nonvacuity_witnesses`

## Formalization Notes

- Disproofs for the literal Section 4.2 classification and literal `Theorem \ref{th:IsotropyLFA}`
  branches appear in `LfaClassificationErrata` and `AutomorphismIsotropyErrata`; per-normal-form
  sharp characterizations appear in `AutomorphismIsotropy`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2603_23709

open MvPolynomial

section Helpers

private lemma algEquiv_ext_generators_cls {K : Type*} [CommSemiring K]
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

private lemma trichotomy_unit_complex (μ : ℂˣ) :
    IsNonResonantScalarAut μ ∨ (μ : ℂ) = 1 ∨
      ∃ d : ℕ, 2 ≤ d ∧ IsPrimitiveRoot (μ : ℂ) d := by
  by_cases hnr : IsNonResonantScalarAut μ
  · exact Or.inl hnr
  · right
    by_cases h1 : (μ : ℂ) = 1
    · exact Or.inl h1
    · right
      simp only [isNonResonantScalarAut_iff, not_forall, not_not] at hnr
      rcases hnr with ⟨k, hk1, hpowk⟩
      have hfin : IsOfFinOrder μ := isOfFinOrder_iff_pow_eq_one.mpr
        ⟨k, hk1, Units.ext (by simp [hpowk])⟩
      let d := orderOf μ
      have hd_pos : 0 < d := orderOf_pos_iff.mpr hfin
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        have hμ1 : μ = 1 := orderOf_eq_one_iff.mp hd1
        exact h1 (by simp [hμ1])
      refine ⟨d, hd2, ?_⟩
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨?_, fun l hl ↦ ?_⟩
      · dsimp only [d]
        rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
      · have hl_u : μ ^ l = 1 := Units.ext (by simpa using hl)
        exact orderOf_dvd_of_pow_eq_one hl_u

end Helpers

/-! ### Repaired global `Theorem \ref{th:IsotropyLFA}` and non-vacuity witnesses -/

section GlobalClassification

/-- **Repaired `Theorem \ref{th:IsotropyLFA}`**: every locally finite `ℂ`-algebra automorphism `ψ`
of `ℂ[X_0, X_1]` conjugates by some `φ` to one of the canonical normal forms below, and in each
branch `σ ∈ ψ.isotropySubgroup` is sharply characterized via `ρ := φ * σ * φ⁻¹`. -/
theorem lfa_isotropySubgroup_classification_repaired
    (ψ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) (hψ : ψ.IsLocallyFinite) :
    ∃ φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
      let ψ' := φ * ψ * φ⁻¹
      let conj (σ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) := φ * σ * φ⁻¹
      (ψ' = 1 ∧ ψ.isotropySubgroup = ⊤) ∨
      (∃ f : ℂ[X], f ≠ 0 ∧ ψ' = shearAut f ∧
        ∀ σ, σ ∈ ψ.isotropySubgroup ↔
          ∃ (α γ : ℂˣ) (β : ℂ) (p : ℂ[X]),
            conj σ (X 0) = C (α : ℂ) * X 0 + C β ∧
              conj σ (X 1) = C (γ : ℂ) * X 1 + Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) p ∧
              f.comp (Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C β) =
                Polynomial.C (γ : ℂ) * f) ∨
      (∃ b : ℂ, ψ' = shiftScaleAut b ∧
        ((IsNonResonantScalarAut (expUnit b) ∧ ∀ σ, σ ∈ ψ.isotropySubgroup ↔
            ∃ (α : ℂ) (γ : ℂˣ),
              conj σ (X 0) = X 0 + C α ∧ conj σ (X 1) = C (γ : ℂ) * X 1) ∨
         (Complex.exp b = 1 ∧ ∀ σ, σ ∈ ψ.isotropySubgroup ↔
            ∃ (γ : ℂˣ) (δ : ℂ) (q : ℂ[X]),
              conj σ (X 0) = X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q ∧
                conj σ (X 1) = C (γ : ℂ) * X 1 + C δ) ∨
         (∃ d : ℕ, 2 ≤ d ∧ IsPrimitiveRoot (Complex.exp b) d ∧ ∀ σ, σ ∈ ψ.isotropySubgroup ↔
            ∃ (γ : ℂˣ) (r : ℂ[X]),
              conj σ (X 0) = X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2) ^ d) r ∧
                conj σ (X 1) = C (γ : ℂ) * X 1))) ∨
      (∃ (a : ℂ) (m : ℕ), IsNonResonantScalarAut (expUnit a) ∧ 2 ≤ m ∧ ψ' = powerShearAut a m ∧
        ∀ σ, σ ∈ ψ.isotropySubgroup ↔
          ∃ (c : ℂˣ) (β : ℂ),
            conj σ (X 0) = C (c : ℂ) * X 0 ∧ conj σ (X 1) = C ((c : ℂ) ^ m) * X 1 + C β * X 0 ^ m) ∨
      (∃ (ζ : ℂˣ) (d m : ℕ) (g : ℂ[X]), IsPrimitiveRoot (ζ : ℂ) d ∧ 2 ≤ d ∧ g ≠ 0 ∧
        ψ' (X 0) = C (ζ : ℂ) * X 0 ∧
        ψ' (X 1) = C ((ζ : ℂ) ^ m) * X 1 + X 0 ^ m * Polynomial.aeval (X (0 : Fin 2) ^ d) g ∧
        let f : ℂ[X] :=
          Polynomial.C ((ζ : ℂ)⁻¹ ^ m) * Polynomial.X ^ m * g.comp (Polynomial.X ^ d)
        ∀ σ, σ ∈ ψ.isotropySubgroup ↔
          ∃ (α γ : ℂˣ) (p : ℂ[X]),
            conj σ (X 0) = C (α : ℂ) * X 0 ∧
              conj σ (X 1) = C (γ : ℂ) * X 1 + Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) p ∧
              f.comp (Polynomial.C (α : ℂ) * Polynomial.X) = Polynomial.C (γ : ℂ) * f ∧
              p.comp (Polynomial.C (ζ : ℂ) * Polynomial.X) = Polynomial.C ((ζ : ℂ) ^ m) * p) ∨
      (∃ lam₁ lam₂ : ℂ, Complex.exp lam₁ ≠ Complex.exp lam₂ ∧
        ψ' = MvPolynomial.diagAut (expUnit lam₁) (expUnit lam₂) ∧
        ∀ σ, σ ∈ ψ.isotropySubgroup ↔
          (∀ n ∈ (conj σ (X 0)).support,
            Complex.exp lam₁ ^ n 0 * Complex.exp lam₂ ^ n 1 = Complex.exp lam₁) ∧
          (∀ n ∈ (conj σ (X 1)).support,
            Complex.exp lam₁ ^ n 0 * Complex.exp lam₂ ^ n 1 = Complex.exp lam₂)) ∨
      (∃ lam : ℂ, ψ' = MvPolynomial.diagAut (expUnit lam) (expUnit lam) ∧
        ((IsNonResonantScalarAut (expUnit lam) ∧ ∀ σ, σ ∈ ψ.isotropySubgroup ↔
            ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
              conj σ (X 0) = C α * X 0 + C β * X 1 ∧
              conj σ (X 1) = C γ * X 0 + C δ * X 1) ∨
         (∃ d : ℕ, 1 ≤ d ∧ IsPrimitiveRoot (Complex.exp lam) d ∧ ∀ σ, σ ∈ ψ.isotropySubgroup ↔
            (∀ n ∈ (conj σ (X 0)).support, (n 0 + n 1) % d = 1 % d) ∧
              (∀ n ∈ (conj σ (X 1)).support, (n 0 + n 1) % d = 1 % d)))) ∨
      (∃ lam : ℂ, ψ' = jordanAut lam ∧
        ((IsNonResonantScalarAut (expUnit lam) ∧ ∀ σ, σ ∈ ψ.isotropySubgroup ↔
            ∃ (α : ℂˣ) (γ : ℂ),
              conj σ (X 0) = C (α : ℂ) * X 0 + C γ * X 1 ∧ conj σ (X 1) = C (α : ℂ) * X 1) ∨
         (Complex.exp lam = 1 ∧ ∀ σ, σ ∈ ψ.isotropySubgroup ↔
            ∃ (α : ℂˣ) (q : ℂ[X]),
              conj σ (X 0) = C (α : ℂ) * X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q ∧
                conj σ (X 1) = C (α : ℂ) * X 1) ∨
         (∃ d : ℕ, 2 ≤ d ∧ IsPrimitiveRoot (Complex.exp lam) d ∧ ∀ σ, σ ∈ ψ.isotropySubgroup ↔
            ∃ (α : ℂˣ) (r : ℂ[X]),
              conj σ (X 0) = C (α : ℂ) * X 0 +
                X 1 * Polynomial.aeval (R := ℂ) (X (1 : Fin 2) ^ d) r ∧
                conj σ (X 1) = C (α : ℂ) * X 1))) := by
  obtain ⟨φ, hclass⟩ := algEquiv_isLocallyFinite_plane_classification_paper ψ hψ
  have htr : ∀ σ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
      σ ∈ ψ.isotropySubgroup ↔ φ * σ * φ⁻¹ ∈ (φ * ψ * φ⁻¹).isotropySubgroup := fun σ ↦ by
    rw [AlgEquiv.isotropySubgroup_conj]
    simp [show φ⁻¹ * (φ * σ * φ⁻¹) * φ = σ by group]
  rcases hclass with h1 | h2 | h3 | h4r | h4d | h4s | h4j
  · rcases h1 with ⟨f, hψ'⟩
    by_cases hf : f = 0
    · subst hf
      have hone_sh : shearAut (0 : ℂ[X]) = 1 :=
        algEquiv_ext_generators_cls (by simp) (by simp)
      refine ⟨φ, Or.inl ⟨hψ'.trans hone_sh, ?_⟩⟩
      ext σ
      rw [htr σ, hψ', hone_sh, AlgEquiv.mem_isotropySubgroup_iff, mul_one, one_mul]
      exact ⟨fun _ ↦ Subgroup.mem_top _, fun _ ↦ rfl⟩
    · refine ⟨φ, Or.inr (Or.inl ⟨f, hf, hψ', fun σ ↦ ?_⟩)⟩
      rw [htr σ, hψ']
      exact mem_isotropySubgroup_shearAut_iff hf (φ * σ * φ⁻¹)
  · rcases h2 with ⟨b, hψ'⟩
    refine ⟨φ, Or.inr (Or.inr (Or.inl ⟨b, hψ', ?_⟩))⟩
    rcases trichotomy_unit_complex (expUnit b) with hnr | hb1 | ⟨d, hd, hroot⟩
    · refine Or.inl ⟨hnr, fun σ ↦ ?_⟩
      rw [htr σ, hψ']
      exact mem_isotropySubgroup_shiftScaleAut_nonRoot_iff hnr (φ * σ * φ⁻¹)
    · have hb1' : Complex.exp b = 1 := by simpa [coe_expUnit] using hb1
      refine Or.inr (Or.inl ⟨hb1', fun σ ↦ ?_⟩)
      rw [htr σ, hψ']
      exact mem_isotropySubgroup_shiftScaleAut_one_iff hb1' (φ * σ * φ⁻¹)
    · have hroot' : IsPrimitiveRoot (Complex.exp b) d := by simpa [coe_expUnit] using hroot
      refine Or.inr (Or.inr ⟨d, hd, hroot', fun σ ↦ ?_⟩)
      rw [htr σ, hψ']
      exact mem_isotropySubgroup_shiftScaleAut_primitiveRoot_iff hd hroot' (φ * σ * φ⁻¹)
  · rcases h3 with ⟨a, m, ha_nr, hm, hψ'⟩
    have ha_nr' : IsNonResonantScalarAut (expUnit a) :=
      (isNonResonantScalarAut_iff _).mpr fun d hd hpow ↦ by
        apply ha_nr d hd
        simpa [coe_expUnit, ← Complex.exp_nat_mul] using hpow
    refine ⟨φ, Or.inr (Or.inr (Or.inr (Or.inl ⟨a, m, ha_nr', hm, hψ', fun σ ↦ ?_⟩)))⟩
    rw [htr σ, hψ']
    exact mem_isotropySubgroup_powerShearAut_nonRoot_iff ha_nr' m (φ * σ * φ⁻¹)
  · rcases h4r with ⟨ζ, d, m, g, hroot, hd, h0, h1⟩
    by_cases hg : g = 0
    · let lam := Complex.log (ζ : ℂ)
      have hlam : Complex.exp lam = (ζ : ℂ) := Complex.exp_log ζ.ne_zero
      have hψ'_diag :
          φ * ψ * φ⁻¹ = MvPolynomial.diagAut (expUnit lam) (expUnit (lam * (m : ℂ))) := by
        refine algEquiv_ext_generators_cls ?_ ?_
        · rw [h0, MvPolynomial.diagAut_X_zero, coe_expUnit, hlam]
        · rw [h1, hg, map_zero, mul_zero, add_zero, MvPolynomial.diagAut_X_one, coe_expUnit,
            mul_comm lam, Complex.exp_nat_mul, hlam]
      by_cases hsame : Complex.exp lam = Complex.exp (lam * (m : ℂ))
      · have hexp_unit : expUnit (lam * (m : ℂ)) = expUnit lam :=
          Units.ext (by simpa [coe_expUnit] using hsame.symm)
        refine ⟨φ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lam, ?_, ?_⟩))))))⟩
        · rw [hψ'_diag, hexp_unit]
        · refine Or.inr ⟨d, hd, by simpa [hlam] using hroot, fun σ ↦ ?_⟩
          rw [htr σ, hψ'_diag, hexp_unit]
          exact mem_isotropySubgroup_scalarAut_primitiveRoot_iff hd
            (by simpa [hlam] using hroot) (φ * σ * φ⁻¹)
      · refine ⟨φ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lam, lam * (m : ℂ), hsame,
          hψ'_diag, fun σ ↦ ?_⟩)))))⟩
        rw [htr σ, hψ'_diag, mem_isotropySubgroup_diagAut_iff]
        simp only [coe_expUnit]
    · by_cases hd1 : d = 1
      · subst hd1
        have hζ1 : (ζ : ℂ) = 1 := by simpa using hroot.pow_eq_one
        let f : ℂ[X] := Polynomial.X ^ m * g
        have hf0 : f ≠ 0 := mul_ne_zero (pow_ne_zero m Polynomial.X_ne_zero) hg
        have hψ'_sh : φ * ψ * φ⁻¹ = shearAut f := by
          refine algEquiv_ext_generators_cls ?_ ?_
          · rw [h0, hζ1, C_1, one_mul, shearAut_X_zero]
          · rw [h1, hζ1, one_pow, C_1, one_mul, shearAut_X_one]
            simp only [f, map_mul, map_pow, Polynomial.aeval_X, pow_one]
        refine ⟨φ, Or.inr (Or.inl ⟨f, hf0, hψ'_sh, fun σ ↦ ?_⟩)⟩
        rw [htr σ, hψ'_sh]
        exact mem_isotropySubgroup_shearAut_iff hf0 (φ * σ * φ⁻¹)
      · have hd2 : 2 ≤ d := by omega
        have hζ1 : (ζ : ℂ) ≠ 1 := fun heq ↦ by
          have := (hroot.pow_eq_one_iff_dvd 1).mp (by simpa using heq)
          have := Nat.le_of_dvd one_pos this
          omega
        refine ⟨φ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨ζ, d, m, g, hroot, hd2, hg, h0, h1, fun σ ↦ ?_⟩))))⟩
        rw [htr σ]
        have hiso := mem_isotropySubgroup_rootOfUnityShearAut_of_ne_zero_iff hd hroot hg
          (φ * ψ * φ⁻¹) (φ * σ * φ⁻¹) h0 h1
        dsimp only at hiso
        rw [hiso]
        constructor
        · rintro ⟨α, γ, β, p, hσ0, hσ1, hβ, hf_c, hp_c⟩
          have hβ0 : β = 0 := hβ.resolve_left hζ1
          subst hβ0
          exact ⟨α, γ, p, by simpa using hσ0, hσ1, by simpa using hf_c, hp_c⟩
        · rintro ⟨α, γ, p, hσ0, hσ1, hf_c, hp_c⟩
          exact ⟨α, γ, 0, p, by simpa using hσ0, hσ1, Or.inr rfl, by simpa using hf_c, hp_c⟩
  · rcases h4d with ⟨lam₁, lam₂, hexp_ne, hψ'⟩
    refine ⟨φ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lam₁, lam₂, hexp_ne, hψ',
      fun σ ↦ ?_⟩)))))⟩
    rw [htr σ, hψ', mem_isotropySubgroup_diagAut_iff]
    simp only [coe_expUnit]
  · rcases h4s with ⟨lam, hψ'⟩
    refine ⟨φ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lam, hψ', ?_⟩))))))⟩
    rcases trichotomy_unit_complex (expUnit lam) with hnr | h1 | ⟨d, hd, hroot⟩
    · refine Or.inl ⟨hnr, fun σ ↦ ?_⟩
      rw [htr σ, hψ']
      exact mem_isotropySubgroup_scalarAut_nonRoot_iff hnr (φ * σ * φ⁻¹)
    · have h1' : Complex.exp lam = 1 := by simpa [coe_expUnit] using h1
      refine Or.inr ⟨1, le_rfl, (IsPrimitiveRoot.iff_def _ 1).mpr ⟨by simpa using h1',
        fun _ _ ↦ one_dvd _⟩, fun σ ↦ ?_⟩
      rw [htr σ, hψ']
      exact mem_isotropySubgroup_scalarAut_primitiveRoot_iff le_rfl
        ((IsPrimitiveRoot.iff_def _ 1).mpr ⟨by simpa using h1', fun _ _ ↦ one_dvd _⟩) (φ * σ * φ⁻¹)
    · have hroot' : IsPrimitiveRoot (Complex.exp lam) d := by simpa [coe_expUnit] using hroot
      refine Or.inr ⟨d, by omega, hroot', fun σ ↦ ?_⟩
      rw [htr σ, hψ']
      exact mem_isotropySubgroup_scalarAut_primitiveRoot_iff (by omega) hroot' (φ * σ * φ⁻¹)
  · rcases h4j with ⟨lam, hψ'⟩
    refine ⟨φ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lam, hψ', ?_⟩))))))⟩
    rcases trichotomy_unit_complex (expUnit lam) with hnr | h1 | ⟨d, hd, hroot⟩
    · refine Or.inl ⟨hnr, fun σ ↦ ?_⟩
      rw [htr σ, hψ']
      exact mem_isotropySubgroup_jordanAut_nonRoot_iff hnr (φ * σ * φ⁻¹)
    · have h1' : Complex.exp lam = 1 := by simpa [coe_expUnit] using h1
      refine Or.inr (Or.inl ⟨h1', fun σ ↦ ?_⟩)
      rw [htr σ, hψ']
      exact mem_isotropySubgroup_jordanAut_one_iff h1' (φ * σ * φ⁻¹)
    · have hroot' : IsPrimitiveRoot (Complex.exp lam) d := by simpa [coe_expUnit] using hroot
      refine Or.inr (Or.inr ⟨d, hd, hroot', fun σ ↦ ?_⟩)
      rw [htr σ, hψ']
      exact mem_isotropySubgroup_jordanAut_primitiveRoot_iff hd hroot' (φ * σ * φ⁻¹)

/-- **Joint non-vacuity witness** across the non-resonant normal-form branches of
`Theorem \ref{th:IsotropyLFA}` (`1`, `2a`, `3`, `4a`, `4b`, `4c`): verifies on explicit complex
parameters (`f = X^2 + 1`, `b = 1`, `a = 1`, `lam₁ = log 2`, `lam₂ = log 3`, `lam = 1`) that every
standing and non-resonance hypothesis is simultaneously satisfiable and its isotropy group
contains non-identity automorphisms. -/
theorem thIsotropyLFA_nonvacuity_witnesses :
    (Polynomial.X ^ 2 + 1 : ℂ[X]) ≠ 0 ∧
      IsNonResonantScalarAut (expUnit 1) ∧
      IsNonResonantLinearAut (expUnit (Complex.log 2)) (expUnit (Complex.log 3)) ∧
      (shearAut (Polynomial.X ^ 2 + 1 : ℂ[X]) ∈
        (shearAut (Polynomial.X ^ 2 + 1 : ℂ[X])).isotropySubgroup) ∧
      (shiftScaleAut 1 ∈ (shiftScaleAut 1).isotropySubgroup) ∧
      (powerShearAut 1 2 ∈ (powerShearAut 1 2).isotropySubgroup) ∧
      (jordanAut 1 ∈ (jordanAut 1).isotropySubgroup) := by
  have hexp1_nr : IsNonResonantScalarAut (expUnit 1) :=
    (isNonResonantScalarAut_iff _).mpr fun d hd hpow ↦ by
      rw [coe_expUnit, ← Complex.exp_nat_mul, mul_one, ← Complex.ofReal_natCast,
        ← Complex.ofReal_exp] at hpow
      have hr : Real.exp (d : ℝ) = 1 := Complex.ofReal_injective hpow
      have hgt : (1 : ℝ) < Real.exp (d : ℝ) := by
        rw [Real.one_lt_exp_iff]
        exact Nat.cast_pos.mpr (by omega)
      exact ne_of_gt hgt hr
  have hf : (Polynomial.X ^ 2 + 1 : ℂ[X]) ≠ 0 := fun hz ↦ by
    have := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hz
    simp at this
  refine ⟨hf, hexp1_nr, exists_isNonResonantLinearAut_exp_witness.2.2, ?_, ?_, ?_, ?_⟩ <;>
    rw [AlgEquiv.mem_isotropySubgroup_iff]

end GlobalClassification

end Papers.arxiv_2603_23709
