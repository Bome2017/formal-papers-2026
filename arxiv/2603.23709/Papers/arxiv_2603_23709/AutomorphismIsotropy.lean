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
public import Papers.arxiv_2603_23709.DerivationIsotropy
public import Papers.arxiv_2603_23709.LinearDerivationIsotropy
public import Papers.arxiv_2603_23709.ExponentialIsotropy
public import Papers.arxiv_2603_23709.LfaNormalForms
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneAutomorphism
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Repaired Isotropy Groups of Normal-Form Locally Finite Plane Automorphisms

Section 4.2 (`Theorem \ref{th:IsotropyLFA}`, L788–856, sharp per-normal-form isotropy
characterizations; see `LfaIsotropyClassification` for the global conjugated theorem and joint
non-vacuity witnesses) of Luis Cid & Marcelo Veloso,
*On isotropy group of locally finite derivations on $\mathbb{K}[X,Y]$* (`arXiv:2603.23709v1`),
inside `Papers.arxiv_2603_23709`:

- **Case (1) — Shears (`shearAut f`)**:
  - `isotropySubgroup_shearAut_zero` (`f = 0`) and `mem_isotropySubgroup_shearAut_iff` (`f ≠ 0`).
- **Case (2) — Shift-scaling (`shiftScaleAut b`)**:
  - Universal characterization `mem_isotropySubgroup_shiftScaleAut_iff` and exact subcases:
    `mem_isotropySubgroup_shiftScaleAut_nonRoot_iff`,
    `mem_isotropySubgroup_shiftScaleAut_primitiveRoot_iff` (`2 ≤ d`), and
    `mem_isotropySubgroup_shiftScaleAut_one_iff` (`Complex.exp b = 1`).
- **Case (3) — Power shears (`powerShearAut a m`) & root-of-unity resonant shears**:
  - `mem_isotropySubgroup_powerShearAut_iff`, `mem_isotropySubgroup_powerShearAut_nonRoot_iff`,
    and `mem_isotropySubgroup_rootOfUnityShearAut_of_ne_zero_iff`.
- **Case (4) — Linear automorphisms (`diagAut`, scalar, `jordanAut`)**:
  - `(4a)`: `mem_isotropySubgroup_diagAut_iff`, `mem_isotropySubgroup_diagAut_nonresonant_iff`,
    and non-vacuity witness `exists_isNonResonantLinearAut_exp_witness` (`log 2, log 3`).
  - `(4b)`: `mem_isotropySubgroup_scalarAut_nonRoot_iff` and
    `mem_isotropySubgroup_scalarAut_primitiveRoot_iff`.
  - `(4c)`: `mem_isotropySubgroup_jordanAut_iff`, `mem_isotropySubgroup_jordanAut_nonRoot_iff`,
    `mem_isotropySubgroup_jordanAut_primitiveRoot_iff`, and
    `mem_isotropySubgroup_jordanAut_one_iff`.

## Main declarations

- `Papers.arxiv_2603_23709.isotropySubgroup_shearAut_zero`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_shearAut_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_shiftScaleAut_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_shiftScaleAut_nonRoot_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_shiftScaleAut_primitiveRoot_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_shiftScaleAut_one_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_powerShearAut_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_powerShearAut_nonRoot_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_rootOfUnityShearAut_of_ne_zero_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_diagAut_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_diagAut_nonresonant_iff`
- `Papers.arxiv_2603_23709.exists_isNonResonantLinearAut_exp_witness`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_scalarAut_nonRoot_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_scalarAut_primitiveRoot_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_jordanAut_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_jordanAut_nonRoot_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_jordanAut_primitiveRoot_iff`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_jordanAut_one_iff`

## Formalization Notes

- Literal disproofs for `Theorem \ref{th:IsotropyLFA}` are in
  `Papers.arxiv_2603_23709.AutomorphismIsotropyErrata`; this module establishes the sharp
  repaired characterizations for each normal form, assembled globally in
  `Papers.arxiv_2603_23709.LfaIsotropyClassification`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2603_23709

open MvPolynomial

section Helpers

private lemma algEquiv_ext_generators_iso {K : Type*} [CommSemiring K]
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

private lemma algEquiv_C_complex_iso (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (r : ℂ) :
    ρ (C r) = C r := by
  rw [← algebraMap_eq, ρ.commutes, algebraMap_eq]

private lemma commute_of_generators_iso
    (S U : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (h0 : S (U (X 0)) = U (S (X 0))) (h1 : S (U (X 1)) = U (S (X 1))) :
    Commute S U :=
  algEquiv_ext_generators_iso h0 h1

private lemma mem_isotropySubgroup_iff_mem_lfParts
    {ψ S U ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ}
    (hψ : ψ.IsLocallyFinite) (hmul : S * U = ψ)
    (hS : S.IsSemisimple) (hU : U.IsUnipotent) (hSU : Commute S U) :
    ρ ∈ ψ.isotropySubgroup ↔ ρ ∈ S.isotropySubgroup ∧ ρ ∈ U.isotropySubgroup := by
  have hparts := AlgEquiv.eq_lfSemisimplePart_and_lfUnipotentPart_of_isSemisimple hψ hmul hS hU hSU
  constructor
  · intro hρ
    refine ⟨?_, ?_⟩
    · rw [hparts.1]
      exact AlgEquiv.isotropySubgroup_le_isotropySubgroup_lfSemisimplePart ψ hψ hρ
    · rw [hparts.2]
      exact AlgEquiv.isotropySubgroup_le_isotropySubgroup_lfUnipotentPart ψ hψ hρ
  · rintro ⟨hρS, hρU⟩
    rw [AlgEquiv.mem_isotropySubgroup_iff] at hρS hρU ⊢
    rw [← hmul]
    calc ρ * (S * U) = (ρ * S) * U := (mul_assoc _ _ _).symm
      _ = (S * ρ) * U := by rw [hρS]
      _ = S * (ρ * U) := mul_assoc _ _ _
      _ = S * (U * ρ) := by rw [hρU]
      _ = S * U * ρ := (mul_assoc _ _ _).symm

private lemma mem_isotropySubgroup_iff_of_lfParts
    {ψ S U ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ}
    (hLF : ψ.IsLocallyFinite)
    (hparts : ψ.lfSemisimplePart hLF = S ∧ ψ.lfUnipotentPart hLF = U ∧ Commute S U)
    (hmul : S * U = ψ) (hS : S.IsSemisimple) :
    ρ ∈ ψ.isotropySubgroup ↔ ρ ∈ S.isotropySubgroup ∧ ρ ∈ U.isotropySubgroup := by
  have hU : U.IsUnipotent := by
    rw [← hparts.2.1]
    exact AlgEquiv.isUnipotent_lfUnipotentPart _ hLF
  exact mem_isotropySubgroup_iff_mem_lfParts hLF hmul hS hU hparts.2.2

private lemma diagAut_apply_monomial (μ₁ μ₂ : ℂˣ) (d : Fin 2 →₀ ℕ) (r : ℂ) :
    MvPolynomial.diagAut μ₁ μ₂ (monomial d r) =
      monomial d ((μ₁ : ℂ) ^ d 0 * (μ₂ : ℂ) ^ d 1 * r) := by
  have hmon : monomial d r = C r * X (0 : Fin 2) ^ d 0 * X 1 ^ d 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; ring
  rw [hmon, map_mul, map_mul, map_pow, map_pow, algEquiv_C_complex_iso,
    MvPolynomial.diagAut_X_zero, MvPolynomial.diagAut_X_one, mul_pow, mul_pow, ← C_pow, ← C_pow]
  have hmon' : monomial d ((μ₁ : ℂ) ^ d 0 * (μ₂ : ℂ) ^ d 1 * r) =
      C ((μ₁ : ℂ) ^ d 0 * (μ₂ : ℂ) ^ d 1 * r) * X (0 : Fin 2) ^ d 0 * X 1 ^ d 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; ring
  rw [hmon', C_mul, C_mul]
  ring

private lemma diagAut_coeff (μ₁ μ₂ : ℂˣ) (p : MvPolynomial (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.diagAut μ₁ μ₂ p).coeff d = (μ₁ : ℂ) ^ d 0 * (μ₂ : ℂ) ^ d 1 * p.coeff d := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
  simp only [diagAut_apply_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · rw [notMem_support_iff.mp hd, mul_zero]

private lemma aeval_X_zero_injective_iso :
    Function.Injective
      (Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)) := by
  intro p q hpq
  have hbv := congrArg (bivarEquiv ℂ) hpq
  rw [bivarEquiv_aeval_X_zero, bivarEquiv_aeval_X_zero] at hbv
  exact Polynomial.C_injective hbv

private lemma X_pow_comp_poly (r : ℂ[X]) (n : ℕ) :
    (Polynomial.X ^ n).comp r = r ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Polynomial.mul_comp, Polynomial.X_comp, ih, pow_succ]

private lemma coeff_comp_C_mul_X (q : ℂ[X]) (c : ℂ) (k : ℕ) :
    (q.comp (Polynomial.C c * Polynomial.X)).coeff k = q.coeff k * c ^ k := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      X_pow_comp_poly, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma comp_C_mul_X_eq_iff_coeff (q : ℂ[X]) (c d : ℂ) :
    q.comp (Polynomial.C c * Polynomial.X) = Polynomial.C d * q ↔
      ∀ k : ℕ, q.coeff k * c ^ k = d * q.coeff k := by
  rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul]

private lemma comp_C_mul_X_eq_of_isPrimitiveRoot {ζ : ℂ} {d : ℕ} (hd : 1 ≤ d)
    (hζ : IsPrimitiveRoot ζ d) (q : ℂ[X]) :
    q.comp (Polynomial.C ζ * Polynomial.X) = q ↔ ∃ r : ℂ[X], q = r.comp (Polynomial.X ^ d) := by
  constructor
  · intro hq
    have hcoeff := (comp_C_mul_X_eq_iff_coeff q ζ 1).mp (by simpa using hq)
    have hdvd : ∀ k : ℕ, q.coeff k ≠ 0 → d ∣ k := fun k hk ↦ by
      have hk1 : ζ ^ k = 1 :=
        mul_left_cancel₀ (mul_ne_zero one_ne_zero hk) (by simpa [mul_comm] using hcoeff k)
      exact (hζ.pow_eq_one_iff_dvd k).mp hk1
    let r : ℂ[X] :=
      ∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff (d * j)) * Polynomial.X ^ j
    refine ⟨r, AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)⟩
    have hr_comp : r.comp (Polynomial.X ^ d) =
        ∑ j ∈ Finset.range (q.natDegree + 1),
          Polynomial.C (q.coeff (d * j)) * Polynomial.X ^ (d * j) := by
      simp only [r, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, X_pow_comp_poly,
        ← pow_mul, mul_comm d]
    rw [hr_comp, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hdk : d ∣ k
    · obtain ⟨j, rfl⟩ := hdk
      by_cases hj : j < q.natDegree + 1
      · have hsum_eq : ∑ x ∈ Finset.range (q.natDegree + 1),
            (if d * j = d * x then q.coeff (d * x) else 0) =
            ∑ x ∈ Finset.range (q.natDegree + 1), (if x = j then q.coeff (d * x) else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have heq : (d * j = d * x) ↔ (x = j) := by
            constructor
            · intro h; exact (Nat.mul_left_cancel (by omega) h).symm
            · intro h; subst h; rfl
          simp only [heq]
        rw [hsum_eq, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · exact absurd (Finset.mem_range.mpr hj) hmem
      · have hgt : q.natDegree < d * j := by nlinarith
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        symm
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        split_ifs with heq
        · have hx_lt : x < q.natDegree + 1 := Finset.mem_range.mp hx
          have hxj : j = x := Nat.mul_left_cancel (by omega) heq
          omega
        · rfl
    · have hq0 : q.coeff k = 0 := by
        by_contra hne
        exact hdk (hdvd k hne)
      rw [hq0]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with heq
      · exact absurd ⟨x, heq⟩ hdk
      · rfl
  · rintro ⟨r, rfl⟩
    rw [Polynomial.comp_assoc, X_pow_comp_poly, mul_pow, ← Polynomial.C_pow, hζ.pow_eq_one,
      Polynomial.C_1, one_mul]

private lemma comp_C_mul_X_eq_mul_of_isPrimitiveRoot {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d)
    (hζ : IsPrimitiveRoot ζ d) (q : ℂ[X]) :
    q.comp (Polynomial.C ζ * Polynomial.X) = Polynomial.C ζ * q ↔
      ∃ r : ℂ[X], q = Polynomial.X * r.comp (Polynomial.X ^ d) := by
  constructor
  · intro hq
    have hcoeff := (comp_C_mul_X_eq_iff_coeff q ζ ζ).mp hq
    have hq0 : q.coeff 0 = 0 := by
      have h0 := hcoeff 0
      rw [pow_zero, mul_one] at h0
      by_contra hne
      have hζ1 : ζ = 1 := by
        have hmul : (1 - ζ) * q.coeff 0 = 0 := by linear_combination h0
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)).symm
      have hd1 : d ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp (by simpa using hζ1)
      have := Nat.le_of_dvd one_pos hd1
      omega
    have hx_dvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr hq0
    obtain ⟨s, hs⟩ := hx_dvd
    have hs_comp : s.comp (Polynomial.C ζ * Polynomial.X) = s := by
      have hmul : (Polynomial.C ζ * Polynomial.X) * s.comp (Polynomial.C ζ * Polynomial.X) =
          (Polynomial.C ζ * Polynomial.X) * s := by
        calc (Polynomial.C ζ * Polynomial.X) * s.comp (Polynomial.C ζ * Polynomial.X)
            = q.comp (Polynomial.C ζ * Polynomial.X) := by
                rw [hs, Polynomial.mul_comp, Polynomial.X_comp]
          _ = Polynomial.C ζ * q := hq
          _ = (Polynomial.C ζ * Polynomial.X) * s := by rw [hs]; ring
      exact mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr (hζ.ne_zero (by omega)))
        Polynomial.X_ne_zero) hmul
    obtain ⟨r, hr⟩ := (comp_C_mul_X_eq_of_isPrimitiveRoot (by omega : 1 ≤ d) hζ s).mp hs_comp
    exact ⟨r, by rw [hs, hr]⟩
  · rintro ⟨r, rfl⟩
    rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc, X_pow_comp_poly, mul_pow,
      ← Polynomial.C_pow, hζ.pow_eq_one, Polynomial.C_1, one_mul, mul_assoc]

private lemma comp_C_mul_X_eq_C_mul_of_nonRoot {μ : ℂˣ} (hμ : IsNonResonantScalarAut μ)
    (m : ℕ) {p : ℂ[X]}
    (hp : p.comp (Polynomial.C (μ : ℂ) * Polynomial.X) = Polynomial.C ((μ : ℂ) ^ m) * p) :
    p = Polynomial.C (p.coeff m) * Polynomial.X ^ m := by
  rw [isNonResonantScalarAut_iff] at hμ
  have hcoeff := (comp_C_mul_X_eq_iff_coeff p (μ : ℂ) ((μ : ℂ) ^ m)).mp hp
  ext k
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · subst hk; rfl
  · by_contra hne
    have hk_eq := hcoeff k
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hpow : (μ : ℂ) ^ (m - k) = 1 := by
        have hmul : (μ : ℂ) ^ k * p.coeff k = (μ : ℂ) ^ (m - k) * ((μ : ℂ) ^ k * p.coeff k) := by
          calc (μ : ℂ) ^ k * p.coeff k = (μ : ℂ) ^ m * p.coeff k := by rw [mul_comm, hk_eq]
            _ = (μ : ℂ) ^ (m - k + k) * p.coeff k := by rw [Nat.sub_add_cancel hlt.le]
            _ = (μ : ℂ) ^ (m - k) * ((μ : ℂ) ^ k * p.coeff k) := by rw [pow_add, mul_assoc]
        exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero k μ.ne_zero) hne)
          (hmul.symm.trans (one_mul _).symm)
      exact hμ (m - k) (by omega) hpow
    · have hpow : (μ : ℂ) ^ (k - m) = 1 := by
        have hmul : (μ : ℂ) ^ (k - m) * ((μ : ℂ) ^ m * p.coeff k) = (μ : ℂ) ^ m * p.coeff k := by
          calc (μ : ℂ) ^ (k - m) * ((μ : ℂ) ^ m * p.coeff k)
              = (μ : ℂ) ^ (k - m + m) * p.coeff k := by rw [pow_add, mul_assoc]
            _ = (μ : ℂ) ^ k * p.coeff k := by rw [Nat.sub_add_cancel hgt.le]
            _ = (μ : ℂ) ^ m * p.coeff k := by rw [mul_comm, hk_eq]
        exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero m μ.ne_zero) hne)
          (hmul.trans (one_mul _).symm)
      exact hμ (k - m) (by omega) hpow

private lemma det_ne_zero_of_linear_aut
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) {α β γ δ : ℂ}
    (h0 : ρ (X 0) = C α * X 0 + C β * X 1) (h1 : ρ (X 1) = C γ * X 0 + C δ * X 1) :
    α * δ - β * γ ≠ 0 := by
  obtain ⟨u, hu0, hJ⟩ := MvPolynomial.PlaneAutomorphism.exists_jacobian_eq_C_ne_zero ρ
  have hJ_eval : MvPolynomial.PlaneAutomorphism.jacobian (ρ (X 0)) (ρ (X 1)) =
      C (α * δ - β * γ) := by
    change pderiv (0 : Fin 2) (ρ (X 0)) * pderiv (1 : Fin 2) (ρ (X 1)) -
        pderiv (1 : Fin 2) (ρ (X 0)) * pderiv (0 : Fin 2) (ρ (X 1)) = _
    rw [h0, h1]
    simp [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_sub, C_mul]
  rw [hJ_eval] at hJ
  intro hdet
  rw [hdet, C_0] at hJ
  exact hu0 (MvPolynomial.C_injective (Fin 2) ℂ (hJ.symm.trans C_0.symm))

private lemma diagAut_aeval_X_zero (μ₁ μ₂ : ℂˣ) (p : ℂ[X]) :
    MvPolynomial.diagAut μ₁ μ₂ (Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) p) =
      Polynomial.aeval (R := ℂ) (X (0 : Fin 2))
        (p.comp (Polynomial.C (μ₁ : ℂ) * Polynomial.X)) := by
  rw [← AlgEquiv.coe_toAlgHom (MvPolynomial.diagAut μ₁ μ₂), ← Polynomial.aeval_algHom_apply,
    AlgEquiv.coe_toAlgHom, MvPolynomial.diagAut_X_zero, Polynomial.aeval_comp]
  simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]

private lemma diagAut_aeval_X_one (μ₁ μ₂ : ℂˣ) (q : ℂ[X]) :
    MvPolynomial.diagAut μ₁ μ₂ (Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q) =
      Polynomial.aeval (R := ℂ) (X (1 : Fin 2))
        (q.comp (Polynomial.C (μ₂ : ℂ) * Polynomial.X)) := by
  rw [← AlgEquiv.coe_toAlgHom (MvPolynomial.diagAut μ₁ μ₂), ← Polynomial.aeval_algHom_apply,
    AlgEquiv.coe_toAlgHom, MvPolynomial.diagAut_X_one, Polynomial.aeval_comp]
  simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]

private lemma mem_isotropySubgroup_diagAut_upperTri_iff (μ₁ μ₂ : ℂˣ)
    {ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ}
    {α γ : ℂˣ} {β : ℂ} {p : ℂ[X]}
    (h0 : ρ (X 0) = C (α : ℂ) * X 0 + C β)
    (h1 : ρ (X 1) = C (γ : ℂ) * X 1 + Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) p) :
    ρ ∈ (MvPolynomial.diagAut μ₁ μ₂).isotropySubgroup ↔
      ((μ₁ : ℂ) = 1 ∨ β = 0) ∧
        p.comp (Polynomial.C (μ₁ : ℂ) * Polynomial.X) = Polynomial.C (μ₂ : ℂ) * p := by
  constructor
  · intro hρS
    rw [AlgEquiv.mem_isotropySubgroup_iff] at hρS
    have hS0 : ρ (MvPolynomial.diagAut μ₁ μ₂ (X 0)) = MvPolynomial.diagAut μ₁ μ₂ (ρ (X 0)) :=
      congrArg (fun τ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ ↦ τ (X 0)) hρS
    have hS1 : ρ (MvPolynomial.diagAut μ₁ μ₂ (X 1)) = MvPolynomial.diagAut μ₁ μ₂ (ρ (X 1)) :=
      congrArg (fun τ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ ↦ τ (X 1)) hρS
    have hβ : (μ₁ : ℂ) = 1 ∨ β = 0 := by
      by_cases hμ1 : (μ₁ : ℂ) = 1
      · exact Or.inl hμ1
      · right
        rw [MvPolynomial.diagAut_X_zero, map_mul, algEquiv_C_complex_iso, h0, map_add, map_mul,
          algEquiv_C_complex_iso, algEquiv_C_complex_iso, MvPolynomial.diagAut_X_zero] at hS0
        have hev := congrArg (MvPolynomial.eval ![(0 : ℂ), 0]) hS0
        simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, mul_zero, zero_add] at hev
        exact (mul_eq_zero.mp (by linear_combination hev : ((μ₁ : ℂ) - 1) * β = 0)).resolve_left
          (sub_ne_zero.mpr hμ1)
    refine ⟨hβ, ?_⟩
    rw [MvPolynomial.diagAut_X_one, map_mul, algEquiv_C_complex_iso, h1, map_add, map_mul,
      algEquiv_C_complex_iso, MvPolynomial.diagAut_X_one, diagAut_aeval_X_zero] at hS1
    have hmul_p : Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
        (p.comp (Polynomial.C (μ₁ : ℂ) * Polynomial.X)) =
        Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) (Polynomial.C (μ₂ : ℂ) * p) := by
      rw [map_mul, Polynomial.aeval_C, algebraMap_eq]
      linear_combination -hS1
    exact aeval_X_zero_injective_iso hmul_p
  · rintro ⟨hβ, hp_comp⟩
    rw [AlgEquiv.mem_isotropySubgroup_iff]
    refine algEquiv_ext_generators_iso ?_ ?_
    · change ρ (MvPolynomial.diagAut μ₁ μ₂ (X 0)) = MvPolynomial.diagAut μ₁ μ₂ (ρ (X 0))
      rw [MvPolynomial.diagAut_X_zero, map_mul, algEquiv_C_complex_iso, h0, map_add, map_mul,
        algEquiv_C_complex_iso, algEquiv_C_complex_iso, MvPolynomial.diagAut_X_zero]
      rcases hβ with hμ1 | rfl
      · rw [hμ1, C_1, one_mul, one_mul]
      · rw [C_0, add_zero, add_zero]
        ring
    · change ρ (MvPolynomial.diagAut μ₁ μ₂ (X 1)) = MvPolynomial.diagAut μ₁ μ₂ (ρ (X 1))
      rw [MvPolynomial.diagAut_X_one, map_mul, algEquiv_C_complex_iso, h1, map_add, map_mul,
        algEquiv_C_complex_iso, MvPolynomial.diagAut_X_one, diagAut_aeval_X_zero, hp_comp,
        map_mul, Polynomial.aeval_C, algebraMap_eq]
      ring

private lemma mem_isotropySubgroup_diagAut_lowerTri_iff (μ₁ μ₂ : ℂˣ)
    {ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ}
    {α γ : ℂˣ} {δ : ℂ} {q : ℂ[X]}
    (h0 : ρ (X 0) = C (α : ℂ) * X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q)
    (h1 : ρ (X 1) = C (γ : ℂ) * X 1 + C δ) :
    ρ ∈ (MvPolynomial.diagAut μ₁ μ₂).isotropySubgroup ↔
      ((μ₂ : ℂ) = 1 ∨ δ = 0) ∧
        q.comp (Polynomial.C (μ₂ : ℂ) * Polynomial.X) = Polynomial.C (μ₁ : ℂ) * q := by
  constructor
  · intro hρS
    rw [AlgEquiv.mem_isotropySubgroup_iff] at hρS
    have hS0 : ρ (MvPolynomial.diagAut μ₁ μ₂ (X 0)) = MvPolynomial.diagAut μ₁ μ₂ (ρ (X 0)) :=
      congrArg (fun τ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ ↦ τ (X 0)) hρS
    have hS1 : ρ (MvPolynomial.diagAut μ₁ μ₂ (X 1)) = MvPolynomial.diagAut μ₁ μ₂ (ρ (X 1)) :=
      congrArg (fun τ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ ↦ τ (X 1)) hρS
    have hδ : (μ₂ : ℂ) = 1 ∨ δ = 0 := by
      by_cases hμ2 : (μ₂ : ℂ) = 1
      · exact Or.inl hμ2
      · right
        rw [MvPolynomial.diagAut_X_one, map_mul, algEquiv_C_complex_iso, h1, map_add, map_mul,
          algEquiv_C_complex_iso, algEquiv_C_complex_iso, MvPolynomial.diagAut_X_one] at hS1
        have hev := congrArg (MvPolynomial.eval ![(0 : ℂ), 0]) hS1
        simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add] at hev
        exact (mul_eq_zero.mp (by linear_combination hev : ((μ₂ : ℂ) - 1) * δ = 0)).resolve_left
          (sub_ne_zero.mpr hμ2)
    refine ⟨hδ, ?_⟩
    rw [MvPolynomial.diagAut_X_zero, map_mul, algEquiv_C_complex_iso, h0, map_add, map_mul,
      algEquiv_C_complex_iso, MvPolynomial.diagAut_X_zero, diagAut_aeval_X_one] at hS0
    have hq_mv : Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ)
        (q.comp (Polynomial.C (μ₂ : ℂ) * Polynomial.X)) =
        Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) (Polynomial.C (μ₁ : ℂ) * q) := by
      rw [map_mul, Polynomial.aeval_C, algebraMap_eq]
      linear_combination -hS0
    exact MvPolynomial.PlaneAutomorphism.aeval_X_one_injective hq_mv
  · rintro ⟨hδ, hcomp⟩
    rw [AlgEquiv.mem_isotropySubgroup_iff]
    refine algEquiv_ext_generators_iso ?_ ?_
    · change ρ (MvPolynomial.diagAut μ₁ μ₂ (X 0)) = MvPolynomial.diagAut μ₁ μ₂ (ρ (X 0))
      rw [MvPolynomial.diagAut_X_zero, map_mul, algEquiv_C_complex_iso, h0, map_add, map_mul,
        algEquiv_C_complex_iso, MvPolynomial.diagAut_X_zero, diagAut_aeval_X_one, hcomp, map_mul,
        Polynomial.aeval_C, algebraMap_eq]
      ring
    · change ρ (MvPolynomial.diagAut μ₁ μ₂ (X 1)) = MvPolynomial.diagAut μ₁ μ₂ (ρ (X 1))
      rw [MvPolynomial.diagAut_X_one, map_mul, algEquiv_C_complex_iso, h1, map_add, map_mul,
        algEquiv_C_complex_iso, algEquiv_C_complex_iso, MvPolynomial.diagAut_X_one]
      rcases hδ with hμ2 | rfl
      · rw [hμ2, C_1, one_mul, one_mul]
      · rw [C_0, add_zero, add_zero]
        ring

end Helpers

/-! ### 1. Case (1): Triangular shears `shearAut f` (`Theorem \ref{th:IsotropyLFA}`(1)) -/

section Case1

/-- When `f = 0`, `shearAut 0 = 1`, so `(shearAut 0).isotropySubgroup = ⊤`. -/
theorem isotropySubgroup_shearAut_zero :
    (shearAut (0 : ℂ[X])).isotropySubgroup = ⊤ := by
  have hone : shearAut (0 : ℂ[X]) = 1 :=
    algEquiv_ext_generators_iso (by simp) (by simp)
  ext ρ
  simp [hone, AlgEquiv.mem_isotropySubgroup_iff]

/-- **Repaired `Theorem \ref{th:IsotropyLFA}`(1)**: for every nonzero `f : ℂ[X]`,
`Aut(ℂ[X_0, X_1])_{shearAut f} = { (α X_0 + β, γ X_1 + p(X_0)) | f(α X_0 + β) = γ f(X_0) }`. -/
theorem mem_isotropySubgroup_shearAut_iff {f : ℂ[X]} (hf : f ≠ 0)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (shearAut f).isotropySubgroup ↔
      ∃ (α γ : ℂˣ) (β : ℂ) (p : ℂ[X]),
        ρ (X 0) = C (α : ℂ) * X 0 + C β ∧
          ρ (X 1) = C (γ : ℂ) * X 1 + Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) p ∧
          f.comp (Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C β) =
            Polynomial.C (γ : ℂ) * f := by
  let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f •
      MvPolynomial.pderiv (1 : Fin 2)
  have hln : D.IsLocallyNilpotent := isLocallyNilpotent_shearDeriv f
  have hD_exp : D.exp hln.isLocallyFinite = shearAut f := shearAut_eq_exp f hln.isLocallyFinite
  have heq : D.isotropySubgroup = (shearAut f).isotropySubgroup := by
    rw [← hD_exp]
    exact isotropySubgroup_exp_eq_of_isLocallyNilpotent_paper D hln
  rw [← heq]
  exact mem_isotropySubgroup_shearDeriv_iff hf ρ

end Case1

/-! ### 2. Case (2): Shift-scaling automorphisms `shiftScaleAut b` -/

section Case2

private lemma mem_isotropySubgroup_swap_shearAut_one_iff
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    let sw := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1
    let U := sw * shearAut (1 : ℂ[X]) * sw⁻¹
    ρ ∈ U.isotropySubgroup ↔
      ∃ (γ : ℂˣ) (δ : ℂ) (q : ℂ[X]),
        ρ (X 0) = X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q ∧
          ρ (X 1) = C (γ : ℂ) * X 1 + C δ := by
  intro sw U
  rw [show U = sw * shearAut (1 : ℂ[X]) * sw⁻¹ from rfl, AlgEquiv.isotropySubgroup_conj]
  have hsh := mem_isotropySubgroup_shearAut_iff (f := (1 : ℂ[X])) one_ne_zero (sw⁻¹ * ρ * sw)
  rw [hsh]
  have hsw_inv : ∀ x, sw (sw⁻¹ x) = x := fun x ↦ by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  constructor
  · rintro ⟨γ, c, δ, q, h0, h1, hcomp⟩
    have hc1 : (c : ℂ) = 1 := by
      have h := congrArg (fun r : ℂ[X] ↦ r.coeff 0) hcomp
      simpa using h.symm
    refine ⟨γ, δ, q, ?_, ?_⟩
    · have h1' := congrArg sw h1
      change sw (sw⁻¹ (ρ (sw (X 1)))) = _ at h1'
      rw [hsw_inv, MvPolynomial.swapAut_X_right, map_add, map_mul, algEquiv_C_complex_iso, hc1,
        C_1, one_mul, MvPolynomial.swapAut_X_right, ← AlgEquiv.coe_toAlgHom sw,
        ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.swapAut_X_left] at h1'
      exact h1'
    · have h0' := congrArg sw h0
      change sw (sw⁻¹ (ρ (sw (X 0)))) = _ at h0'
      rw [hsw_inv, MvPolynomial.swapAut_X_left, map_add, map_mul, algEquiv_C_complex_iso,
        algEquiv_C_complex_iso, MvPolynomial.swapAut_X_left] at h0'
      exact h0'
  · rintro ⟨γ, δ, q, h0, h1⟩
    refine ⟨γ, 1, δ, q, ?_, ?_, by simp⟩
    · change sw⁻¹ (ρ (sw (X 0))) = _
      rw [MvPolynomial.swapAut_X_left, h1, map_add, map_mul, algEquiv_C_complex_iso,
        algEquiv_C_complex_iso, show sw⁻¹ = sw from MvPolynomial.swapAut_symm _ _,
        MvPolynomial.swapAut_X_right]
    · change sw⁻¹ (ρ (sw (X 1))) = _
      rw [MvPolynomial.swapAut_X_right, h0, map_add, Units.val_one, C_1, one_mul,
        ← AlgEquiv.coe_toAlgHom sw⁻¹, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom,
        show sw⁻¹ = sw from MvPolynomial.swapAut_symm _ _, MvPolynomial.swapAut_X_left,
        MvPolynomial.swapAut_X_right]

/-- **Universal `Theorem \ref{th:IsotropyLFA}`(2)** for all `b : ℂ`:
`ρ ∈ (shiftScaleAut b).isotropySubgroup` if and only if
`ρ(X_0) = X_0 + q(X_1)` and `ρ(X_1) = γ X_1 + δ` with `exp(b) = 1`, or `δ = 0` and
`q(exp(b) X) = q(X)`. -/
theorem mem_isotropySubgroup_shiftScaleAut_iff (b : ℂ)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (shiftScaleAut b).isotropySubgroup ↔
      ∃ (γ : ℂˣ) (δ : ℂ) (q : ℂ[X]),
        ρ (X 0) = X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q ∧
          ρ (X 1) = C (γ : ℂ) * X 1 + C δ ∧
          (Complex.exp b = 1 ∨
            (δ = 0 ∧ q.comp (Polynomial.C (Complex.exp b) * Polynomial.X) = q)) := by
  let S := MvPolynomial.diagAut (1 : ℂˣ) (expUnit b)
  let sw := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1
  let U := sw * shearAut (1 : ℂ[X]) * sw⁻¹
  obtain ⟨hLF, hparts⟩ := shiftScaleAut_lfParts b
  have hsw : (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)⁻¹ = MvPolynomial.swapAut 0 1 :=
    MvPolynomial.swapAut_symm _ _
  have hmul : S * U = shiftScaleAut b := by
    dsimp only [S, sw, U]
    rw [shiftScaleAut_def, hsw]
  rw [mem_isotropySubgroup_iff_of_lfParts hLF (hparts hLF) hmul (isSemisimple_diagAut _ _)]
  have hU_iff := mem_isotropySubgroup_swap_shearAut_one_iff ρ
  dsimp only at hU_iff
  rw [hU_iff]
  constructor
  · rintro ⟨hρS, γ, δ, q, h0, h1⟩
    have h0' : ρ (X 0) = C ((1 : ℂˣ) : ℂ) * X 0 +
        Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q := by
      simpa using h0
    have hS_iff :=
      (mem_isotropySubgroup_diagAut_lowerTri_iff (1 : ℂˣ) (expUnit b) h0' h1).mp hρS
    simp only [coe_expUnit, Units.val_one, Polynomial.C_1, one_mul] at hS_iff
    refine ⟨γ, δ, q, h0, h1, ?_⟩
    by_cases hb : Complex.exp b = 1
    · exact Or.inl hb
    · exact Or.inr ⟨hS_iff.1.resolve_left hb, hS_iff.2⟩
  · rintro ⟨γ, δ, q, h0, h1, hb_or⟩
    have h0' : ρ (X 0) = C ((1 : ℂˣ) : ℂ) * X 0 +
        Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q := by
      simpa using h0
    refine ⟨(mem_isotropySubgroup_diagAut_lowerTri_iff (1 : ℂˣ) (expUnit b) h0' h1).mpr ?_,
      γ, δ, q, h0, h1⟩
    simp only [coe_expUnit, Units.val_one, Polynomial.C_1, one_mul]
    rcases hb_or with hb | ⟨rfl, hcomp⟩
    · simp [hb]
    · exact ⟨Or.inr rfl, hcomp⟩

/-- **Repaired `Theorem \ref{th:IsotropyLFA}`(2a) (non-root-of-unity)**:
when `IsNonResonantScalarAut (expUnit b)`,
`Aut(ℂ[X_0, X_1])_{shiftScaleAut b} = { (X_0 + α, γ X_1) | α ∈ ℂ, γ ∈ ℂˣ }`. -/
theorem mem_isotropySubgroup_shiftScaleAut_nonRoot_iff {b : ℂ}
    (hb : IsNonResonantScalarAut (expUnit b))
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (shiftScaleAut b).isotropySubgroup ↔
      ∃ (α : ℂ) (γ : ℂˣ), ρ (X 0) = X 0 + C α ∧ ρ (X 1) = C (γ : ℂ) * X 1 := by
  rw [mem_isotropySubgroup_shiftScaleAut_iff]
  have hb1 : Complex.exp b ≠ 1 := by
    simpa [coe_expUnit] using (isNonResonantScalarAut_iff _).mp hb 1 le_rfl
  constructor
  · rintro ⟨γ, δ, q, h0, h1, hb_eq | ⟨rfl, hcomp⟩⟩
    · exact absurd hb_eq hb1
    · have hq : q = Polynomial.C (q.coeff 0) := by
        simpa using comp_C_mul_X_eq_C_mul_of_nonRoot hb 0 (by simpa using hcomp)
      rw [hq] at h0
      refine ⟨q.coeff 0, γ, ?_, by simpa using h1⟩
      rw [h0, Polynomial.aeval_C, algebraMap_eq]
  · rintro ⟨α, γ, h0, h1⟩
    refine ⟨γ, 0, Polynomial.C α, ?_, ?_, Or.inr ⟨rfl, by simp⟩⟩
    · simpa using h0
    · simpa using h1

/-- **Repaired `Theorem \ref{th:IsotropyLFA}`(2b) (primitive `d`-th root of unity, `d ≥ 2`)**:
`Aut(ℂ[X_0, X_1])_{shiftScaleAut b} = { (X_0 + r(X_1^d), γ X_1) | r ∈ ℂ[X], γ ∈ ℂˣ }`. -/
theorem mem_isotropySubgroup_shiftScaleAut_primitiveRoot_iff {b : ℂ} {d : ℕ} (hd : 2 ≤ d)
    (hroot : IsPrimitiveRoot (Complex.exp b) d)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (shiftScaleAut b).isotropySubgroup ↔
      ∃ (γ : ℂˣ) (r : ℂ[X]),
        ρ (X 0) = X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2) ^ d) r ∧
          ρ (X 1) = C (γ : ℂ) * X 1 := by
  rw [mem_isotropySubgroup_shiftScaleAut_iff]
  have hb1 : Complex.exp b ≠ 1 := fun heq ↦ by
    have hd1 : d ∣ 1 := (hroot.pow_eq_one_iff_dvd 1).mp (by simpa using heq)
    have := Nat.le_of_dvd one_pos hd1
    omega
  constructor
  · rintro ⟨γ, δ, q, h0, h1, hb_eq | ⟨rfl, hcomp⟩⟩
    · exact absurd hb_eq hb1
    · obtain ⟨r, rfl⟩ := (comp_C_mul_X_eq_of_isPrimitiveRoot (by omega : 1 ≤ d) hroot q).mp hcomp
      refine ⟨γ, r, ?_, by simpa using h1⟩
      rw [h0, Polynomial.aeval_comp, Polynomial.aeval_X_pow]
  · rintro ⟨γ, r, h0, h1⟩
    have hcomp := (comp_C_mul_X_eq_of_isPrimitiveRoot (by omega : 1 ≤ d) hroot
      (r.comp (Polynomial.X ^ d))).mpr ⟨r, rfl⟩
    refine ⟨γ, 0, r.comp (Polynomial.X ^ d), ?_, ?_, Or.inr ⟨rfl, hcomp⟩⟩
    · rw [h0, Polynomial.aeval_comp, Polynomial.aeval_X_pow]
    · simpa using h1

/-- **Repaired `Theorem \ref{th:IsotropyLFA}`(2c) (`exp(b) = 1`)**:
`Aut(ℂ[X_0, X_1])_{shiftScaleAut b} = { (X_0 + q(X_1), γ X_1 + δ) | q ∈ ℂ[X], γ ∈ ℂˣ, δ ∈ ℂ }`. -/
theorem mem_isotropySubgroup_shiftScaleAut_one_iff {b : ℂ} (hb : Complex.exp b = 1)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (shiftScaleAut b).isotropySubgroup ↔
      ∃ (γ : ℂˣ) (δ : ℂ) (q : ℂ[X]),
        ρ (X 0) = X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q ∧
          ρ (X 1) = C (γ : ℂ) * X 1 + C δ := by
  rw [mem_isotropySubgroup_shiftScaleAut_iff]
  constructor
  · rintro ⟨γ, δ, q, h0, h1, _⟩; exact ⟨γ, δ, q, h0, h1⟩
  · rintro ⟨γ, δ, q, h0, h1⟩; exact ⟨γ, δ, q, h0, h1, Or.inl hb⟩

end Case2

/-! ### 3. Case (3): Power shears `powerShearAut a m` and root-of-unity resonant shears -/

section Case3

/-- **Universal `Theorem \ref{th:IsotropyLFA}`(3)** for all `a : ℂ` and `m : ℕ`. -/
theorem mem_isotropySubgroup_powerShearAut_iff (a : ℂ) (m : ℕ)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (powerShearAut a m).isotropySubgroup ↔
      ∃ (α γ : ℂˣ) (β : ℂ) (p : ℂ[X]),
        ρ (X 0) = C (α : ℂ) * X 0 + C β ∧
          ρ (X 1) = C (γ : ℂ) * X 1 + Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) p ∧
          (Complex.exp a = 1 ∨ β = 0) ∧
          (Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C β) ^ m =
            Polynomial.C (γ : ℂ) * Polynomial.X ^ m ∧
          p.comp (Polynomial.C (Complex.exp a) * Polynomial.X) =
            Polynomial.C (Complex.exp (a * (m : ℂ))) * p := by
  let S := MvPolynomial.diagAut (expUnit a) (expUnit (a * (m : ℂ)))
  let U := shearAut (Polynomial.X ^ m : ℂ[X])
  obtain ⟨hLF, hparts⟩ := powerShearAut_lfParts a m
  have hmul : S * U = powerShearAut a m := (powerShearAut_def a m).symm
  rw [mem_isotropySubgroup_iff_of_lfParts hLF (hparts hLF) hmul (isSemisimple_diagAut _ _)]
  have hU_iff := mem_isotropySubgroup_shearAut_iff (f := (Polynomial.X ^ m : ℂ[X]))
    (pow_ne_zero m Polynomial.X_ne_zero) ρ
  rw [hU_iff]
  constructor
  · rintro ⟨hρS, α, γ, β, p, h0, h1, hcomp⟩
    have hpow_comp : (Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C β) ^ m =
        Polynomial.C (γ : ℂ) * Polynomial.X ^ m := by
      simpa [X_pow_comp_poly] using hcomp
    have hS_iff := (mem_isotropySubgroup_diagAut_upperTri_iff (expUnit a)
      (expUnit (a * (m : ℂ))) h0 h1).mp hρS
    simp only [coe_expUnit] at hS_iff
    exact ⟨α, γ, β, p, h0, h1, hS_iff.1, hpow_comp, hS_iff.2⟩
  · rintro ⟨α, γ, β, p, h0, h1, hβ, hpow_comp, hp_comp⟩
    refine ⟨(mem_isotropySubgroup_diagAut_upperTri_iff (expUnit a)
      (expUnit (a * (m : ℂ))) h0 h1).mpr ?_,
      α, γ, β, p, h0, h1, by simpa [X_pow_comp_poly] using hpow_comp⟩
    simpa [coe_expUnit] using And.intro hβ hp_comp

/-- **Repaired `Theorem \ref{th:IsotropyLFA}`(3) (non-root-of-unity)** for all `m : ℕ`:
when `IsNonResonantScalarAut (expUnit a)` (equivalently `a ∉ 2πi ℚ`),
`Aut(ℂ[X_0, X_1])_{powerShearAut a m} = { (c X_0, c^m X_1 + β X_0^m) | c ∈ ℂˣ, β ∈ ℂ }`. -/
theorem mem_isotropySubgroup_powerShearAut_nonRoot_iff {a : ℂ}
    (ha : IsNonResonantScalarAut (expUnit a)) (m : ℕ)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (powerShearAut a m).isotropySubgroup ↔
      ∃ (c : ℂˣ) (β : ℂ),
        ρ (X 0) = C (c : ℂ) * X 0 ∧ ρ (X 1) = C ((c : ℂ) ^ m) * X 1 + C β * X 0 ^ m := by
  rw [mem_isotropySubgroup_powerShearAut_iff a m]
  have ha1 : Complex.exp a ≠ 1 := by
    simpa [coe_expUnit] using (isNonResonantScalarAut_iff _).mp ha 1 le_rfl
  constructor
  · rintro ⟨α, γ, β, p, h0, h1, hβ, hpow, hp_comp⟩
    have hβ0 : β = 0 := hβ.resolve_left ha1
    subst hβ0
    have hγ : (γ : ℂ) = (α : ℂ) ^ m := by
      have hc := congrArg (fun r : ℂ[X] ↦ r.coeff m) hpow
      simp only [mul_pow, ← Polynomial.C_pow, Polynomial.C_0, add_zero,
        Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc
      exact hc.symm
    have hexp_m : Complex.exp (a * (m : ℂ)) = (Complex.exp a) ^ m := by
      rw [mul_comm, Complex.exp_nat_mul]
    rw [hexp_m] at hp_comp
    have hp := comp_C_mul_X_eq_C_mul_of_nonRoot ha m hp_comp
    rw [hp] at h1
    refine ⟨α, p.coeff m, ?_, ?_⟩
    · simpa using h0
    · rw [h1, hγ]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  · rintro ⟨c, β, h0, h1⟩
    refine ⟨c, c ^ m, 0, Polynomial.C β * Polynomial.X ^ m, ?_, ?_, Or.inr rfl, ?_, ?_⟩
    · simpa using h0
    · simpa using h1
    · rw [Polynomial.C_0, add_zero, mul_pow, ← Polynomial.C_pow, Units.val_pow_eq_pow_val]
    · rw [Polynomial.mul_comp, Polynomial.C_comp, X_pow_comp_poly, mul_pow, ← Polynomial.C_pow,
        ← Complex.exp_nat_mul, mul_comm (m : ℂ) a]
      ring

/-- **Root-of-unity resonant shear isotropy** (non-zero `g`, `1 ≤ d`):
for `ψ(X_0, X_1) = (ζ X_0, ζ^m X_1 + X_0^m g(X_0^d))` (`IsPrimitiveRoot ζ d`, `g ≠ 0`),
`ψ = S * U` with `S = diagAut ζ (ζ^m)` semisimple and `U = shearAut f` unipotent commuting. -/
theorem mem_isotropySubgroup_rootOfUnityShearAut_of_ne_zero_iff
    {ζ : ℂˣ} {d m : ℕ} (hd : 1 ≤ d) (hroot : IsPrimitiveRoot (ζ : ℂ) d)
    {g : ℂ[X]} (hg : g ≠ 0)
    (ψ ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (hψ0 : ψ (X 0) = C (ζ : ℂ) * X 0)
    (hψ1 : ψ (X 1) = C ((ζ : ℂ) ^ m) * X 1 + X 0 ^ m * Polynomial.aeval (X (0 : Fin 2) ^ d) g) :
    let f : ℂ[X] :=
      Polynomial.C ((ζ : ℂ)⁻¹ ^ m) * Polynomial.X ^ m * g.comp (Polynomial.X ^ d)
    ρ ∈ ψ.isotropySubgroup ↔
      ∃ (α γ : ℂˣ) (β : ℂ) (p : ℂ[X]),
        ρ (X 0) = C (α : ℂ) * X 0 + C β ∧
          ρ (X 1) = C (γ : ℂ) * X 1 + Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) p ∧
          ((ζ : ℂ) = 1 ∨ β = 0) ∧
          f.comp (Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C β) =
            Polynomial.C (γ : ℂ) * f ∧
          p.comp (Polynomial.C (ζ : ℂ) * Polynomial.X) = Polynomial.C ((ζ : ℂ) ^ m) * p := by
  intro f
  let S := MvPolynomial.diagAut ζ (ζ ^ m)
  let U := shearAut f
  have hg_comp0 : g.comp (Polynomial.X ^ d) ≠ 0 := fun hz ↦ by
    have hdeg := congrArg Polynomial.natDegree hz
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
    rcases Nat.mul_eq_zero.mp hdeg with hgdeg | hd0
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hgdeg
      rw [← hc, Polynomial.C_comp] at hz
      exact hg (by rw [← hc, hz])
    · omega
  have hf0 : f ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero m (inv_ne_zero ζ.ne_zero)))
      (pow_ne_zero m Polynomial.X_ne_zero)) hg_comp0
  have hmul : S * U = ψ := by
    refine algEquiv_ext_generators_iso ?_ ?_
    · change S (U (X 0)) = ψ (X 0)
      rw [shearAut_X_zero, MvPolynomial.diagAut_X_zero, hψ0]
    · change S (U (X 1)) = ψ (X 1)
      rw [shearAut_X_one, map_add, MvPolynomial.diagAut_X_one, Units.val_pow_eq_pow_val,
        ← AlgEquiv.coe_toAlgHom S, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom,
        MvPolynomial.diagAut_X_zero]
      have hSf : Polynomial.aeval (C (ζ : ℂ) * X (0 : Fin 2)) f =
          X 0 ^ m * Polynomial.aeval (X (0 : Fin 2) ^ d) g := by
        simp only [f, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq,
          Polynomial.aeval_comp]
        simp only [mul_pow, ← C_pow, hroot.pow_eq_one, C_1, one_mul]
        have hinv : C ((ζ : ℂ)⁻¹ ^ m) * C ((ζ : ℂ) ^ m) = (1 : MvPolynomial (Fin 2) ℂ) := by
          rw [← C_mul, ← mul_pow, inv_mul_cancel₀ ζ.ne_zero, one_pow, C_1]
        calc C ((ζ : ℂ)⁻¹ ^ m) * (C ((ζ : ℂ) ^ m) * X 0 ^ m) *
              Polynomial.aeval (X (0 : Fin 2) ^ d) g
            = (C ((ζ : ℂ)⁻¹ ^ m) * C ((ζ : ℂ) ^ m)) * X 0 ^ m *
                Polynomial.aeval (X (0 : Fin 2) ^ d) g := by ring
          _ = X 0 ^ m * Polynomial.aeval (X (0 : Fin 2) ^ d) g := by rw [hinv, one_mul]
      rw [hSf, hψ1]
  have hSU : Commute S U := by
    refine commute_of_generators_iso S U ?_ ?_
    · change S (U (X 0)) = U (S (X 0))
      dsimp only [S, U]
      rw [shearAut_X_zero, MvPolynomial.diagAut_X_zero, map_mul, algEquiv_C_complex_iso,
        shearAut_X_zero]
    · change S (U (X 1)) = U (S (X 1))
      rw [shearAut_X_one, map_add, MvPolynomial.diagAut_X_one, Units.val_pow_eq_pow_val,
        ← AlgEquiv.coe_toAlgHom S, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom,
        MvPolynomial.diagAut_X_zero]
      conv_rhs => rw [map_mul, algEquiv_C_complex_iso, shearAut_X_one, mul_add]
      have hSf : Polynomial.aeval (C (ζ : ℂ) * X (0 : Fin 2)) f =
          C ((ζ : ℂ) ^ m) * Polynomial.aeval (R := ℂ) (X (0 : Fin 2)) f := by
        simp only [f, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq,
          Polynomial.aeval_comp]
        simp only [mul_pow, ← C_pow, hroot.pow_eq_one, C_1, one_mul]
        have hinv : C ((ζ : ℂ)⁻¹ ^ m) * C ((ζ : ℂ) ^ m) = (1 : MvPolynomial (Fin 2) ℂ) := by
          rw [← C_mul, ← mul_pow, inv_mul_cancel₀ ζ.ne_zero, one_pow, C_1]
        have hlhs : C ((ζ : ℂ)⁻¹ ^ m) * (C ((ζ : ℂ) ^ m) * X 0 ^ m) *
              Polynomial.aeval (X (0 : Fin 2) ^ d) g =
            X 0 ^ m * Polynomial.aeval (X (0 : Fin 2) ^ d) g := by
          rw [← mul_assoc (C ((ζ : ℂ)⁻¹ ^ m)), hinv, one_mul]
        have hrhs : C ((ζ : ℂ) ^ m) * (C ((ζ : ℂ)⁻¹ ^ m) * X 0 ^ m *
              Polynomial.aeval (X (0 : Fin 2) ^ d) g) =
            X 0 ^ m * Polynomial.aeval (X (0 : Fin 2) ^ d) g := by
          have hinv2 : C ((ζ : ℂ) ^ m) * C ((ζ : ℂ)⁻¹ ^ m) = (1 : MvPolynomial (Fin 2) ℂ) := by
            rw [← C_mul, ← mul_pow, mul_inv_cancel₀ ζ.ne_zero, one_pow, C_1]
          rw [← mul_assoc (C ((ζ : ℂ) ^ m)), ← mul_assoc (C ((ζ : ℂ) ^ m)), hinv2, one_mul]
        exact hlhs.trans hrhs.symm
      rw [hSf]
  have hS : S.IsSemisimple := isSemisimple_diagAut _ _
  have hU : U.IsUnipotent := isUnipotent_shearAut _
  have hψLF : ψ.IsLocallyFinite := hmul ▸ hS.isLocallyFinite.mul_of_commute hU.isLocallyFinite hSU
  rw [mem_isotropySubgroup_iff_mem_lfParts hψLF hmul hS hU hSU]
  have hU_iff := mem_isotropySubgroup_shearAut_iff hf0 ρ
  rw [hU_iff]
  constructor
  · rintro ⟨hρS, α, γ, β, p, h0, h1, hcomp⟩
    have hS_iff := (mem_isotropySubgroup_diagAut_upperTri_iff ζ (ζ ^ m) h0 h1).mp hρS
    simp only [Units.val_pow_eq_pow_val] at hS_iff
    exact ⟨α, γ, β, p, h0, h1, hS_iff.1, hcomp, hS_iff.2⟩
  · rintro ⟨α, γ, β, p, h0, h1, hβ, hcomp, hp_comp⟩
    refine ⟨(mem_isotropySubgroup_diagAut_upperTri_iff ζ (ζ ^ m) h0 h1).mpr ?_,
      α, γ, β, p, h0, h1, hcomp⟩
    simpa [Units.val_pow_eq_pow_val] using And.intro hβ hp_comp

end Case3

/-! ### 4. Case (4): Linear normal forms (`diagAut`, scalar, `jordanAut`) -/

section Case4

/-- **Universal diagonal isotropy characterization**:
`ρ ∈ (diagAut μ₁ μ₂).isotropySubgroup` iff every monomial `d` in `(ρ (X 0)).support` has weight
`μ₁^(d 0) μ₂^(d 1) = μ₁` and every monomial `d` in `(ρ (X 1)).support` has weight `μ₂`. -/
theorem mem_isotropySubgroup_diagAut_iff (μ₁ μ₂ : ℂˣ)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (MvPolynomial.diagAut μ₁ μ₂).isotropySubgroup ↔
      (∀ d ∈ (ρ (X 0)).support, (μ₁ : ℂ) ^ d 0 * (μ₂ : ℂ) ^ d 1 = (μ₁ : ℂ)) ∧
        (∀ d ∈ (ρ (X 1)).support, (μ₁ : ℂ) ^ d 0 * (μ₂ : ℂ) ^ d 1 = (μ₂ : ℂ)) := by
  rw [AlgEquiv.mem_isotropySubgroup_iff]
  have hgen : ρ * MvPolynomial.diagAut μ₁ μ₂ = MvPolynomial.diagAut μ₁ μ₂ * ρ ↔
      ρ (MvPolynomial.diagAut μ₁ μ₂ (X 0)) = MvPolynomial.diagAut μ₁ μ₂ (ρ (X 0)) ∧
        ρ (MvPolynomial.diagAut μ₁ μ₂ (X 1)) = MvPolynomial.diagAut μ₁ μ₂ (ρ (X 1)) :=
    ⟨fun h ↦ ⟨congrArg (fun τ ↦ τ (X 0)) h, congrArg (fun τ ↦ τ (X 1)) h⟩,
      fun ⟨h0, h1⟩ ↦ algEquiv_ext_generators_iso h0 h1⟩
  rw [hgen, MvPolynomial.diagAut_X_zero, MvPolynomial.diagAut_X_one, map_mul, map_mul,
    algEquiv_C_complex_iso, algEquiv_C_complex_iso]
  have hiff_poly : ∀ (q : MvPolynomial (Fin 2) ℂ) (μ : ℂ),
      C μ * q = MvPolynomial.diagAut μ₁ μ₂ q ↔
        ∀ d ∈ q.support, (μ₁ : ℂ) ^ d 0 * (μ₂ : ℂ) ^ d 1 = μ := fun q μ ↦ by
    rw [MvPolynomial.ext_iff]
    constructor
    · intro h d hd
      have hc := h d
      rw [coeff_C_mul, diagAut_coeff] at hc
      exact mul_right_cancel₀ (mem_support_iff.mp hd) hc.symm
    · intro h d
      rw [coeff_C_mul, diagAut_coeff]
      by_cases hd : d ∈ q.support
      · rw [h d hd]
      · simp [notMem_support_iff.mp hd]
  rw [hiff_poly, hiff_poly]

/-- **Repaired `Theorem \ref{th:IsotropyLFA}`(4a) (diagonal non-resonant)**:
if `IsNonResonantLinearAut μ₁ μ₂`, then
`Aut(ℂ[X_0, X_1])_{diagAut μ₁ μ₂} = { (α X_0, β X_1) | α, β ∈ ℂˣ }`. -/
theorem mem_isotropySubgroup_diagAut_nonresonant_iff {μ₁ μ₂ : ℂˣ}
    (hres : IsNonResonantLinearAut μ₁ μ₂)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (MvPolynomial.diagAut μ₁ μ₂).isotropySubgroup ↔
      ∃ α β : ℂˣ, ρ (X 0) = C (α : ℂ) * X 0 ∧ ρ (X 1) = C (β : ℂ) * X 1 := by
  rw [mem_isotropySubgroup_diagAut_iff]
  rw [isNonResonantLinearAut_iff] at hres
  constructor
  · rintro ⟨h0, h1⟩
    have hs0 : ∀ d ∈ (ρ (X 0)).support, d = Finsupp.single 0 1 := fun d hd ↦ by
      have ⟨hd0, hd1⟩ := (hres (d 0) (d 1)).1 (h0 d hd)
      ext i; fin_cases i <;> simp [hd0, hd1]
    have hs1 : ∀ d ∈ (ρ (X 1)).support, d = Finsupp.single 1 1 := fun d hd ↦ by
      have ⟨hd0, hd1⟩ := (hres (d 0) (d 1)).2 (h1 d hd)
      ext i; fin_cases i <;> simp [hd0, hd1]
    have eq_of_supp : ∀ (p : MvPolynomial (Fin 2) ℂ) (j : Fin 2),
        (∀ d ∈ p.support, d = Finsupp.single j 1) →
          p = C (p.coeff (Finsupp.single j 1)) * X j := fun p j hp ↦ by
      ext d
      rw [coeff_C_mul, coeff_X]
      by_cases hd : d = Finsupp.single j 1
      · subst hd; simp
      · have hnot : d ∉ p.support := fun hm ↦ hd (hp d hm)
        simp [notMem_support_iff.mp hnot, Ne.symm hd]
    have h0_eq := eq_of_supp (ρ (X 0)) 0 hs0
    have h1_eq := eq_of_supp (ρ (X 1)) 1 hs1
    have hα0 : (ρ (X 0)).coeff (Finsupp.single 0 1) ≠ 0 := fun hz ↦ by
      rw [hz, C_0, zero_mul] at h0_eq
      exact X_ne_zero (0 : Fin 2) (ρ.injective (h0_eq.trans (map_zero ρ).symm))
    have hβ0 : (ρ (X 1)).coeff (Finsupp.single 1 1) ≠ 0 := fun hz ↦ by
      rw [hz, C_0, zero_mul] at h1_eq
      exact X_ne_zero (1 : Fin 2) (ρ.injective (h1_eq.trans (map_zero ρ).symm))
    exact ⟨Units.mk0 _ hα0, Units.mk0 _ hβ0, h0_eq, h1_eq⟩
  · rintro ⟨α, β, h0, h1⟩
    constructor
    · intro d hd
      rw [h0] at hd
      have hc : (C (α : ℂ) * X (0 : Fin 2)).coeff d ≠ 0 := mem_support_iff.mp hd
      rw [coeff_C_mul, coeff_X] at hc
      have hsingle : Finsupp.single (0 : Fin 2) 1 = d := by
        by_contra hne; simp [hne] at hc
      subst hsingle
      simp
    · intro d hd
      rw [h1] at hd
      have hc : (C (β : ℂ) * X (1 : Fin 2)).coeff d ≠ 0 := mem_support_iff.mp hd
      rw [coeff_C_mul, coeff_X] at hc
      have hsingle : Finsupp.single (1 : Fin 2) 1 = d := by
        by_contra hne; simp [hne] at hc
      subst hsingle
      simp

/-- **Non-vacuity witness for `Theorem \ref{th:IsotropyLFA}`(4a)**:
`λ₁ = log 2` and `λ₂ = log 3` give `exp(λ₁) = 2 ≠ 3 = exp(λ₂)` satisfying
`IsNonResonantLinearAut (expUnit λ₁) (expUnit λ₂)`. -/
theorem exists_isNonResonantLinearAut_exp_witness :
    let lam₁ : ℂ := Complex.log 2
    let lam₂ : ℂ := Complex.log 3
    lam₁ ≠ lam₂ ∧ Complex.exp lam₁ ≠ Complex.exp lam₂ ∧
      IsNonResonantLinearAut (expUnit lam₁) (expUnit lam₂) := by
  intro lam₁ lam₂
  have h1 : Complex.exp lam₁ = 2 := Complex.exp_log (by norm_num)
  have h2 : Complex.exp lam₂ = 3 := Complex.exp_log (by norm_num)
  have hexp_ne : Complex.exp lam₁ ≠ Complex.exp lam₂ := by rw [h1, h2]; norm_num
  have hlam_ne : lam₁ ≠ lam₂ := ne_of_apply_ne Complex.exp hexp_ne
  refine ⟨hlam_ne, hexp_ne, (isNonResonantLinearAut_iff _ _).mpr fun k l ↦ ?_⟩
  simp only [coe_expUnit, h1, h2]
  constructor
  · intro heq
    have hnat : (2 : ℕ) ^ k * 3 ^ l = 2 := by
      refine Nat.cast_injective (R := ℂ) ?_
      push_cast
      exact heq
    have hl0 : l = 0 := by
      by_contra hne
      have h3_dvd : 3 ∣ 2 := by
        rw [← hnat]
        exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne) _
      norm_num at h3_dvd
    subst hl0
    have hk1 : k = 1 := by
      rw [pow_zero, mul_one] at hnat
      rcases k with _ | _ | k
      · norm_num at hnat
      · rfl
      · have hge : 4 ≤ 2 ^ (k + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    exact ⟨hk1, rfl⟩
  · intro heq
    have hnat : (2 : ℕ) ^ k * 3 ^ l = 3 := by
      refine Nat.cast_injective (R := ℂ) ?_
      push_cast
      exact heq
    have hk0 : k = 0 := by
      by_contra hne
      have h2_dvd : 2 ∣ 3 := by
        rw [← hnat]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 hne) _
      norm_num at h2_dvd
    subst hk0
    have hl1 : l = 1 := by
      rw [pow_zero, one_mul] at hnat
      rcases l with _ | _ | l
      · norm_num at hnat
      · rfl
      · have hge : 9 ≤ 3 ^ (l + 2) := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ (l + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    exact ⟨rfl, hl1⟩

/-- **Repaired `Theorem \ref{th:IsotropyLFA}`(4b) (non-root-of-unity scalar)**:
when `IsNonResonantScalarAut (expUnit lam)`,
`Aut(ℂ[X_0, X_1])_{diagAut (expUnit lam) (expUnit lam)} = GL_2(ℂ)`. -/
theorem mem_isotropySubgroup_scalarAut_nonRoot_iff {lam : ℂ}
    (hlam : IsNonResonantScalarAut (expUnit lam))
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (MvPolynomial.diagAut (expUnit lam) (expUnit lam)).isotropySubgroup ↔
      ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
        ρ (X 0) = C α * X 0 + C β * X 1 ∧ ρ (X 1) = C γ * X 0 + C δ * X 1 := by
  rw [mem_isotropySubgroup_diagAut_iff]
  let μ := expUnit lam
  rw [isNonResonantScalarAut_iff] at hlam
  have hpow_one : ∀ n : ℕ, (μ : ℂ) ^ n = (μ : ℂ) → n = 1 := fun n hn ↦ by
    rcases n with _ | _ | n
    · rw [pow_zero] at hn
      exact absurd hn.symm (by simpa [μ] using hlam 1 le_rfl)
    · rfl
    · have h1 : (μ : ℂ) ^ (n + 1) * (μ : ℂ) = 1 * (μ : ℂ) := by
        rw [← pow_succ, one_mul]; exact hn
      have hpow1 : (μ : ℂ) ^ (n + 1) = 1 := mul_right_cancel₀ μ.ne_zero h1
      exact absurd hpow1 (hlam (n + 1) (by omega))
  have lin_of_supp : ∀ p : MvPolynomial (Fin 2) ℂ,
      (∀ d ∈ p.support, (μ : ℂ) ^ d 0 * (μ : ℂ) ^ d 1 = (μ : ℂ)) →
      ∃ u v : ℂ, p = C u * X 0 + C v * X 1 := fun p hp ↦ by
    refine ⟨p.coeff (Finsupp.single 0 1), p.coeff (Finsupp.single 1 1), ?_⟩
    ext d
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
      coeff_C_mul, coeff_X]
    by_cases h01 : d = Finsupp.single 0 1
    · subst h01
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
        have := DFunLike.congr_fun h 1; simp at this
      simp [hne]
    · by_cases h11 : d = Finsupp.single 1 1
      · subst h11
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
          have := DFunLike.congr_fun h 0; simp at this
        simp [hne]
      · have hnot : d ∉ p.support := fun hm ↦ by
          have hadd := hp d hm
          rw [← pow_add] at hadd
          have hsum := hpow_one (d 0 + d 1) hadd
          have hc0 : d 0 = 0 ∨ d 0 = 1 := by omega
          rcases hc0 with hd0 | hd0
          · have hd1 : d 1 = 1 := by omega
            exact h11 (by ext i; fin_cases i <;> simp [hd0, hd1])
          · have hd1 : d 1 = 0 := by omega
            exact h01 (by ext i; fin_cases i <;> simp [hd0, hd1])
        simp [notMem_support_iff.mp hnot, Ne.symm h01, Ne.symm h11]
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨α, β, h0_eq⟩ := lin_of_supp (ρ (X 0)) h0
    obtain ⟨γ, δ, h1_eq⟩ := lin_of_supp (ρ (X 1)) h1
    exact ⟨α, β, γ, δ, det_ne_zero_of_linear_aut ρ h0_eq h1_eq, h0_eq, h1_eq⟩
  · rintro ⟨α, β, γ, δ, _, h0, h1⟩
    have hsupp_lin : ∀ (u v : ℂ) (d : Fin 2 →₀ ℕ),
        d ∈ (C u * X (0 : Fin 2) + C v * X 1).support →
          (μ : ℂ) ^ d 0 * (μ : ℂ) ^ d 1 = (μ : ℂ) := fun u v d hd ↦ by
      have hc : (C u * X (0 : Fin 2) + C v * X 1).coeff d ≠ 0 := mem_support_iff.mp hd
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
        coeff_C_mul, coeff_X] at hc
      by_cases h01 : Finsupp.single (0 : Fin 2) 1 = d
      · rw [← h01]; simp
      · by_cases h11 : Finsupp.single (1 : Fin 2) 1 = d
        · rw [← h11]; simp
        · simp [h01, h11] at hc
    exact ⟨fun d hd ↦ hsupp_lin α β d (h0 ▸ hd), fun d hd ↦ hsupp_lin γ δ d (h1 ▸ hd)⟩

/-- **Root-of-unity scalar isotropy (`1 ≤ d`, `IsPrimitiveRoot (exp lam) d`)**:
`ρ ∈ (diagAut (expUnit lam) (expUnit lam)).isotropySubgroup` iff every monomial exponent
`n` in `(ρ (X 0)).support` and `(ρ (X 1)).support` satisfies `(n 0 + n 1) % d = 1 % d`. -/
theorem mem_isotropySubgroup_scalarAut_primitiveRoot_iff {lam : ℂ} {d : ℕ} (hd : 1 ≤ d)
    (hroot : IsPrimitiveRoot (Complex.exp lam) d)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (MvPolynomial.diagAut (expUnit lam) (expUnit lam)).isotropySubgroup ↔
      (∀ n ∈ (ρ (X 0)).support, (n 0 + n 1) % d = 1 % d) ∧
        (∀ n ∈ (ρ (X 1)).support, (n 0 + n 1) % d = 1 % d) := by
  rw [mem_isotropySubgroup_diagAut_iff]
  have hmod_iff : ∀ k : ℕ, Complex.exp lam ^ k = Complex.exp lam ↔ k % d = 1 % d := fun k ↦ by
    have hpow_mod : Complex.exp lam ^ k = Complex.exp lam ^ (k % d) := by
      conv_lhs => rw [← Nat.div_add_mod k d]
      rw [pow_add, pow_mul, hroot.pow_eq_one, one_pow, one_mul]
    have hpow_one : Complex.exp lam = Complex.exp lam ^ (1 % d) := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · simpa using hroot.pow_eq_one
      · rw [Nat.mod_eq_of_lt hd2, pow_one]
    rw [hpow_mod]
    conv_lhs => rhs; rw [hpow_one]
    constructor
    · intro heq
      exact hroot.pow_inj (Nat.mod_lt k hd) (Nat.mod_lt 1 hd) heq
    · intro heq; rw [heq]
  simp only [coe_expUnit, ← pow_add, hmod_iff]

/-- **Universal `Theorem \ref{th:IsotropyLFA}`(4c) (Jordan block)** for all `lam : ℂ`:
`Aut(ℂ[X_0, X_1])_{jordanAut lam}` consists of
`{ (α X_0 + q(X_1), α X_1) | α ∈ ℂˣ, q ∈ ℂ[X], q(exp(λ) X) = exp(λ) q(X) }`. -/
theorem mem_isotropySubgroup_jordanAut_iff (lam : ℂ)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (jordanAut lam).isotropySubgroup ↔
      ∃ (α : ℂˣ) (q : ℂ[X]),
        ρ (X 0) = C (α : ℂ) * X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q ∧
          ρ (X 1) = C (α : ℂ) * X 1 ∧
          q.comp (Polynomial.C (Complex.exp lam) * Polynomial.X) =
            Polynomial.C (Complex.exp lam) * q := by
  let S := MvPolynomial.diagAut (expUnit lam) (expUnit lam)
  let sw := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1
  let U := sw * shearAut Polynomial.X * sw⁻¹
  obtain ⟨hLF, hparts⟩ := jordanAut_lfParts lam
  have hsw : (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)⁻¹ = MvPolynomial.swapAut 0 1 :=
    MvPolynomial.swapAut_symm _ _
  have hmul : S * U = jordanAut lam := by
    dsimp only [S, sw, U]
    rw [jordanAut_def, hsw]
  rw [mem_isotropySubgroup_iff_of_lfParts hLF (hparts hLF) hmul (isSemisimple_diagAut _ _)]
  have hU_iff : ρ ∈ U.isotropySubgroup ↔ ∃ (α : ℂˣ) (q : ℂ[X]),
      ρ (X 0) = C (α : ℂ) * X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q ∧
        ρ (X 1) = C (α : ℂ) * X 1 := by
    rw [show U = sw * shearAut Polynomial.X * sw⁻¹ from rfl, AlgEquiv.isotropySubgroup_conj]
    have hsh := mem_isotropySubgroup_shearAut_iff (f := (Polynomial.X : ℂ[X]))
      Polynomial.X_ne_zero (sw⁻¹ * ρ * sw)
    rw [hsh]
    have hsw_inv : ∀ x, sw (sw⁻¹ x) = x := fun x ↦ by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    constructor
    · rintro ⟨α, γ, β, p, h0, h1, hcomp⟩
      have hβ0 : β = 0 := by
        have hc := congrArg (fun r : ℂ[X] ↦ r.coeff 0) hcomp
        simpa using hc
      have hγα : (γ : ℂ) = (α : ℂ) := by
        have hc := congrArg (fun r : ℂ[X] ↦ r.coeff 1) hcomp
        simpa using hc.symm
      refine ⟨α, p, ?_, ?_⟩
      · have h1' := congrArg sw h1
        change sw (sw⁻¹ (ρ (sw (X 1)))) = _ at h1'
        rw [hsw_inv, MvPolynomial.swapAut_X_right, map_add, map_mul, algEquiv_C_complex_iso, hγα,
          MvPolynomial.swapAut_X_right, ← AlgEquiv.coe_toAlgHom sw,
          ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.swapAut_X_left]
          at h1'
        exact h1'
      · have h0' := congrArg sw h0
        change sw (sw⁻¹ (ρ (sw (X 0)))) = _ at h0'
        rw [hsw_inv, MvPolynomial.swapAut_X_left, map_add, map_mul, algEquiv_C_complex_iso,
          algEquiv_C_complex_iso, hβ0, C_0, add_zero, MvPolynomial.swapAut_X_left] at h0'
        exact h0'
    · rintro ⟨α, q, h0, h1⟩
      refine ⟨α, α, 0, q, ?_, ?_, by simp⟩
      · change sw⁻¹ (ρ (sw (X 0))) = _
        rw [MvPolynomial.swapAut_X_left, h1, map_mul, algEquiv_C_complex_iso,
          show sw⁻¹ = sw from MvPolynomial.swapAut_symm _ _, MvPolynomial.swapAut_X_right,
          C_0, add_zero]
      · change sw⁻¹ (ρ (sw (X 1))) = _
        rw [MvPolynomial.swapAut_X_right, h0, map_add, map_mul, algEquiv_C_complex_iso,
          ← AlgEquiv.coe_toAlgHom sw⁻¹, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom,
          show sw⁻¹ = sw from MvPolynomial.swapAut_symm _ _, MvPolynomial.swapAut_X_left,
          MvPolynomial.swapAut_X_right]
  rw [hU_iff]
  constructor
  · rintro ⟨hρS, α, q, h0, h1⟩
    have h1' : ρ (X 1) = C (α : ℂ) * X 1 + C (0 : ℂ) := by simpa using h1
    have hS_iff := (mem_isotropySubgroup_diagAut_lowerTri_iff (expUnit lam) (expUnit lam)
      h0 h1').mp hρS
    simp only [coe_expUnit] at hS_iff
    exact ⟨α, q, h0, h1, hS_iff.2⟩
  · rintro ⟨α, q, h0, h1, hcomp⟩
    have h1' : ρ (X 1) = C (α : ℂ) * X 1 + C (0 : ℂ) := by simpa using h1
    refine ⟨(mem_isotropySubgroup_diagAut_lowerTri_iff (expUnit lam) (expUnit lam) h0 h1').mpr
      ⟨Or.inr rfl, ?_⟩, α, q, h0, h1⟩
    simpa [coe_expUnit] using hcomp

/-- **Repaired `Theorem \ref{th:IsotropyLFA}`(4c) (non-root-of-unity Jordan block)**:
when `IsNonResonantScalarAut (expUnit lam)`,
`Aut(ℂ[X_0, X_1])_{jordanAut lam} = { (α X_0 + γ X_1, α X_1) | α ∈ ℂˣ, γ ∈ ℂ }`. -/
theorem mem_isotropySubgroup_jordanAut_nonRoot_iff {lam : ℂ}
    (hlam : IsNonResonantScalarAut (expUnit lam))
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (jordanAut lam).isotropySubgroup ↔
      ∃ (α : ℂˣ) (γ : ℂ),
        ρ (X 0) = C (α : ℂ) * X 0 + C γ * X 1 ∧ ρ (X 1) = C (α : ℂ) * X 1 := by
  rw [mem_isotropySubgroup_jordanAut_iff]
  constructor
  · rintro ⟨α, q, h0, h1, hcomp⟩
    have hq := comp_C_mul_X_eq_C_mul_of_nonRoot hlam 1 (by simpa using hcomp)
    rw [hq] at h0
    refine ⟨α, q.coeff 1, ?_, h1⟩
    rw [h0]
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq, pow_one]
  · rintro ⟨α, γ, h0, h1⟩
    refine ⟨α, Polynomial.C γ * Polynomial.X, ?_, h1, ?_⟩
    · simpa using h0
    · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]; ring

/-- **Root-of-unity Jordan block isotropy (`2 ≤ d`, `IsPrimitiveRoot (exp lam) d`)**:
`Aut(ℂ[X_0, X_1])_{jordanAut lam} = { (α X_0 + X_1 r(X_1^d), α X_1) | α ∈ ℂˣ, r ∈ ℂ[X] }`. -/
theorem mem_isotropySubgroup_jordanAut_primitiveRoot_iff {lam : ℂ} {d : ℕ} (hd : 2 ≤ d)
    (hroot : IsPrimitiveRoot (Complex.exp lam) d)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (jordanAut lam).isotropySubgroup ↔
      ∃ (α : ℂˣ) (r : ℂ[X]),
        ρ (X 0) = C (α : ℂ) * X 0 + X 1 * Polynomial.aeval (R := ℂ) (X (1 : Fin 2) ^ d) r ∧
          ρ (X 1) = C (α : ℂ) * X 1 := by
  rw [mem_isotropySubgroup_jordanAut_iff]
  constructor
  · rintro ⟨α, q, h0, h1, hcomp⟩
    obtain ⟨r, rfl⟩ := (comp_C_mul_X_eq_mul_of_isPrimitiveRoot hd hroot q).mp hcomp
    refine ⟨α, r, ?_, h1⟩
    rw [h0, map_mul, Polynomial.aeval_X, Polynomial.aeval_comp, Polynomial.aeval_X_pow]
  · rintro ⟨α, r, h0, h1⟩
    have hcomp := (comp_C_mul_X_eq_mul_of_isPrimitiveRoot hd hroot
      (Polynomial.X * r.comp (Polynomial.X ^ d))).mpr ⟨r, rfl⟩
    refine ⟨α, Polynomial.X * r.comp (Polynomial.X ^ d), ?_, h1, hcomp⟩
    rw [h0, map_mul, Polynomial.aeval_X, Polynomial.aeval_comp, Polynomial.aeval_X_pow]

/-- **Unipotent Jordan block isotropy (`exp(lam) = 1`)**:
`Aut(ℂ[X_0, X_1])_{jordanAut lam} = { (α X_0 + q(X_1), α X_1) | α ∈ ℂˣ, q ∈ ℂ[X] }`. -/
theorem mem_isotropySubgroup_jordanAut_one_iff {lam : ℂ} (hlam : Complex.exp lam = 1)
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (jordanAut lam).isotropySubgroup ↔
      ∃ (α : ℂˣ) (q : ℂ[X]),
        ρ (X 0) = C (α : ℂ) * X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) q ∧
          ρ (X 1) = C (α : ℂ) * X 1 := by
  rw [mem_isotropySubgroup_jordanAut_iff]
  simp [hlam]

end Case4

end Papers.arxiv_2603_23709
