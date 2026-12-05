module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento-Rosales, José Alberto
   Guzmán-Vega, Juan Carlos Jiménez-Cervantes, "Generalized Hamming Weights of AJ-Gorenstein
   One-Point Codes", arXiv:2608.29508 (v1), https://arxiv.org/abs/2608.29508v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import PaperLib.FieldTheory.FunctionField.WeierstrassNongap
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Coweight

import TauCeti.FieldTheory.FunctionField.Divisor.DisjointSupport

/-!
# AJ-Gorenstein Triples and One-Point Algebraic-Geometry Codes

This module defines AJ-Gorenstein triples `(F / k, Q, P)` and their associated one-point
evaluation codes `C_X(h Q)` on `ι → k` (Section 2 of `arXiv:2608.29508v1`), building directly on
`TauCeti`'s algebraic function fields, Riemann–Roch spaces, Weierstrass semigroups, Goppa
evaluation codes, and generalized coweights.

## Main declarations

* `Papers.arxiv_2608_29508.ajThreshold`: the threshold integer `N = n + 2 g - 2`.
* `Papers.arxiv_2608_29508.IsAJGorenstein`: the AJ-Gorenstein predicate requiring `g ≥ 1`,
  rationality of `Q` and `P i`, injectivity and disjointness of `P` from `Q`, symmetry of the
  Weierstrass semigroup `H(Q)`, and linear equivalence `D_P ~ n Q`.
* `Papers.arxiv_2608_29508.onePointDivisor`,
  `Papers.arxiv_2608_29508.onePointEvalLinearMap`,
  `Papers.arxiv_2608_29508.onePointCode`, `Papers.arxiv_2608_29508.nongapCode`,
  `Papers.arxiv_2608_29508.zeroRowEntry`, `Papers.arxiv_2608_29508.evalSubdivisor`: one-point
  divisors `h Q`, evaluation maps, one-point codes `C_X(h Q)`, nongap codes `C_j = C_X(λ_j Q)`,
  zero-row entries `M_{j, s} = M_s(C_j)`, and evaluation subdivisors `D_U`.
* `Papers.arxiv_2608_29508.onePointEvalLinearMap_injective_of_lt_card`,
  `Papers.arxiv_2608_29508.finrank_onePointCode_eq_card_window`,
  `Papers.arxiv_2608_29508.finrank_onePointCode_add_compl`: injectivity for `h < n`, the
  semigroup window dimension formula `dim C_X(h Q) = #(H(Q) ∩ (h - n, h])`, and complementary
  dimensions `dim C_X(h Q) + dim C_X((N - h) Q) = n`.

## Source correspondence

* `gHwAJG1pc.tex` (`arXiv:2608.29508v1`):
  * Section 2.1 and Section 3: formalized in
    `PaperLib.InformationTheory.GeneralizedHammingWeight.{WeiDuality,Coweight}`.
  * Section 2.2: formalized in
    `PaperLib.FieldTheory.FunctionField.{WeierstrassSemigroup,WeierstrassNongap}` and
    `Papers.arxiv_2608_29508.onePointCode`.
  * Section 2.3: `Papers.arxiv_2608_29508.IsAJGorenstein`.
  * Section 2.3:
    `Papers.arxiv_2608_29508.onePointEvalLinearMap_injective_of_lt_card`,
    `Papers.arxiv_2608_29508.finrank_onePointCode_eq_card_window`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29508

open TauCeti TauCeti.AlgebraicGeometry InformationTheory

section AJGorenstein

/-- The full-diagram threshold integer `N = n + 2 g - 2` associated to an evaluation set of
size `n` on a function field `F / k` of genus `g`. -/
noncomputable def ajThreshold (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) : ℕ :=
  n + 2 * genus k F - 2

/-- Definitional formula for `ajThreshold`. -/
theorem ajThreshold_def (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) :
    ajThreshold k F n = n + 2 * genus k F - 2 := rfl

/-- An **AJ-Gorenstein triple** `(F / k, Q, P)`: an algebraic function field `F / k` of genus
`g ≥ 1`, a rational base place `Q`, an injective family `P : ι → Place k F` of `n = |ι|`
rational evaluation places distinct from `Q`, such that `D_P - n Q` is principal (Abel–Jacobi
condition) and the Weierstrass semigroup `H(Q)` is symmetric (Gorenstein condition). -/
def IsAJGorenstein (k F : Type*) [Field k] [Field F] [Algebra k F] {ι : Type*} [Fintype ι]
    (Q : Place k F) (P : ι → Place k F) : Prop :=
  ∃ hF : IsFunctionField k F,
    1 ≤ genus k F ∧
    Q.degree = 1 ∧
    (∀ i : ι, (P i).degree = 1) ∧
    Function.Injective P ∧
    (∀ i : ι, P i ≠ Q) ∧
    Q.weierstrassSemigroup.IsSymmetricNumerical ∧
    ∃ f : Fˣ,
      Divisor.principal hF f =
        Divisor.goppaEvalDivisor P - (Fintype.card ι : ℤ) • WeilDivisor.ofPoint Q

section Accessors

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {Q : Place k F} {P : ι → Place k F}

/-- Extract the function-field witness from `IsAJGorenstein`. -/
theorem IsAJGorenstein.isFunctionField (hAJ : IsAJGorenstein k F Q P) : IsFunctionField k F :=
  hAJ.choose

/-- Positive-genus hypothesis `1 ≤ genus k F` of an AJ-Gorenstein triple. -/
theorem IsAJGorenstein.one_le_genus (hAJ : IsAJGorenstein k F Q P) : 1 ≤ genus k F :=
  hAJ.choose_spec.1

/-- Rationality `Q.degree = 1` of the base place `Q` in an AJ-Gorenstein triple. -/
theorem IsAJGorenstein.degree_point (hAJ : IsAJGorenstein k F Q P) : Q.degree = 1 :=
  hAJ.choose_spec.2.1

/-- Rationality `(P i).degree = 1` of every evaluation place in an AJ-Gorenstein triple. -/
theorem IsAJGorenstein.degree_eval (hAJ : IsAJGorenstein k F Q P) (i : ι) : (P i).degree = 1 :=
  hAJ.choose_spec.2.2.1 i

/-- Injectivity of the evaluation place family `P : ι → Place k F`. -/
theorem IsAJGorenstein.injective_eval (hAJ : IsAJGorenstein k F Q P) : Function.Injective P :=
  hAJ.choose_spec.2.2.2.1

/-- Disjointness `P i ≠ Q` of every evaluation place from `Q`. -/
theorem IsAJGorenstein.ne_point (hAJ : IsAJGorenstein k F Q P) (i : ι) : P i ≠ Q :=
  hAJ.choose_spec.2.2.2.2.1 i

/-- Symmetry of the Weierstrass semigroup `H(Q)`. -/
theorem IsAJGorenstein.isSymmetricNumerical (hAJ : IsAJGorenstein k F Q P) :
    Q.weierstrassSemigroup.IsSymmetricNumerical :=
  hAJ.choose_spec.2.2.2.2.2.1

/-- Exactness of the constant field `k` in `F`, deduced from `Q.degree = 1`. -/
theorem IsAJGorenstein.isIntegrallyClosedIn (hAJ : IsAJGorenstein k F Q P) :
    IsIntegrallyClosedIn k F :=
  Q.isIntegrallyClosedIn_of_degree_eq_one hAJ.degree_point

/-- The Abel–Jacobi witness `f : Fˣ` satisfying `div(f) = D_P - |ι| Q`. -/
theorem IsAJGorenstein.exists_principal_eq (hAJ : IsAJGorenstein k F Q P) :
    ∃ f : Fˣ,
      Divisor.principal hAJ.isFunctionField f =
        Divisor.goppaEvalDivisor P - (Fintype.card ι : ℤ) • WeilDivisor.ofPoint Q :=
  hAJ.choose_spec.2.2.2.2.2.2

/-- Integer-cast identity `(ajThreshold k F n : ℤ) = n + 2 * genus k F - 2` when `1 ≤ genus k F`. -/
theorem IsAJGorenstein.natCast_ajThreshold (hAJ : IsAJGorenstein k F Q P) (n : ℕ) :
    (ajThreshold k F n : ℤ) = (n : ℤ) + 2 * (genus k F : ℤ) - 2 := by
  have hg := hAJ.one_le_genus
  rw [ajThreshold_def]
  omega

/-- The evaluation length `|ι|` belongs to the Weierstrass semigroup `H(Q)` of an AJ-Gorenstein
triple. -/
theorem IsAJGorenstein.card_mem_weierstrassSemigroup (hAJ : IsAJGorenstein k F Q P) :
    Fintype.card ι ∈ Q.weierstrassSemigroup := by
  obtain ⟨f, hf⟩ := hAJ.exists_principal_eq
  rw [Place.mem_weierstrassSemigroup_iff, Place.isPoleNumber_iff]
  refine ⟨(f : F), Units.ne_zero f, ?_, ?_⟩
  · have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff Q) hf
    rw [Divisor.coeff_principal, WeilDivisor.coeff_sub,
      Divisor.coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hAJ.ne_point i).symm,
      WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self] at hcoeff
    omega
  · intro R hRQ
    have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff R) hf
    rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne hRQ, mul_zero, sub_zero] at hcoeff
    rw [hcoeff]
    exact WeilDivisor.coeff_nonneg (Divisor.goppaEvalDivisor_nonneg P) R

/-- In an AJ-Gorenstein triple, `N Q - D_P` represents the canonical divisor class, where
`N = ajThreshold k F |ι|`. -/
theorem IsAJGorenstein.divisorClass_ajThreshold_sub_eq_canonicalClass
    (hAJ : IsAJGorenstein k F Q P) :
    (Place.orderSystem hAJ.isFunctionField).divisorClass
        ((ajThreshold k F (Fintype.card ι) : ℤ) • WeilDivisor.ofPoint Q -
          Divisor.goppaEvalDivisor P) =
      canonicalClass hAJ.isFunctionField hAJ.isIntegrallyClosedIn := by
  have hF := hAJ.isFunctionField
  have hg := hAJ.one_le_genus
  obtain ⟨f, hf⟩ := hAJ.exists_principal_eq
  have hcan :=
    (Q.isSymmetricNumerical_weierstrassSemigroup_iff_divisorClass_eq_canonicalClass hF
      hAJ.degree_point hg).mp hAJ.isSymmetricNumerical
  have hsplit :
      (ajThreshold k F (Fintype.card ι) : ℤ) • WeilDivisor.ofPoint Q -
          Divisor.goppaEvalDivisor P =
        ((2 * genus k F - 2 : ℕ) : ℤ) • WeilDivisor.ofPoint Q - Divisor.principal hF f := by
    rw [hf, ajThreshold_def]
    have hcast :
        ((Fintype.card ι + 2 * genus k F - 2 : ℕ) : ℤ) =
          ((2 * genus k F - 2 : ℕ) : ℤ) + (Fintype.card ι : ℤ) := by omega
    rw [hcast, add_smul]
    abel
  rw [hsplit, map_sub, (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨f, rfl⟩, sub_zero, hcan]

/-- In an AJ-Gorenstein triple, `N Q - D_P` is the divisor of a nonzero Weil differential. -/
theorem IsAJGorenstein.exists_weilDifferential_isGreatest (hAJ : IsAJGorenstein k F Q P) :
    ∃ ω ∈ weilDifferentialSpace k F, ω ≠ 0 ∧
      IsGreatest {E : Divisor k F | ω ∈ weilDifferentialFiltration E}
        ((ajThreshold k F (Fintype.card ι) : ℤ) • WeilDivisor.ofPoint Q -
          Divisor.goppaEvalDivisor P) :=
  exists_isGreatest_of_divisorClass_eq_canonicalClass hAJ.isFunctionField hAJ.isIntegrallyClosedIn
    hAJ.divisorClass_ajThreshold_sub_eq_canonicalClass

end Accessors

end AJGorenstein

/-! ### One-point divisors, evaluation maps, codes, and zero rows -/

section OnePointCodes

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- The one-point divisor `h • Q` attached to a place `Q` and an integer `h`. -/
noncomputable def onePointDivisor (Q : Place k F) (h : ℤ) : Divisor k F :=
  h • WeilDivisor.ofPoint Q

/-- Definitional formula for `onePointDivisor`. -/
theorem onePointDivisor_def (Q : Place k F) (h : ℤ) :
    onePointDivisor Q h = h • WeilDivisor.ofPoint Q := rfl

/-- At any place `P ≠ Q`, the one-point divisor `h • Q` has coefficient `0`. -/
@[simp, grind =]
theorem coeff_onePointDivisor_of_ne {Q P : Place k F} (hPQ : P ≠ Q) (h : ℤ) :
    (onePointDivisor Q h).coeff P = 0 := by
  simp [onePointDivisor_def, hPQ]

/-- Degree of `onePointDivisor Q h` when `Q` is rational. -/
@[simp, grind =]
theorem degree_onePointDivisor {Q : Place k F} (hQ : Q.degree = 1) (h : ℤ) :
    Divisor.degree (onePointDivisor Q h) = h := by
  simp [onePointDivisor_def, hQ]

/-- The one-point evaluation map `ev_X : L(h Q) →ₗ[k] (ι → k)` at rational places `P i ≠ Q`. -/
noncomputable def onePointEvalLinearMap (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) (h : ℤ) :
    riemannRochSpace (onePointDivisor Q h) →ₗ[k] (ι → k) :=
  Divisor.goppaEvalLinearMap hP fun i ↦ coeff_onePointDivisor_of_ne (hPQ i) h

/-- Definitional formula for `onePointEvalLinearMap`. -/
theorem onePointEvalLinearMap_def (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) (h : ℤ) :
    onePointEvalLinearMap Q P hP hPQ h =
      Divisor.goppaEvalLinearMap hP fun i ↦ coeff_onePointDivisor_of_ne (hPQ i) h := rfl

/-- Coordinatewise application formula for `onePointEvalLinearMap`. -/
@[simp, grind =]
theorem onePointEvalLinearMap_apply (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) (h : ℤ)
    (f : riemannRochSpace (onePointDivisor Q h)) (i : ι) :
    onePointEvalLinearMap Q P hP hPQ h f i =
      (P i).evalAtRational (hP i)
        ⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_onePointDivisor_of_ne (hPQ i) h) f.2⟩ := by
  rw [onePointEvalLinearMap_def, Divisor.goppaEvalLinearMap_apply]

/-- The one-point algebraic-geometry code `C_X(h Q) = ev_X(L(h Q)) : LinearCode k ι`. -/
noncomputable def onePointCode (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) (h : ℤ) : LinearCode k ι :=
  Divisor.goppaEvalCode hP fun i ↦ coeff_onePointDivisor_of_ne (hPQ i) h

/-- Definitional formula for `onePointCode`. -/
theorem onePointCode_def (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) (h : ℤ) :
    onePointCode Q P hP hPQ h =
      Divisor.goppaEvalCode hP fun i ↦ coeff_onePointDivisor_of_ne (hPQ i) h := rfl

/-- Membership in `onePointCode` is existence of a preimage in `L(h Q)`. -/
@[simp, grind =]
theorem mem_onePointCode_iff {Q : Place k F} {P : ι → Place k F}
    {hP : ∀ i : ι, (P i).degree = 1} {hPQ : ∀ i : ι, P i ≠ Q} {h : ℤ} {c : ι → k} :
    c ∈ onePointCode Q P hP hPQ h ↔
      ∃ f : riemannRochSpace (onePointDivisor Q h),
        onePointEvalLinearMap Q P hP hPQ h f = c := by
  rw [onePointCode_def, Divisor.mem_goppaEvalCode_iff, onePointEvalLinearMap_def]

/-- Monotonicity of one-point codes: `h₁ ≤ h₂ → C_X(h₁ Q) ≤ C_X(h₂ Q)`. -/
theorem onePointCode_mono (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) {h₁ h₂ : ℤ} (h : h₁ ≤ h₂) :
    onePointCode Q P hP hPQ h₁ ≤ onePointCode Q P hP hPQ h₂ := by
  intro c hc
  obtain ⟨f, rfl⟩ := mem_onePointCode_iff.mp hc
  rw [mem_onePointCode_iff]
  have hle : onePointDivisor Q h₁ ≤ onePointDivisor Q h₂ :=
    zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg Q) h
  exact ⟨⟨f.1, riemannRochSpace_mono hle f.2⟩,
    funext fun i ↦ by simp only [onePointEvalLinearMap_apply]⟩

/-- The constant function `1` belongs to `L(h Q)` whenever `0 ≤ h`. -/
theorem one_mem_riemannRochSpace_onePointDivisor (Q : Place k F) {h : ℤ} (hh : 0 ≤ h) :
    (1 : F) ∈ riemannRochSpace (onePointDivisor Q h) := by
  refine riemannRochSpace_mono (D := 0) (zsmul_nonneg (WeilDivisor.ofPoint_nonneg Q) hh) ?_
  exact mem_riemannRochSpace_iff.mpr fun R ↦ by
    rw [WeilDivisor.coeff_zero, WithZero.exp_zero, map_one]

/-- The all-ones word `fun _ ↦ 1` belongs to `C_X(h Q)` whenever `0 ≤ h`. -/
theorem one_mem_onePointCode (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) {h : ℤ} (hh : 0 ≤ h) :
    (fun _ : ι ↦ (1 : k)) ∈ onePointCode Q P hP hPQ h := by
  rw [mem_onePointCode_iff]
  refine ⟨⟨1, one_mem_riemannRochSpace_onePointDivisor Q hh⟩, funext fun i ↦ ?_⟩
  rw [onePointEvalLinearMap_apply]
  have hone :
      (⟨(1 : F), Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_onePointDivisor_of_ne (hPQ i) h)
        (one_mem_riemannRochSpace_onePointDivisor Q hh)⟩ : (P i).integers) =
        algebraMap k (P i).integers 1 := by
    apply Subtype.ext
    simp
  rw [hone, Place.evalAtRational_algebraMap]

/-- The `j`-th nongap code `C_j = C_X(λ_j Q)`. -/
noncomputable def nongapCode (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) (j : ℕ) : LinearCode k ι :=
  onePointCode Q P hP hPQ (Q.weierstrassNongap j)

/-- Definitional formula for `nongapCode`. -/
theorem nongapCode_def (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) (j : ℕ) :
    nongapCode Q P hP hPQ j = onePointCode Q P hP hPQ (Q.weierstrassNongap j) := rfl

/-- Between consecutive nongaps `λ_j ≤ h < λ_{j + 1}`, the one-point code `C_X(h Q)` equals
`C_j = C_X(λ_j Q)`. -/
theorem onePointCode_eq_nongapCode (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) {j : ℕ} {h : ℤ}
    (hlo : (Q.weierstrassNongap j : ℤ) ≤ h) (hhi : h < Q.weierstrassNongap (j + 1)) :
    onePointCode Q P hP hPQ h = nongapCode Q P hP hPQ j := by
  have hm0 : 0 ≤ h := le_trans (Nat.cast_nonneg _) hlo
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, h = m := ⟨h.toNat, (Int.toNat_of_nonneg hm0).symm⟩
  have hrr := Q.riemannRochSpace_eq_of_lt_weierstrassNongap (j := j) (m := m)
    (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  ext c
  rw [nongapCode_def, mem_onePointCode_iff, mem_onePointCode_iff]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨⟨f.1, hrr ▸ f.2⟩, funext fun i ↦ ?_⟩
    simp only [onePointEvalLinearMap_apply]
  · rintro ⟨f, rfl⟩
    refine ⟨⟨f.1, hrr.symm ▸ f.2⟩, funext fun i ↦ ?_⟩
    simp only [onePointEvalLinearMap_apply]

/-- The `(j, s)`-entry `M_{j, s} = M_s(C_j)` of the zero diagram (`1`-indexed in `s`). -/
noncomputable def zeroRowEntry (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) (j s : ℕ) : ℕ :=
  generalizedCoweight (nongapCode Q P hP hPQ j) s

/-- Definitional formula for `zeroRowEntry`. -/
theorem zeroRowEntry_def (Q : Place k F) (P : ι → Place k F)
    (hP : ∀ i : ι, (P i).degree = 1) (hPQ : ∀ i : ι, P i ≠ Q) (j s : ℕ) :
    zeroRowEntry Q P hP hPQ j s = generalizedCoweight (nongapCode Q P hP hPQ j) s := rfl

/-- The evaluation subdivisor `D_U = ∑ i ∈ U, P_i` attached to a finset `U : Finset ι`. -/
noncomputable def evalSubdivisor (P : ι → Place k F) (U : Finset ι) : Divisor k F :=
  ∑ i ∈ U, WeilDivisor.ofPoint (P i)

/-- Definitional formula for `evalSubdivisor`. -/
theorem evalSubdivisor_def (P : ι → Place k F) (U : Finset ι) :
    evalSubdivisor P U = ∑ i ∈ U, WeilDivisor.ofPoint (P i) := rfl

/-- `evalSubdivisor P U` is effective. -/
@[simp]
theorem evalSubdivisor_nonneg (P : ι → Place k F) (U : Finset ι) : 0 ≤ evalSubdivisor P U :=
  Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (P i)

/-- Degree of `evalSubdivisor P U` when every `P i` is rational. -/
@[simp, grind =]
theorem degree_evalSubdivisor {P : ι → Place k F} (hP : ∀ i : ι, (P i).degree = 1)
    (U : Finset ι) :
    Divisor.degree (evalSubdivisor P U) = U.card := by
  rw [evalSubdivisor_def, map_sum]
  simp [hP]

/-- `evalSubdivisor P Finset.univ` equals `Divisor.goppaEvalDivisor P`. -/
@[simp]
theorem evalSubdivisor_univ [Fintype ι] (P : ι → Place k F) :
    evalSubdivisor P Finset.univ = Divisor.goppaEvalDivisor P := by
  rw [evalSubdivisor_def, Divisor.goppaEvalDivisor_def]

/-- Complement relation `D_U + D_{univ \ U} = D_P`. -/
theorem evalSubdivisor_add_compl [Fintype ι] [DecidableEq ι] (P : ι → Place k F) (U : Finset ι) :
    evalSubdivisor P U + evalSubdivisor P (Finset.univ \ U) = Divisor.goppaEvalDivisor P := by
  rw [evalSubdivisor_def, evalSubdivisor_def, Divisor.goppaEvalDivisor_def, add_comm,
    Finset.sum_sdiff (Finset.subset_univ U)]

end OnePointCodes

/-! ### Injectivity and the semigroup window dimension formula -/

section WindowFormula

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {Q : Place k F} {P : ι → Place k F}

/-- **Window formula, part (i)**: in an AJ-Gorenstein triple, if `h < |ι|`, then the evaluation
map `ev_X : L(h Q) →ₗ[k] (ι → k)` is injective. -/
theorem onePointEvalLinearMap_injective_of_lt_card (hAJ : IsAJGorenstein k F Q P) {h : ℤ}
    (hh : h < Fintype.card ι) :
    Function.Injective (onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point h) := by
  refine Divisor.goppaEvalLinearMap_injective_of_degree_lt hAJ.isFunctionField
    hAJ.injective_eval hAJ.degree_eval _ ?_
  rw [degree_onePointDivisor hAJ.degree_point]
  exact hh

/-- Dimension difference formula `dim C_X(h Q) = ℓ(h Q) - ℓ((h - |ι|) Q)` for every `h : ℤ`
in an AJ-Gorenstein triple. -/
theorem finrank_onePointCode_eq_dim_sub (hAJ : IsAJGorenstein k F Q P) (h : ℤ) :
    Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) =
      (onePointDivisor Q h).dim - (onePointDivisor Q (h - Fintype.card ι)).dim := by
  have hF := hAJ.isFunctionField
  rw [onePointCode_def, Divisor.finrank_goppaEvalCode hF hAJ.injective_eval hAJ.degree_eval]
  obtain ⟨f, hf⟩ := hAJ.exists_principal_eq
  have hlin : (Place.orderSystem hF).LinearlyEquivalent
      (onePointDivisor Q h - Divisor.goppaEvalDivisor P)
      (onePointDivisor Q (h - Fintype.card ι)) := by
    rw [Divisor.linearlyEquivalent_iff hF]
    refine ⟨f⁻¹, ?_⟩
    rw [Divisor.principal_inv, hf, onePointDivisor_def, onePointDivisor_def, sub_smul]
    abel
  rw [Divisor.dim_eq_of_linearlyEquivalent hF hlin]

/-- **Window formula, part (ii)**: in an AJ-Gorenstein triple, for every `h : ℤ` (in particular
for `0 ≤ h ≤ N`), `dim C_X(h Q) = #(H(Q) ∩ (h - n, h])`. -/
theorem finrank_onePointCode_eq_ncard_window (hAJ : IsAJGorenstein k F Q P) (h : ℤ) :
    Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) =
      {m : ℕ | m ∈ Q.weierstrassSemigroup ∧ h - (Fintype.card ι : ℤ) < (m : ℤ) ∧
        (m : ℤ) ≤ h}.ncard := by
  rw [finrank_onePointCode_eq_dim_sub hAJ h, onePointDivisor_def, onePointDivisor_def]
  exact Q.dim_zsmul_ofPoint_sub_eq_ncard hAJ.isFunctionField hAJ.degree_point (by omega)

/-- `Finset`-filtered version of the window formula for `0 ≤ h`:
`dim C_X(h Q) = #{m ∈ Finset.range (h.toNat + 1) | h - n < m ∧ m ∈ H(Q)}`. -/
theorem finrank_onePointCode_eq_card_window (hAJ : IsAJGorenstein k F Q P) {h : ℤ} (hh : 0 ≤ h)
    [DecidablePred (· ∈ Q.weierstrassSemigroup)] :
    Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) =
      ((Finset.range (h.toNat + 1)).filter
        (fun m : ℕ ↦ m ∈ Q.weierstrassSemigroup ∧ h - (Fintype.card ι : ℤ) < (m : ℤ))).card := by
  rw [finrank_onePointCode_eq_ncard_window hAJ h, ← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
  constructor
  · rintro ⟨hmS, hlo, hhi⟩
    exact ⟨by omega, hmS, hlo⟩
  · rintro ⟨hlt, hmS, hlo⟩
    exact ⟨hmS, hlo, by omega⟩

/-- On the injective range `λ_j < |ι|`, the `j`-th nongap code `C_j = C_X(λ_j Q)` has dimension
`j + 1`. -/
theorem finrank_nongapCode_of_lt_card (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap j < Fintype.card ι) :
    Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) = j + 1 := by
  rw [nongapCode_def, onePointCode_def, Divisor.finrank_goppaEvalCode_of_degree_lt
      hAJ.isFunctionField hAJ.injective_eval hAJ.degree_eval _
      (by rw [degree_onePointDivisor hAJ.degree_point]; exact_mod_cast hj),
    onePointDivisor_def, Q.dim_weierstrassNongap hAJ.isFunctionField hAJ.degree_point j]

/-- Complementary dimensions along the one-point flag: for every `h : ℤ`,
`dim C_X(h Q) + dim C_X((N - h) Q) = |ι|` where `N = ajThreshold k F |ι|`. -/
theorem finrank_onePointCode_add_compl (hAJ : IsAJGorenstein k F Q P) (h : ℤ) :
    Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) +
      Module.finrank k
        (onePointCode Q P hAJ.degree_eval hAJ.ne_point
          ((ajThreshold k F (Fintype.card ι) : ℤ) - h)) =
      Fintype.card ι := by
  have hF := hAJ.isFunctionField
  have hex := hAJ.isIntegrallyClosedIn
  obtain ⟨ω, hωmem, hω0, hW⟩ := hAJ.exists_weilDifferential_isGreatest
  set W : Divisor k F :=
    (ajThreshold k F (Fintype.card ι) : ℤ) • WeilDivisor.ofPoint Q - Divisor.goppaEvalDivisor P
  have hWRR : W.IsRiemannRochDivisor (genus k F) :=
    isRiemannRochDivisor_of_isGreatest_mem_weilDifferentialFiltration hF hex hW
  have hrr1 := Divisor.isRiemannRochDivisor_iff.mp hWRR (onePointDivisor Q h)
  have hrr2 := Divisor.isRiemannRochDivisor_iff.mp hWRR
    (onePointDivisor Q ((ajThreshold k F (Fintype.card ι) : ℤ) - h))
  have hw1 : W - onePointDivisor Q h =
      onePointDivisor Q ((ajThreshold k F (Fintype.card ι) : ℤ) - h) -
        Divisor.goppaEvalDivisor P := by
    simp only [W, onePointDivisor_def, sub_smul]
    abel
  have hw2 : W - onePointDivisor Q ((ajThreshold k F (Fintype.card ι) : ℤ) - h) =
      onePointDivisor Q h - Divisor.goppaEvalDivisor P := by
    simp only [W, onePointDivisor_def, sub_smul]
    abel
  rw [hw1, degree_onePointDivisor hAJ.degree_point] at hrr1
  rw [hw2, degree_onePointDivisor hAJ.degree_point] at hrr2
  rw [onePointCode_def, Divisor.finrank_goppaEvalCode hF hAJ.injective_eval hAJ.degree_eval,
    onePointCode_def, Divisor.finrank_goppaEvalCode hF hAJ.injective_eval hAJ.degree_eval]
  have hN := hAJ.natCast_ajThreshold (Fintype.card ι)
  have hle1 := Divisor.dim_mono hF
    (sub_le_self (onePointDivisor Q h) (Divisor.goppaEvalDivisor_nonneg P))
  have hle2 := Divisor.dim_mono hF
    (sub_le_self (onePointDivisor Q ((ajThreshold k F (Fintype.card ι) : ℤ) - h))
      (Divisor.goppaEvalDivisor_nonneg P))
  omega

/-- Beyond `N = ajThreshold k F |ι|`, the one-point code `C_X(h Q)` fills the entire ambient
space `ι → k`. -/
theorem onePointCode_eq_top_of_ajThreshold_lt (hAJ : IsAJGorenstein k F Q P) {h : ℤ}
    (hh : (ajThreshold k F (Fintype.card ι) : ℤ) < h) :
    onePointCode Q P hAJ.degree_eval hAJ.ne_point h = ⊤ := by
  have hF := hAJ.isFunctionField
  have hsum := finrank_onePointCode_add_compl hAJ h
  have hneg : onePointDivisor Q ((ajThreshold k F (Fintype.card ι) : ℤ) - h) < 0 :=
    WeilDivisor.zsmul_ofPoint_lt_zero Q (by omega)
  have hdim0 : Module.finrank k
      (onePointCode Q P hAJ.degree_eval hAJ.ne_point
        ((ajThreshold k F (Fintype.card ι) : ℤ) - h)) = 0 := by
    rw [onePointCode_def, Divisor.finrank_goppaEvalCode hF hAJ.injective_eval hAJ.degree_eval,
      Divisor.dim_eq_zero_of_lt_zero hF hneg]
    simp
  rw [hdim0, add_zero] at hsum
  apply Submodule.eq_top_of_finrank_eq
  simpa [Module.finrank_fintype_fun_eq_card] using hsum

end WindowFormula

end Papers.arxiv_2608_29508
