module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import Papers.arxiv_2607_08389.KaplanskySantharoubane
public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.LinearCombination

/-!
# Graded $q$-Pre-Lie Witt Algebra Module Structure and Indecomposability (Section 3.1)

This module formalizes the first half of Section 3.1 of Chengyang Lu and Yanyong Hong,
"On $q$-pre-Lie algebras" (`arXiv:2607.08389v3`): graded $q$-pre-Lie structures on the Witt
algebra (`q ≠ 0` from Definition 2.1), Lemma `\ref{lem-phi}`, Proposition `\ref{formula}`,
Lemma `\ref{lem-weight rep}`, and Proposition `\ref{assump}` (showing `(S, q L_∘)` is an
indecomposable weight module isomorphic to one of `V_α`, `V^β`, or `V_{α,β}`), proved over
standard Lean axioms.

## Main declarations

* `wittGradedMul`, `IsGradedWittQPreLie`, `exists_wittGradedMul_of_isGradedWittQPreLie`:
  graded bilinear products `W_m ∘ W_n = φ(m, n) W_{m + n}` on `WittAlgebra k`.
* `isCompatibleQPreLie_wittGradedMul_iff`: Lemma `\ref{lem-phi}` characterizing graded
  compatible $q$-pre-Lie structures (`q ≠ 0`) via Eqs. (\ref{phi1})–(\ref{phi2}).
* `not_exists_isGradedWittQPreLie_zero`: immediate consequence of `q ∈ k^\times` in Definition 2.1
  (no graded compatible $0$-pre-Lie algebra structure exists on `WittAlgebra k`).
* `wittGraded_formula`: Proposition `\ref{formula}` (`q φ(0, 0) + (1 - q) m = q φ(m, 0)`).
* `WittScaledRep`, `wittScaledRep_weightSpace`, `isWittWeightRep_wittScaledRep`,
  `isIndecomposable_wittScaledRep`, `exists_iso_standard_of_wittGraded`:
  Lemma `\ref{lem-weight rep}` and Proposition `\ref{assump}`.

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex`: Section 3.1
  (`arXiv:2607.08389v3`, lines 1044–1186 within lines 1044–1365), labels `\label{graded-circ}`,
  and `\label{assump}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule LinearMap

section GradedWittSetup

/-- Graded bilinear multiplication on `WittAlgebra k` induced by `φ : ℤ → ℤ → k`, satisfying
`W_m ∘ W_n = φ(m, n) • W_{m + n}`. -/
def wittGradedMul {k : Type*} [CommRing k] (φ : ℤ → ℤ → k) :
    WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k :=
  (wittBasis k).constr k fun m ↦ (wittBasis k).constr k fun n ↦ φ m n • W (m + n)

/-- Evaluation of `wittGradedMul φ` on Witt basis generators `W m` and `W n`. -/
@[simp] theorem wittGradedMul_W {k : Type*} [CommRing k] (φ : ℤ → ℤ → k) (m n : ℤ) :
    wittGradedMul φ (W m : WittAlgebra k) (W n : WittAlgebra k) = φ m n • W (m + n) := by
  rw [wittGradedMul, ← wittBasis_apply m, Module.Basis.constr_basis,
    ← wittBasis_apply n, Module.Basis.constr_basis]

/-- Commutator bracket of `wittGradedMul φ` on Witt basis generators. -/
theorem commBracket_wittGradedMul_W {k : Type*} [CommRing k] (φ : ℤ → ℤ → k) (m n : ℤ) :
    commBracket (wittGradedMul φ) (W m : WittAlgebra k) (W n : WittAlgebra k) =
      (φ m n - φ n m) • W (m + n) := by
  rw [commBracket_apply, wittGradedMul_W, wittGradedMul_W, add_comm n m, sub_smul]

/-- Predicate expressing that `mul` is a graded compatible $q$-pre-Lie algebra structure on
`WittAlgebra k` (`W_m ∘ W_n ∈ k • W_{m + n}`). -/
def IsGradedWittQPreLie {k : Type*} [CommRing k] (q : k)
    (mul : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k) : Prop :=
  IsCompatibleQPreLie q mul ∧ ∀ m n : ℤ, ∃ c : k, mul (W m) (W n) = c • W (m + n)

/-- Definitional unfolding of `IsGradedWittQPreLie`. -/
theorem isGradedWittQPreLie_def {k : Type*} [CommRing k] (q : k)
    (mul : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k) :
    IsGradedWittQPreLie q mul ↔
      IsCompatibleQPreLie q mul ∧ ∀ m n : ℤ, ∃ c : k, mul (W m) (W n) = c • W (m + n) :=
  Iff.rfl

/-- Evaluation form of `IsGradedWittQPreLie`. -/
@[simp] theorem isGradedWittQPreLie_iff {k : Type*} [CommRing k] (q : k)
    (mul : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k) :
    IsGradedWittQPreLie q mul ↔
      IsCompatibleQPreLie q mul ∧ ∀ m n : ℤ, ∃ c : k, mul (W m) (W n) = c • W (m + n) :=
  Iff.rfl

/-- Two `k`-bilinear maps out of `WittAlgebra k` agree if they agree on all pairs `(W m, W n)`. -/
theorem witt_bilinear_ext {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    {F G : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] M}
    (hW : ∀ m n : ℤ, F (W m) (W n) = G (W m) (W n)) : F = G := by
  apply (wittBasis k).ext; intro m
  apply (wittBasis k).ext; intro n
  simp [hW m n]

/-- Every graded compatible $q$-pre-Lie multiplication on `WittAlgebra k` is of the form
`wittGradedMul φ` for some `φ : ℤ → ℤ → k`. -/
theorem exists_wittGradedMul_of_isGradedWittQPreLie {k : Type*} [CommRing k] {q : k}
    {mul : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k}
    (h : IsGradedWittQPreLie q mul) :
    ∃ φ : ℤ → ℤ → k, mul = wittGradedMul φ := by
  choose φ hφ using h.2
  refine ⟨φ, witt_bilinear_ext fun m n ↦ ?_⟩
  rw [hφ m n, wittGradedMul_W]

/-- `wittGradedMul φ` automatically satisfies the grading condition of `IsGradedWittQPreLie`. -/
theorem isGradedWittQPreLie_wittGradedMul_iff {k : Type*} [CommRing k] (q : k)
    (φ : ℤ → ℤ → k) :
    IsGradedWittQPreLie q (wittGradedMul φ) ↔ IsCompatibleQPreLie q (wittGradedMul φ) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m n ↦ ⟨φ m n, wittGradedMul_W φ m n⟩⟩⟩

private lemma witt_trilinear_eq_zero_of_W {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (T : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] M)
    (hW : ∀ m n l : ℤ, T (W m) (W n) (W l) = 0) (x y z : WittAlgebra k) :
    T x y z = 0 := by
  have h1 : ∀ m n : ℤ, (T (W m) (W n) : WittAlgebra k →ₗ[k] M) = 0 := fun m n ↦ by
    apply (wittBasis k).ext; intro l; simp [hW m n l]
  have h2 : ∀ m : ℤ, (T (W m) : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] M) = 0 := fun m ↦ by
    apply (wittBasis k).ext; intro n; simp [h1 m n]
  have h3 : T = 0 := by
    apply (wittBasis k).ext; intro m; simp [h2 m]
  rw [h3]; simp

/-- Lemma `\ref{lem-phi}`: for `q ≠ 0`, `wittGradedMul φ` is a compatible $q$-pre-Lie algebra
structure on `WittAlgebra k` if and only if `φ` satisfies Eqs. (\ref{phi1}) and (\ref{phi2}). -/
theorem isCompatibleQPreLie_wittGradedMul_iff {k : Type*} [CommRing k] {q : k} (hq0 : q ≠ 0)
    (φ : ℤ → ℤ → k) :
    IsCompatibleQPreLie q (wittGradedMul φ) ↔
      (∀ m n : ℤ, φ m n - φ n m = ((n - m : ℤ) : k)) ∧
      (∀ m n l : ℤ, ((n - m : ℤ) : k) * φ (m + n) l =
        q * (φ n l * φ m (n + l) - φ m l * φ n (m + l))) := by
  constructor
  · intro hcompat
    obtain ⟨hqpre, hcomm⟩ := (isCompatibleQPreLie_def q (wittGradedMul φ)).mp hcompat
    refine ⟨fun m n ↦ ?_, fun m n l ↦ ?_⟩
    · have hc := hcomm (W m) (W n)
      rw [commBracket_wittGradedMul_W, wittBracket_W] at hc
      have hcoeff := congrArg (fun x : WittAlgebra k ↦ (wittBasis k).repr x (m + n)) hc
      simp only [map_smul, wittBasis_repr_W, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same] at hcoeff
      exact hcoeff
    · have h1 := hqpre.eq_one (W m) (W n) (W l)
      rw [hcomm (W m) (W n), wittBracket_W] at h1
      simp only [wittGradedMul_W, map_smul, LinearMap.smul_apply, smul_smul,
        show m + (n + l) = m + n + l by omega, show n + (m + l) = m + n + l by omega] at h1
      have hcoeff := congrArg (fun x : WittAlgebra k ↦ (wittBasis k).repr x (m + n + l)) h1
      simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
        wittBasis_repr_W, Finsupp.single_eq_same, mul_one] at hcoeff
      exact hcoeff.symm
  · rintro ⟨hphi1, hphi2⟩
    have hcomm : ∀ x y : WittAlgebra k, commBracket (wittGradedMul φ) x y = ⁅x, y⁆ := by
      let F : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k :=
        { toFun := fun x ↦
            { toFun := fun y ↦ commBracket (wittGradedMul φ) x y - ⁅x, y⁆
              map_add' := fun y₁ y₂ ↦ by
                simp only [commBracket_apply, map_add, lie_add]; abel
              map_smul' := fun r y ↦ by
                simp only [RingHom.id_apply, commBracket_apply, map_smul, lie_smul, smul_sub] }
          map_add' := fun x₁ x₂ ↦ by
            ext y; simp [commBracket_apply, add_lie]; abel
          map_smul' := fun r x ↦ by
            ext y; simp [commBracket_apply, smul_lie, smul_sub] }
      have hF : F = 0 := witt_bilinear_ext fun m n ↦ by
        change commBracket (wittGradedMul φ) (W m) (W n) - ⁅(W m : WittAlgebra k), W n⁆ = 0
        rw [commBracket_wittGradedMul_W, wittBracket_W, hphi1 m n, sub_self]
      intro x y
      exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun hF x) y)
    refine (isCompatibleQPreLie_def q (wittGradedMul φ)).mpr ⟨?_, hcomm⟩
    rw [isQPreLie_iff]
    refine ⟨hq0, ?_, ?_⟩
    · let T₁ : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k :=
        { toFun := fun x ↦
            { toFun := fun y ↦
                { toFun := fun z ↦
                    q • (wittGradedMul φ x (wittGradedMul φ y z) -
                      wittGradedMul φ y (wittGradedMul φ x z)) -
                      wittGradedMul φ (commBracket (wittGradedMul φ) x y) z
                  map_add' := fun z₁ z₂ ↦ by
                    simp only [map_add, smul_sub, smul_add]; abel
                  map_smul' := fun r z ↦ by
                    simp only [RingHom.id_apply, map_smul, smul_sub, smul_comm r q] }
              map_add' := fun y₁ y₂ ↦ by
                ext z
                simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
                  commBracket_apply, map_add, map_sub, LinearMap.sub_apply, smul_sub, smul_add]
                abel
              map_smul' := fun r y ↦ by
                ext z
                simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                  commBracket_apply, map_smul, map_sub, LinearMap.sub_apply, smul_sub,
                  smul_comm r q] }
          map_add' := fun x₁ x₂ ↦ by
            ext y z
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
              commBracket_apply, map_add, map_sub, LinearMap.sub_apply, smul_sub, smul_add]
            abel
          map_smul' := fun r x ↦ by
            ext y z
            simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              commBracket_apply, map_smul, map_sub, LinearMap.sub_apply, smul_sub,
              smul_comm r q] }
      intro a b c
      refine sub_eq_zero.mp (witt_trilinear_eq_zero_of_W T₁ (fun m n l ↦ ?_) a b c)
      change q • (wittGradedMul φ (W m) (wittGradedMul φ (W n) (W l)) -
        wittGradedMul φ (W n) (wittGradedMul φ (W m) (W l))) -
        wittGradedMul φ (commBracket (wittGradedMul φ) (W m) (W n)) (W l) = 0
      rw [hcomm (W m) (W n), wittBracket_W]
      simp only [wittGradedMul_W, map_smul, LinearMap.smul_apply, smul_smul,
        show m + (n + l) = m + n + l by omega, show n + (m + l) = m + n + l by omega,
        hphi2 m n l]
      module
    · let T₂ : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k :=
        { toFun := fun x ↦
            { toFun := fun y ↦
                { toFun := fun z ↦
                    (q - 1) • (wittGradedMul φ (commBracket (wittGradedMul φ) x y) z +
                      wittGradedMul φ (commBracket (wittGradedMul φ) y z) x +
                      wittGradedMul φ (commBracket (wittGradedMul φ) z x) y)
                  map_add' := fun z₁ z₂ ↦ by
                    simp only [commBracket_apply, map_add, map_sub, LinearMap.add_apply,
                      LinearMap.sub_apply, smul_add]; abel
                  map_smul' := fun r z ↦ by
                    simp only [RingHom.id_apply, commBracket_apply, map_smul, map_sub,
                      LinearMap.smul_apply, LinearMap.sub_apply, smul_add, smul_comm r (q - 1)] }
              map_add' := fun y₁ y₂ ↦ by
                ext z
                simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, commBracket_apply,
                  map_add, map_sub, LinearMap.sub_apply, smul_add]
                abel
              map_smul' := fun r y ↦ by
                ext z
                simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                  commBracket_apply, map_smul, map_sub, LinearMap.sub_apply, smul_add,
                  smul_comm r (q - 1)] }
          map_add' := fun x₁ x₂ ↦ by
            ext y z
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, commBracket_apply,
              map_add, map_sub, LinearMap.sub_apply, smul_add]
            abel
          map_smul' := fun r x ↦ by
            ext y z
            simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              commBracket_apply, map_smul, map_sub, LinearMap.sub_apply, smul_add,
              smul_comm r (q - 1)] }
      intro a b c
      refine witt_trilinear_eq_zero_of_W T₂ (fun m n l ↦ ?_) a b c
      change (q - 1) • (wittGradedMul φ (commBracket (wittGradedMul φ) (W m) (W n)) (W l) +
        wittGradedMul φ (commBracket (wittGradedMul φ) (W n) (W l)) (W m) +
        wittGradedMul φ (commBracket (wittGradedMul φ) (W l) (W m)) (W n)) = 0
      rw [hcomm (W m) (W n), hcomm (W n) (W l), hcomm (W l) (W m), wittBracket_W, wittBracket_W,
        wittBracket_W]
      simp only [wittGradedMul_W, map_smul, LinearMap.smul_apply, smul_smul,
        show n + l + m = m + n + l by omega, show l + m + n = m + n + l by omega,
        ← add_smul]
      have hcyc : (q - 1) * (((n - m : ℤ) : k) * φ (m + n) l +
          ((l - n : ℤ) : k) * φ (n + l) m + ((m - l : ℤ) : k) * φ (l + m) n) = 0 := by
        have e1 := hphi2 m n l
        have e2 := hphi2 n l m
        have e3 := hphi2 l m n
        have d1 : φ m (n + l) - φ (n + l) m = ((n + l - m : ℤ) : k) := hphi1 m (n + l)
        have d2 : φ n (l + m) - φ (l + m) n = ((l + m - n : ℤ) : k) := hphi1 n (l + m)
        have d3 : φ l (m + n) - φ (m + n) l = ((m + n - l : ℤ) : k) := hphi1 l (m + n)
        have s1 : φ n l - φ l n = ((l - n : ℤ) : k) := hphi1 n l
        have s2 : φ l m - φ m l = ((m - l : ℤ) : k) := hphi1 l m
        have s3 : φ m n - φ n m = ((n - m : ℤ) : k) := hphi1 m n
        have hS :
            ((n - m : ℤ) : k) * φ (m + n) l + ((l - n : ℤ) : k) * φ (n + l) m +
              ((m - l : ℤ) : k) * φ (l + m) n =
            q * (((n - m : ℤ) : k) * φ (m + n) l + ((l - n : ℤ) : k) * φ (n + l) m +
              ((m - l : ℤ) : k) * φ (l + m) n) := by
          calc
            ((n - m : ℤ) : k) * φ (m + n) l + ((l - n : ℤ) : k) * φ (n + l) m +
                ((m - l : ℤ) : k) * φ (l + m) n =
                q * (φ n l * φ m (n + l) - φ m l * φ n (m + l)) +
                  q * (φ l m * φ n (l + m) - φ n m * φ l (n + m)) +
                  q * (φ m n * φ l (m + n) - φ l n * φ m (l + n)) := by
              rw [e1, e2, e3]
            _ = q * (φ m (n + l) * (φ n l - φ l n) + φ n (l + m) * (φ l m - φ m l) +
                  φ l (m + n) * (φ m n - φ n m)) := by
              rw [show m + l = l + m by omega, show n + m = m + n by omega,
                show l + n = n + l by omega]
              ring
            _ = q * ((φ (n + l) m + ((n + l - m : ℤ) : k)) * ((l - n : ℤ) : k) +
                  (φ (l + m) n + ((l + m - n : ℤ) : k)) * ((m - l : ℤ) : k) +
                  (φ (m + n) l + ((m + n - l : ℤ) : k)) * ((n - m : ℤ) : k)) := by
              rw [s1, s2, s3, eq_add_of_sub_eq' d1, eq_add_of_sub_eq' d2, eq_add_of_sub_eq' d3]
            _ = q * (((n - m : ℤ) : k) * φ (m + n) l + ((l - n : ℤ) : k) * φ (n + l) m +
                  ((m - l : ℤ) : k) * φ (l + m) n) := by
              push_cast; ring
        linear_combination -hS
      rw [hcyc, zero_smul]

/-- There are no graded compatible $0$-pre-Lie algebra structures on `WittAlgebra k`, holding
directly from `q ∈ k^\times` in Definition 2.1 (`arXiv:2607.08389v3`). -/
theorem not_exists_isGradedWittQPreLie_zero {k : Type*} [CommRing k] :
    ¬ ∃ mul : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k,
      IsGradedWittQPreLie (0 : k) mul := by
  rintro ⟨mul, hmul⟩
  exact hmul.1.ne_zero rfl

end GradedWittSetup

section FormulaAndScaledRep

/-- Proposition `\ref{formula}`: For `q ≠ 1`, any graded compatible $q$-pre-Lie algebra
structure `wittGradedMul φ` over a characteristic-zero field `k` satisfies
`q * φ 0 0 + (1 - q) * m = q * φ m 0` for all `m : ℤ`. -/
theorem wittGraded_formula {k : Type*} [Field k] [CharZero k] {q : k} (hq1 : q ≠ 1)
    {φ : ℤ → ℤ → k} (hφ : IsCompatibleQPreLie q (wittGradedMul φ)) (m : ℤ) :
    q * φ 0 0 + (1 - q) * (m : k) = q * φ m 0 := by
  have hq0 : q ≠ 0 := hφ.ne_zero
  obtain ⟨hphi1, hphi2⟩ := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hφ
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_ne : (m : k) ≠ 0 := Int.cast_ne_zero.mpr hm
    obtain ⟨ψ, hψ_def⟩ : ∃ ψ : ℤ → ℤ → k, ψ = fun a b ↦ (m : k)⁻¹ * φ (a * m) (b * m) :=
      ⟨_, rfl⟩
    have hψ1 : ∀ a b : ℤ, ψ a b - ψ b a = ((b - a : ℤ) : k) := fun a b ↦ by
      rw [hψ_def, ← mul_sub, hphi1 (a * m) (b * m)]
      push_cast; field_simp [hm_ne]
    have hψ2 : ∀ a b c : ℤ, ((b - a : ℤ) : k) * ψ (a + b) c =
        q * (ψ b c * ψ a (b + c) - ψ a c * ψ b (a + c)) := fun a b c ↦ by
      rw [hψ_def]
      have h := hphi2 (a * m) (b * m) (c * m)
      rw [show a * m + b * m = (a + b) * m by ring, show b * m + c * m = (b + c) * m by ring,
        show a * m + c * m = (a + c) * m by ring] at h
      have hmul : ((b - a : ℤ) : k) * ((m : k)⁻¹ * φ ((a + b) * m) (c * m)) =
          (m : k)⁻¹ * ((m : k)⁻¹ * (((b * m - a * m : ℤ) : k) * φ ((a + b) * m) (c * m))) := by
        push_cast; field_simp [hm_ne]
      rw [hmul, h]
      ring
    have hψ_main : q * ψ 0 0 + (1 - q) = q * ψ 1 0 := by
      by_cases h10 : ψ 1 0 = 0
      · have h01 : ψ 0 1 = 1 := by
          have h := hψ1 0 1
          rw [h10, sub_zero, sub_zero, Int.cast_one] at h
          exact h
        have h11_ne : ψ 1 1 ≠ 0 := by
          intro h11
          have h := hψ2 (-1) 1 1
          rw [show (-1 + 1 : ℤ) = 0 by decide, h01, h11, h10, zero_mul, mul_zero,
            sub_self, mul_zero] at h
          norm_num at h
        have h02 : q * ψ 0 2 = q + 1 := by
          have h := hψ2 0 1 1
          simp only [sub_zero, Int.cast_one, one_mul, Int.reduceAdd, h01] at h
          have hfac : (q * ψ 0 2 - (q + 1)) * ψ 1 1 = 0 := by
            linear_combination -h
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h11_ne)
        have h20 : q * ψ 2 0 = 1 - q := by
          have h := hψ1 0 2
          have h' : ψ 0 2 = ψ 2 0 + 2 := by
            push_cast at h ⊢; linear_combination h
          rw [h', mul_add] at h02
          linear_combination h02
        have h20_ne : ψ 2 0 ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at h20
          exact hq1 (sub_eq_zero.mp h20.symm).symm
        have h := hψ2 0 2 0
        simp only [sub_zero, Int.cast_ofNat, zero_add, add_zero] at h
        have hfac : (2 - q * ψ 0 2 + q * ψ 0 0) * ψ 2 0 = 0 := by
          linear_combination h
        have hlin := (mul_eq_zero.mp hfac).resolve_right h20_ne
        rw [h02] at hlin
        rw [h10, mul_zero]
        linear_combination hlin
      · have h := hψ2 0 1 0
        simp only [sub_zero, Int.cast_one, one_mul, zero_add, add_zero] at h
        have h01 : ψ 0 1 = ψ 1 0 + 1 := by
          have hd := hψ1 0 1
          push_cast at hd ⊢; linear_combination hd
        rw [h01] at h
        have hfac : (q * ψ 0 0 + (1 - q) - q * ψ 1 0) * ψ 1 0 = 0 := by
          linear_combination h
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h10)
    have hm_mul : ∀ a b : ℤ, (m : k) * ψ a b = φ (a * m) (b * m) := fun a b ↦ by
      rw [hψ_def, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
    have hscaled := congrArg ((m : k) * ·) hψ_main
    rw [mul_add, mul_left_comm (m : k) q (ψ 0 0), hm_mul 0 0, zero_mul,
      mul_left_comm (m : k) q (ψ 1 0), hm_mul 1 0, one_mul, mul_comm (m : k) (1 - q),
      zero_mul] at hscaled
    exact hscaled

/-- Carrier type for the scaled left-multiplication representation `(S, q L_∘)` of `WittAlgebra k`
associated to a compatible $q$-pre-Lie structure `mul`. -/
structure WittScaledRep {k : Type*} [Field k] {q : k}
    {mul : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k}
    (_hcompat : IsCompatibleQPreLie q mul) where
  /-- Underlying Witt algebra element. -/
  toWitt : WittAlgebra k

namespace WittScaledRep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] {q : k}
  {mul : WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k}
  {hcompat : IsCompatibleQPreLie q mul}

/-- Extensionality for `WittScaledRep`. -/
@[ext] theorem ext {x y : WittScaledRep hcompat} (h : x.toWitt = y.toWitt) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

instance instAddCommGroup : AddCommGroup (WittScaledRep hcompat) where
  zero := ⟨0⟩
  add x y := ⟨x.toWitt + y.toWitt⟩
  neg x := ⟨-x.toWitt⟩
  sub x y := ⟨x.toWitt - y.toWitt⟩
  nsmul n x := ⟨n • x.toWitt⟩
  zsmul z x := ⟨z • x.toWitt⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

instance instInhabited : Inhabited (WittScaledRep hcompat) := ⟨0⟩

instance instModule : Module k (WittScaledRep hcompat) where
  smul r x := ⟨r • x.toWitt⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] theorem zero_toWitt : (0 : WittScaledRep hcompat).toWitt = 0 := by rfl
@[simp] theorem add_toWitt (x y : WittScaledRep hcompat) :
    (x + y).toWitt = x.toWitt + y.toWitt := by rfl
@[simp] theorem neg_toWitt (x : WittScaledRep hcompat) : (-x).toWitt = -x.toWitt := by rfl
@[simp] theorem sub_toWitt (x y : WittScaledRep hcompat) :
    (x - y).toWitt = x.toWitt - y.toWitt := by rfl
@[simp] theorem smul_toWitt (r : k) (x : WittScaledRep hcompat) :
    (r • x).toWitt = r • x.toWitt := by rfl

/-- Canonical `k`-linear equivalence `WittAlgebra k ≃ₗ[k] WittScaledRep hcompat`. -/
def ofWitt (hcompat : IsCompatibleQPreLie q mul) :
    WittAlgebra k ≃ₗ[k] WittScaledRep hcompat where
  toFun x := ⟨x⟩
  invFun x := x.toWitt
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp] theorem ofWitt_toWitt (x : WittScaledRep hcompat) :
    ofWitt hcompat x.toWitt = x := by rfl

@[simp] theorem toWitt_ofWitt (x : WittAlgebra k) :
    (ofWitt hcompat x).toWitt = x := by rfl

/-- Lie algebra homomorphism `WittAlgebra k →ₗ⁅k⁆ Module.End k (WittScaledRep hcompat)` given by
scaled left multiplication `x ↦ q • L_∘(x)`. -/
def scaledLeftMulHom (hcompat : IsCompatibleQPreLie q mul) :
    WittAlgebra k →ₗ⁅k⁆ Module.End k (WittScaledRep hcompat) :=
  { toFun := fun x ↦
      { toFun := fun y ↦ ⟨q • mul x y.toWitt⟩
        map_add' := fun y₁ y₂ ↦ ext (by simp [map_add, smul_add])
        map_smul' := fun r y ↦ ext (by simp [map_smul, smul_comm r q]) }
    map_add' := fun x₁ x₂ ↦ by
      refine LinearMap.ext fun y ↦ ext ?_
      simp [map_add, smul_add]
    map_smul' := fun r x ↦ by
      refine LinearMap.ext fun y ↦ ext ?_
      simp [map_smul, smul_comm r q]
    map_lie' := fun {x y} ↦ by
      refine LinearMap.ext fun z ↦ ext ?_
      change q • mul ⁅x, y⁆ z.toWitt =
        q • mul x (q • mul y z.toWitt) - q • mul y (q • mul x z.toWitt)
      have ⟨hq, hcomm⟩ := (isCompatibleQPreLie_def q mul).mp hcompat
      rw [← hcomm x y, map_smul, map_smul, ← smul_sub, ← smul_sub, hq.eq_one] }

instance instLieRingModule (hcompat : IsCompatibleQPreLie q mul) :
    LieRingModule (WittAlgebra k) (WittScaledRep hcompat) :=
  LieRingModule.compLieHom (WittScaledRep hcompat) (scaledLeftMulHom hcompat)

instance instLieModule (hcompat : IsCompatibleQPreLie q mul) :
    LieModule k (WittAlgebra k) (WittScaledRep hcompat) :=
  LieModule.compLieHom (WittScaledRep hcompat) (scaledLeftMulHom hcompat)

/-- Bracket action formula in `WittScaledRep hcompat`. -/
@[simp] theorem lie_toWitt (hcompat : IsCompatibleQPreLie q mul)
    (x : WittAlgebra k) (y : WittScaledRep hcompat) :
    ⁅x, y⁆.toWitt = q • mul x y.toWitt := by
  rfl

end WittScaledRep

/-- Action of `W m` on `ofWitt hcompat (W n)` in `WittScaledRep hcompat`. -/
theorem wittScaledRep_lie_W {k : Type*} [Field k] {q : k} {φ : ℤ → ℤ → k}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) (m n : ℤ) :
    ⁅(W m : WittAlgebra k), WittScaledRep.ofWitt hcompat (W n)⁆ =
      (q * φ m n) • WittScaledRep.ofWitt hcompat (W (m + n)) := by
  apply WittScaledRep.ext
  rw [WittScaledRep.lie_toWitt, WittScaledRep.toWitt_ofWitt, WittScaledRep.smul_toWitt,
    WittScaledRep.toWitt_ofWitt, wittGradedMul_W, smul_smul]

/-- Lemma `\ref{lem-weight rep}` (weight space characterization): under `WittScaledRep hcompat`
for a graded compatible $q$-pre-Lie structure (`q ≠ 0, 1`), the `(q φ(0, 0) + i)`-weight space
is `ℂ • ofWitt hcompat (W i)` (dimension `1`), and these weight spaces span the module. -/
theorem wittScaledRep_weightSpace {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) :
    let lam := q * φ 0 0
    (∀ i : ℤ, wittWeightSpace ℂ (WittScaledRep hcompat) (lam + (i : ℂ)) =
        Submodule.span ℂ {WittScaledRep.ofWitt hcompat (W i : WittAlgebra ℂ)}) ∧
      (∀ i : ℤ,
        Module.finrank ℂ (wittWeightSpace ℂ (WittScaledRep hcompat) (lam + (i : ℂ))) = 1) ∧
      (⨆ i : ℤ, wittWeightSpace ℂ (WittScaledRep hcompat) (lam + (i : ℂ)) = ⊤) := by
  intro lam
  let eW : ℤ → WittScaledRep hcompat := fun i ↦ WittScaledRep.ofWitt hcompat (W i : WittAlgebra ℂ)
  have heW_ne : ∀ i : ℤ, eW i ≠ 0 := fun i h0 ↦
    W_ne_zero i ((WittScaledRep.ofWitt hcompat).injective (h0.trans (map_zero _).symm))
  have hW0 : ∀ i : ℤ, ⁅(W 0 : WittAlgebra ℂ), eW i⁆ = (lam + (i : ℂ)) • eW i := fun i ↦ by
    dsimp only [eW]
    rw [wittScaledRep_lie_W hcompat 0 i, zero_add]
    have hphi1 := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.1 0 i
    have hform := wittGraded_formula hq1 hcompat i
    refine congrArg (· • WittScaledRep.ofWitt hcompat (W i : WittAlgebra ℂ)) ?_
    change q * φ 0 i = q * φ 0 0 + (i : ℂ)
    push_cast at hphi1 ⊢
    linear_combination q * hphi1 - hform
  have hwsp : ∀ i : ℤ,
      wittWeightSpace ℂ (WittScaledRep hcompat) (lam + (i : ℂ)) =
        Submodule.span ℂ {eW i} := by
    intro i
    refine le_antisymm ?_ ?_
    · intro v hv
      rw [mem_wittWeightSpace_iff] at hv
      have hv_sum : v = ((wittBasis ℂ).repr v.toWitt).sum fun j a ↦ a • eW j := by
        have hs := congrArg (WittScaledRep.ofWitt hcompat) (witt_eq_sum_W v.toWitt)
        rw [WittScaledRep.ofWitt_toWitt, map_finsuppSum] at hs
        exact hs
      have hact : ⁅(W 0 : WittAlgebra ℂ), v⁆ =
          ((wittBasis ℂ).repr v.toWitt).sum fun j a ↦ (a * (lam + (j : ℂ))) • eW j := by
        conv_lhs => rw [hv_sum]
        rw [Finsupp.sum, lie_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [lie_smul, hW0 j, smul_smul]
      have hj0 : ∀ j : ℤ, j ≠ i → (wittBasis ℂ).repr v.toWitt j = 0 := fun j hji ↦ by
        have hcoeff := congrArg (fun x : WittScaledRep hcompat ↦ (wittBasis ℂ).repr x.toWitt j)
          (hv.symm.trans hact)
        have hLHS : (wittBasis ℂ).repr ((lam + (i : ℂ)) • v).toWitt j =
            (lam + (i : ℂ)) * (wittBasis ℂ).repr v.toWitt j := by
          rw [WittScaledRep.smul_toWitt, map_smul, Finsupp.smul_apply, smul_eq_mul]
        have hRHS : (wittBasis ℂ).repr (((wittBasis ℂ).repr v.toWitt).sum fun k a ↦
            (a * (lam + (k : ℂ))) • eW k).toWitt j =
            (wittBasis ℂ).repr v.toWitt j * (lam + (j : ℂ)) := by
          rw [← WittScaledRep.ofWitt_toWitt
            (((wittBasis ℂ).repr v.toWitt).sum fun k a ↦ (a * (lam + (k : ℂ))) • eW k)]
          have hmap : (WittScaledRep.ofWitt hcompat).symm
              (((wittBasis ℂ).repr v.toWitt).sum fun k a ↦ (a * (lam + (k : ℂ))) • eW k) =
              ((wittBasis ℂ).repr v.toWitt).sum fun k a ↦
                (a * (lam + (k : ℂ))) • (W k : WittAlgebra ℂ) := by
            rw [map_finsuppSum]
            refine Finsupp.sum_congr fun k a ↦ ?_
            rw [map_smul]
            rfl
          change (wittBasis ℂ).repr ((WittScaledRep.ofWitt hcompat).symm _) j = _
          rw [hmap, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
          by_cases hj : j ∈ ((wittBasis ℂ).repr v.toWitt).support
          · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
                simp [map_smul, wittBasis_repr_W, Finsupp.single_eq_of_ne hkj.symm])
              (fun h ↦ absurd hj h)]
            simp [map_smul, wittBasis_repr_W]
          · rw [Finset.sum_eq_zero (fun k hk ↦ by
              have hkj : j ≠ k := fun heq ↦ hj (heq ▸ hk)
              simp [map_smul, wittBasis_repr_W, Finsupp.single_eq_of_ne hkj]),
              Finsupp.notMem_support_iff.mp hj, zero_mul]
        rw [hLHS, hRHS] at hcoeff
        have hdiff : ((i - j : ℤ) : ℂ) * (wittBasis ℂ).repr v.toWitt j = 0 := by
          push_cast; linear_combination hcoeff
        exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hji.symm))
      have hvi : v = (wittBasis ℂ).repr v.toWitt i • eW i := by
        apply WittScaledRep.ext; apply (wittBasis ℂ).repr.injective; ext j
        rw [WittScaledRep.smul_toWitt, map_smul, Finsupp.smul_apply, smul_eq_mul]
        change (wittBasis ℂ).repr v.toWitt j =
          (wittBasis ℂ).repr v.toWitt i * (wittBasis ℂ).repr (W i : WittAlgebra ℂ) j
        rw [wittBasis_repr_W]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, hj0 j hj]
      rw [hvi]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem, mem_wittWeightSpace_iff]
      exact hW0 i
  refine ⟨hwsp, fun i ↦ ?_, ?_⟩
  · rw [hwsp i]
    exact finrank_span_singleton (heW_ne i)
  · rw [eq_top_iff]
    intro v _
    have hv_sum : v = ((wittBasis ℂ).repr v.toWitt).sum fun j a ↦ a • eW j := by
      have hs := congrArg (WittScaledRep.ofWitt hcompat) (witt_eq_sum_W v.toWitt)
      rw [WittScaledRep.ofWitt_toWitt, map_finsuppSum] at hs
      exact hs
    rw [hv_sum]
    exact Submodule.finsuppSum_mem _ _ _ _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i (mem_wittWeightSpace_iff.mpr (hW0 i)))

/-- Lemma `\ref{lem-weight rep}`: `WittScaledRep hcompat` is a weight representation of
`WittAlgebra ℂ`. -/
theorem isWittWeightRep_wittScaledRep {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) :
    IsWittWeightRep ℂ (WittScaledRep hcompat) := by
  rw [isWittWeightRep_iff, eq_top_iff]
  intro v _
  obtain ⟨_, _, hspan⟩ := wittScaledRep_weightSpace hq0 hq1 hcompat
  have hv : v ∈ ⨆ i : ℤ, wittWeightSpace ℂ (WittScaledRep hcompat) (q * φ 0 0 + (i : ℂ)) := by
    rw [hspan]; trivial
  refine iSup_le (fun i : ℤ ↦ le_iSup (wittWeightSpace ℂ (WittScaledRep hcompat))
    (q * φ 0 0 + (i : ℂ))) hv

end FormulaAndScaledRep

section IndecomposabilityProof

private def wittShiftPoly {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : Module.End ℂ V) (lam : ℂ) : List ℤ → Module.End ℂ V
  | [] => 1
  | j :: L => (D - (lam + (j : ℂ)) • (1 : Module.End ℂ V)) * wittShiftPoly D lam L

private lemma wittShiftPoly_mem {q : ℂ} {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ))
    (T : LieSubmodule ℂ (WittAlgebra ℂ) (WittScaledRep hcompat))
    (lam : ℂ) (L : List ℤ) (u : WittScaledRep hcompat) (hu : u ∈ T) :
    wittShiftPoly (LieModule.toEnd ℂ (WittAlgebra ℂ) (WittScaledRep hcompat) (W 0)) lam L u ∈
      T := by
  induction L with
  | nil => simpa [wittShiftPoly] using hu
  | cons j L ih =>
    rw [wittShiftPoly, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LieModule.toEnd_apply_apply]
    exact T.sub_mem (LieSubmodule.lie_mem T ih) (T.smul_mem _ ih)

private lemma wittShiftPoly_W {q : ℂ} {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) (lam : ℂ)
    (hW0 : ∀ k : ℤ,
      ⁅(W 0 : WittAlgebra ℂ), WittScaledRep.ofWitt hcompat (W k : WittAlgebra ℂ)⁆ =
        (lam + (k : ℂ)) • WittScaledRep.ofWitt hcompat (W k : WittAlgebra ℂ))
    (L : List ℤ) (k : ℤ) :
    wittShiftPoly (LieModule.toEnd ℂ (WittAlgebra ℂ) (WittScaledRep hcompat) (W 0)) lam L
        (WittScaledRep.ofWitt hcompat (W k : WittAlgebra ℂ)) =
      (L.map fun j ↦ ((k - j : ℤ) : ℂ)).prod •
        WittScaledRep.ofWitt hcompat (W k : WittAlgebra ℂ) := by
  induction L with
  | nil => simp [wittShiftPoly]
  | cons j L ih =>
    rw [wittShiftPoly, mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, LieModule.toEnd_apply_apply, hW0 k, ← sub_smul,
      smul_smul, List.map_cons, List.prod_cons]
    refine congrArg (· • WittScaledRep.ofWitt hcompat (W k : WittAlgebra ℂ)) ?_
    push_cast
    ring

private lemma mem_lieSubmodule_W_of_coeff_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    {φ : ℤ → ℤ → ℂ} (hcompat : IsCompatibleQPreLie q (wittGradedMul φ))
    (T : LieSubmodule ℂ (WittAlgebra ℂ) (WittScaledRep hcompat))
    {v : WittScaledRep hcompat} (hv : v ∈ T) {m : ℤ}
    (hm : (wittBasis ℂ).repr v.toWitt m ≠ 0) :
    WittScaledRep.ofWitt hcompat (W m : WittAlgebra ℂ) ∈ T := by
  let eW : ℤ → WittScaledRep hcompat := fun k ↦ WittScaledRep.ofWitt hcompat (W k : WittAlgebra ℂ)
  have hW0 : ∀ k : ℤ, ⁅(W 0 : WittAlgebra ℂ), eW k⁆ = (q * φ 0 0 + (k : ℂ)) • eW k :=
    fun k ↦ by
      dsimp only [eW]
      rw [wittScaledRep_lie_W hcompat 0 k, zero_add]
      have hphi1 := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.1 0 k
      have hform := wittGraded_formula hq1 hcompat k
      refine congrArg (· • WittScaledRep.ofWitt hcompat (W k : WittAlgebra ℂ)) ?_
      push_cast at hphi1 ⊢
      linear_combination q * hphi1 - hform
  let D : Module.End ℂ (WittScaledRep hcompat) :=
    LieModule.toEnd ℂ (WittAlgebra ℂ) (WittScaledRep hcompat) (W 0)
  let L : List ℤ := (((wittBasis ℂ).repr v.toWitt).support.erase m).toList
  have hPv : wittShiftPoly D (q * φ 0 0) L v ∈ T :=
    wittShiftPoly_mem hcompat T (q * φ 0 0) L v hv
  have hPv_eq : wittShiftPoly D (q * φ 0 0) L v =
      ((wittBasis ℂ).repr v.toWitt m * (L.map fun j ↦ ((m - j : ℤ) : ℂ)).prod) • eW m := by
    have hv_sum : v = ((wittBasis ℂ).repr v.toWitt).sum fun k a ↦ a • eW k := by
      have hs := congrArg (WittScaledRep.ofWitt hcompat) (witt_eq_sum_W v.toWitt)
      rw [WittScaledRep.ofWitt_toWitt, map_finsuppSum] at hs
      exact hs
    conv_lhs => rw [hv_sum]
    rw [Finsupp.sum, map_sum]
    have hm_mem : m ∈ ((wittBasis ℂ).repr v.toWitt).support := Finsupp.mem_support_iff.mpr hm
    rw [Finset.sum_eq_single m (fun k hk hkm ↦ by
      rw [map_smul, wittShiftPoly_W hcompat (q * φ 0 0) hW0 L k]
      have hkL : k ∈ L := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hkm, hk⟩)
      have h0_mem : (0 : ℂ) ∈ L.map fun j ↦ ((k - j : ℤ) : ℂ) :=
        List.mem_map.mpr ⟨k, hkL, by simp⟩
      rw [List.prod_eq_zero h0_mem, zero_smul, smul_zero]) (fun h ↦ absurd hm_mem h)]
    rw [map_smul, wittShiftPoly_W hcompat (q * φ 0 0) hW0 L m, smul_smul]
  rw [hPv_eq] at hPv
  have hprod_ne : (L.map fun j ↦ ((m - j : ℤ) : ℂ)).prod ≠ 0 := by
    refine List.prod_ne_zero fun hx ↦ ?_
    obtain ⟨j, hjL, hjx⟩ := List.mem_map.mp hx
    have hjm : j ≠ m := (Finset.mem_erase.mp (Finset.mem_toList.mp hjL)).1
    exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr hjm.symm) hjx
  have hcoeff_ne :
      (wittBasis ℂ).repr v.toWitt m * (L.map fun j ↦ ((m - j : ℤ) : ℂ)).prod ≠ 0 :=
    mul_ne_zero hm hprod_ne
  have hW_mem := T.smul_mem
    ((wittBasis ℂ).repr v.toWitt m * (L.map fun j ↦ ((m - j : ℤ) : ℂ)).prod)⁻¹ hPv
  rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at hW_mem

private lemma pos_mem_of_split {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ))
    (S₁ S₂ : LieSubmodule ℂ (WittAlgebra ℂ) (WittScaledRep hcompat))
    (hsup : S₁ ⊔ S₂ = ⊤) (hinf : S₁ ⊓ S₂ = ⊥)
    (h0 : WittScaledRep.ofWitt hcompat (W 0 : WittAlgebra ℂ) ∈ S₁) :
    ∀ m : ℤ, 0 < m → WittScaledRep.ofWitt hcompat (W m : WittAlgebra ℂ) ∈ S₁ := by
  classical
  let eW : ℤ → WittScaledRep hcompat := fun m ↦ WittScaledRep.ofWitt hcompat (W m : WittAlgebra ℂ)
  have heW_ne : ∀ m : ℤ, eW m ≠ 0 := fun m h0 ↦
    W_ne_zero m ((WittScaledRep.ofWitt hcompat).injective (h0.trans (map_zero _).symm))
  let B₁ : Set ℤ := {m : ℤ | eW m ∈ S₁}
  let B₂ : Set ℤ := {m : ℤ | eW m ∈ S₂}
  have hdisj : ∀ m : ℤ, ¬ (m ∈ B₁ ∧ m ∈ B₂) := by
    rintro m ⟨h1, h2⟩
    have hbot : eW m ∈ S₁ ⊓ S₂ := ⟨h1, h2⟩
    rw [hinf, LieSubmodule.mem_bot] at hbot
    exact heW_ne m hbot
  have huniv : ∀ m : ℤ, m ∈ B₁ ∨ m ∈ B₂ := by
    intro m
    have hm_top : eW m ∈ S₁ ⊔ S₂ := by rw [hsup]; trivial
    rw [LieSubmodule.mem_sup] at hm_top
    obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := hm_top
    have hcoeff := congrArg (fun x : WittScaledRep hcompat ↦ (wittBasis ℂ).repr x.toWitt m) heq
    rw [WittScaledRep.add_toWitt, map_add, Finsupp.add_apply] at hcoeff
    simp only [eW, WittScaledRep.toWitt_ofWitt, wittBasis_repr_W, Finsupp.single_eq_same] at hcoeff
    by_cases h1 : (wittBasis ℂ).repr u₁.toWitt m = 0
    · right
      have h2 : (wittBasis ℂ).repr u₂.toWitt m ≠ 0 := by
        rw [h1, zero_add] at hcoeff
        rw [hcoeff]
        exact one_ne_zero
      exact mem_lieSubmodule_W_of_coeff_ne_zero hq0 hq1 hcompat S₂ hu₂ h2
    · left
      exact mem_lieSubmodule_W_of_coeff_ne_zero hq0 hq1 hcompat S₁ hu₁ h1
  by_contra! hcon
  obtain ⟨m₀, hm₀_pos, hm₀_not⟩ := hcon
  have hm₀_B2 : m₀ ∈ B₂ := (huniv m₀).resolve_left hm₀_not
  have hex_nat : ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∈ B₂ :=
    ⟨m₀.toNat, by omega, by rwa [Int.toNat_of_nonneg (by omega)]⟩
  let r : ℕ := Nat.find hex_nat
  have hr_spec : 0 < r ∧ (r : ℤ) ∈ B₂ := Nat.find_spec hex_nat
  have hr_pos : 0 < r := hr_spec.1
  have hr_B2 : (r : ℤ) ∈ B₂ := hr_spec.2
  have hphi_r0 : φ (r : ℤ) 0 = 0 := by
    have hmem1 : ⁅(W (r : ℤ) : WittAlgebra ℂ), eW 0⁆ ∈ S₁ := LieSubmodule.lie_mem S₁ h0
    have hmem2 : (q * φ (r : ℤ) 0) • eW (r : ℤ) ∈ S₂ := S₂.smul_mem _ hr_B2
    dsimp only [eW] at hmem1 hmem2
    rw [wittScaledRep_lie_W hcompat (r : ℤ) 0, add_zero] at hmem1
    have hbot : (q * φ (r : ℤ) 0) • WittScaledRep.ofWitt hcompat (W (r : ℤ) : WittAlgebra ℂ) ∈
        S₁ ⊓ S₂ := ⟨hmem1, hmem2⟩
    rw [hinf, LieSubmodule.mem_bot] at hbot
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hbot).resolve_right (heW_ne (r : ℤ)))).resolve_left hq0
  have hclaim1_m0 : ∀ m : ℤ, φ m 0 = (1 - q⁻¹) * ((r : ℤ) - m) := fun m ↦ by
    have h00 : q * φ 0 0 = (q - 1) * (r : ℤ) := by
      have hf := wittGraded_formula hq1 hcompat (r : ℤ)
      rw [hphi_r0, mul_zero] at hf
      linear_combination hf
    have hf := wittGraded_formula hq1 hcompat m
    rw [h00] at hf
    have hq_eq : q * φ m 0 = q * ((1 - q⁻¹) * ((r : ℤ) - m)) := by
      calc
        q * φ m 0 = (q - 1) * (r : ℤ) + (1 - q) * (m : ℂ) := hf.symm
        _ = (q - 1) * ((r : ℤ) - (m : ℂ)) := by ring
        _ = q * ((1 - q⁻¹) * ((r : ℤ) - (m : ℂ))) := by field_simp [hq0]
    exact mul_left_cancel₀ hq0 hq_eq
  have hclaim1_0m : ∀ m : ℤ, φ 0 m = (1 - q⁻¹) * (r : ℤ) + q⁻¹ * m := fun m ↦ by
    have hd := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.1 0 m
    rw [hclaim1_m0 m] at hd
    push_cast at hd ⊢
    linear_combination hd
  have hphi_m1_r : φ (-1) (r : ℤ) = 0 := by
    by_contra hm1
    have hmem : ⁅(W (-1) : WittAlgebra ℂ), eW (r : ℤ)⁆ ∈ S₂ := LieSubmodule.lie_mem S₂ hr_B2
    dsimp only [eW] at hmem
    rw [wittScaledRep_lie_W hcompat (-1) (r : ℤ),
      show -1 + (r : ℤ) = ((r - 1 : ℕ) : ℤ) by omega] at hmem
    have hr1_B2 : ((r - 1 : ℕ) : ℤ) ∈ B₂ := by
      have hmem' := S₂.smul_mem (q * φ (-1) (r : ℤ))⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hq0 hm1), one_smul] at hmem'
    by_cases hr1 : r = 1
    · rw [hr1, Nat.sub_self, Nat.cast_zero] at hr1_B2
      exact hdisj 0 ⟨h0, hr1_B2⟩
    · have hmin := Nat.find_min hex_nat (show r - 1 < r by omega)
      exact hmin ⟨by omega, hr1_B2⟩
  have hphi_1_r : φ 1 (r : ℤ) ≠ 0 := by
    have h2 := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.2 (-1) 1 (r : ℤ)
    rw [show (1 - (-1 : ℤ)) = 2 by decide, show (-1 + 1 : ℤ) = 0 by decide,
      hclaim1_0m (r : ℤ), hphi_m1_r, zero_mul, sub_zero] at h2
    have hr_ne : (2 : ℂ) * ((1 - q⁻¹) * (r : ℤ) + q⁻¹ * (r : ℤ)) ≠ 0 := by
      have heq : (2 : ℂ) * ((1 - q⁻¹) * (r : ℤ) + q⁻¹ * (r : ℤ)) = 2 * (r : ℂ) := by
        push_cast; ring
      rw [heq]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
    intro h1r
    rw [h1r] at h2
    simp only [zero_mul, mul_zero] at h2
    exact hr_ne h2
  have hrp1_B2 : ((r : ℤ) + 1) ∈ B₂ := by
    have hmem : ⁅(W 1 : WittAlgebra ℂ), eW (r : ℤ)⁆ ∈ S₂ := LieSubmodule.lie_mem S₂ hr_B2
    dsimp only [eW] at hmem
    rw [wittScaledRep_lie_W hcompat 1 (r : ℤ), add_comm 1 (r : ℤ)] at hmem
    have hmem' := S₂.smul_mem (q * φ 1 (r : ℤ))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hq0 hphi_1_r), one_smul] at hmem'
  have hphi_rp1_0 : φ ((r : ℤ) + 1) 0 = 0 := by
    have hmem1 : ⁅(W ((r : ℤ) + 1) : WittAlgebra ℂ), eW 0⁆ ∈ S₁ := LieSubmodule.lie_mem S₁ h0
    have hmem2 : (q * φ ((r : ℤ) + 1) 0) • eW ((r : ℤ) + 1) ∈ S₂ := S₂.smul_mem _ hrp1_B2
    dsimp only [eW] at hmem1 hmem2
    rw [wittScaledRep_lie_W hcompat ((r : ℤ) + 1) 0, add_zero] at hmem1
    have hbot : (q * φ ((r : ℤ) + 1) 0) • WittScaledRep.ofWitt hcompat
        (W ((r : ℤ) + 1) : WittAlgebra ℂ) ∈ S₁ ⊓ S₂ := ⟨hmem1, hmem2⟩
    rw [hinf, LieSubmodule.mem_bot] at hbot
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hbot).resolve_right
      (heW_ne ((r : ℤ) + 1)))).resolve_left hq0
  have hcontra := hclaim1_m0 ((r : ℤ) + 1)
  rw [hphi_rp1_0] at hcontra
  have hq_inv : q⁻¹ - 1 = 0 := by
    push_cast at hcontra
    linear_combination -hcontra
  have hq_eq_1 : q = 1 := by
    have : q⁻¹ = 1 := sub_eq_zero.mp hq_inv
    calc
      q = (q⁻¹)⁻¹ := (inv_inv q).symm
      _ = 1⁻¹ := by rw [this]
      _ = 1 := inv_one
  exact hq1 hq_eq_1

/-- Proposition `\ref{assump}` (indecomposability): for `q ≠ 0, 1`, `WittScaledRep hcompat` is an
indecomposable representation of `WittAlgebra ℂ`. -/
theorem isIndecomposable_wittScaledRep {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) :
    IsIndecomposableLieModule ℂ (WittAlgebra ℂ) (WittScaledRep hcompat) := by
  rw [isIndecomposableLieModule_iff]
  intro S₁ S₂ hsup hinf
  let eW : ℤ → WittScaledRep hcompat := fun m ↦ WittScaledRep.ofWitt hcompat (W m : WittAlgebra ℂ)
  have hW_mem : ∀ (T₁ T₂ : LieSubmodule ℂ (WittAlgebra ℂ) (WittScaledRep hcompat)),
      T₁ ⊔ T₂ = ⊤ → T₁ ⊓ T₂ = ⊥ → eW 0 ∈ T₁ → ∀ m : ℤ, eW m ∈ T₁ := by
    intro T₁ T₂ hsupT hinfT h0 m
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · let φ' : ℤ → ℤ → ℂ := fun a b ↦ -φ (-a) (-b)
      have hcompat' : IsCompatibleQPreLie q (wittGradedMul φ') := by
        rw [isCompatibleQPreLie_wittGradedMul_iff hq0]
        obtain ⟨h1, h2⟩ := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat
        refine ⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩
        · dsimp only [φ']
          have := h1 (-a) (-b)
          push_cast at this ⊢; linear_combination -this
        · dsimp only [φ']
          have := h2 (-a) (-b) (-c)
          rw [show -a + -b = -(a + b) by omega, show -b + -c = -(b + c) by omega,
            show -a + -c = -(a + c) by omega] at this
          push_cast at this ⊢
          linear_combination this
      let τ : WittAlgebra ℂ ≃ₗ⁅ℂ⁆ WittAlgebra ℂ := wittNegFlipLieEquiv (1 : ℂˣ)
      have hτ_W : ∀ k : ℤ, τ (W k : WittAlgebra ℂ) = -W (-k) := fun k ↦ by
        simp [τ]
      have hτ_mul : ∀ x y : WittAlgebra ℂ,
          wittGradedMul φ' (τ x) (τ y) = τ (wittGradedMul φ x y) := by
        let F : WittAlgebra ℂ →ₗ[ℂ] WittAlgebra ℂ →ₗ[ℂ] WittAlgebra ℂ :=
          { toFun := fun x ↦
              { toFun := fun y ↦ wittGradedMul φ' (τ x) (τ y) - τ (wittGradedMul φ x y)
                map_add' := fun y₁ y₂ ↦ by simp only [map_add]; abel
                map_smul' := fun r y ↦ by simp only [RingHom.id_apply, map_smul, smul_sub] }
            map_add' := fun x₁ x₂ ↦ by
              ext y j; simp [map_add, LinearMap.add_apply]; abel
            map_smul' := fun r x ↦ by
              ext y j; simp [map_smul, LinearMap.smul_apply, smul_sub] }
        have hnegL : ∀ u v : WittAlgebra ℂ, wittGradedMul φ' (-u) v = -wittGradedMul φ' u v :=
          fun u v ↦ by rw [map_neg, LinearMap.neg_apply]
        have hnegR : ∀ u v : WittAlgebra ℂ, wittGradedMul φ' u (-v) = -wittGradedMul φ' u v :=
          fun u v ↦ map_neg (wittGradedMul φ' u) v
        have hF : F = 0 := witt_bilinear_ext fun a b ↦ by
          change wittGradedMul φ' (τ (W a)) (τ (W b)) - τ (wittGradedMul φ (W a) (W b)) = 0
          rw [hτ_W a, hτ_W b, hnegL, hnegR, neg_neg, wittGradedMul_W,
            wittGradedMul_W, map_smul, hτ_W (a + b), smul_neg, show -a + -b = -(a + b) by omega]
          dsimp only [φ']
          rw [neg_neg, neg_neg, neg_smul, sub_self]
        intro x y
        exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun hF x) y)
      let τRep : WittScaledRep hcompat ≃ₗ[ℂ] WittScaledRep hcompat' :=
        (WittScaledRep.ofWitt hcompat).symm.trans
          (τ.toLinearEquiv.trans (WittScaledRep.ofWitt hcompat'))
      have hτRep_apply : ∀ u : WittScaledRep hcompat,
          τRep u = WittScaledRep.ofWitt hcompat' (τ u.toWitt) := fun _ ↦ rfl
      let mapSub : LieSubmodule ℂ (WittAlgebra ℂ) (WittScaledRep hcompat) →
          LieSubmodule ℂ (WittAlgebra ℂ) (WittScaledRep hcompat') := fun T ↦
        { carrier := τRep '' (T : Set (WittScaledRep hcompat))
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, T.add_mem hx hy, map_add τRep x y⟩
          zero_mem' := ⟨0, T.zero_mem, map_zero τRep⟩
          smul_mem' := by
            rintro r _ ⟨x, hx, rfl⟩
            exact ⟨r • x, T.smul_mem r hx, map_smul τRep r x⟩
          lie_mem := by
            rintro x _ ⟨y, hy, rfl⟩
            have hact : ⁅x, τRep y⁆ = τRep ⁅τ.symm x, y⁆ := by
              apply WittScaledRep.ext
              rw [WittScaledRep.lie_toWitt, hτRep_apply ⁅τ.symm x, y⁆,
                WittScaledRep.toWitt_ofWitt, WittScaledRep.lie_toWitt,
                hτRep_apply y, WittScaledRep.toWitt_ofWitt]
              conv_lhs => rw [← τ.apply_symm_apply x, hτ_mul]
              rw [← map_smul]
            rw [hact]
            exact ⟨⁅τ.symm x, y⁆, LieSubmodule.lie_mem T hy, rfl⟩ }
      let T₁' := mapSub T₁
      let T₂' := mapSub T₂
      have hsup' : T₁' ⊔ T₂' = ⊤ := by
        rw [eq_top_iff]
        intro y _
        have hy : τRep.symm y ∈ T₁ ⊔ T₂ := by rw [hsupT]; trivial
        rw [LieSubmodule.mem_sup] at hy
        obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := hy
        have hy_eq : y = τRep u₁ + τRep u₂ := by
          calc
            y = τRep (τRep.symm y) := (τRep.apply_symm_apply y).symm
            _ = τRep (u₁ + u₂) := by rw [heq]
            _ = τRep u₁ + τRep u₂ := map_add τRep u₁ u₂
        rw [hy_eq]
        exact (T₁' ⊔ T₂').add_mem
          (LieSubmodule.mem_sup_left (show τRep u₁ ∈ T₁' from ⟨u₁, hu₁, rfl⟩))
          (LieSubmodule.mem_sup_right (show τRep u₂ ∈ T₂' from ⟨u₂, hu₂, rfl⟩))
      have hinf' : T₁' ⊓ T₂' = ⊥ := by
        rw [eq_bot_iff]
        rintro y ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩
        have hu : u₁ = u₂ := τRep.injective heq.symm
        subst hu
        have hbot : u₁ ∈ T₁ ⊓ T₂ := ⟨hu₁, hu₂⟩
        rw [hinfT, LieSubmodule.mem_bot] at hbot
        rw [hbot, map_zero, LieSubmodule.mem_bot]
      have h0' : WittScaledRep.ofWitt hcompat' (W 0 : WittAlgebra ℂ) ∈ T₁' := by
        refine ⟨-eW 0, T₁.neg_mem h0, ?_⟩
        apply WittScaledRep.ext
        simp only [eW, hτRep_apply, WittScaledRep.neg_toWitt, WittScaledRep.toWitt_ofWitt,
          map_neg, hτ_W 0, neg_zero, neg_neg]
      have hpos' := pos_mem_of_split hq0 hq1 hcompat' T₁' T₂' hsup' hinf' h0' (-m) (by omega)
      rcases hpos' with ⟨u, hu, heq⟩
      have hu_eq : u = -eW m := by
        apply τRep.injective
        rw [heq]
        apply WittScaledRep.ext
        simp only [eW, hτRep_apply, WittScaledRep.neg_toWitt, WittScaledRep.toWitt_ofWitt,
          map_neg, hτ_W m, neg_neg]
      rw [hu_eq] at hu
      simpa using T₁.neg_mem hu
    · exact h0
    · exact pos_mem_of_split hq0 hq1 hcompat T₁ T₂ hsupT hinfT h0 m hm_pos
  have hsub_of_all : ∀ T : LieSubmodule ℂ (WittAlgebra ℂ) (WittScaledRep hcompat),
      (∀ m : ℤ, eW m ∈ T) → T = ⊤ := fun T hT ↦ by
    rw [eq_top_iff]
    intro v _
    have hv_sum : v = ((wittBasis ℂ).repr v.toWitt).sum fun m a ↦ a • eW m := by
      have hs := congrArg (WittScaledRep.ofWitt hcompat) (witt_eq_sum_W v.toWitt)
      rw [WittScaledRep.ofWitt_toWitt, map_finsuppSum] at hs
      exact hs
    rw [hv_sum]
    exact Submodule.finsuppSum_mem _ _ _ _ fun m _ ↦ T.smul_mem _ (hT m)
  have hW0_top : eW 0 ∈ S₁ ⊔ S₂ := by rw [hsup]; trivial
  rw [LieSubmodule.mem_sup] at hW0_top
  obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := hW0_top
  have hcoeff := congrArg (fun x : WittScaledRep hcompat ↦ (wittBasis ℂ).repr x.toWitt 0) heq
  rw [WittScaledRep.add_toWitt, map_add, Finsupp.add_apply] at hcoeff
  simp only [eW, WittScaledRep.toWitt_ofWitt, wittBasis_repr_W, Finsupp.single_eq_same] at hcoeff
  by_cases h1 : (wittBasis ℂ).repr u₁.toWitt 0 = 0
  · left
    have h2 : (wittBasis ℂ).repr u₂.toWitt 0 ≠ 0 := by
      rw [h1, zero_add] at hcoeff
      rw [hcoeff]
      exact one_ne_zero
    have h0_S2 : eW 0 ∈ S₂ :=
      mem_lieSubmodule_W_of_coeff_ne_zero hq0 hq1 hcompat S₂ hu₂ h2
    have hS2_top : S₂ = ⊤ :=
      hsub_of_all S₂ (hW_mem S₂ S₁ (by rw [sup_comm, hsup]) (by rw [inf_comm, hinf]) h0_S2)
    simpa [hS2_top] using hinf
  · right
    have h0_S1 : eW 0 ∈ S₁ :=
      mem_lieSubmodule_W_of_coeff_ne_zero hq0 hq1 hcompat S₁ hu₁ h1
    have hS1_top : S₁ = ⊤ := hsub_of_all S₁ (hW_mem S₁ S₂ hsup hinf h0_S1)
    simpa [hS1_top] using hinf

/-- Proposition `\ref{assump}` (second part): `WittScaledRep hcompat` is isomorphic to one of
`V_α`, `V^β`, or `V_{α,β}`. -/
theorem exists_iso_standard_of_wittGraded {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) :
    (∃ α : ℂ, Nonempty (WittScaledRep hcompat ≃ₗ⁅ℂ,WittAlgebra ℂ⁆ WittVAlpha ℂ α)) ∨
    (∃ β : ℂ, Nonempty (WittScaledRep hcompat ≃ₗ⁅ℂ,WittAlgebra ℂ⁆ WittVBeta ℂ β)) ∨
    (∃ α β : ℂ, 0 ≤ α.re ∧ α.re < 1 ∧
      Nonempty (WittScaledRep hcompat ≃ₗ⁅ℂ,WittAlgebra ℂ⁆ WittVAlphaBeta ℂ α β)) := by
  obtain ⟨_, hdim, hspan⟩ := wittScaledRep_weightSpace hq0 hq1 hcompat
  exact witt_indecomposable_weight_rep_classification (q * φ 0 0)
    (isIndecomposable_wittScaledRep hq0 hq1 hcompat) hspan hdim

end IndecomposabilityProof

section NonVacuity

/-- Non-vacuity witness: `φ(n, m) = 2⁻¹ (1 + m + (1 - 2) n)` gives a compatible `2`-pre-Lie
algebra structure on `WittAlgebra ℂ`. -/
theorem isCompatibleQPreLie_wittGradedMul_two_one :
    IsCompatibleQPreLie (2 : ℂ)
      (wittGradedMul fun n m : ℤ ↦ (2 : ℂ)⁻¹ * (1 + (m : ℂ) + (1 - (2 : ℂ)) * (n : ℂ))) := by
  rw [isCompatibleQPreLie_wittGradedMul_iff (by norm_num)]
  refine ⟨fun m n ↦ ?_, fun m n l ↦ ?_⟩
  · push_cast; field_simp; ring
  · push_cast; field_simp; ring

/-- Non-vacuity witness: `φ(n, m) = 2⁻¹ (1 + m + (1 - 2) n)` gives a graded compatible
`2`-pre-Lie algebra structure on `WittAlgebra ℂ`. -/
theorem isGradedWittQPreLie_wittGradedMul_two_one :
    IsGradedWittQPreLie (2 : ℂ)
      (wittGradedMul fun n m : ℤ ↦ (2 : ℂ)⁻¹ * (1 + (m : ℂ) + (1 - (2 : ℂ)) * (n : ℂ))) :=
  (isGradedWittQPreLie_wittGradedMul_iff (2 : ℂ) _).mpr isCompatibleQPreLie_wittGradedMul_two_one

/-- Unconditional joint non-vacuity witness for graded compatible `q`-pre-Lie structures on
`WittAlgebra ℂ` (`q = 2 ≠ 0, 1`, `λ = q φ(0, 0) = 1 ≠ 0`), witnessing both
`IsGradedWittQPreLie` and the indecomposable `1`-dimensional weight-space representation
`WittScaledRep`. -/
theorem nonvacuity_wittScaledRep_graded :
    IsGradedWittQPreLie (2 : ℂ)
        (wittGradedMul fun n m : ℤ ↦ (2 : ℂ)⁻¹ * (1 + (m : ℂ) + (1 - (2 : ℂ)) * (n : ℂ))) ∧
      IsIndecomposableLieModule ℂ (WittAlgebra ℂ)
        (WittScaledRep isCompatibleQPreLie_wittGradedMul_two_one) ∧
      (∀ i : ℤ, Module.finrank ℂ (wittWeightSpace ℂ
        (WittScaledRep isCompatibleQPreLie_wittGradedMul_two_one) (1 + (i : ℂ))) = 1) ∧
      (⨆ i : ℤ, wittWeightSpace ℂ
        (WittScaledRep isCompatibleQPreLie_wittGradedMul_two_one) (1 + (i : ℂ)) = ⊤) := by
  have hq0 : (2 : ℂ) ≠ 0 := by norm_num
  have hq1 : (2 : ℂ) ≠ 1 := by norm_num
  have hlam :
      (2 : ℂ) * ((2 : ℂ)⁻¹ * (1 + ((0 : ℤ) : ℂ) + (1 - (2 : ℂ)) * ((0 : ℤ) : ℂ))) = 1 := by
    norm_num
  obtain ⟨_, hdim, hspan⟩ := wittScaledRep_weightSpace hq0 hq1
    isCompatibleQPreLie_wittGradedMul_two_one
  rw [hlam] at hdim hspan
  exact ⟨isGradedWittQPreLie_wittGradedMul_two_one,
    isIndecomposable_wittScaledRep hq0 hq1 isCompatibleQPreLie_wittGradedMul_two_one,
    hdim, hspan⟩

end NonVacuity

end Papers.arxiv_2607_08389

end
