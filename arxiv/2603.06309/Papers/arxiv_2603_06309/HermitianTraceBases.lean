module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v2), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2603_06309.TraceBases

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.LinearAlgebra.BilinearForm.CharTwo
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Hermitian Trace Bilinear Forms $\mathcal{B}_2$ and $\mathcal{B}_{2r}$

Formalization of the Hermitian trace bilinear form theory (Propositions 8.11, 9.4, and 9.6,
Equations (8.1), (9.1), and (9.2), and the characteristic-2 non-vanishing lemma for Theorem 8.14)
from Sections 8 and 9 of Abdukhalikov and Verma, *Quasi-twisted codes and their connection with
additive constacyclic codes over finite fields* (`arXiv:2603.06309v2`), in Lean under standard Lean
axioms.

For $\mathbb{F}_{q^{2r}} / \mathbb{F}_q$ with $\sigma(\beta) = \beta^{q^r}$,
$\mathcal{B}_{2r}(\alpha, \beta) = \mathrm{Tr}(\alpha \beta^{q^r})$ is nondegenerate and
symmetric. When $q$ is even, $\mathcal{B}_{2r}$ is alternating, every basis $\{w_0, w_1\}$ of
$\mathbb{F}_{q^2}/\mathbb{F}_q$ satisfies $\mathrm{Tr}(w_0 w_1^q) \neq 0$, and
$\mathbb{F}_{q^{2r}}/\mathbb{F}_q$ admits a symplectic basis. When $q$ is odd,
$\det(\mathrm{Gram}_{\mathcal{B}_{2r}}(w)) = (-1)^r \det(\mathrm{Gram}_{\mathrm{Tr}}(w))$, so
$(-1)^r \det(\mathrm{Gram}_{\mathcal{B}_{2r}}(w))$ is always a non-square in $\mathbb{F}_q^\times$.

## Main declarations

* `hermitianTraceForm`, `frobeniusPowAlgEquiv`, `finiteHermitianTraceForm`,
  `isSymm_hermitianTraceForm`, `nondegenerate_hermitianTraceForm`,
  `isAlt_hermitianTraceForm_of_char_two`, `trace_mul_conj_ne_zero_of_basis_fin_two`,
  `exists_symplectic_basis_hermitianTraceForm_of_char_two`,
  `exists_symplectic_basis_finAdd_hermitianTraceForm_of_char_two`,
  `exists_symplectic_basis_two_mul_hermitianTraceForm_of_char_two`.
* `det_finiteHermitianTraceForm_toMatrix`, `neg_hermitianTraceForm_self_is_nonsquare_of_ortho`,
  `not_isSquare_hermitianTraceForm_second_iff_isSquare_neg_one`,
  `not_exists_hermitianTraceBasis_nonsquare_when_not_isSquare_neg_one`,
  `not_exists_hermitianTraceBasis_nonsquare_galoisField_three_two`,
  `not_exists_hermitianTraceBasis_nonsquare_when_not_isSquare_neg_one_pow`,
  `not_exists_hermitianTraceBasis_nonsquare_galoisField_three_two_mul`,
  `hermitianTraceBasis_nonsquare_refutation_nonvacuous`,
  `hermitianTraceBasis_nonsquare_refutation_family_nonvacuous`,
  `exists_hermitianTraceBasis_fin_two`, `exists_hermitianTraceBasis`.

## Source correspondence

* Section 8: Equation (8.1) (`\epsilon` definition), Proposition 8.11, Equation (8.2),
  Theorem 8.14.
* Section 9: Equation (9.1) (`\epsilon` definition), Proposition 9.4, Proposition 9.6,
  Equation (9.2).
-/

public section

namespace Papers.arxiv_2603_06309
open Module

private lemma ringChar_ne_two_of_invertible_two {F : Type*} [Field F] [Invertible (2 : F)] :
    ringChar F ≠ 2 := fun h ↦ not_ringChar_dvd_of_invertible (R := F) (t := 2) h.dvd

private lemma isSquare_div_of_not_isSquare' {F : Type*} [Field F] [Finite F] {a b : F}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a / b) := by
  let _ := Fintype.ofFinite F
  have ha0 : a ≠ 0 := by rintro rfl; exact ha .zero
  have hb0 : b ≠ 0 := by rintro rfl; exact hb .zero
  have hchar : ringChar F ≠ 2 := fun h ↦ ha (FiniteField.isSquare_of_char_two h a)
  have hpa : a ^ (Fintype.card F / 2) = -1 := by
    simpa [Nat.card_eq_fintype_card] using TauCeti.FiniteField.pow_card_div_two_eq_neg_one ha
  have hpb : b ^ (Fintype.card F / 2) = -1 := by
    simpa [Nat.card_eq_fintype_card] using TauCeti.FiniteField.pow_card_div_two_eq_neg_one hb
  exact (FiniteField.isSquare_iff hchar (div_ne_zero ha0 hb0)).mpr
    (by rw [div_pow, hpa, hpb, div_self (neg_ne_zero.mpr one_ne_zero)])

private lemma isSquare_mul_of_not_isSquare' {F : Type*} [Field F] [Finite F] {a b : F}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  have hbinv : ¬ IsSquare b⁻¹ := fun ⟨s, hs⟩ ↦ hb ⟨s⁻¹, by rw [← mul_inv, ← hs, inv_inv]⟩
  simpa [div_inv_eq_mul] using isSquare_div_of_not_isSquare' ha hbinv

section GeneralField
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

variable (F E) in
/-- The Hermitian trace bilinear form `(α, β) ↦ Algebra.trace F E (α * σ β)` on `E / F`. -/
noncomputable def hermitianTraceForm (σ : E ≃ₐ[F] E) : LinearMap.BilinForm F E :=
  (Algebra.traceForm F E).compl₂ σ.toLinearMap

variable (F E) in
/-- Definitional formula for `hermitianTraceForm`. -/
theorem hermitianTraceForm_def (σ : E ≃ₐ[F] E) :
    hermitianTraceForm F E σ = (Algebra.traceForm F E).compl₂ σ.toLinearMap := by
  rfl

/-- Pointwise evaluation of `hermitianTraceForm`. -/
@[simp, grind =]
theorem hermitianTraceForm_apply (σ : E ≃ₐ[F] E) (α β : E) :
    hermitianTraceForm F E σ α β = Algebra.trace F E (α * σ β) := by
  rfl

private lemma trace_algEquiv_apply {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S ≃ₐ[R] S) (x : S) : Algebra.trace R S (σ x) = Algebra.trace R S x :=
  Algebra.trace_eq_of_algEquiv σ x

/-- When `σ : E ≃ₐ[F] E` is an involution, `hermitianTraceForm F E σ` is symmetric. -/
theorem isSymm_hermitianTraceForm {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ) :
    (hermitianTraceForm F E σ).IsSymm := ⟨fun α β ↦ by
  rw [hermitianTraceForm_apply, hermitianTraceForm_apply, ← trace_algEquiv_apply σ (α * σ β),
    map_mul, hσ β, mul_comm]⟩

variable (F E) in
/-- For any finite separable extension `E / F` and any `σ : E ≃ₐ[F] E`,
`hermitianTraceForm F E σ` is nondegenerate. -/
theorem nondegenerate_hermitianTraceForm [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (σ : E ≃ₐ[F] E) : (hermitianTraceForm F E σ).Nondegenerate := by
  have htr := traceForm_nondegenerate F E
  refine ⟨fun α hα ↦ htr.1 α fun y ↦ ?_, fun β hβ ↦ σ.injective <| (map_zero σ).symm ▸
    htr.2 (σ β) fun α ↦ hβ α⟩
  simpa [hermitianTraceForm_apply] using hα (σ.symm y)

private lemma finrank_fixedField_zpowers_eq_two [FiniteDimensional F E]
    {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ) (hne : σ ≠ AlgEquiv.refl) :
    Module.finrank (IntermediateField.fixedField (Subgroup.zpowers σ)) E = 2 := by
  have hsq : σ ^ 2 = 1 := by ext x; rw [sq, AlgEquiv.mul_apply, hσ x, AlgEquiv.one_apply]
  let _ := Fintype.ofFinite (Subgroup.zpowers σ)
  calc Module.finrank (IntermediateField.fixedField (Subgroup.zpowers σ)) E
      = Fintype.card (Subgroup.zpowers σ) := FixedPoints.finrank_eq_card (Subgroup.zpowers σ) E
    _ = orderOf σ := by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
    _ = 2 := orderOf_eq_prime hsq hne

/-- In characteristic `2`, for any non-identity involutive `F`-algebra automorphism `σ : E ≃ₐ[F] E`
of a finite-dimensional field extension `E / F`, `hermitianTraceForm F E σ` is alternating. -/
theorem isAlt_hermitianTraceForm_of_char_two [FiniteDimensional F E]
    (hchar : ringChar F = 2) {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    (hne : σ ≠ AlgEquiv.refl) : (hermitianTraceForm F E σ).IsAlt := by
  have : CharP F 2 := ringChar.of_eq hchar
  let K₀ : IntermediateField F E := IntermediateField.fixedField (Subgroup.zpowers σ)
  have : CharP K₀ 2 :=
    (RingHom.charP_iff (algebraMap F K₀) (algebraMap F K₀).injective 2).mp inferInstance
  have hfin2 : Module.finrank K₀ E = 2 := finrank_fixedField_zpowers_eq_two hσ hne
  intro α; rw [hermitianTraceForm_apply]
  have hmem : α * σ α ∈ K₀ := by
    rw [IntermediateField.mem_fixedField_zpowers_iff, map_mul, hσ α, mul_comm]
  let z₀ : K₀ := ⟨α * σ α, hmem⟩
  have hz₀ : (α * σ α : E) = algebraMap K₀ E z₀ := rfl
  rw [hz₀, ← Algebra.trace_trace (R := F) (S := K₀) (T := E), Algebra.trace_algebraMap, hfin2,
    nsmul_eq_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul, map_zero]

/-- **Non-vanishing of the off-diagonal Hermitian trace pairing on a degree-2 basis in
characteristic `2`**. -/
theorem trace_mul_conj_ne_zero_of_basis_fin_two [Algebra.IsSeparable F E]
    (hchar : ringChar F = 2) {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    (hne : σ ≠ AlgEquiv.refl) (w : Module.Basis (Fin 2) F E) :
    Algebra.trace F E (w 0 * σ (w 1)) ≠ 0 := by
  have : FiniteDimensional F E := w.finiteDimensional_of_finite
  let B := hermitianTraceForm F E σ
  have halt : B.IsAlt := isAlt_hermitianTraceForm_of_char_two hchar hσ hne
  have hsymm : B.IsSymm := isSymm_hermitianTraceForm hσ
  have hnd : B.Nondegenerate := nondegenerate_hermitianTraceForm F E σ
  intro h01; have h10 : B (w 1) (w 0) = 0 := (hsymm.eq (w 1) (w 0)).trans h01
  have hM0 : B.toMatrix w = 0 := Matrix.ext fun i j ↦ by
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> first | exact halt _ | exact h01 | exact h10
  exact ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero w).mp hnd)
    (by rw [hM0, Matrix.det_zero])

/-- **Existence of a symplectic basis for the Hermitian trace form in characteristic `2`**
(indexed by `Fin r ⊕ Fin r`). -/
theorem exists_symplectic_basis_hermitianTraceForm_of_char_two [FiniteDimensional F E]
    [Algebra.IsSeparable F E] {r : ℕ} (hl : Module.finrank F E = 2 * r)
    (hchar : ringChar F = 2) {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    (hne : σ ≠ AlgEquiv.refl) :
    ∃ w : Module.Basis (Fin r ⊕ Fin r) F E,
      (∀ i j : Fin r,
        hermitianTraceForm F E σ (w (Sum.inl i)) (w (Sum.inr j)) = if i = j then 1 else 0) ∧
      (∀ i j : Fin r,
        hermitianTraceForm F E σ (w (Sum.inr i)) (w (Sum.inl j)) = if i = j then 1 else 0) ∧
      (∀ i j : Fin r, hermitianTraceForm F E σ (w (Sum.inl i)) (w (Sum.inl j)) = 0) ∧
      (∀ i j : Fin r, hermitianTraceForm F E σ (w (Sum.inr i)) (w (Sum.inr j)) = 0) := by
  have : CharP F 2 := ringChar.of_eq hchar
  let B := hermitianTraceForm F E σ
  obtain ⟨m, b, hb⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J
    (isAlt_hermitianTraceForm_of_char_two hchar hσ hne) (nondegenerate_hermitianTraceForm F E σ)
  have hm : m = r := by
    have hcard := Module.finrank_eq_card_basis b
    rw [Fintype.card_sum, Fintype.card_fin, ← two_mul, hl] at hcard; omega
  subst hm; refine ⟨b, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simpa [B, LinearMap.BilinForm.toMatrix_apply, Matrix.J, Matrix.one_apply, CharTwo.neg_eq] using
      congrArg (fun M ↦ M (Sum.inl i) (Sum.inr j)) hb
  · simpa [B, LinearMap.BilinForm.toMatrix_apply, Matrix.J, Matrix.one_apply] using
      congrArg (fun M ↦ M (Sum.inr i) (Sum.inl j)) hb
  · simpa [B, LinearMap.BilinForm.toMatrix_apply, Matrix.J] using
      congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) hb
  · simpa [B, LinearMap.BilinForm.toMatrix_apply, Matrix.J] using
      congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) hb

/-- **Existence of a symplectic basis for the Hermitian trace form in characteristic `2`**
(indexed by `Fin (r + r)` via `Fin.castAdd r` and `Fin.natAdd r`). -/
theorem exists_symplectic_basis_finAdd_hermitianTraceForm_of_char_two [FiniteDimensional F E]
    [Algebra.IsSeparable F E] {r : ℕ} (hl : Module.finrank F E = 2 * r)
    (hchar : ringChar F = 2) {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    (hne : σ ≠ AlgEquiv.refl) :
    ∃ w : Module.Basis (Fin (r + r)) F E,
      (∀ i j : Fin r,
        hermitianTraceForm F E σ (w (Fin.castAdd r i)) (w (Fin.natAdd r j)) =
          if i = j then 1 else 0) ∧
      (∀ i j : Fin r,
        hermitianTraceForm F E σ (w (Fin.natAdd r i)) (w (Fin.castAdd r j)) =
          if i = j then 1 else 0) ∧
      (∀ i j : Fin r, hermitianTraceForm F E σ (w (Fin.castAdd r i)) (w (Fin.castAdd r j)) = 0) ∧
      (∀ i j : Fin r, hermitianTraceForm F E σ (w (Fin.natAdd r i)) (w (Fin.natAdd r j)) = 0) := by
  obtain ⟨b, h1, h2, h3, h4⟩ :=
    exists_symplectic_basis_hermitianTraceForm_of_char_two hl hchar hσ hne
  let w : Module.Basis (Fin (r + r)) F E := b.reindex finSumFinEquiv
  have hinl (i : Fin r) : w (Fin.castAdd r i) = b (Sum.inl i) := by
    rw [Basis.reindex_apply, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
  have hinr (i : Fin r) : w (Fin.natAdd r i) = b (Sum.inr i) := by
    rw [Basis.reindex_apply, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
  exact ⟨w, fun i j ↦ by rw [hinl, hinr, h1], fun i j ↦ by rw [hinr, hinl, h2],
    fun i j ↦ by rw [hinl, hinl, h3], fun i j ↦ by rw [hinr, hinr, h4]⟩

/-- **Existence of a symplectic basis for the Hermitian trace form in characteristic `2`**
(indexed directly by `Fin (2 * r)` via `⟨i, _⟩` and `⟨r + i, _⟩`). -/
theorem exists_symplectic_basis_two_mul_hermitianTraceForm_of_char_two [FiniteDimensional F E]
    [Algebra.IsSeparable F E] {r : ℕ} (hl : Module.finrank F E = 2 * r)
    (hchar : ringChar F = 2) {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    (hne : σ ≠ AlgEquiv.refl) :
    ∃ w : Module.Basis (Fin (2 * r)) F E,
      (∀ i j : Fin r,
        hermitianTraceForm F E σ (w ⟨i.1, by omega⟩) (w ⟨r + j.1, by omega⟩) =
          if i = j then 1 else 0) ∧
      (∀ i j : Fin r,
        hermitianTraceForm F E σ (w ⟨r + i.1, by omega⟩) (w ⟨j.1, by omega⟩) =
          if i = j then 1 else 0) ∧
      (∀ i j : Fin r,
        hermitianTraceForm F E σ (w ⟨i.1, by omega⟩) (w ⟨j.1, by omega⟩) = 0) ∧
      (∀ i j : Fin r,
        hermitianTraceForm F E σ (w ⟨r + i.1, by omega⟩) (w ⟨r + j.1, by omega⟩) = 0) := by
  obtain ⟨w₀, h1, h2, h3, h4⟩ :=
    exists_symplectic_basis_finAdd_hermitianTraceForm_of_char_two hl hchar hσ hne
  let w : Module.Basis (Fin (2 * r)) F E := w₀.reindex (finCongr (by omega))
  have hcast (i : Fin r) : w ⟨i.1, by omega⟩ = w₀ (Fin.castAdd r i) := by
    rw [Basis.reindex_apply]; congr 1
  have hnat (i : Fin r) : w ⟨r + i.1, by omega⟩ = w₀ (Fin.natAdd r i) := by
    rw [Basis.reindex_apply]; congr 1
  exact ⟨w, fun i j ↦ by rw [hcast, hnat, h1], fun i j ↦ by rw [hnat, hcast, h2],
    fun i j ↦ by rw [hcast, hcast, h3], fun i j ↦ by rw [hnat, hnat, h4]⟩

end GeneralField

/-! #### Finite-field half-Frobenius automorphism and $\mathcal{B}_{2r}$ -/

section FiniteFieldHermitian
variable {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

variable (F E) in
/-- The `r`-th iterate of the `Nat.card F`-power Frobenius `F`-algebra automorphism on `E / F`. -/
noncomputable def frobeniusPowAlgEquiv (r : ℕ) : E ≃ₐ[F] E :=
  let _ := Fintype.ofFinite F
  (AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F E)
    ((Finite.injective_iff_bijective).mp (FiniteField.frobeniusAlgHom F E).injective)) ^ r

variable (F E) in
/-- Pointwise evaluation of `frobeniusPowAlgEquiv F E r`. -/
@[simp, grind =]
theorem frobeniusPowAlgEquiv_apply (r : ℕ) (x : E) :
    frobeniusPowAlgEquiv F E r x = x ^ (Nat.card F ^ r) := by
  let _ := Fintype.ofFinite F
  have h1 : ∀ k : ℕ, ∀ y : E,
      ((AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F E)
        ((Finite.injective_iff_bijective).mp (FiniteField.frobeniusAlgHom F E).injective)) ^ k) y =
        ((FiniteField.frobeniusAlgHom F E ^ k) y) := fun k ↦ by
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgHom.mul_apply, ih]; rfl
  rw [frobeniusPowAlgEquiv, h1, TauCeti.FiniteField.frobeniusAlgHom_pow_apply]

/-- On an extension `E / F` of degree `2 * r`, `frobeniusPowAlgEquiv F E r` is an involution. -/
theorem frobeniusPowAlgEquiv_involutive {r : ℕ} (hl : Module.finrank F E = 2 * r) :
    Function.Involutive (frobeniusPowAlgEquiv F E r) := by
  let _ := Fintype.ofFinite E
  have hcardE : Fintype.card E = Nat.card F ^ (2 * r) := by
    rw [← hl, ← Nat.card_eq_fintype_card]; exact Module.natCard_eq_pow_finrank
  intro x; rw [frobeniusPowAlgEquiv_apply, frobeniusPowAlgEquiv_apply, ← pow_mul, ← pow_add,
    ← two_mul, ← hcardE, FiniteField.pow_card]

/-- On an extension `E / F` of positive even degree `2 * r` (`0 < r`),
`frobeniusPowAlgEquiv F E r` is distinct from `AlgEquiv.refl`. -/
theorem frobeniusPowAlgEquiv_ne_refl {r : ℕ} (hr : 0 < r) (hl : Module.finrank F E = 2 * r) :
    frobeniusPowAlgEquiv F E r ≠ AlgEquiv.refl := by
  intro heq
  have htop : IntermediateField.frobeniusPow F E r = ⊤ := by
    ext x; rw [IntermediateField.mem_frobeniusPow]
    have hx : frobeniusPowAlgEquiv F E r x = x := DFunLike.congr_fun heq x
    rw [frobeniusPowAlgEquiv_apply] at hx; exact ⟨fun _ ↦ trivial, fun _ ↦ hx⟩
  have hdeg := congrArg (fun K : IntermediateField F E ↦ Module.finrank F K) htop
  rw [IntermediateField.finrank_frobeniusPow, IntermediateField.finrank_top', hl,
    Nat.gcd_eq_left ⟨2, by ring⟩] at hdeg; omega

variable (F E) in
/-- The finite-field Hermitian trace bilinear form $\mathcal{B}_{2r}$ on an extension `E / F`. -/
noncomputable def finiteHermitianTraceForm (r : ℕ) : LinearMap.BilinForm F E :=
  hermitianTraceForm F E (frobeniusPowAlgEquiv F E r)

variable (F E) in
/-- Definitional formula for `finiteHermitianTraceForm`. -/
theorem finiteHermitianTraceForm_def (r : ℕ) :
    finiteHermitianTraceForm F E r = hermitianTraceForm F E (frobeniusPowAlgEquiv F E r) := by
  rfl

variable (F E) in
/-- Pointwise evaluation of `finiteHermitianTraceForm`. -/
@[simp, grind =]
theorem finiteHermitianTraceForm_apply (r : ℕ) (α β : E) :
    finiteHermitianTraceForm F E r α β = Algebra.trace F E (α * β ^ (Nat.card F ^ r)) := by
  simp [finiteHermitianTraceForm]

private lemma finiteHermitianTraceForm_toMatrix_map_eq {l : ℕ}
    (w : Module.Basis (Fin l) F E) (r : ℕ) :
    ((finiteHermitianTraceForm F E r).toMatrix w).map (algebraMap F E) =
      (frobeniusMooreMatrix w).transpose *
        (frobeniusMooreMatrix w).submatrix ((finRotate l) ^ r) id := by
  let _ := Fintype.ofFinite E
  have hl : Module.finrank F E = l := by rw [Module.finrank_eq_card_basis w, Fintype.card_fin]
  ext i k; rw [Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, finiteHermitianTraceForm_apply,
    FiniteField.algebraMap_trace_eq_sum_pow, hl, ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, frobeniusMooreMatrix_finRotate_pow]
  simp only [frobeniusMooreMatrix_apply, mul_pow, ← pow_mul, mul_comm (Nat.card F ^ r)]

/-- For any basis `w : Module.Basis (Fin l) F E` of a finite field extension `E / F` and any
`r : ℕ`, the Gram determinant of `finiteHermitianTraceForm F E r` in basis `w` equals
`(-1 : F) ^ ((l - 1) * r) * ((Algebra.traceForm F E).toMatrix w).det`. -/
theorem det_finiteHermitianTraceForm_toMatrix_general {l : ℕ}
    (w : Module.Basis (Fin l) F E) (r : ℕ) :
    ((finiteHermitianTraceForm F E r).toMatrix w).det =
      (-1 : F) ^ ((l - 1) * r) * ((Algebra.traceForm F E).toMatrix w).det := by
  apply (algebraMap F E).injective
  rw [map_mul, map_pow, map_neg, map_one, algebraMap_det_traceForm_toMatrix,
    RingHom.map_det, RingHom.mapMatrix_apply, finiteHermitianTraceForm_toMatrix_map_eq,
    Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute, map_pow, sign_finRotate, ← pow_mul]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]; ring

/-- For any basis `w : Module.Basis (Fin (2 * r)) F E` of an even-degree extension `E / F` with
`0 < r`, the Gram determinant of `finiteHermitianTraceForm F E r` in basis `w` equals
`(-1 : F) ^ r * ((Algebra.traceForm F E).toMatrix w).det`. -/
theorem det_finiteHermitianTraceForm_toMatrix {r : ℕ} (hr : 0 < r)
    (w : Module.Basis (Fin (2 * r)) F E) :
    ((finiteHermitianTraceForm F E r).toMatrix w).det =
      (-1 : F) ^ r * ((Algebra.traceForm F E).toMatrix w).det := by
  rw [det_finiteHermitianTraceForm_toMatrix_general, pow_mul, Odd.neg_one_pow ⟨r - 1, by omega⟩]

/-- For any basis `w : Module.Basis (Fin 2) F E` of a quadratic extension `E / F`, the Gram
determinant of `finiteHermitianTraceForm F E 1` ($\mathcal{B}_2$) in basis `w` equals
`- ((Algebra.traceForm F E).toMatrix w).det`. -/
theorem det_finiteHermitianTraceForm_fin_two (w : Module.Basis (Fin 2) F E) :
    ((finiteHermitianTraceForm F E 1).toMatrix w).det =
      - ((Algebra.traceForm F E).toMatrix w).det := by
  simpa using det_finiteHermitianTraceForm_toMatrix one_pos w

/-- Over a finite field `F` of odd characteristic (`ringChar F ≠ 2`), for any basis
`w : Module.Basis (Fin (2 * r)) F E` with `0 < r`,
`(-1 : F) ^ r * ((finiteHermitianTraceForm F E r).toMatrix w).det` is a non-square in `F`. -/
theorem not_isSquare_neg_one_pow_mul_det_finiteHermitianTraceForm {r : ℕ}
    (hr : 0 < r) (hchar : ringChar F ≠ 2) (w : Module.Basis (Fin (2 * r)) F E) :
    ¬ IsSquare ((-1 : F) ^ r * ((finiteHermitianTraceForm F E r).toMatrix w).det) := by
  rw [det_finiteHermitianTraceForm_toMatrix hr w, ← mul_assoc, ← pow_add, ← two_mul,
    (even_two_mul r).neg_one_pow, one_mul]
  exact not_isSquare_det_traceForm_of_even w hchar (even_two_mul r)

/-- **Algebraic invariant of $\mathcal{B}_2$ in odd characteristic**. -/
theorem neg_hermitianTraceForm_self_is_nonsquare_of_ortho
    (hchar : ringChar F ≠ 2) (hl : Module.finrank F E = 2) {w₁ w₂ : E}
    (hw₁ : Algebra.trace F E (w₁ * w₁ ^ Nat.card F) = 1)
    (hw₁₂ : Algebra.trace F E (w₁ * w₂ ^ Nat.card F) = 0) (hw₂0 : w₂ ≠ 0) :
    ¬ IsSquare (- Algebra.trace F E (w₂ * w₂ ^ Nat.card F)) := by
  let B := finiteHermitianTraceForm F E 1
  have hB_symm : B.IsSymm := isSymm_hermitianTraceForm
    (frobeniusPowAlgEquiv_involutive (by omega : Module.finrank F E = 2 * 1))
  have hB11 : B w₁ w₁ = 1 := by simpa [B] using hw₁
  have hB12 : B w₁ w₂ = 0 := by simpa [B] using hw₁₂
  have hB21 : B w₂ w₁ = 0 := (hB_symm.eq w₂ w₁).trans hB12
  have hli : LinearIndependent F ![w₁, w₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
    have hc0 : c 0 = 0 := by simpa [hB11, hB21] using congrArg (fun x ↦ B x w₁) hc
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_zero] at hc
      exact hc.resolve_right hw₂0
    intro i; fin_cases i <;> assumption
  let w : Module.Basis (Fin 2) F E :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hl])
  have hw0 : w 0 = w₁ := by simp [w, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hw1 : w 1 = w₂ := by simp [w, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hdet : (B.toMatrix w).det = Algebra.trace F E (w₂ * w₂ ^ Nat.card F) := by
    rw [Matrix.det_fin_two]
    simp [LinearMap.BilinForm.toMatrix_apply, hw0, hw1, hB11, hB12, hB21, B]
  simpa [B, hdet] using
    not_isSquare_neg_one_pow_mul_det_finiteHermitianTraceForm (r := 1) one_pos hchar w

/-- **Sharp quadratic-character dichotomy for $\mathcal{B}_2$-orthogonal bases**. -/
theorem not_isSquare_hermitianTraceForm_second_iff_isSquare_neg_one
    (hchar : ringChar F ≠ 2) (w : Module.Basis (Fin 2) F E)
    (hw01 : finiteHermitianTraceForm F E 1 (w 0) (w 1) = 0)
    (hw00 : finiteHermitianTraceForm F E 1 (w 0) (w 0) = 1) :
    ¬ IsSquare (finiteHermitianTraceForm F E 1 (w 1) (w 1)) ↔ IsSquare (-1 : F) := by
  have hl : Module.finrank F E = 2 := by rw [Module.finrank_eq_card_basis w, Fintype.card_fin]
  have hw00' : Algebra.trace F E (w 0 * w 0 ^ Nat.card F) = 1 := by
    simpa [finiteHermitianTraceForm_apply] using hw00
  have hw01' : Algebra.trace F E (w 0 * w 1 ^ Nat.card F) = 0 := by
    simpa [finiteHermitianTraceForm_apply] using hw01
  have hneg_nsq : ¬ IsSquare (- finiteHermitianTraceForm F E 1 (w 1) (w 1)) := by
    simpa [finiteHermitianTraceForm_apply] using
      neg_hermitianTraceForm_self_is_nonsquare_of_ortho hchar hl hw00' hw01' (w.ne_zero 1)
  set c := finiteHermitianTraceForm F E 1 (w 1) (w 1)
  have hc0 : c ≠ 0 := by intro h0; rw [h0, neg_zero] at hneg_nsq; exact hneg_nsq .zero
  refine ⟨fun hc_nsq ↦ ?_, fun hneg1 hc_sq ↦ hneg_nsq (by simpa using hneg1.mul hc_sq)⟩
  obtain ⟨s, hs⟩ := isSquare_mul_of_not_isSquare' hneg_nsq hc_nsq
  exact ⟨s / c, by rw [div_mul_div_comm, ← hs, neg_mul, neg_div, div_self (mul_ne_zero hc0 hc0)]⟩

/-- When `¬ IsSquare (-1 : F)`, for every basis `w : Module.Basis (Fin 2) F E` with
`finiteHermitianTraceForm F E 1 (w 0) (w 1) = 0` and
`finiteHermitianTraceForm F E 1 (w 0) (w 0) = 1`, `finiteHermitianTraceForm F E 1 (w 1) (w 1)` is a
square in `F`. -/
theorem isSquare_hermitianTraceForm_second_of_not_isSquare_neg_one
    (hchar : ringChar F ≠ 2) (hneg1 : ¬ IsSquare (-1 : F)) (w : Module.Basis (Fin 2) F E)
    (hw01 : finiteHermitianTraceForm F E 1 (w 0) (w 1) = 0)
    (hw00 : finiteHermitianTraceForm F E 1 (w 0) (w 0) = 1) :
    IsSquare (finiteHermitianTraceForm F E 1 (w 1) (w 1)) := by
  by_contra hnsq
  exact hneg1
    ((not_isSquare_hermitianTraceForm_second_iff_isSquare_neg_one hchar w hw01 hw00).mp hnsq)

/-- General obstruction to a `finiteHermitianTraceForm F E 1`-orthogonal basis with diagonal
`(1, ε)` and non-square `ε` when `-1` is not a square in `F`. -/
theorem not_exists_hermitianTraceBasis_nonsquare_when_not_isSquare_neg_one
    (hchar : ringChar F ≠ 2) (hneg1 : ¬ IsSquare (-1 : F)) :
    ¬ ∃ (w : Module.Basis (Fin 2) F E) (ε : F),
      ¬ IsSquare ε ∧ finiteHermitianTraceForm F E 1 (w 0) (w 1) = 0 ∧
        finiteHermitianTraceForm F E 1 (w 0) (w 0) = 1 ∧
        finiteHermitianTraceForm F E 1 (w 1) (w 1) = ε := by
  rintro ⟨w, ε, hε, hw01, hw00, hw11⟩
  have hsq := isSquare_hermitianTraceForm_second_of_not_isSquare_neg_one hchar hneg1 w hw01 hw00
  rw [hw11] at hsq; exact hε hsq

/-- Concrete counterexample over `GaloisField 3 2 / ZMod 3`: no `ZMod 3`-basis `w` satisfies
`finiteHermitianTraceForm` diagonal `(1, ε)` with non-square `ε`. -/
theorem not_exists_hermitianTraceBasis_nonsquare_galoisField_three_two :
    ¬ ∃ (w : Module.Basis (Fin 2) (ZMod 3) (GaloisField 3 2)) (ε : ZMod 3),
      ¬ IsSquare ε ∧
        finiteHermitianTraceForm (ZMod 3) (GaloisField 3 2) 1 (w 0) (w 1) = 0 ∧
        finiteHermitianTraceForm (ZMod 3) (GaloisField 3 2) 1 (w 0) (w 0) = 1 ∧
        finiteHermitianTraceForm (ZMod 3) (GaloisField 3 2) 1 (w 1) (w 1) = ε :=
  not_exists_hermitianTraceBasis_nonsquare_when_not_isSquare_neg_one
    (by rw [ZMod.ringChar_zmod_n]; decide) (by decide)

/-- General Proposition 9.4 disproof: over a finite field `F` of odd characteristic
(`ringChar F ≠ 2`), whenever `(-1 : F) ^ r` is a non-square (`0 < r`), no basis
`w : Module.Basis (Fin (2 * r)) F E` satisfies
`IsAlmostOrthonormalBasis (finiteHermitianTraceForm F E r) w ε` with non-square `ε`. -/
theorem not_exists_hermitianTraceBasis_nonsquare_when_not_isSquare_neg_one_pow
    {r : ℕ} (hr : 0 < r) (hchar : ringChar F ≠ 2) (hneg1 : ¬ IsSquare ((-1 : F) ^ r)) :
    ¬ ∃ (w : Module.Basis (Fin (2 * r)) F E) (ε : F),
      ¬ IsSquare ε ∧ IsAlmostOrthonormalBasis (finiteHermitianTraceForm F E r) w ε := by
  rintro ⟨w, ε, hε, hw⟩
  have hdet : ((finiteHermitianTraceForm F E r).toMatrix w).det = ε :=
    hw.det_toMatrix (by omega)
  have hnsq := not_isSquare_neg_one_pow_mul_det_finiteHermitianTraceForm hr hchar w
  rw [hdet] at hnsq
  exact hnsq (isSquare_mul_of_not_isSquare' hneg1 hε)

/-- Concrete Proposition 9.4 counterexample family over `GaloisField 3 (2 * r) / ZMod 3`: for
every odd `r`, no `ZMod 3`-basis `w` satisfies
`IsAlmostOrthonormalBasis (finiteHermitianTraceForm (ZMod 3) (GaloisField 3 (2 * r)) r) w ε`
with non-square `ε : ZMod 3`. -/
theorem not_exists_hermitianTraceBasis_nonsquare_galoisField_three_two_mul
    {r : ℕ} (hr : Odd r) :
    ¬ ∃ (w : Module.Basis (Fin (2 * r)) (ZMod 3) (GaloisField 3 (2 * r))) (ε : ZMod 3),
      ¬ IsSquare ε ∧
        IsAlmostOrthonormalBasis
          (finiteHermitianTraceForm (ZMod 3) (GaloisField 3 (2 * r)) r) w ε := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hneg1 : ¬ IsSquare ((-1 : ZMod 3) ^ r) := by rw [hr.neg_one_pow]; decide
  exact not_exists_hermitianTraceBasis_nonsquare_when_not_isSquare_neg_one_pow hr.pos hchar hneg1

/-- Standing-hypothesis non-vacuity witness for the Proposition 8.11 and Proposition 9.4
refutations (`r = 1`, `F = ZMod 3`, `E = GaloisField 3 2`, `ε₀ = 2`): all standing and regime
hypotheses hold jointly on this concrete quadratic extension of odd characteristic. -/
theorem hermitianTraceBasis_nonsquare_refutation_nonvacuous :
    0 < (1 : ℕ) ∧
      ringChar (ZMod 3) ≠ 2 ∧
      Module.finrank (ZMod 3) (GaloisField 3 2) = 2 * 1 ∧
      ¬ IsSquare (2 : ZMod 3) ∧
      ¬ IsSquare ((-1 : ZMod 3) ^ 1) := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcardE : Nat.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [GaloisField.card 3 2 two_ne_zero]
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 * 1 := by
    have hnat := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 2)
    rw [hcardE, Nat.card_eq_fintype_card, ZMod.card] at hnat
    exact Nat.pow_right_injective (by decide : 1 < 3) hnat.symm
  exact ⟨one_pos, hchar, hfin, by decide, by decide⟩

/-- Standing-hypothesis non-vacuity witness family for Proposition 9.4 across every odd `r`:
`F = ZMod 3`, `E = GaloisField 3 (2 * r)`, and `ε₀ = 2` satisfy all standing and regime
hypotheses jointly. -/
theorem hermitianTraceBasis_nonsquare_refutation_family_nonvacuous {r : ℕ} (hr : Odd r) :
    0 < r ∧
      ringChar (ZMod 3) ≠ 2 ∧
      Module.finrank (ZMod 3) (GaloisField 3 (2 * r)) = 2 * r ∧
      ¬ IsSquare (2 : ZMod 3) ∧
      ¬ IsSquare ((-1 : ZMod 3) ^ r) := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hneg1 : ¬ IsSquare ((-1 : ZMod 3) ^ r) := by rw [hr.neg_one_pow]; decide
  have hne : 2 * r ≠ 0 := by have := hr.pos; omega
  have hcardE : Nat.card (GaloisField 3 (2 * r)) = 3 ^ (2 * r) := by
    rw [GaloisField.card 3 (2 * r) hne]
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 (2 * r)) = 2 * r := by
    have hnat := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 (2 * r))
    rw [hcardE, Nat.card_eq_fintype_card, ZMod.card] at hnat
    exact Nat.pow_right_injective (by decide : 1 < 3) hnat.symm
  exact ⟨hr.pos, hchar, hfin, by decide, hneg1⟩

/-- Sharp existence theorem for an almost-orthonormal (or orthonormal) basis of
`finiteHermitianTraceForm F E r` in odd characteristic (`Invertible (2 : F)`, `0 < r`,
`finrank F E = 2 * r`): given a non-square `ε₀`, yields a basis with diagonal `(1, ..., 1, ε)`
satisfying `ε = 1 ∨ ε = ε₀`, `¬ IsSquare ((-1) ^ r * ε)`, and the exact dichotomy determined by
whether `(-1) ^ r` is a square. -/
theorem exists_hermitianTraceBasis [Invertible (2 : F)]
    {r : ℕ} (hr : 0 < r) (hl : Module.finrank F E = 2 * r) {ε₀ : F} (hε₀ : ¬ IsSquare ε₀) :
    ∃ (w : Module.Basis (Fin (2 * r)) F E) (ε : F),
      ε ≠ 0 ∧ (ε = 1 ∨ ε = ε₀) ∧ ¬ IsSquare ((-1 : F) ^ r * ε) ∧
        IsAlmostOrthonormalBasis (finiteHermitianTraceForm F E r) w ε ∧
        ((IsSquare ((-1 : F) ^ r) ∧ ε = ε₀) ∨
          (¬ IsSquare ((-1 : F) ^ r) ∧ ε = 1 ∧
            IsOrthonormalBasis (finiteHermitianTraceForm F E r) w)) := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_invertible_two (F := F)
  let B := finiteHermitianTraceForm F E r
  obtain ⟨w₀, hw₀⟩ := exists_almostOrthonormalBasis_one_or_nonsquare B
    (isSymm_hermitianTraceForm (frobeniusPowAlgEquiv_involutive hl))
    (nondegenerate_hermitianTraceForm F E (frobeniusPowAlgEquiv F E r)) hε₀
  let w : Module.Basis (Fin (2 * r)) F E := w₀.reindex (finCongr hl)
  have hnsq_prod : ¬ IsSquare ((-1 : F) ^ r * (B.toMatrix w).det) :=
    not_isSquare_neg_one_pow_mul_det_finiteHermitianTraceForm hr hchar w
  rcases hw₀ with ⟨hw_one, _⟩ | ⟨hw_eps, _⟩
  · have hw' : IsOrthonormalBasis B w := hw_one.reindex_finCongr hl
    have hnot_sq_neg1 : ¬ IsSquare ((-1 : F) ^ r) := by simpa [hw'.det_toMatrix] using hnsq_prod
    exact ⟨w, 1, one_ne_zero, Or.inl rfl, by simpa using hnot_sq_neg1,
      isAlmostOrthonormalBasis_one_iff.mpr hw', Or.inr ⟨hnot_sq_neg1, rfl, hw'⟩⟩
  · have hw' : IsAlmostOrthonormalBasis B w ε₀ := hw_eps.reindex_finCongr hl
    have hdet_eps : (B.toMatrix w).det = ε₀ := hw'.det_toMatrix (by omega)
    have hε₀_ne : ε₀ ≠ 0 := by rintro rfl; exact hε₀ .zero
    have hsq_neg1 : IsSquare ((-1 : F) ^ r) := by
      by_contra hnsq_neg1
      exact hnsq_prod (hdet_eps ▸ isSquare_mul_of_not_isSquare' hnsq_neg1 hε₀)
    exact ⟨w, ε₀, hε₀_ne, Or.inr rfl, hdet_eps ▸ hnsq_prod, hw', Or.inl ⟨hsq_neg1, rfl⟩⟩

/-- Sharp existence theorem for an orthogonal basis `{w 0, w 1}` of
`finiteHermitianTraceForm F E 1` in odd characteristic (`Invertible (2 : F)`, `finrank F E = 2`):
given a non-square `ε₀`, yields diagonal `(1, ε)` with `ε = 1 ∨ ε = ε₀`, `¬ IsSquare (-ε)`, and
the exact dichotomy determined by `IsSquare (-1 : F)`. -/
theorem exists_hermitianTraceBasis_fin_two [Invertible (2 : F)]
    (hl : Module.finrank F E = 2) {ε₀ : F} (hε₀ : ¬ IsSquare ε₀) :
    ∃ (w : Module.Basis (Fin 2) F E) (ε : F),
      ε ≠ 0 ∧ (ε = 1 ∨ ε = ε₀) ∧ ¬ IsSquare (-ε) ∧
        finiteHermitianTraceForm F E 1 (w 0) (w 1) = 0 ∧
        finiteHermitianTraceForm F E 1 (w 1) (w 0) = 0 ∧
        finiteHermitianTraceForm F E 1 (w 0) (w 0) = 1 ∧
        finiteHermitianTraceForm F E 1 (w 1) (w 1) = ε ∧
        ((IsSquare (-1 : F) ∧ ε = ε₀) ∨ (¬ IsSquare (-1 : F) ∧ ε = 1)) := by
  obtain ⟨w, ε, hε0, hε_or, hnsq, hw, hdich⟩ :=
    exists_hermitianTraceBasis (r := 1) one_pos (by omega : Module.finrank F E = 2 * 1) hε₀
  rw [isAlmostOrthonormalBasis_iff] at hw
  refine ⟨w, ε, hε0, hε_or, by simpa using hnsq,
    hw.1 0 1 (by decide), hw.1 1 0 (by decide), hw.2.1 0 (by decide), hw.2.2 two_pos, ?_⟩
  rcases hdich with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
  · exact Or.inl ⟨by simpa using h1, h2⟩
  · exact Or.inr ⟨by simpa using h1, h2⟩

end FiniteFieldHermitian
end Papers.arxiv_2603_06309
