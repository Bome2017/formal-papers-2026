module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.HermitianDual
public import PaperLib.InformationTheory.EntanglementAssistedCode.LinearCodeHull
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2605_23119.SymplecticCodes
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quadratic Extensions, Hermitian & Trace-Alternating Forms, and Isometry `φ` (Section 2.2)

Formalization of Section 2.2 of Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect
ebits* (`arXiv:2605.23119v1`).
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### 2. Quadratic Extensions, Hermitian & Trace-Alternating Forms, and Isometry `φ` -/

section QuadraticExtension

variable (F K : Type*) [Field F] [Finite F] [Field K] [Finite K] [Algebra F K]

/-- Quadratic conjugation automorphism `x ↦ x^q` on `K` over `F` (`q = Nat.card F`). -/
noncomputable def quadConj : K ≃ₐ[F] K := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite K
  exact AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F K)
    ⟨(FiniteField.frobeniusAlgHom F K).injective,
     Finite.surjective_of_injective (FiniteField.frobeniusAlgHom F K).injective⟩

/-- Evaluating `quadConj F K x` gives `x ^ Nat.card F`. -/
theorem quadConj_apply (x : K) : quadConj F K x = x ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite K
  change (FiniteField.frobeniusAlgHom F K) x = x ^ Nat.card F
  rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

/-- `quadConj F K` fixes elements of the base field `F`. -/
theorem quadConj_algebraMap (c : F) : quadConj F K (algebraMap F K c) = algebraMap F K c :=
  AlgEquiv.commutes (quadConj F K) c

/-- When `[K : F] = 2`, `quadConj F K` is an involution (`(x^q)^q = x`). -/
theorem quadConj_involutive (hdeg : Module.finrank F K = 2) :
    Function.Involutive (quadConj F K) := by
  intro x
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite K
  rw [quadConj_apply, quadConj_apply, ← pow_mul, ← sq]
  have hcard : Fintype.card K = Nat.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), hdeg, Nat.card_eq_fintype_card]
  rw [← hcard, FiniteField.pow_card]

@[simp]
theorem quadConj_quadConj (hdeg : Module.finrank F K = 2) (x : K) :
    quadConj F K (quadConj F K x) = x :=
  quadConj_involutive F K hdeg x

/-- When `[K : F] = 2`, `algebraMap F K (Algebra.trace F K x) = x + quadConj F K x`. -/
theorem algebraMap_trace_eq_add_quadConj (hdeg : Module.finrank F K = 2) (x : K) :
    algebraMap F K (Algebra.trace F K x) = x + quadConj F K x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow F K x, hdeg, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, pow_one, quadConj_apply]

/-- An element `x : K` is fixed by `quadConj F K` if and only if `x` lies in `F`. -/
theorem quadConj_eq_self_iff (x : K) :
    quadConj F K x = x ↔ x ∈ (algebraMap F K).range := by
  classical
  constructor
  · intro hx
    let _ := Fintype.ofFinite F
    let _ := Fintype.ofFinite K
    have hne_poly : (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial K) ≠ 0 := by
      rw [Nat.card_eq_fintype_card]
      exact Polynomial.X_pow_sub_X_ne_zero (R := K) Fintype.one_lt_card
    have hroots : (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial K).roots.toFinset =
        Finset.univ.image (algebraMap F K) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        simp only [Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq, hne_poly,
          not_false_eq_true, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, sub_eq_zero, true_and] at hy
        by_contra hnot
        have hcard_img : (Finset.univ.image (algebraMap F K)).card = Nat.card F := by
          rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ,
            Nat.card_eq_fintype_card]
        have hsub : insert y (Finset.univ.image (algebraMap F K)) ⊆
            (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial K).roots.toFinset := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
          simp only [Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq, hne_poly,
            not_false_eq_true, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, sub_eq_zero, true_and]
          rcases hz with rfl | ⟨c, rfl⟩
          · exact hy
          · rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, hcard_img] at hle
        have hdeg_poly :
            (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial K).natDegree = Nat.card F := by
          have h1 : 1 < Nat.card F := Finite.one_lt_card
          rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · simp
          · simpa using h1
        have hroots_le :
            (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial K).roots.toFinset.card ≤
              Nat.card F := by
          calc
            (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial K).roots.toFinset.card ≤
                Multiset.card (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial K).roots :=
              Multiset.toFinset_card_le _
            _ ≤ (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial K).natDegree :=
              Polynomial.card_roots' _
            _ = Nat.card F := hdeg_poly
        omega
      · refine Finset.card_le_card fun y hy ↦ ?_
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
        obtain ⟨c, rfl⟩ := hy
        simp only [Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq, hne_poly,
          not_false_eq_true, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, sub_eq_zero, true_and]
        rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have hx_root :
        x ∈ (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial K).roots.toFinset := by
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq, hne_poly,
        not_false_eq_true, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero, true_and]
      rw [← quadConj_apply F K x, hx]
    rw [hroots, Finset.mem_image] at hx_root
    obtain ⟨c, _, rfl⟩ := hx_root
    exact RingHom.mem_range_self _ c
  · rintro ⟨c, rfl⟩
    exact quadConj_algebraMap F K c

/-- `{β, quadConj F K β}` is `F`-linearly independent iff `β^2 - (quadConj F K β)^2 ≠ 0`. -/
theorem linearIndependent_quadConj_iff (hdeg : Module.finrank F K = 2) (β : K) :
    LinearIndependent F ![β, quadConj F K β] ↔ β ^ 2 - (quadConj F K β) ^ 2 ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro hli hzero
    have hfac : (β - quadConj F K β) * (β + quadConj F K β) = 0 := by
      linear_combination hzero
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · have h1 : (1 : F) • β + (-1 : F) • quadConj F K β = 0 := by
        rw [← sub_eq_zero.mp hsub]
        simp
      exact one_ne_zero (hli 1 (-1) h1).1
    · have h1 : (1 : F) • β + (1 : F) • quadConj F K β = 0 := by
        simpa using hadd
      exact one_ne_zero (hli 1 1 h1).1
  · intro hne s t hst
    have hconj := congrArg (quadConj F K) hst
    simp only [map_add, map_smul, map_zero, quadConj_quadConj F K hdeg] at hconj
    have hmul : (s ^ 2 - t ^ 2) • β = 0 := by
      have h1 : (algebraMap F K s) * β + (algebraMap F K t) * quadConj F K β = 0 := by
        simpa [Algebra.smul_def] using hst
      have h2 : (algebraMap F K s) * quadConj F K β + (algebraMap F K t) * β = 0 := by
        simpa [Algebra.smul_def] using hconj
      have h3 : (algebraMap F K (s ^ 2 - t ^ 2)) * β = 0 := by
        rw [map_sub, map_pow, map_pow]
        linear_combination (algebraMap F K s) * h1 - (algebraMap F K t) * h2
      simpa [Algebra.smul_def] using h3
    rcases smul_eq_zero.mp hmul with hst2 | hβ0
    · have hfac : (s - t) * (s + t) = 0 := by linear_combination hst2
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · have hs : s = t := sub_eq_zero.mp hsub
        subst hs
        have hsum : s • (β + quadConj F K β) = 0 := by
          simpa [smul_add] using hst
        rcases smul_eq_zero.mp hsum with rfl | hsum0
        · exact ⟨rfl, rfl⟩
        · exact absurd (by linear_combination (β - quadConj F K β) * hsum0) hne
      · have hs : s = -t := eq_neg_of_add_eq_zero_left hadd
        subst hs
        have hdiff : (-t) • (β - quadConj F K β) = 0 := by
          simpa [smul_sub, sub_eq_add_neg] using hst
        rcases smul_eq_zero.mp hdiff with ht0 | hdiff0
        · have ht : t = 0 := neg_eq_zero.mp ht0
          subst ht
          exact ⟨by simp, rfl⟩
        · exact absurd (by linear_combination (β + quadConj F K β) * hdiff0) hne
    · subst hβ0
      simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_self, not_true_eq_false] at hne

/-- Hermitian inner product `(u, v)_h = ∑ j, u_j * quadConj(v_j)` on `J → K` (Definition 2). -/
noncomputable def hermitianInner {J : Type*} [Fintype J] (u v : J → K) : K :=
  ∑ j : J, u j * quadConj F K (v j)

/-- Definitional expansion of `Papers.arxiv_2605_23119.hermitianInner`. -/
theorem hermitianInner_def {J : Type*} [Fintype J] (u v : J → K) :
    hermitianInner F K u v = ∑ j : J, u j * quadConj F K (v j) := by rfl

/-- Trace inner product `(u, v)_t = tr_{K/F}((u, v)_h)` on `J → K` (Definition 2). -/
noncomputable def traceInner {J : Type*} [Fintype J] (u v : J → K) : F :=
  Algebra.trace F K (hermitianInner F K u v)

/-- Definitional expansion of `Papers.arxiv_2605_23119.traceInner`. -/
theorem traceInner_def {J : Type*} [Fintype J] (u v : J → K) :
    traceInner F K u v = Algebra.trace F K (hermitianInner F K u v) := by rfl

/-- Trace-alternating Hermitian inner product `⟨u, v⟩_a = tr_{K/F}((β^2 - β̄^2)⁻¹ (u, v)_h)` on
`J → K`, which is alternating and isometric to `symplecticInner` for all prime powers `q`. -/
noncomputable def traceAlternatingInner (β : K) {J : Type*} [Fintype J] (u v : J → K) : F :=
  Algebra.trace F K ((β ^ 2 - (quadConj F K β) ^ 2)⁻¹ * hermitianInner F K u v)

/-- Definitional expansion of `Papers.arxiv_2605_23119.traceAlternatingInner`. -/
theorem traceAlternatingInner_def (β : K) {J : Type*} [Fintype J] (u v : J → K) :
    traceAlternatingInner F K β u v =
      Algebra.trace F K ((β ^ 2 - (quadConj F K β) ^ 2)⁻¹ * hermitianInner F K u v) := by rfl

/-- `F`-linear map `φ((a | b)) = β a + β^q b` from `SymplecticSpace F J` to `J → K`. -/
noncomputable def phiMap (β : K) {J : Type*} (x : SymplecticSpace F J) : J → K :=
  fun j ↦ algebraMap F K (x.1 j) * β + algebraMap F K (x.2 j) * quadConj F K β

/-- Definitional expansion of `Papers.arxiv_2605_23119.phiMap`. -/
theorem phiMap_def (β : K) {J : Type*} (x : SymplecticSpace F J) :
    phiMap F K β x =
      fun j ↦ algebraMap F K (x.1 j) * β + algebraMap F K (x.2 j) * quadConj F K β := by rfl

/-- Exact symplectic isometry property of `φ` with respect to `traceAlternatingInner` for all
finite-field quadratic extensions `K / F`. -/
theorem traceAlternatingInner_phiMap (hdeg : Module.finrank F K = 2) {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) {J : Type*} [Fintype J]
    (x y : SymplecticSpace F J) :
    traceAlternatingInner F K β (phiMap F K β x) (phiMap F K β y) = symplecticInner x y := by
  set γ : K := (β ^ 2 - (quadConj F K β) ^ 2)⁻¹
  have hγ_conj : quadConj F K γ = -γ := by
    dsimp [γ]
    rw [map_inv₀, map_sub, map_pow, map_pow, quadConj_quadConj F K hdeg, ← neg_sub, inv_neg]
  have hγ_tr : Algebra.trace F K γ = 0 := by
    apply (algebraMap F K).injective
    rw [map_zero, algebraMap_trace_eq_add_quadConj F K hdeg, hγ_conj, add_neg_cancel]
  have hγβ2_tr : Algebra.trace F K (γ * β ^ 2) = 1 := by
    apply (algebraMap F K).injective
    rw [map_one, algebraMap_trace_eq_add_quadConj F K hdeg, map_mul, map_pow, hγ_conj]
    have hcalc : γ * β ^ 2 + -γ * (quadConj F K β) ^ 2 = γ * (β ^ 2 - (quadConj F K β) ^ 2) := by
      ring
    rw [hcalc]
    exact inv_mul_cancel₀ hβ
  have hγβb2_tr : Algebra.trace F K (γ * (quadConj F K β) ^ 2) = -1 := by
    apply (algebraMap F K).injective
    rw [map_neg, map_one, algebraMap_trace_eq_add_quadConj F K hdeg, map_mul, map_pow, hγ_conj,
      quadConj_quadConj F K hdeg]
    have hcalc : γ * (quadConj F K β) ^ 2 + -γ * β ^ 2 = -(γ * (β ^ 2 - (quadConj F K β) ^ 2)) := by
      ring
    rw [hcalc, inv_mul_cancel₀ hβ]
  have hβ_norm : β * quadConj F K β ∈ (algebraMap F K).range := by
    rw [← quadConj_eq_self_iff F K, map_mul, quadConj_quadConj F K hdeg, mul_comm]
  obtain ⟨n₀, hn₀⟩ := hβ_norm
  rw [traceAlternatingInner_def, hermitianInner_def, Finset.mul_sum, map_sum, symplecticInner_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm :
      γ * (phiMap F K β x j * quadConj F K (phiMap F K β y j)) =
        algebraMap F K ((x.1 j * y.1 j + x.2 j * y.2 j) * n₀) * γ +
        algebraMap F K (x.1 j * y.2 j) * (γ * β ^ 2) +
        algebraMap F K (x.2 j * y.1 j) * (γ * (quadConj F K β) ^ 2) := by
    simp only [phiMap_def, map_add, map_mul, hn₀, quadConj_algebraMap, quadConj_quadConj F K hdeg]
    ring
  rw [hterm]
  simp only [map_add, ← Algebra.smul_def, map_smul, smul_eq_mul, hγ_tr, mul_zero, zero_add,
    hγβ2_tr, hγβb2_tr, mul_one, mul_neg, ← sub_eq_add_neg]

/-- In characteristic `2`, when `Algebra.trace F K β = 1`, `traceAlternatingInner` coincides
identically with `traceInner`. -/
theorem traceAlternatingInner_eq_traceInner_of_charTwo (hdeg : Module.finrank F K = 2)
    [CharP K 2] {β : K} (htr : Algebra.trace F K β = 1) {J : Type*} [Fintype J]
    (u v : J → K) :
    traceAlternatingInner F K β u v = traceInner F K u v := by
  have h1 : β + quadConj F K β = 1 := by
    rw [← algebraMap_trace_eq_add_quadConj F K hdeg, htr, map_one]
  have h2 : β ^ 2 - (quadConj F K β) ^ 2 = 1 := by
    rw [sub_eq_add_neg, CharTwo.neg_eq]
    linear_combination (β + quadConj F K β + 1) * h1 -
      (β * quadConj F K β) * (CharTwo.two_eq_zero : (2 : K) = 0)
  rw [traceAlternatingInner_def, traceInner_def, h2, inv_one, one_mul]

/-- Bundled `F`-linear map `φ : SymplecticSpace F J →ₗ[F] (J → K)`. -/
@[expose]
noncomputable def phiLinearMap (β : K) (J : Type*) :
    SymplecticSpace F J →ₗ[F] (J → K) where
  toFun := phiMap F K β
  map_add' x y := by
    ext j
    simp only [phiMap_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
    ring
  map_smul' c x := by
    ext j
    change algebraMap F K (c * x.1 j) * β + algebraMap F K (c * x.2 j) * quadConj F K β =
      c • (algebraMap F K (x.1 j) * β + algebraMap F K (x.2 j) * quadConj F K β)
    rw [Algebra.smul_def, map_mul, map_mul]
    ring

/-- Bundled `F`-linear isomorphism `φ : SymplecticSpace F J ≃ₗ[F] (J → K)` for any basis
`{β, quadConj F K β}`. -/
@[expose]
noncomputable def phiLinearEquiv (hdeg : Module.finrank F K = 2) {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) (J : Type*) [Fintype J] :
    SymplecticSpace F J ≃ₗ[F] (J → K) := by
  have hli := LinearIndependent.pair_iff.mp ((linearIndependent_quadConj_iff F K hdeg β).mpr hβ)
  have hinj : Function.Injective (phiLinearMap F K β J) := fun x y hxy ↦ by
    ext j
    · have hj : (x.1 j - y.1 j) • β + (x.2 j - y.2 j) • quadConj F K β = 0 := by
        have h0 := congrFun hxy j
        change algebraMap F K (x.1 j) * β + algebraMap F K (x.2 j) * quadConj F K β =
          algebraMap F K (y.1 j) * β + algebraMap F K (y.2 j) * quadConj F K β at h0
        rw [Algebra.smul_def, Algebra.smul_def, map_sub, map_sub]
        linear_combination h0
      exact sub_eq_zero.mp (hli (x.1 j - y.1 j) (x.2 j - y.2 j) hj).1
    · have hj : (x.1 j - y.1 j) • β + (x.2 j - y.2 j) • quadConj F K β = 0 := by
        have h0 := congrFun hxy j
        change algebraMap F K (x.1 j) * β + algebraMap F K (x.2 j) * quadConj F K β =
          algebraMap F K (y.1 j) * β + algebraMap F K (y.2 j) * quadConj F K β at h0
        rw [Algebra.smul_def, Algebra.smul_def, map_sub, map_sub]
        linear_combination h0
      exact sub_eq_zero.mp (hli (x.1 j - y.1 j) (x.2 j - y.2 j) hj).2
  have hdim : Module.finrank F (SymplecticSpace F J) = Module.finrank F (J → K) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, hdeg]
    omega
  exact (phiLinearMap F K β J).linearEquivOfInjective hinj hdim

@[simp]
theorem phiLinearEquiv_apply (hdeg : Module.finrank F K = 2) {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) (J : Type*) [Fintype J]
    (x : SymplecticSpace F J) :
    phiLinearEquiv F K hdeg hβ J x = phiMap F K β x := rfl

/-- `φ` is a Hamming-weight isometry: `hammingNorm (φ(a | b)) = symplecticWeight (a | b)`. -/
theorem hammingNorm_phiMap (hdeg : Module.finrank F K = 2) {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) {J : Type*} [Fintype J] [DecidableEq K]
    (x : SymplecticSpace F J) :
    hammingNorm (phiMap F K β x) = symplecticWeight x := by
  classical
  rw [hammingNorm, symplecticWeight_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  constructor
  · intro hne
    by_contra! h0
    apply hne
    simp [phiMap_def, h0.1, h0.2]
  · intro hor h0
    have heq : phiLinearEquiv F K hdeg hβ J (Pi.single j (x.1 j), Pi.single j (x.2 j)) =
        phiLinearEquiv F K hdeg hβ J 0 := by
      rw [map_zero]
      ext k
      by_cases hkj : k = j
      · subst hkj; simpa [phiMap_def] using h0
      · simp [phiMap_def, Pi.single_eq_of_ne hkj]
    have hzero := (phiLinearEquiv F K hdeg hβ J).injective heq
    have h1 : x.1 j = 0 := by simpa using congrFun (congrArg Prod.fst hzero) j
    have h2 : x.2 j = 0 := by simpa using congrFun (congrArg Prod.snd hzero) j
    rcases hor with h | h <;> contradiction

/-! ### 3. Additive & Hermitian Duality on `K^J` (Definitions 3–4, Lemma 1) -/

/-- Trace-alternating bilinear form on `J → K` over `F`. -/
@[expose]
noncomputable def traceAlternatingBilinForm (β : K) (J : Type*) [Fintype J] :
    LinearMap.BilinForm F (J → K) :=
  LinearMap.mk₂ F (traceAlternatingInner F K β)
    (fun u₁ u₂ v ↦ by
      simp only [traceAlternatingInner_def, hermitianInner_def, Pi.add_apply, add_mul,
        Finset.sum_add_distrib, mul_add, map_add])
    (fun c u v ↦ by
      simp only [traceAlternatingInner_def, hermitianInner_def, Pi.smul_apply]
      have hsum : (β ^ 2 - (quadConj F K β) ^ 2)⁻¹ * ∑ j : J, (c • u j) * quadConj F K (v j) =
          c • ((β ^ 2 - (quadConj F K β) ^ 2)⁻¹ * ∑ j : J, u j * quadConj F K (v j)) := by
        rw [Algebra.smul_def, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def]
        ring
      rw [hsum, map_smul])
    (fun u v₁ v₂ ↦ by
      simp only [traceAlternatingInner_def, hermitianInner_def, Pi.add_apply, map_add, mul_add,
        Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [traceAlternatingInner_def, hermitianInner_def, Pi.smul_apply, map_smul]
      have hsum : (β ^ 2 - (quadConj F K β) ^ 2)⁻¹ * ∑ j : J, u j * (c • quadConj F K (v j)) =
          c • ((β ^ 2 - (quadConj F K β) ^ 2)⁻¹ * ∑ j : J, u j * quadConj F K (v j)) := by
        rw [Algebra.smul_def, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def]
        ring
      rw [hsum, map_smul])

/-- Trace-alternating dual `C^{⊥_a}` of an `F`-linear additive code `C ≤ J → K`. -/
noncomputable def additiveAltDual (β : K) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) : Submodule F (J → K) :=
  (traceAlternatingBilinForm F K β J).orthogonal C

/-- Definitional expansion of `Papers.arxiv_2605_23119.additiveAltDual`. -/
theorem additiveAltDual_def (β : K) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) :
    additiveAltDual F K β C = (traceAlternatingBilinForm F K β J).orthogonal C := by rfl

@[simp]
theorem mem_additiveAltDual_iff (β : K) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) (v : J → K) :
    v ∈ additiveAltDual F K β C ↔ ∀ u ∈ C, traceAlternatingInner F K β u v = 0 :=
  LinearMap.BilinForm.mem_orthogonal_iff

/-- Trace-alternating radical `R_a(C) = C ⊓ C^{⊥_a}` of an `F`-linear additive code `C`. -/
noncomputable def additiveAltRadical (β : K) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) : Submodule F (J → K) :=
  C ⊓ additiveAltDual F K β C

/-- Definitional expansion of `Papers.arxiv_2605_23119.additiveAltRadical`. -/
theorem additiveAltRadical_def (β : K) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) :
    additiveAltRadical F K β C = C ⊓ additiveAltDual F K β C := by rfl

@[simp]
theorem mem_additiveAltRadical_iff (β : K) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) (v : J → K) :
    v ∈ additiveAltRadical F K β C ↔ v ∈ C ∧ v ∈ additiveAltDual F K β C :=
  Submodule.mem_inf

/-- An `F`-linear additive code `C` is trace-alternating self-orthogonal if `C ≤ C^{⊥_a}`. -/
def IsAltSelfOrthogonal (β : K) {J : Type*} [Fintype J] (C : Submodule F (J → K)) : Prop :=
  C ≤ additiveAltDual F K β C

/-- Definitional expansion of `Papers.arxiv_2605_23119.IsAltSelfOrthogonal`. -/
theorem isAltSelfOrthogonal_def (β : K) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) :
    IsAltSelfOrthogonal F K β C ↔ C ≤ additiveAltDual F K β C := Iff.rfl

@[simp]
theorem isAltSelfOrthogonal_iff (β : K) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) :
    IsAltSelfOrthogonal F K β C ↔ ∀ u ∈ C, ∀ v ∈ C, traceAlternatingInner F K β u v = 0 := by
  rw [isAltSelfOrthogonal_def]
  exact ⟨fun h u hu v hv ↦ (mem_additiveAltDual_iff F K β C v).mp (h hv) u hu,
    fun h v hv ↦ (mem_additiveAltDual_iff F K β C v).mpr fun u hu ↦ h u hu v hv⟩

/-- An `F`-linear additive code `C` is additive complementary dual (ACD) for `⟨·, ·⟩_a` if
`Disjoint C C^{⊥_a}`. -/
@[expose]
def IsAltComplementaryDual (β : K) {J : Type*} [Fintype J] (C : Submodule F (J → K)) : Prop :=
  Disjoint C (additiveAltDual F K β C)

/-- Definitional expansion of `Papers.arxiv_2605_23119.IsAltComplementaryDual`. -/
theorem isAltComplementaryDual_def (β : K) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) :
    IsAltComplementaryDual F K β C ↔ Disjoint C (additiveAltDual F K β C) := Iff.rfl

/-- Hermitian dual `D^{⊥_h}` of a `K`-linear code `D ≤ J → K` (Definition 4). -/
noncomputable abbrev hermitianDual {J : Type*} [Fintype J] (D : Submodule K (J → K)) :
    Submodule K (J → K) :=
  RingEquiv.galoisDual (quadConj F K).toRingEquiv D

/-- Definitional expansion of `Papers.arxiv_2605_23119.hermitianDual`. -/
theorem hermitianDual_def {J : Type*} [Fintype J] (D : Submodule K (J → K)) :
    hermitianDual F K D = RingEquiv.galoisDual (quadConj F K).toRingEquiv D := rfl

theorem mem_hermitianDual_iff {J : Type*} [Fintype J] (D : Submodule K (J → K)) (v : J → K) :
    v ∈ hermitianDual F K D ↔ ∀ u ∈ D, hermitianInner F K u v = 0 := by
  rw [hermitianDual_def, RingEquiv.mem_galoisDual]
  rfl

/-- Hermitian radical `R_h(D) = D ⊓ D^{⊥_h}` of a `K`-linear code `D` (Definition 4). -/
noncomputable abbrev hermitianRadical {J : Type*} [Fintype J] (D : Submodule K (J → K)) :
    Submodule K (J → K) :=
  PaperLib.LinearCode.galoisHull (quadConj F K).toRingEquiv D

/-- Definitional expansion of `Papers.arxiv_2605_23119.hermitianRadical`. -/
theorem hermitianRadical_def {J : Type*} [Fintype J] (D : Submodule K (J → K)) :
    hermitianRadical F K D = D ⊓ hermitianDual F K D :=
  PaperLib.LinearCode.galoisHull_def (quadConj F K).toRingEquiv D

theorem mem_hermitianRadical_iff {J : Type*} [Fintype J] (D : Submodule K (J → K)) (v : J → K) :
    v ∈ hermitianRadical F K D ↔ v ∈ D ∧ v ∈ hermitianDual F K D :=
  PaperLib.LinearCode.mem_galoisHull

/-- A `K`-linear code `D` is Hermitian LCD if `Disjoint D D^{⊥_h}` (Definition 4). -/
def IsHermitianLCD {J : Type*} [Fintype J] (D : Submodule K (J → K)) : Prop :=
  Disjoint D (hermitianDual F K D)

/-- Definitional expansion of `Papers.arxiv_2605_23119.IsHermitianLCD`. -/
theorem isHermitianLCD_def {J : Type*} [Fintype J] (D : Submodule K (J → K)) :
    IsHermitianLCD F K D ↔ Disjoint D (hermitianDual F K D) := Iff.rfl

/-- For any `K`-linear code `D`, its Hermitian dual `D^{⊥_h}` coincides with its
trace-alternating dual `D^{⊥_a}` over `F`. -/
theorem hermitianDual_eq_additiveAltDual {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) {J : Type*} [Fintype J]
    (D : Submodule K (J → K)) :
    (hermitianDual F K D).restrictScalars F = additiveAltDual F K β (D.restrictScalars F) := by
  let _ := Fintype.ofFinite K
  ext v
  rw [Submodule.restrictScalars_mem, hermitianDual_def, RingEquiv.mem_galoisDual,
    additiveAltDual, LinearMap.BilinForm.mem_orthogonal_iff]
  change (∀ u ∈ D, ∑ j, u j * quadConj F K (v j) = 0) ↔
    ∀ u ∈ D, traceAlternatingInner F K β u v = 0
  constructor
  · intro h u hu
    rw [traceAlternatingInner_def, hermitianInner_def, h u hu, mul_zero, map_zero]
  · intro h u hu
    set γ : K := (β ^ 2 - (quadConj F K β) ^ 2)⁻¹
    have hγ : γ ≠ 0 := inv_ne_zero hβ
    have htr0 : ∀ c : K, Algebra.trace F K (c * (γ * hermitianInner F K u v)) = 0 := fun c ↦ by
      have hc := h (c • u) (D.smul_mem c hu)
      rw [traceAlternatingInner_def, hermitianInner_def] at hc
      have hmul : γ * ∑ j : J, (c • u) j * quadConj F K (v j) =
          c * (γ * hermitianInner F K u v) := by
        simp only [Pi.smul_apply, smul_eq_mul, hermitianInner_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rwa [hmul] at hc
    have hzero : γ * hermitianInner F K u v = 0 :=
      (traceForm_nondegenerate F K).1 _ fun c ↦ by
        rw [Algebra.traceForm_apply, mul_comm]
        exact htr0 c
    exact (mul_eq_zero.mp hzero).resolve_left hγ

/-- `φ` maps `symplecticDual S` onto `additiveAltDual F K β (S.map φ)`. -/
theorem map_symplecticDual_phiLinearEquiv (hdeg : Module.finrank F K = 2) {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) {J : Type*} [Fintype J]
    (S : Submodule F (SymplecticSpace F J)) :
    (symplecticDual S).map (phiLinearEquiv F K hdeg hβ J).toLinearMap =
      additiveAltDual F K β (S.map (phiLinearEquiv F K hdeg hβ J).toLinearMap) := by
  ext u
  obtain ⟨x, rfl⟩ := (phiLinearEquiv F K hdeg hβ J).surjective u
  rw [Submodule.mem_map, additiveAltDual, LinearMap.BilinForm.mem_orthogonal_iff]
  simp only [LinearEquiv.coe_coe, phiLinearEquiv_apply, mem_symplecticDual_iff]
  constructor
  · rintro ⟨y, hy, hyx⟩ n ⟨z, hz, rfl⟩
    have hxy : y = x := (phiLinearEquiv F K hdeg hβ J).injective hyx
    subst hxy
    change traceAlternatingInner F K β (phiMap F K β z) (phiMap F K β y) = 0
    rw [traceAlternatingInner_phiMap F K hdeg hβ, symplecticInner_neg_swap, hy z hz, neg_zero]
  · intro h
    refine ⟨x, fun z hz ↦ ?_, rfl⟩
    have hxz := h (phiMap F K β z) ⟨z, hz, rfl⟩
    change traceAlternatingInner F K β (phiMap F K β z) (phiMap F K β x) = 0 at hxz
    rwa [traceAlternatingInner_phiMap F K hdeg hβ, symplecticInner_neg_swap, neg_eq_zero] at hxz

/-- `φ` preserves the radical-symplectic decomposition `S = S_I ⊕ S_E` (lines 270–271). -/
theorem phi_symplectic_decomp (hdeg : Module.finrank F K = 2) {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) {J : Type*} [Fintype J]
    (S S_E : Submodule F (SymplecticSpace F J)) (hSE : IsSymplecticNonIsotropic S_E)
    (hcompl : Disjoint (symplecticRadical S) S_E ∧ symplecticRadical S ⊔ S_E = S) :
    let e := (phiLinearEquiv F K hdeg hβ J).toLinearMap
    additiveAltRadical F K β (S.map e) = (symplecticRadical S).map e ∧
    IsAltComplementaryDual F K β (S_E.map e) ∧
    Disjoint (additiveAltRadical F K β (S.map e)) (S_E.map e) ∧
    additiveAltRadical F K β (S.map e) ⊔ S_E.map e = S.map e := by
  intro e
  have hrad : additiveAltRadical F K β (S.map e) = (symplecticRadical S).map e := by
    dsimp only [e]
    rw [additiveAltRadical, ← map_symplecticDual_phiLinearEquiv F K hdeg hβ,
      ← Submodule.map_inf _ (phiLinearEquiv F K hdeg hβ J).injective, symplecticRadical_def]
  refine ⟨hrad, ?_, ?_, ?_⟩
  · dsimp only [e]
    rw [IsAltComplementaryDual, ← map_symplecticDual_phiLinearEquiv F K hdeg hβ S_E]
    exact Submodule.disjoint_map (phiLinearEquiv F K hdeg hβ J).injective hSE
  · rw [hrad]
    dsimp only [e]
    exact Submodule.disjoint_map (phiLinearEquiv F K hdeg hβ J).injective hcompl.1
  · rw [hrad]
    dsimp only [e]
    rw [← Submodule.map_sup, hcompl.2]

/-- Lemma 1 (for all `q`): every `F`-linear additive code `C ≤ J → K` decomposes as
`C = R_a(C) ⊕ C_e` with `C_e` an ACD code. -/
theorem exists_additiveAlt_decomp (hdeg : Module.finrank F K = 2) {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) :
    ∃ C_e : Submodule F (J → K),
      C_e ≤ C ∧ IsAltComplementaryDual F K β C_e ∧
      Disjoint (additiveAltRadical F K β C) C_e ∧ additiveAltRadical F K β C ⊔ C_e = C := by
  let e := (phiLinearEquiv F K hdeg hβ J).toLinearMap
  let S : Submodule F (SymplecticSpace F J) := C.comap e
  have hS : S.map e = C :=
    Submodule.map_comap_eq_of_surjective (phiLinearEquiv F K hdeg hβ J).surjective C
  obtain ⟨S_E, hSE_le, hSE_noniso, hdisj, hsup⟩ := exists_symplectic_decomp S
  have hphi := phi_symplectic_decomp F K hdeg hβ S S_E hSE_noniso ⟨hdisj, hsup⟩
  dsimp only at hphi
  rw [hS] at hphi
  refine ⟨S_E.map e, ?_, hphi.2.1, hphi.2.2.1, hphi.2.2.2⟩
  rw [← hS]
  exact Submodule.map_mono hSE_le

end QuadraticExtension

/-! ### 4. Section 2.2 Source Erratum Counterexample -/

section Section22Errata

/-- **Erratum 1 counterexample**: Over `F = ZMod 3` and `K = GaloisField 3 2` (`[K : F] = 2`),
there exists `β : K` such that `{β, quadConj F K β}` is an `F`-basis of `K`, yet `φ` is NOT an
isometry with respect to `traceInner` (which is symmetric rather than alternating). -/
theorem erratum_1_traceInner_not_isometry_odd :
    ∃ (β : GaloisField 3 2),
      LinearIndependent (ZMod 3) ![β, quadConj (ZMod 3) (GaloisField 3 2) β] ∧
      traceInner (ZMod 3) (GaloisField 3 2)
        (phiMap (ZMod 3) (GaloisField 3 2) β (fun _ : Unit ↦ 1, fun _ : Unit ↦ 0))
        (phiMap (ZMod 3) (GaloisField 3 2) β (fun _ : Unit ↦ 0, fun _ : Unit ↦ 1)) ≠
        symplecticInner (fun _ : Unit ↦ (1 : ZMod 3), fun _ : Unit ↦ (0 : ZMod 3))
          (fun _ : Unit ↦ (0 : ZMod 3), fun _ : Unit ↦ (1 : ZMod 3)) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 3 2)
  have hdeg : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 := GaloisField.finrank 3 (by omega)
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by omega)]
    norm_num
  have hsub_card : (Finset.univ.filter fun x : GaloisField 3 2 ↦
      x ^ 2 - (quadConj (ZMod 3) (GaloisField 3 2) x) ^ 2 = 0).card <
      (Finset.univ : Finset (GaloisField 3 2)).card := by
    let Sneg : Finset (GaloisField 3 2) :=
      Finset.univ.filter fun x : GaloisField 3 2 ↦ quadConj (ZMod 3) (GaloisField 3 2) x = -x
    have hsub : (Finset.univ.filter fun x : GaloisField 3 2 ↦
        x ^ 2 - (quadConj (ZMod 3) (GaloisField 3 2) x) ^ 2 = 0) ⊆
        (Finset.univ.image (algebraMap (ZMod 3) (GaloisField 3 2))) ∪ Sneg := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hfac : (x - quadConj (ZMod 3) (GaloisField 3 2) x) *
          (x + quadConj (ZMod 3) (GaloisField 3 2) x) = 0 := by linear_combination hx
      simp only [Sneg, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left
        have heq := (quadConj_eq_self_iff (ZMod 3) (GaloisField 3 2) x).mp (sub_eq_zero.mp h1).symm
        obtain ⟨c, rfl⟩ := heq
        exact ⟨c, rfl⟩
      · right
        exact eq_neg_of_add_eq_zero_right h2
    have hcard_roots : Sneg.card ≤ 3 := by
      have hdeg3 :
          (Polynomial.X ^ 3 + Polynomial.X : Polynomial (GaloisField 3 2)).natDegree = 3 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · simp
        · simp
      have hsub_r : Sneg ⊆
          (Polynomial.X ^ 3 + Polynomial.X : Polynomial (GaloisField 3 2)).roots.toFinset := by
        intro x hx
        simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and, quadConj_apply,
          Nat.card_eq_fintype_card, ZMod.card] at hx
        simp only [Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq, Polynomial.IsRoot.def,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
        refine ⟨?_, by linear_combination hx⟩
        intro h0
        have hdeg0 := congrArg Polynomial.natDegree h0
        simp [hdeg3] at hdeg0
      calc
        Sneg.card ≤
            (Polynomial.X ^ 3 + Polynomial.X : Polynomial (GaloisField 3 2)).roots.toFinset.card :=
          Finset.card_le_card hsub_r
        _ ≤ Multiset.card (Polynomial.X ^ 3 + Polynomial.X : Polynomial (GaloisField 3 2)).roots :=
          Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ 3 + Polynomial.X : Polynomial (GaloisField 3 2)).natDegree :=
          Polynomial.card_roots' _
        _ = 3 := hdeg3
    have hcard_img : (Finset.univ.image (algebraMap (ZMod 3) (GaloisField 3 2))).card = 3 := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod 3) (GaloisField 3 2)).injective,
        Finset.card_univ, ZMod.card]
    calc
      (Finset.univ.filter fun x : GaloisField 3 2 ↦
          x ^ 2 - (quadConj (ZMod 3) (GaloisField 3 2) x) ^ 2 = 0).card
          ≤ ((Finset.univ.image (algebraMap (ZMod 3) (GaloisField 3 2))) ∪ Sneg).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ.image (algebraMap (ZMod 3) (GaloisField 3 2))).card + Sneg.card :=
          Finset.card_union_le _ _
      _ ≤ 3 + 3 := Nat.add_le_add hcard_img.le hcard_roots
      _ < 9 := by omega
      _ = (Finset.univ : Finset (GaloisField 3 2)).card := by rw [Finset.card_univ, hcard]
  obtain ⟨β, _, hβ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub_card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ_not
  refine ⟨β, (linearIndependent_quadConj_iff (ZMod 3) (GaloisField 3 2) hdeg β).mpr hβ_not, ?_⟩
  have h1 : traceInner (ZMod 3) (GaloisField 3 2)
      (phiMap (ZMod 3) (GaloisField 3 2) β (fun _ : Unit ↦ 1, fun _ : Unit ↦ 0))
      (phiMap (ZMod 3) (GaloisField 3 2) β (fun _ : Unit ↦ 0, fun _ : Unit ↦ 1)) =
      Algebra.trace (ZMod 3) (GaloisField 3 2) (β ^ 2) := by
    simp only [traceInner_def, hermitianInner_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, phiMap_def, map_one, map_zero, one_mul, zero_mul, add_zero, zero_add,
      quadConj_quadConj (ZMod 3) (GaloisField 3 2) hdeg, sq]
  intro heq
  have hs1 : symplecticInner (fun _ : Unit ↦ (1 : ZMod 3), fun _ : Unit ↦ (0 : ZMod 3))
      (fun _ : Unit ↦ (0 : ZMod 3), fun _ : Unit ↦ (1 : ZMod 3)) = 1 := by
    simp [symplecticInner_def]
  rw [hs1] at heq
  have htr1 : Algebra.trace (ZMod 3) (GaloisField 3 2) (β ^ 2) = 1 := h1.symm.trans heq
  have hsum : algebraMap (ZMod 3) (GaloisField 3 2)
      (Algebra.trace (ZMod 3) (GaloisField 3 2) (β ^ 2)) =
      β ^ 2 + (quadConj (ZMod 3) (GaloisField 3 2) β) ^ 2 := by
    rw [algebraMap_trace_eq_add_quadConj (ZMod 3) (GaloisField 3 2) hdeg, map_pow]
  rw [htr1, map_one] at hsum
  have hquad_add : (β + quadConj (ZMod 3) (GaloisField 3 2) β) ∈
      (algebraMap (ZMod 3) (GaloisField 3 2)).range := by
    rw [← algebraMap_trace_eq_add_quadConj (ZMod 3) (GaloisField 3 2) hdeg]
    exact RingHom.mem_range_self _ _
  obtain ⟨c, hc⟩ := hquad_add
  have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hc_cases with rfl | rfl | rfl
  · simp only [map_zero] at hc
    exact hβ_not (by linear_combination -(β - quadConj (ZMod 3) (GaloisField 3 2) β) * hc)
  · have hβb : quadConj (ZMod 3) (GaloisField 3 2) β = 1 - β := by
      simp only [map_one] at hc
      exact eq_sub_of_add_eq' hc.symm
    rw [hβb] at hsum
    have hprod0 : β * (β - 1) = 0 := by
      have hchar3 : (3 : GaloisField 3 2) = 0 := CharP.cast_eq_zero _ 3
      linear_combination hsum + (β * (β - 1)) * hchar3
    rcases mul_eq_zero.mp hprod0 with rfl | h1
    · simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_self, not_true_eq_false] at hβ_not
    · have : β = 1 := sub_eq_zero.mp h1
      subst this
      simp only [map_one, one_pow, sub_self, not_true_eq_false] at hβ_not
  · have hβb : quadConj (ZMod 3) (GaloisField 3 2) β = -1 - β := by
      have h2 : (algebraMap (ZMod 3) (GaloisField 3 2)) 2 = -1 := by
        rw [show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
      rw [h2] at hc
      exact eq_sub_of_add_eq' hc.symm
    rw [hβb] at hsum
    have hprod0 : β * (β + 1) = 0 := by
      have hchar3 : (3 : GaloisField 3 2) = 0 := CharP.cast_eq_zero _ 3
      linear_combination hsum + (β * (β + 1)) * hchar3
    rcases mul_eq_zero.mp hprod0 with rfl | h1
    · simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_self, not_true_eq_false] at hβ_not
    · have hneg1 : β = -1 := eq_neg_of_add_eq_zero_left h1
      subst hneg1
      simp only [map_neg, map_one, neg_sq, one_pow, sub_self, not_true_eq_false] at hβ_not

end Section22Errata

/-- Equivalence between `Papers.arxiv_2605_23119.hermitianDual` and
`PaperLib`'s canonical `Submodule.hermitianDual` when `[K : F] = 2`. -/
theorem hermitianDual_eq_submoduleHermitianDual {F K : Type*} [Field F] [Finite F]
    [Field K] [Finite K] [Algebra F K] (hdeg : Module.finrank F K = 2)
    {J : Type*} [Fintype J] (D : Submodule K (J → K)) :
    ∃ hq : Nat.card K = Nat.card F ^ 2,
      hermitianDual F K D = Submodule.hermitianDual (Nat.card F) hq D := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite K
  have hq : Nat.card K = Nat.card F ^ 2 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := K), hdeg]
  refine ⟨hq, ?_⟩
  ext v
  rw [mem_hermitianDual_iff, Submodule.mem_hermitianDual]
  refine forall₂_congr fun u _ ↦ ?_
  simp only [hermitianInner_def, CodingTheory.hermitianInner_def, quadConj_apply]
  refine Eq.congr (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _) rfl

end Papers.arxiv_2605_23119
