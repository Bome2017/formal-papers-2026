module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Kumar, Sumandeep Kaur,
   "Irreducible $\mathbb Z_+$-modules over $\mathbb Z[\sqrt[m]{d_1},\sqrt[m]{d_2},\ldots,
   \sqrt[m]{d_r}]$", arXiv:2609.36904, https://arxiv.org/abs/2609.36904. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2609_36904.Defs
public import Papers.arxiv_2609_36904.MatrixMethod
public import Papers.arxiv_2609_36904.RadicalRing
public import Papers.arxiv_2609_36904.SingleRadical

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Pi

/-!
# Classification of Irreducible $\mathbb{Z}_+$-Modules over Multi-Radical Rings

This module formalizes the multi-radical classification theorem (`Theorem 3.4` `\label{su}`) from
Section 3 of Surender Kumar and Sumandeep Kaur (`arXiv:2609.36904`), repaired for the exact
arithmetic hypotheses identified in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2609_36904.singleRadicalInclusion`: the canonical ring inclusion
  `ℤ[d_j^(1/m)] →+* ℤ[d₁^(1/m), ..., dᵣ^(1/m)]` inside `ℝ`.
* `Papers.arxiv_2609_36904.RestrictedModule`, `Papers.arxiv_2609_36904.restrictedModule`:
  restriction of scalars along a ring homomorphism.
* `Papers.arxiv_2609_36904.irreducible_multi_radical_card_eq`: `Theorem 3.4(i)` — every
  irreducible $\mathbb{Z}_+$-module `(M, bM)` over `ℤ[d₁^(1/m), ..., dᵣ^(1/m)]` (`0 < m`,
  `IsNotPrimePower m (d j)`, pairwise coprime) has rank `Fintype.card κ = m ^ r`.
* `Papers.arxiv_2609_36904.irreducible_multi_radical_restrict_decomp`: `Theorem 3.4(ii)` — for
  any `j : Fin r`, restricting `(M, bM)` along `ℤ[d_j^(1/m)] →+* R` yields a $\mathbb{Z}_+$-module
  isomorphic to the direct sum of `m ^ (r - 1)` copies of a single explicit cyclic module attached
  to a factorization `∏ i, b i = d j`.
* `Papers.arxiv_2609_36904.irreducible_multi_radical_classification`: combined statement of
  repaired `Theorem 3.4`.

## Source correspondence

* Section 3, Theorem 3.4:
  `irreducible_multi_radical_card_eq`, `irreducible_multi_radical_restrict_decomp`,
  `irreducible_multi_radical_classification`

## Formalization Notes

* `Theorem 3.4`: requires `IsNotPrimePower m (d j)` rather than merely "$m$-th power free" (e.g.
  `m = 4, r = 1, d₁ = 4`), and in part `(ii)` all `m^{r-1}` summands share the same cyclic
  factorization `b₁ ⋯ b_m = d_j` of `d_j` (correcting the typos `d_i` and `b_{i1}, …, b_{im}`
  in the display of `Theorem 3.4(ii)`).
-/

@[expose] public section

namespace Papers.arxiv_2609_36904

section MultiRadicalTheory

/-- Canonical ring inclusion `ℤ[(d j)^(1/m)] →+* ℤ[d₁^(1/m), ..., dᵣ^(1/m)]` inside `ℝ`. -/
noncomputable def singleRadicalInclusion {r m : ℕ} (d : Fin r → ℕ) (j : Fin r) :
    radicalSubring m (fun _ : Fin 1 ↦ d j) →+* radicalSubring m d :=
  Subring.inclusion <| Subring.closure_le.mpr <| by
    rintro _ ⟨_, rfl⟩
    exact radicalRoot_mem_subring m d j

@[simp]
theorem singleRadicalInclusion_coe {r m : ℕ} (d : Fin r → ℕ) (j : Fin r)
    (x : radicalSubring m (fun _ : Fin 1 ↦ d j)) :
    ((singleRadicalInclusion d j x : radicalSubring m d) : ℝ) = (x : ℝ) :=
  rfl

/-- Type wrapper equipping an `R`-module `M` with a restricted `S`-module structure. -/
def RestrictedModule (_S _R M : Type*) := M

instance instAddCommGroupRestrictedModule (S R M : Type*) [AddCommGroup M] :
    AddCommGroup (RestrictedModule S R M) :=
  inferInstanceAs (AddCommGroup M)

/-- Restriction-of-scalars `Module` instance on `RestrictedModule S R M` along a ring homomorphism
`f : S →+* R`. -/
@[instance_reducible]
def restrictedModule {S R M : Type*} [Ring S] [Ring R] [AddCommGroup M] [Module R M]
    (f : S →+* R) : Module S (RestrictedModule S R M) :=
  Module.compHom M f

/-- View a `ℤ`-basis of `M` as a `ℤ`-basis of `RestrictedModule S R M`. -/
def restrictedBasis {S R M κ : Type*} [AddCommGroup M] (bM : Module.Basis κ ℤ M) :
    Module.Basis κ ℤ (RestrictedModule S R M) :=
  bM

private theorem singleRadicalInclusion_basis {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    (j : Fin r) (e₁ : Fin 1 → Fin m) :
    let hcop1 : Pairwise (fun _ _ : Fin 1 ↦ Nat.Coprime (d j) (d j)) :=
      fun ⦃_ _ : Fin 1⦄ h ↦ absurd (Subsingleton.elim _ _) h
    singleRadicalInclusion d j (radicalBasis hm (fun _ ↦ hd j) hcop1 e₁) =
      radicalBasis hm hd hcop (fun k ↦ if k = j then e₁ 0 else ⟨0, hm⟩) := by
  classical
  intro hcop1
  apply Subtype.ext
  change ((singleRadicalInclusion d j (radicalBasis hm (fun _ ↦ hd j) hcop1 e₁) :
    radicalSubring m d) : ℝ) =
    ((radicalBasis hm hd hcop (fun k ↦ if k = j then e₁ 0 else ⟨0, hm⟩) :
      radicalSubring m d) : ℝ)
  rw [singleRadicalInclusion_coe, radicalBasis_apply, radicalBasis_apply,
    radicalMonomial_eq_prod_pow, radicalMonomial_eq_prod_pow, Fintype.prod_unique,
    Finset.prod_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

private theorem alpha_eq_basis_or_d_multi {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂)) (j : Fin r) :
    let α : radicalSubring m d := ⟨radicalRoot m (d j), radicalRoot_mem_subring m d j⟩
    (m = 1 → α = (d j : ℤ) • radicalBasis hm hd hcop (fun _ ↦ ⟨0, hm⟩)) ∧
      (1 < m → ∃ e₁ : Fin r → Fin m, α = radicalBasis hm hd hcop e₁) := by
  classical
  intro α
  constructor
  · intro hm1
    subst hm1
    apply Subtype.ext
    change radicalRoot 1 (d j) =
      ((d j : ℤ) • ((radicalBasis Nat.one_pos hd hcop (fun _ ↦ ⟨0, Nat.one_pos⟩) :
        radicalSubring 1 d) : ℝ))
    rw [radicalBasis_apply, radicalMonomial_zero Nat.one_pos]
    simp [zsmul_eq_mul]
  · intro hm1
    refine ⟨fun k ↦ if k = j then ⟨1, hm1⟩ else ⟨0, hm⟩, ?_⟩
    apply Subtype.ext
    change radicalRoot m (d j) =
      ((radicalBasis hm hd hcop (fun k ↦ if k = j then ⟨1, hm1⟩ else ⟨0, hm⟩) :
        radicalSubring m d) : ℝ)
    rw [radicalBasis_apply, radicalMonomial_single hm1 d j]

/-- Each radical generator `d_j^(1/m)` acts with nonnegative integer coordinates on `bM`. -/
theorem alpha_smul_nonneg_multi {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    {M κ : Type*} [AddCommGroup M] [Module (radicalSubring m d) M]
    {bM : Module.Basis κ ℤ M} (hbM : IsZPlusModuleBasis (radicalBasis hm hd hcop) bM)
    (j : Fin r) :
    let α : radicalSubring m d := ⟨radicalRoot m (d j), radicalRoot_mem_subring m d j⟩
    ∀ a c : κ, 0 ≤ bM.repr (α • bM a) c := by
  intro α a c
  obtain ⟨hm1, hgt1⟩ := alpha_eq_basis_or_d_multi hm hd hcop j
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | hm_gt
  · dsimp only [α]
    rw [hm1 h1.symm, smul_assoc, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg (d j)) (hbM _ a c)
  · obtain ⟨e₁, he₁⟩ := hgt1 hm_gt
    dsimp only [α]
    rw [he₁]
    exact hbM e₁ a c

/-- Entrywise formula for conjugating an `ℕ`-matrix by a permutation matrix. -/
theorem permMatrix_conj_nat_apply_multi {n : ℕ} (π : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℕ) (a b : Fin n) :
    (Equiv.Perm.permMatrix ℕ π⁻¹ * A * Equiv.Perm.permMatrix ℕ π) a b =
      A (π.symm a) (π.symm b) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (π.symm a)]
  · have hL : Equiv.Perm.permMatrix ℕ π⁻¹ a (π.symm a) = 1 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def]
    rw [hL, one_mul, Matrix.mul_apply, Finset.sum_eq_single (π.symm b)]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro x _ hx
      have hne : π x ≠ b := fun h ↦ hx (π.symm_apply_eq.mpr h.symm).symm
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro x _ hx
    have hne : π.symm a ≠ x := fun h ↦ hx h.symm
    have hL0 : Equiv.Perm.permMatrix ℕ π⁻¹ a x = 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Equiv.Perm.inv_def, hne]
    rw [hL0, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private theorem exists_int_ne_zero_eq_mul_of_aeval_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] (z : R) (hz : z ≠ 0) :
    ∀ n : ℕ, ∀ P : Polynomial ℤ, P.natDegree ≤ n → P ≠ 0 → Polynomial.aeval z P = 0 →
      ∃ (c : ℤ) (w : R), c ≠ 0 ∧ (c : R) = z * w := by
  intro n
  induction n with
  | zero =>
    intro P hdeg hP_ne hP_eval
    have hdeg0 : P.natDegree = 0 := Nat.le_zero.mp hdeg
    have hP_C : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP_ne (by rw [hP_C, h, Polynomial.C_0])
    have hev : (P.coeff 0 : R) = 0 := by
      have := hP_eval
      rw [hP_C, Polynomial.aeval_C] at this
      simpa using this
    exact absurd (Int.cast_injective (by simpa using hev : (P.coeff 0 : R) = ((0 : ℤ) : R))) hc0
  | succ n ih =>
    intro P hdeg hP_ne hP_eval
    by_cases hc0 : P.coeff 0 = 0
    · have hX_mul : Polynomial.X * P.divX = P := by
        simpa [hc0] using Polynomial.X_mul_divX_add P
      have hdiv_ne : P.divX ≠ 0 := fun h ↦ hP_ne (by rw [← hX_mul, h, mul_zero])
      have hdiv_deg : P.divX.natDegree ≤ n := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      have hdiv_eval : Polynomial.aeval z P.divX = 0 := by
        have hev := congrArg (Polynomial.aeval z) hX_mul.symm
        rw [hP_eval, map_mul, Polynomial.aeval_X, zero_eq_mul] at hev
        exact hev.resolve_left hz
      exact ih P.divX hdiv_deg hdiv_ne hdiv_eval
    · have hev := congrArg (Polynomial.aeval z) (Polynomial.X_mul_divX_add P)
      rw [hP_eval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hev
      refine ⟨P.coeff 0, -Polynomial.aeval z P.divX, hc0, ?_⟩
      change z * Polynomial.aeval z P.divX + (P.coeff 0 : R) = 0 at hev
      rw [mul_neg, eq_neg_of_add_eq_zero_right hev]

/-- Any element of `radicalSubring m d` annihilating a nontrivial module with `ℤ`-basis `bM` is
`0`. -/
theorem radicalSubring_annihilator_zero_of_nontrivial {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    {M κ : Type*} [AddCommGroup M] [Module (radicalSubring m d) M]
    (bM : Module.Basis κ ℤ M) (hnon : Nontrivial M) (z : radicalSubring m d)
    (hz : ∀ k : κ, z • bM k = 0) :
    z = 0 := by
  classical
  by_contra hz0
  let bR := radicalBasis hm hd hcop
  let R := radicalSubring m d
  let L : R →ₗ[ℤ] R := Algebra.lmul ℤ R z
  let A : Matrix (Fin r → Fin m) (Fin r → Fin m) ℤ := LinearMap.toMatrixAlgEquiv bR L
  let P : Polynomial ℤ := A.charpoly
  have hP_eval_A : Polynomial.aeval A P = 0 := Matrix.aeval_self_charpoly A
  have hpow : ∀ n : ℕ, L ^ n = Algebra.lmul ℤ R (z ^ n) := by
    intro n
    induction n with
    | zero =>
      apply LinearMap.ext
      intro x
      simp [Algebra.coe_lmul_eq_mul]
    | succ n ih =>
      rw [pow_succ']
      apply LinearMap.ext
      intro x
      change L ((L ^ n) x) = z ^ (n + 1) * x
      rw [ih]
      change z * (z ^ n * x) = z ^ (n + 1) * x
      rw [← mul_assoc, ← pow_succ']
  have haev : ∀ Q : Polynomial ℤ,
      Polynomial.aeval L Q = Algebra.lmul ℤ R (Polynomial.aeval z Q) := fun Q ↦ by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow]
      apply LinearMap.ext
      intro x
      change a • (z ^ n * x) = (a • (1 : R) * z ^ n) * x
      rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_assoc, mul_left_comm (a : R) (z ^ n) x]
  have hP_eval_L : Polynomial.aeval L P = 0 := by
    apply (LinearMap.toMatrixAlgEquiv bR).injective
    rw [map_zero, ← hP_eval_A]
    have hcomp : Polynomial.aeval ((LinearMap.toMatrixAlgEquiv bR : (R →ₗ[ℤ] R) →ₐ[ℤ]
        Matrix (Fin r → Fin m) (Fin r → Fin m) ℤ) L) P =
        (LinearMap.toMatrixAlgEquiv bR : (R →ₗ[ℤ] R) →ₐ[ℤ]
          Matrix (Fin r → Fin m) (Fin r → Fin m) ℤ) (Polynomial.aeval L P) :=
      Polynomial.aeval_algHom_apply _ L P
    exact hcomp.symm
  have hP_eval_z : Polynomial.aeval z P = 0 := by
    have hmul_inj : ∀ a : R, Algebra.lmul ℤ R a = 0 → a = 0 := fun a ha ↦ by
      have h1 := LinearMap.congr_fun ha 1
      simpa [Algebra.coe_lmul_eq_mul, mul_one] using h1
    apply hmul_inj
    rwa [haev P] at hP_eval_L
  obtain ⟨c, w, hc_ne, hcw⟩ := exists_int_ne_zero_eq_mul_of_aeval_eq_zero z hz0
    P.natDegree P le_rfl A.charpoly_monic.ne_zero hP_eval_z
  have hk0 : ∃ k : κ, True := by
    by_contra hk
    push Not at hk
    have : Subsingleton M := by
      have _ : IsEmpty κ := ⟨fun k ↦ hk k⟩
      exact bM.repr.toEquiv.subsingleton
    exact absurd hnon (not_nontrivial_iff_subsingleton.mpr this)
  obtain ⟨k₀, _⟩ := hk0
  have hsm_zero : (c • bM k₀) = 0 := by
    have h1 : (c : R) • bM k₀ = c • bM k₀ := by simp [Int.cast_smul_eq_zsmul]
    rw [← h1, hcw, mul_smul, smul_comm, hz k₀, smul_zero]
  have hc0 : c = 0 := by
    have hrepr := congrArg (fun x ↦ bM.repr x k₀) hsm_zero
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM.repr_self_apply,
      ↓reduceIte, mul_one, map_zero, Finsupp.zero_apply] at hrepr
    exact hrepr
  exact hc_ne hc0

private theorem irreducible_multi_radical_monomial_basis_hit {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    {M κ : Type*} [AddCommGroup M] [Module (radicalSubring m d) M] [Finite κ]
    {bM : Module.Basis κ ℤ M} (hbM : IsZPlusModuleBasis (radicalBasis hm hd hcop) bM)
    (k₀ : κ) :
    ∀ e : Fin r → Fin m, ∃ (w : ℕ) (l : κ),
      0 < w ∧ radicalBasis hm hd hcop e • bM k₀ = (w : ℤ) • bM l := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let R := radicalSubring m d
  let bR := radicalBasis hm hd hcop
  have hgen_map : ∀ (j : Fin r) (k : κ), ∃ (w : ℕ) (l : κ),
      0 < w ∧ (⟨radicalRoot m (d j), radicalRoot_mem_subring m d j⟩ : R) • bM k =
        (w : ℤ) • bM l := by
    intro j k
    let αj : R := ⟨radicalRoot m (d j), radicalRoot_mem_subring m d j⟩
    have hα_nonneg : ∀ a c : κ, 0 ≤ bM.repr (αj • bM a) c :=
      alpha_smul_nonneg_multi hm hd hcop hbM j
    let n := Fintype.card κ
    let eκ : Fin n ≃ κ := (Fintype.equivFin κ).symm
    let bM' := bM.reindex eκ.symm
    have hα_nonneg' : ∀ a c : Fin n, 0 ≤ bM'.repr (αj • bM' c) a := fun a c ↦ by
      simpa [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex] using
        hα_nonneg (eκ c) (eκ a)
    have hpow_α : αj ^ m = (d j : R) := by
      apply Subtype.ext
      change (radicalRoot m (d j)) ^ m = (d j : ℝ)
      exact radicalRoot_pow_m hm
    have hmat := natActionMatrix_pow_eq_smul_one hα_nonneg' hpow_α
    obtain ⟨t, hnt, π, blocks, hblocks_prod, hconj⟩ := pow_eq_smul_one_decomp hm (hd j) hmat
    let cCast : Fin (t * m) ≃ Fin n := (Fin.castOrderIso hnt).toEquiv.symm
    let eBlock : Fin (t * m) ≃ κ := (cCast.trans (π : Equiv.Perm (Fin n)).symm).trans eκ
    let idx := eBlock.symm k
    obtain ⟨⟨q, u⟩, hidx⟩ := finProdFinEquiv.surjective idx
    let _ : NeZero m := ⟨hm.ne'⟩
    let idx' := finProdFinEquiv (q, u - 1)
    let l : κ := eBlock idx'
    refine ⟨blocks q (u - 1), l, ?_, ?_⟩
    · have hdvd : blocks q (u - 1) ∣ d j := by
        rw [← hblocks_prod q]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
      exact Nat.pos_of_dvd_of_pos hdvd (hd j).1
    · apply bM.repr.injective
      ext c
      by_cases hcl : c = l
      · subst hcl
        have hconj_e := congrFun (congrFun hconj idx') idx
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hidx, blockDiagCyclic_apply]
          at hconj_e
        simp only [↓reduceIte, cyclicMatrix_apply] at hconj_e
        have hu_eq : u = (u - 1) + 1 := (sub_add_cancel u 1).symm
        have h_ite : (if u = (u - 1) + 1 then blocks q (u - 1) else 0) = blocks q (u - 1) := by
          split_ifs
          rfl
        rw [h_ite, hidx] at hconj_e
        change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix bM' αj *
            Equiv.Perm.permMatrix ℕ π) (cCast idx')) (cCast idx) = blocks q (u - 1) at hconj_e
        rw [permMatrix_conj_nat_apply_multi] at hconj_e
        have hπ₁ : π.symm (cCast idx') = eκ.symm l := by
          have hl' : idx' = eBlock.symm l := (Equiv.symm_apply_apply eBlock idx').symm
          rw [hl']
          change π.symm (cCast (eBlock.symm l)) = eκ.symm l
          rw [Equiv.symm_apply_eq]
          rfl
        have hπ₂ : π.symm (cCast idx) = eκ.symm k := by
          change π.symm (cCast (eBlock.symm k)) = eκ.symm k
          rw [Equiv.symm_apply_eq]
          rfl
        rw [hπ₁, hπ₂, natActionMatrix_apply] at hconj_e
        have hrepr_eq : bM'.repr (αj • bM' (eκ.symm k)) (eκ.symm l) = bM.repr (αj • bM k) l := by
          simp [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex]
        rw [hrepr_eq] at hconj_e
        have hnon := hα_nonneg k l
        have hc_eq : bM.repr (αj • bM k) l = (blocks q (u - 1) : ℤ) := by omega
        rw [hc_eq, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          bM.repr_self_apply]
        simp
      · let hc_idx := eBlock.symm c
        obtain ⟨⟨qc, uc⟩, hqc⟩ := finProdFinEquiv.surjective hc_idx
        have hne_pair : (qc, uc) ≠ (q, u - 1) := by
          intro heq
          apply hcl
          have h1 : eBlock.symm c = eBlock.symm l := by
            calc eBlock.symm c = hc_idx := rfl
              _ = finProdFinEquiv (qc, uc) := hqc.symm
              _ = finProdFinEquiv (q, u - 1) := congrArg finProdFinEquiv heq
              _ = eBlock.symm l := by simp [l, idx']
          exact eBlock.symm.injective h1
        have hconj_e := congrFun (congrFun hconj hc_idx) idx
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hqc, ← hidx,
          blockDiagCyclic_apply] at hconj_e
        have hcy0 : (if qc = q then cyclicMatrix (blocks qc) uc u else 0) = 0 := by
          by_cases hqq : qc = q
          · subst hqq
            simp only [↓reduceIte, cyclicMatrix_apply]
            have hu_ne : u ≠ uc + 1 := by
              intro h
              apply hne_pair
              ext
              · rfl
              · have hu' : u - 1 = uc := by rw [h]; abel
                exact congrArg Fin.val hu'.symm
            simp [hu_ne]
          · simp [hqq]
        rw [hcy0, hqc, hidx] at hconj_e
        change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix bM' αj *
            Equiv.Perm.permMatrix ℕ π) (cCast hc_idx)) (cCast idx) = 0 at hconj_e
        rw [permMatrix_conj_nat_apply_multi] at hconj_e
        have hπ₁ : π.symm (cCast hc_idx) = eκ.symm c := by
          change π.symm (cCast (eBlock.symm c)) = eκ.symm c
          rw [Equiv.symm_apply_eq]
          rfl
        have hπ₂ : π.symm (cCast idx) = eκ.symm k := by
          change π.symm (cCast (eBlock.symm k)) = eκ.symm k
          rw [Equiv.symm_apply_eq]
          rfl
        rw [hπ₁, hπ₂, natActionMatrix_apply] at hconj_e
        have hrepr_eq : bM'.repr (αj • bM' (eκ.symm k)) (eκ.symm c) = bM.repr (αj • bM k) c := by
          simp [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex]
        rw [hrepr_eq] at hconj_e
        have hnon := hα_nonneg k c
        have hc0 : bM.repr (αj • bM k) c = 0 := by omega
        have hlc : l ≠ c := fun h ↦ hcl h.symm
        rw [hc0, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          bM.repr_self_apply]
        simp [hlc]
  have hprod_map : ∀ (s : Finset (Fin r)) (f : Fin r → ℕ) (k : κ),
      ∃ (w : ℕ) (l : κ), 0 < w ∧
        (∏ j ∈ s, (⟨radicalRoot m (d j), radicalRoot_mem_subring m d j⟩ : R) ^ f j) • bM k =
          (w : ℤ) • bM l := by
    intro s f k
    induction s using Finset.induction_on generalizing k with
    | empty => exact ⟨1, k, Nat.one_pos, by simp⟩
    | @insert j s hjs ih =>
      rw [Finset.prod_insert hjs, mul_smul]
      obtain ⟨w₁, k₁, hw₁, hk₁⟩ := ih k
      have hpow_map : ∀ (n : ℕ) (a : κ), ∃ (w : ℕ) (l : κ), 0 < w ∧
          ((⟨radicalRoot m (d j), radicalRoot_mem_subring m d j⟩ : R) ^ n) • bM a =
            (w : ℤ) • bM l := by
        intro n
        induction n with
        | zero => intro a; exact ⟨1, a, Nat.one_pos, by simp⟩
        | succ n ihn =>
          intro a
          rw [pow_succ', mul_smul]
          obtain ⟨u₁, a₁, hu₁, ha₁⟩ := ihn a
          obtain ⟨u₂, a₂, hu₂, ha₂⟩ := hgen_map j a₁
          refine ⟨u₁ * u₂, a₂, Nat.mul_pos hu₁ hu₂, ?_⟩
          rw [ha₁, smul_comm, ha₂, smul_smul]
          push_cast
          rfl
      obtain ⟨w₂, l, hw₂, hl⟩ := hpow_map (f j) k₁
      refine ⟨w₁ * w₂, l, Nat.mul_pos hw₁ hw₂, ?_⟩
      rw [hk₁, smul_comm, hl, smul_smul]
      push_cast
      rfl
  intro e
  have hb_prod : bR e =
      ∏ j ∈ Finset.univ,
        (⟨radicalRoot m (d j), radicalRoot_mem_subring m d j⟩ : R) ^ (e j : ℕ) := by
    apply Subtype.ext
    change ((radicalBasis hm hd hcop e : R) : ℝ) =
      ((∏ j ∈ Finset.univ,
        (⟨radicalRoot m (d j), radicalRoot_mem_subring m d j⟩ : R) ^ (e j : ℕ) : R) : ℝ)
    rw [radicalBasis_apply, radicalMonomial_eq_prod_pow]
    push_cast
    rfl
  rw [hb_prod]
  exact hprod_map Finset.univ (fun j ↦ (e j : ℕ)) k₀

/-- Repaired `Theorem 3.4(i)`: every irreducible $\mathbb{Z}_+$-module `(M, bM)` over
`ℤ[d₁^(1/m), ..., dᵣ^(1/m)]` (`0 < m`, `∀ j, IsNotPrimePower m (d j)`, pairwise coprime) has
rank `Fintype.card κ = m ^ r`. -/
theorem irreducible_multi_radical_card_eq {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    {M κ : Type*} [AddCommGroup M] [Module (radicalSubring m d) M] [Fintype κ]
    {bM : Module.Basis κ ℤ M} (hbM : IsZPlusModuleBasis (radicalBasis hm hd hcop) bM)
    (hirr : IsIrreducibleZPlusModule (radicalSubring m d) bM) :
    Fintype.card κ = m ^ r := by
  classical
  let R := radicalSubring m d
  let bR := radicalBasis hm hd hcop
  have hnonκ : Nonempty κ := nonempty_of_isIrreducible hirr
  let k₀ : κ := Classical.arbitrary κ
  have hhit := irreducible_multi_radical_monomial_basis_hit hm hd hcop hbM k₀
  choose w f hw hf using hhit
  have hf_surj : Function.Surjective f := by
    let S : Set κ := Set.range f
    have hS_sub : IsZPlusSubmodule R bM S := by
      rw [isZPlusSubmodule_iff_repr_eq_zero bR bM S]
      intro e₁ j hj l hl
      rcases hj with ⟨e₂, rfl⟩
      have hmul_b : ∃ (c : ℕ) (e₃ : Fin r → Fin m), bR e₁ * bR e₂ = (c : ℤ) • bR e₃ := by
        let c : ℕ := ∏ q : Fin r, d q ^ (((e₁ q : ℕ) + (e₂ q : ℕ)) / m)
        let e₃ : Fin r → Fin m := fun q ↦ ⟨((e₁ q : ℕ) + (e₂ q : ℕ)) % m, Nat.mod_lt _ hm⟩
        refine ⟨c, e₃, Subtype.ext ?_⟩
        change ((bR e₁ : R) : ℝ) * ((bR e₂ : R) : ℝ) = ((c : ℤ) • ((bR e₃ : R) : ℝ))
        rw [radicalBasis_apply, radicalBasis_apply, radicalBasis_apply,
          radicalMonomial_mul hm (fun q ↦ (hd q).1) e₁ e₂]
        simp [c, e₃, zsmul_eq_mul]
      rcases hmul_b with ⟨c, e₃, hmul_eq⟩
      have heq1 : (w e₂ : ℤ) • (bR e₁ • bM (f e₂)) = ((c : ℤ) * (w e₃ : ℤ)) • bM (f e₃) := by
        calc
          (w e₂ : ℤ) • (bR e₁ • bM (f e₂)) = bR e₁ • ((w e₂ : ℤ) • bM (f e₂)) := by
            rw [smul_comm]
          _ = bR e₁ • (bR e₂ • bM k₀) := by rw [← hf e₂]
          _ = (bR e₁ * bR e₂) • bM k₀ := by rw [mul_smul]
          _ = ((c : ℤ) • bR e₃) • bM k₀ := by rw [hmul_eq]
          _ = (c : ℤ) • (bR e₃ • bM k₀) := by rw [smul_assoc]
          _ = (c : ℤ) • ((w e₃ : ℤ) • bM (f e₃)) := by rw [hf e₃]
          _ = ((c : ℤ) * (w e₃ : ℤ)) • bM (f e₃) := by rw [smul_smul]
      have hcoord := congrArg (fun x ↦ bM.repr x l) heq1
      rw [map_zsmul, map_zsmul, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, bM.repr_self_apply] at hcoord
      have hne : f e₃ ≠ l := fun h ↦ hl (h ▸ ⟨e₃, rfl⟩)
      simp only [hne, ↓reduceIte, mul_zero] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_left (Int.natCast_ne_zero.mpr (hw e₂).ne')
    rcases hirr.2 S hS_sub with h_empty | h_univ
    · have hk_mem : f (fun _ ↦ ⟨0, hm⟩) ∈ S := ⟨fun _ ↦ ⟨0, hm⟩, rfl⟩
      rw [h_empty] at hk_mem
      exact absurd hk_mem (Set.notMem_empty _)
    · intro l
      have hl : l ∈ S := h_univ.symm ▸ Set.mem_univ l
      exact hl
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ heq
    let z : R := (w e₂ : ℤ) • bR e₁ - (w e₁ : ℤ) • bR e₂
    have hz_k0 : z • bM k₀ = 0 := by
      change ((w e₂ : ℤ) • bR e₁ - (w e₁ : ℤ) • bR e₂) • bM k₀ = 0
      rw [sub_smul, smul_assoc, smul_assoc, hf e₁, hf e₂, heq, smul_smul, smul_smul,
        mul_comm (w e₂ : ℤ) (w e₁ : ℤ), sub_self]
    have hz_all : ∀ l : κ, z • bM l = 0 := by
      intro l
      obtain ⟨e, rfl⟩ := hf_surj l
      have hsm_mul : (w e : ℤ) • (z • bM (f e)) = 0 := by
        calc
          (w e : ℤ) • (z • bM (f e)) = z • ((w e : ℤ) • bM (f e)) := by rw [smul_comm]
          _ = z • (bR e • bM k₀) := by rw [← hf e]
          _ = bR e • (z • bM k₀) := by rw [smul_comm z (bR e) (bM k₀)]
          _ = 0 := by rw [hz_k0, smul_zero]
      apply bM.repr.injective
      ext a
      have hc := congrArg (fun x ↦ bM.repr x a) hsm_mul
      rw [map_zsmul, map_zero, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.zero_apply] at hc
      have h0 : (bM.repr (z • bM (f e))) a = 0 :=
        (mul_eq_zero.mp hc).resolve_left (Int.natCast_ne_zero.mpr (hw e).ne')
      simpa using h0
    have hz0 := radicalSubring_annihilator_zero_of_nontrivial hm hd hcop bM hirr.1 z hz_all
    have hlin : (w e₂ : ℤ) • bR e₁ - (w e₁ : ℤ) • bR e₂ = 0 := hz0
    have he_eq : (w e₂ : ℤ) • bR e₁ = (w e₁ : ℤ) • bR e₂ := sub_eq_zero.mp hlin
    have hcoeff := congrArg (fun x ↦ bR.repr x e₁) he_eq
    rw [map_zsmul, map_zsmul, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, bR.repr_self_apply, bR.repr_self_apply] at hcoeff
    simp only [↓reduceIte, mul_one] at hcoeff
    by_contra hne
    have hne' : e₂ ≠ e₁ := fun h ↦ hne h.symm
    simp only [hne', ↓reduceIte, mul_zero] at hcoeff
    exact (Int.natCast_ne_zero.mpr (hw e₂).ne') hcoeff
  have hbij := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hcard := Fintype.card_congr hbij
  simpa [Fintype.card_fun, Fintype.card_fin] using hcard.symm

private theorem alpha_single_step_decomp {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    {M κ : Type*} [AddCommGroup M] [Module (radicalSubring m d) M] [Finite κ]
    {bM : Module.Basis κ ℤ M} (hbM : IsZPlusModuleBasis (radicalBasis hm hd hcop) bM)
    (e : Fin r) (k : κ) :
    let αe : radicalSubring m d := ⟨radicalRoot m (d e), radicalRoot_mem_subring m d e⟩
    ∃ (w : ℕ) (l : κ), 0 < w ∧ w ∣ d e ∧ αe • bM k = (w : ℤ) • bM l := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  intro αe
  have hα_nonneg : ∀ a c : κ, 0 ≤ bM.repr (αe • bM a) c :=
    alpha_smul_nonneg_multi hm hd hcop hbM e
  let n := Fintype.card κ
  let eκ : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let bM' := bM.reindex eκ.symm
  have hα_nonneg' : ∀ a c : Fin n, 0 ≤ bM'.repr (αe • bM' c) a := fun a c ↦ by
    simpa [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex] using
      hα_nonneg (eκ c) (eκ a)
  have hpow_α : αe ^ m = (d e : radicalSubring m d) := by
    apply Subtype.ext
    change (radicalRoot m (d e)) ^ m = (d e : ℝ)
    exact radicalRoot_pow_m hm
  have hmat := natActionMatrix_pow_eq_smul_one hα_nonneg' hpow_α
  obtain ⟨t, hnt, π, blocks, hblocks_prod, hconj⟩ := pow_eq_smul_one_decomp hm (hd e) hmat
  let cCast : Fin (t * m) ≃ Fin n := (Fin.castOrderIso hnt).toEquiv.symm
  let eBlock : Fin (t * m) ≃ κ := (cCast.trans (π : Equiv.Perm (Fin n)).symm).trans eκ
  obtain ⟨⟨q, u⟩, hidx⟩ := finProdFinEquiv.surjective (eBlock.symm k)
  let _ : NeZero m := ⟨hm.ne'⟩
  let l : κ := eBlock (finProdFinEquiv (q, u - 1))
  have hdvd : blocks q (u - 1) ∣ d e := by
    rw [← hblocks_prod q]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  refine ⟨blocks q (u - 1), l, Nat.pos_of_dvd_of_pos hdvd (hd e).1, hdvd, ?_⟩
  apply bM.repr.injective
  ext c
  by_cases hcl : c = l
  · subst hcl
    have hconj_e := congrFun (congrFun hconj (finProdFinEquiv (q, u - 1))) (eBlock.symm k)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hidx, blockDiagCyclic_apply] at hconj_e
    simp only [↓reduceIte, cyclicMatrix_apply] at hconj_e
    have hu_eq : u = (u - 1) + 1 := (sub_add_cancel u 1).symm
    have h_ite : (if u = (u - 1) + 1 then blocks q (u - 1) else 0) = blocks q (u - 1) := by
      split_ifs; rfl
    have hl_idx : finProdFinEquiv (q, u - 1) = eBlock.symm l :=
      (Equiv.symm_apply_apply eBlock (finProdFinEquiv (q, u - 1))).symm
    rw [h_ite, hidx, hl_idx] at hconj_e
    change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix bM' αe *
        Equiv.Perm.permMatrix ℕ π) (cCast (eBlock.symm l))) (cCast (eBlock.symm k)) =
      blocks q (u - 1) at hconj_e
    rw [permMatrix_conj_nat_apply_multi] at hconj_e
    have hπ₁ : π.symm (cCast (eBlock.symm l)) = eκ.symm l := by
      rw [Equiv.symm_apply_eq]; rfl
    have hπ₂ : π.symm (cCast (eBlock.symm k)) = eκ.symm k := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [hπ₁, hπ₂, natActionMatrix_apply] at hconj_e
    have hrepr_eq : bM'.repr (αe • bM' (eκ.symm k)) (eκ.symm l) = bM.repr (αe • bM k) l := by
      simp [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex]
    rw [hrepr_eq] at hconj_e
    have hnon := hα_nonneg k l
    have hc_eq : bM.repr (αe • bM k) l = (blocks q (u - 1) : ℤ) := by omega
    rw [hc_eq, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM.repr_self_apply]
    simp
  · obtain ⟨⟨qc, uc⟩, hqc⟩ := finProdFinEquiv.surjective (eBlock.symm c)
    have hne_pair : (qc, uc) ≠ (q, u - 1) := by
      intro heq
      apply hcl
      have h1 : eBlock.symm c = eBlock.symm l := by
        calc eBlock.symm c = finProdFinEquiv (qc, uc) := hqc.symm
          _ = finProdFinEquiv (q, u - 1) := congrArg finProdFinEquiv heq
          _ = eBlock.symm l := by simp [l]
      exact eBlock.symm.injective h1
    have hconj_e := congrFun (congrFun hconj (eBlock.symm c)) (eBlock.symm k)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hqc, ← hidx,
      blockDiagCyclic_apply] at hconj_e
    have hcy0 : (if qc = q then cyclicMatrix (blocks qc) uc u else 0) = 0 := by
      by_cases hqq : qc = q
      · subst hqq
        simp only [↓reduceIte, cyclicMatrix_apply]
        have hu_ne : u ≠ uc + 1 := by
          intro h; apply hne_pair; ext
          · rfl
          · have hu' : u - 1 = uc := by rw [h]; abel
            exact congrArg Fin.val hu'.symm
        simp [hu_ne]
      · simp [hqq]
    rw [hcy0, hqc, hidx] at hconj_e
    change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix bM' αe *
        Equiv.Perm.permMatrix ℕ π) (cCast (eBlock.symm c))) (cCast (eBlock.symm k)) =
      0 at hconj_e
    rw [permMatrix_conj_nat_apply_multi] at hconj_e
    have hπ₁ : π.symm (cCast (eBlock.symm c)) = eκ.symm c := by
      rw [Equiv.symm_apply_eq]; rfl
    have hπ₂ : π.symm (cCast (eBlock.symm k)) = eκ.symm k := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [hπ₁, hπ₂, natActionMatrix_apply] at hconj_e
    have hrepr_eq : bM'.repr (αe • bM' (eκ.symm k)) (eκ.symm c) = bM.repr (αe • bM k) c := by
      simp [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex]
    rw [hrepr_eq] at hconj_e
    have hnon := hα_nonneg k c
    have hc0 : bM.repr (αe • bM k) c = 0 := by omega
    have hlc : l ≠ c := fun h ↦ hcl h.symm
    rw [hc0, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM.repr_self_apply]
    simp [hlc]

private theorem single_step_dvd_radicand {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    {M κ : Type*} [AddCommGroup M] [Module (radicalSubring m d) M] [Finite κ]
    {bM : Module.Basis κ ℤ M} (hbM : IsZPlusModuleBasis (radicalBasis hm hd hcop) bM)
    (e : Fin r) (k l : κ) :
    let αe : radicalSubring m d := ⟨radicalRoot m (d e), radicalRoot_mem_subring m d e⟩
    (bM.repr (αe • bM k) l).toNat ≠ 0 → (bM.repr (αe • bM k) l).toNat ∣ d e := by
  classical
  intro αe hnz
  obtain ⟨w, l₀, hw, hdvd, hsm⟩ := alpha_single_step_decomp hm hd hcop hbM e k
  have hc := congrArg (fun x ↦ bM.repr x l) hsm
  rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM.repr_self_apply] at hc
  by_cases hll : l₀ = l
  · subst hll
    simp only [↓reduceIte, mul_one] at hc
    rw [hc]
    simpa using hdvd
  · simp only [hll, ↓reduceIte, mul_zero] at hc
    rw [hc] at hnz
    exact absurd rfl hnz

private theorem cyclic_shift_blocks_all_equiv {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    {M κ : Type*} [AddCommGroup M] [Module (radicalSubring m d) M] [Finite κ]
    {bM : Module.Basis κ ℤ M} (hbM : IsZPlusModuleBasis (radicalBasis hm hd hcop) bM)
    (hirr : IsIrreducibleZPlusModule (radicalSubring m d) bM)
    (j : Fin r) {n t : ℕ} (eκ : Fin n ≃ κ) (hnt : n = t * m) (π : Equiv.Perm (Fin n))
    (blocks : Fin t → Fin m → ℕ) (hblocks_prod : ∀ q : Fin t, ∏ i : Fin m, blocks q i = d j)
    (hconj : ((Equiv.Perm.permMatrix ℕ π⁻¹) *
        natActionMatrix (bM.reindex eκ.symm)
          (⟨radicalRoot m (d j), radicalRoot_mem_subring m d j⟩ : radicalSubring m d) *
        (Equiv.Perm.permMatrix ℕ π)).reindex
        (Fin.castOrderIso hnt).toEquiv (Fin.castOrderIso hnt).toEquiv =
          blockDiagCyclic blocks) (q₀ : Fin t) :
    ∀ q : Fin t, ∃ s : Fin m, ∀ i : Fin m, blocks q₀ i = blocks q (i + s) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : NeZero m := ⟨hm.ne'⟩
  let R := radicalSubring m d
  let bR := radicalBasis hm hd hcop
  let cCast : Fin (t * m) ≃ Fin n := (Fin.castOrderIso hnt).toEquiv.symm
  let eBlock : Fin (t * m) ≃ κ := (cCast.trans (π : Equiv.Perm (Fin n)).symm).trans eκ
  let Sim : Fin t → Prop := fun q ↦ ∃ s : Fin m, ∀ i : Fin m, blocks q₀ i = blocks q (i + s)
  let S : Set κ := {k : κ | Sim (finProdFinEquiv.symm (eBlock.symm k)).1}
  have hS_sub : IsZPlusSubmodule R bM S := by
    let α : Fin r → R := fun e ↦ ⟨radicalRoot m (d e), radicalRoot_mem_subring m d e⟩
    have hα_closed : ∀ (e : Fin r), ∀ k ∈ S, ∀ l ∉ S, bM.repr (α e • bM k) l = 0 := by
      intro e k hk l hl
      obtain ⟨⟨q, u⟩, hidx_k⟩ := finProdFinEquiv.surjective (eBlock.symm k)
      obtain ⟨⟨ql, ul⟩, hidx_l⟩ := finProdFinEquiv.surjective (eBlock.symm l)
      have hSim_q : Sim q := by
        change Sim (finProdFinEquiv.symm (eBlock.symm k)).1 at hk
        rwa [← hidx_k, finProdFinEquiv.symm_apply_apply] at hk
      have hnotSim_ql : ¬ Sim ql := by
        intro h
        apply hl
        change Sim (finProdFinEquiv.symm (eBlock.symm l)).1
        rwa [← hidx_l, finProdFinEquiv.symm_apply_apply]
      have hne_q : ql ≠ q := fun heq ↦ hnotSim_ql (heq ▸ hSim_q)
      by_cases hej : e = j
      · subst hej
        have hconj_e := congrFun (congrFun hconj (eBlock.symm l)) (eBlock.symm k)
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hidx_l, ← hidx_k,
          blockDiagCyclic_apply, hidx_l, hidx_k] at hconj_e
        simp only [hne_q, ↓reduceIte] at hconj_e
        change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix (bM.reindex eκ.symm) (α e) *
            Equiv.Perm.permMatrix ℕ π) (cCast (eBlock.symm l))) (cCast (eBlock.symm k)) =
          0 at hconj_e
        rw [permMatrix_conj_nat_apply_multi] at hconj_e
        have hπ₁ : π.symm (cCast (eBlock.symm l)) = eκ.symm l := by
          rw [Equiv.symm_apply_eq]; rfl
        have hπ₂ : π.symm (cCast (eBlock.symm k)) = eκ.symm k := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [hπ₁, hπ₂, natActionMatrix_apply] at hconj_e
        have hrepr_eq :
            (bM.reindex eκ.symm).repr (α e • (bM.reindex eκ.symm) (eκ.symm k)) (eκ.symm l) =
              bM.repr (α e • bM k) l := by
          simp [Module.Basis.reindex_apply, Module.Basis.repr_reindex]
        rw [hrepr_eq] at hconj_e
        have hnon := alpha_smul_nonneg_multi hm hd hcop hbM e k l
        have hrepr_nat : (bM.repr (α e • bM k) l).toNat = 0 := hconj_e
        have hnat_eq : bM.repr (α e • bM k) l = ((bM.repr (α e • bM k) l).toNat : ℤ) :=
          (Int.toNat_of_nonneg hnon).symm
        rw [hnat_eq, hrepr_nat]
        rfl
      · let Ablock : Matrix (Fin m) (Fin m) ℕ := Matrix.of fun a b ↦
          (bM.repr (α e • bM (eBlock (finProdFinEquiv (q, b))))
            (eBlock (finProdFinEquiv (ql, a)))).toNat
        have hA_dvd : ∀ a b : Fin m, Ablock a b ≠ 0 → Ablock a b ∣ d e := fun a b hnz ↦ by
          dsimp only [Ablock, Matrix.of_apply] at hnz ⊢
          exact single_step_dvd_radicand hm hd hcop hbM e _ _ hnz
        have hα_comm : α j * α e = α e * α j := mul_comm _ _
        have hB_comm : cyclicMatrix (blocks ql) * Ablock = Ablock * cyclicMatrix (blocks q) := by
          ext a b
          have hact_eq : (α j • (α e • bM (eBlock (finProdFinEquiv (q, b))))) =
              (α e • (α j • bM (eBlock (finProdFinEquiv (q, b))))) := by
            rw [← mul_smul, hα_comm, mul_smul]
          have hcoord := congrArg
            (fun x ↦ bM.repr x (eBlock (finProdFinEquiv (ql, a)))) hact_eq
          have h_αj_mat : ∀ (q' : Fin t) (x y : Fin m),
              (bM.repr (α j • bM (eBlock (finProdFinEquiv (q', y))))
                (eBlock (finProdFinEquiv (q', x)))).toNat = cyclicMatrix (blocks q') x y := by
            intro q' x y
            have hconj_e := congrFun (congrFun hconj (finProdFinEquiv (q', x)))
              (finProdFinEquiv (q', y))
            rw [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagCyclic_apply] at hconj_e
            simp only [↓reduceIte] at hconj_e
            change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix (bM.reindex eκ.symm) (α j) *
                Equiv.Perm.permMatrix ℕ π) (cCast (finProdFinEquiv (q', x))))
                (cCast (finProdFinEquiv (q', y))) = cyclicMatrix (blocks q') x y at hconj_e
            rw [permMatrix_conj_nat_apply_multi] at hconj_e
            have hπx : π.symm (cCast (finProdFinEquiv (q', x))) =
                eκ.symm (eBlock (finProdFinEquiv (q', x))) := by
              simp [eBlock]
            have hπy : π.symm (cCast (finProdFinEquiv (q', y))) =
                eκ.symm (eBlock (finProdFinEquiv (q', y))) := by
              simp [eBlock]
            rw [hπx, hπy, natActionMatrix_apply] at hconj_e
            have hrepr_eq :
                (bM.reindex eκ.symm).repr
                  (α j • (bM.reindex eκ.symm) (eκ.symm (eBlock (finProdFinEquiv (q', y)))))
                  (eκ.symm (eBlock (finProdFinEquiv (q', x)))) =
                  bM.repr (α j • bM (eBlock (finProdFinEquiv (q', y))))
                    (eBlock (finProdFinEquiv (q', x))) := by
              simp [Module.Basis.reindex_apply, Module.Basis.repr_reindex]
            rwa [hrepr_eq] at hconj_e
          have h_αj_zero : ∀ (q₁ q₂ : Fin t) (x y : Fin m), q₁ ≠ q₂ →
              bM.repr (α j • bM (eBlock (finProdFinEquiv (q₂, y))))
                (eBlock (finProdFinEquiv (q₁, x))) = 0 := by
            intro q₁ q₂ x y hqq'
            have hconj_e := congrFun (congrFun hconj (finProdFinEquiv (q₁, x)))
              (finProdFinEquiv (q₂, y))
            rw [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagCyclic_apply] at hconj_e
            simp only [hqq', ↓reduceIte] at hconj_e
            change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix (bM.reindex eκ.symm) (α j) *
                Equiv.Perm.permMatrix ℕ π) (cCast (finProdFinEquiv (q₁, x))))
                (cCast (finProdFinEquiv (q₂, y))) = 0 at hconj_e
            rw [permMatrix_conj_nat_apply_multi] at hconj_e
            have hπx : π.symm (cCast (finProdFinEquiv (q₁, x))) =
                eκ.symm (eBlock (finProdFinEquiv (q₁, x))) := by
              simp [eBlock]
            have hπy : π.symm (cCast (finProdFinEquiv (q₂, y))) =
                eκ.symm (eBlock (finProdFinEquiv (q₂, y))) := by
              simp [eBlock]
            rw [hπx, hπy, natActionMatrix_apply] at hconj_e
            have hrepr_eq :
                (bM.reindex eκ.symm).repr
                  (α j • (bM.reindex eκ.symm) (eκ.symm (eBlock (finProdFinEquiv (q₂, y)))))
                  (eκ.symm (eBlock (finProdFinEquiv (q₁, x)))) =
                  bM.repr (α j • bM (eBlock (finProdFinEquiv (q₂, y))))
                    (eBlock (finProdFinEquiv (q₁, x))) := by
              simp [Module.Basis.reindex_apply, Module.Basis.repr_reindex]
            rw [hrepr_eq] at hconj_e
            have hnon := alpha_smul_nonneg_multi hm hd hcop hbM j
              (eBlock (finProdFinEquiv (q₂, y))) (eBlock (finProdFinEquiv (q₁, x)))
            have hrepr_nat :
                (bM.repr (α j • bM (eBlock (finProdFinEquiv (q₂, y))))
                  (eBlock (finProdFinEquiv (q₁, x)))).toNat = 0 := hconj_e
            have hnat_eq :
                bM.repr (α j • bM (eBlock (finProdFinEquiv (q₂, y))))
                  (eBlock (finProdFinEquiv (q₁, x))) =
                ((bM.repr (α j • bM (eBlock (finProdFinEquiv (q₂, y))))
                  (eBlock (finProdFinEquiv (q₁, x)))).toNat : ℤ) :=
              (Int.toNat_of_nonneg hnon).symm
            rw [hnat_eq, hrepr_nat]
            rfl
          have h_expand_lhs : bM.repr (α j • (α e • bM (eBlock (finProdFinEquiv (q, b)))))
              (eBlock (finProdFinEquiv (ql, a))) =
              ((cyclicMatrix (blocks ql) * Ablock) a b : ℤ) := by
            have hrepr : α e • bM (eBlock (finProdFinEquiv (q, b))) =
                ∑ q' : Fin t, ∑ x : Fin m,
                  bM.repr (α e • bM (eBlock (finProdFinEquiv (q, b))))
                    (eBlock (finProdFinEquiv (q', x))) •
                    bM (eBlock (finProdFinEquiv (q', x))) := by
              conv_lhs => rw [← bM.sum_repr (α e • bM (eBlock (finProdFinEquiv (q, b))))]
              symm
              calc ∑ q' : Fin t, ∑ x : Fin m,
                  bM.repr (α e • bM (eBlock (finProdFinEquiv (q, b))))
                    (eBlock (finProdFinEquiv (q', x))) •
                    bM (eBlock (finProdFinEquiv (q', x)))
                  = ∑ p : Fin t × Fin m,
                      bM.repr (α e • bM (eBlock (finProdFinEquiv (q, b))))
                        (eBlock (finProdFinEquiv (p.1, p.2))) •
                        bM (eBlock (finProdFinEquiv (p.1, p.2))) :=
                    (Fintype.sum_prod_type (fun p : Fin t × Fin m ↦
                      bM.repr (α e • bM (eBlock (finProdFinEquiv (q, b))))
                        (eBlock (finProdFinEquiv (p.1, p.2))) •
                        bM (eBlock (finProdFinEquiv (p.1, p.2))))).symm
                _ = ∑ i : κ,
                      bM.repr (α e • bM (eBlock (finProdFinEquiv (q, b)))) i • bM i :=
                    Fintype.sum_equiv (finProdFinEquiv.trans eBlock) _ _ fun _ ↦ rfl
            rw [hrepr, Finset.smul_sum, map_sum, Finset.sum_apply']
            rw [Finset.sum_eq_single ql]
            · rw [Finset.smul_sum, map_sum, Finset.sum_apply']
              rw [cyclicMatrix_mul_apply hm, Finset.sum_eq_single (a + 1)]
              · have hnon1 := alpha_smul_nonneg_multi hm hd hcop hbM e
                  (eBlock (finProdFinEquiv (q, b))) (eBlock (finProdFinEquiv (ql, a + 1)))
                have hnon2 := alpha_smul_nonneg_multi hm hd hcop hbM j
                  (eBlock (finProdFinEquiv (ql, a + 1))) (eBlock (finProdFinEquiv (ql, a)))
                have hmat_entry := h_αj_mat ql a (a + 1)
                simp only [cyclicMatrix_apply, ↓reduceIte] at hmat_entry
                rw [smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                dsimp only [Ablock, Matrix.of_apply]
                push_cast
                rw [Int.toNat_of_nonneg hnon1, ← hmat_entry, Int.toNat_of_nonneg hnon2, mul_comm]
              · intro x _ hx
                rw [smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                have hmat_entry := h_αj_mat ql a x
                have hne : x ≠ a + 1 := hx
                simp only [cyclicMatrix_apply, hne, ↓reduceIte] at hmat_entry
                have hnon2 := alpha_smul_nonneg_multi hm hd hcop hbM j
                  (eBlock (finProdFinEquiv (ql, x))) (eBlock (finProdFinEquiv (ql, a)))
                have hnat_eq :
                    bM.repr (α j • bM (eBlock (finProdFinEquiv (ql, x))))
                      (eBlock (finProdFinEquiv (ql, a))) =
                    ((bM.repr (α j • bM (eBlock (finProdFinEquiv (ql, x))))
                      (eBlock (finProdFinEquiv (ql, a)))).toNat : ℤ) :=
                  (Int.toNat_of_nonneg hnon2).symm
                have hz2 : bM.repr (α j • bM (eBlock (finProdFinEquiv (ql, x))))
                    (eBlock (finProdFinEquiv (ql, a))) = 0 := by
                  rw [hnat_eq, hmat_entry]
                  rfl
                rw [hz2, mul_zero]
              · exact fun h ↦ absurd (Finset.mem_univ _) h
            · intro q' _ hq'
              rw [Finset.smul_sum, map_sum, Finset.sum_apply']
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              rw [smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                h_αj_zero ql q' a x hq'.symm, mul_zero]
            · exact fun h ↦ absurd (Finset.mem_univ _) h
          have h_expand_rhs : bM.repr (α e • (α j • bM (eBlock (finProdFinEquiv (q, b)))))
              (eBlock (finProdFinEquiv (ql, a))) =
              ((Ablock * cyclicMatrix (blocks q)) a b : ℤ) := by
            have hrepr : α j • bM (eBlock (finProdFinEquiv (q, b))) =
                ∑ q' : Fin t, ∑ x : Fin m,
                  bM.repr (α j • bM (eBlock (finProdFinEquiv (q, b))))
                    (eBlock (finProdFinEquiv (q', x))) •
                    bM (eBlock (finProdFinEquiv (q', x))) := by
              conv_lhs => rw [← bM.sum_repr (α j • bM (eBlock (finProdFinEquiv (q, b))))]
              symm
              calc ∑ q' : Fin t, ∑ x : Fin m,
                  bM.repr (α j • bM (eBlock (finProdFinEquiv (q, b))))
                    (eBlock (finProdFinEquiv (q', x))) •
                    bM (eBlock (finProdFinEquiv (q', x)))
                  = ∑ p : Fin t × Fin m,
                      bM.repr (α j • bM (eBlock (finProdFinEquiv (q, b))))
                        (eBlock (finProdFinEquiv (p.1, p.2))) •
                        bM (eBlock (finProdFinEquiv (p.1, p.2))) :=
                    (Fintype.sum_prod_type (fun p : Fin t × Fin m ↦
                      bM.repr (α j • bM (eBlock (finProdFinEquiv (q, b))))
                        (eBlock (finProdFinEquiv (p.1, p.2))) •
                        bM (eBlock (finProdFinEquiv (p.1, p.2))))).symm
                _ = ∑ i : κ,
                      bM.repr (α j • bM (eBlock (finProdFinEquiv (q, b)))) i • bM i :=
                    Fintype.sum_equiv (finProdFinEquiv.trans eBlock) _ _ fun _ ↦ rfl
            rw [hrepr, Finset.smul_sum, map_sum, Finset.sum_apply']
            rw [Finset.sum_eq_single q]
            · rw [Finset.smul_sum, map_sum, Finset.sum_apply']
              rw [mul_cyclicMatrix_apply hm, Finset.sum_eq_single (b - 1)]
              · have hnon1 := alpha_smul_nonneg_multi hm hd hcop hbM j
                  (eBlock (finProdFinEquiv (q, b))) (eBlock (finProdFinEquiv (q, b - 1)))
                have hnon2 := alpha_smul_nonneg_multi hm hd hcop hbM e
                  (eBlock (finProdFinEquiv (q, b - 1))) (eBlock (finProdFinEquiv (ql, a)))
                have hmat_entry := h_αj_mat q (b - 1) b
                have hb_eq : b = (b - 1) + 1 := (sub_add_cancel b 1).symm
                rw [cyclicMatrix_apply] at hmat_entry
                split_ifs at hmat_entry
                rw [smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                dsimp only [Ablock, Matrix.of_apply]
                push_cast
                rw [Int.toNat_of_nonneg hnon2, ← hmat_entry, Int.toNat_of_nonneg hnon1, mul_comm]
              · intro x _ hx
                rw [smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                have hmat_entry := h_αj_mat q x b
                have hxb : b ≠ x + 1 := fun h ↦ hx (eq_sub_of_add_eq h.symm)
                rw [cyclicMatrix_apply] at hmat_entry
                split_ifs at hmat_entry with h_cond
                · exact absurd h_cond hxb
                · have hnon1 := alpha_smul_nonneg_multi hm hd hcop hbM j
                    (eBlock (finProdFinEquiv (q, b))) (eBlock (finProdFinEquiv (q, x)))
                  have hnat_eq :
                      bM.repr (α j • bM (eBlock (finProdFinEquiv (q, b))))
                        (eBlock (finProdFinEquiv (q, x))) =
                      ((bM.repr (α j • bM (eBlock (finProdFinEquiv (q, b))))
                        (eBlock (finProdFinEquiv (q, x)))).toNat : ℤ) :=
                    (Int.toNat_of_nonneg hnon1).symm
                  have hz1 : bM.repr (α j • bM (eBlock (finProdFinEquiv (q, b))))
                      (eBlock (finProdFinEquiv (q, x))) = 0 := by
                    rw [hnat_eq, hmat_entry]
                    rfl
                  rw [hz1, zero_mul]
              · exact fun h ↦ absurd (Finset.mem_univ _) h
            · intro q' _ hq'
              rw [Finset.smul_sum, map_sum, Finset.sum_apply']
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              rw [smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                h_αj_zero q' q x b hq', zero_mul]
            · exact fun h ↦ absurd (Finset.mem_univ _) h
          rw [h_expand_lhs, h_expand_rhs] at hcoord
          exact Int.ofNat.inj hcoord
        have hnot_shift : ∀ s : Fin m, ∃ i : Fin m, blocks ql i ≠ blocks q (i + s) := by
          intro s
          by_contra heq
          push Not at heq
          apply hnotSim_ql
          rcases hSim_q with ⟨s₀, hs₀⟩
          refine ⟨s₀ - s, fun i ↦ ?_⟩
          have h_assoc : i + s₀ = i + (s₀ - s) + s := by abel
          rw [hs₀ i, h_assoc, ← heq (i + (s₀ - s))]
        have hA0 := cyclicMatrix_intertwine_eq_zero hm (hcop (Ne.symm hej)) (hd j).1
          (hblocks_prod ql) (hblocks_prod q) hnot_shift hA_dvd hB_comm
        have hA_ul_u := congrFun (congrFun hA0 ul) u
        dsimp only [Ablock, Matrix.of_apply, Matrix.zero_apply] at hA_ul_u
        have h_kl_eq : eBlock (finProdFinEquiv (q, u)) = k := by
          rw [hidx_k]; exact Equiv.apply_symm_apply _ _
        have h_ll_eq : eBlock (finProdFinEquiv (ql, ul)) = l := by
          rw [hidx_l]; exact Equiv.apply_symm_apply _ _
        rw [h_kl_eq, h_ll_eq] at hA_ul_u
        have hnon := alpha_smul_nonneg_multi hm hd hcop hbM e k l
        have hnat_eq : bM.repr (α e • bM k) l = ((bM.repr (α e • bM k) l).toNat : ℤ) :=
          (Int.toNat_of_nonneg hnon).symm
        rw [hnat_eq, hA_ul_u]
        rfl
    have hpow_closed : ∀ (f : Fin r → ℕ) (k : κ), k ∈ S →
        ∀ l ∉ S, bM.repr ((∏ e : Fin r, α e ^ f e) • bM k) l = 0 := by
      have hα_span : ∀ (e : Fin r), ∀ x ∈ Submodule.span ℤ (bM '' S),
          α e • x ∈ Submodule.span ℤ (bM '' S) := by
        intro e x hx
        induction hx using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨k, hk, rfl⟩
          rw [← bM.sum_repr (α e • bM k)]
          refine Submodule.sum_mem _ fun l _ ↦ ?_
          by_cases hl : l ∈ S
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
          · rw [hα_closed e k hk l hl, zero_smul]
            exact Submodule.zero_mem _
        | zero => simp
        | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ c ha
      have hprod_span : ∀ (s : Finset (Fin r)) (f : Fin r → ℕ) (x : M),
          x ∈ Submodule.span ℤ (bM '' S) →
          (∏ e ∈ s, α e ^ f e) • x ∈ Submodule.span ℤ (bM '' S) := by
        intro s f x hx
        induction s using Finset.induction_on generalizing x with
        | empty => simpa using hx
        | @insert e s hes ih =>
          rw [Finset.prod_insert hes, mul_smul]
          have hpow : ∀ n : ℕ, ∀ y ∈ Submodule.span ℤ (bM '' S),
              α e ^ n • y ∈ Submodule.span ℤ (bM '' S) := fun n ↦ by
            induction n with
            | zero => intro y hy; simpa using hy
            | succ n ihn =>
              intro y hy
              rw [pow_succ', mul_smul]
              exact hα_span e _ (ihn y hy)
          exact hpow (f e) _ (ih x hx)
      intro f k hk l hl
      have hmem : (∏ e : Fin r, α e ^ f e) • bM k ∈ Submodule.span ℤ (bM '' S) :=
        hprod_span Finset.univ f (bM k) (Submodule.subset_span ⟨k, hk, rfl⟩)
      rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
      rcases hmem with ⟨c, hc_supp, hc_eq⟩
      have hrepr : c = bM.repr ((∏ e : Fin r, α e ^ f e) • bM k) := by
        have hcoe : bM.repr.symm c = Finsupp.linearCombination ℤ bM c :=
          DFunLike.congr_fun bM.coe_repr_symm c
        apply bM.repr.symm.injective
        rw [bM.repr.symm_apply_apply, hcoe, hc_eq]
      rw [← hrepr]
      exact Finsupp.notMem_support_iff.mp fun hsupp ↦ hl (hc_supp hsupp)
    rw [isZPlusSubmodule_iff_repr_eq_zero bR bM S]
    intro e k hk l hl
    have hb_prod : bR e = ∏ i : Fin r, α i ^ (e i : ℕ) := by
      apply Subtype.ext
      change ((bR e : R) : ℝ) = ((∏ i : Fin r, α i ^ (e i : ℕ) : R) : ℝ)
      rw [radicalBasis_apply, radicalMonomial_eq_prod_pow]
      push_cast
      rfl
    rw [hb_prod]
    exact hpow_closed (fun i ↦ (e i : ℕ)) k hk l hl
  rcases hirr.2 S hS_sub with h_empty | h_univ
  · let k₀ : κ := eBlock (finProdFinEquiv (q₀, ⟨0, hm⟩))
    have hk₀ : k₀ ∈ S := by
      change Sim (finProdFinEquiv.symm (eBlock.symm k₀)).1
      simp only [k₀, Equiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
      exact ⟨0, fun i ↦ by simp⟩
    rw [h_empty] at hk₀
    exact absurd hk₀ (Set.notMem_empty _)
  · intro q
    let kq : κ := eBlock (finProdFinEquiv (q, ⟨0, hm⟩))
    have hkq : kq ∈ S := h_univ.symm ▸ Set.mem_univ kq
    change Sim (finProdFinEquiv.symm (eBlock.symm kq)).1 at hkq
    simpa [kq] using hkq

/-- Repaired `Theorem 3.4(ii)`: for any `j : Fin r`, restricting an irreducible
$\mathbb{Z}_+$-module `(M, bM)` over `ℤ[d₁^(1/m), ..., dᵣ^(1/m)]` along
`singleRadicalInclusion d j : ℤ[d_j^(1/m)] →+* R` yields a $\mathbb{Z}_+$-module isomorphic over
`ℤ[d_j^(1/m)]` to the direct sum of `m ^ (r - 1)` copies of a single explicit cyclic module
`(singleRadicalSubmodule hm (hd j).1 hprod, singleRadicalBasis hm (hd j) hprod)`. -/
theorem irreducible_multi_radical_restrict_decomp {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    {M κ : Type*} [AddCommGroup M] [Module (radicalSubring m d) M] [Finite κ]
    {bM : Module.Basis κ ℤ M} (hbM : IsZPlusModuleBasis (radicalBasis hm hd hcop) bM)
    (hirr : IsIrreducibleZPlusModule (radicalSubring m d) bM) (j : Fin r) :
    ∃ (b : Fin m → ℕ) (hprod : ∏ i : Fin m, b i = d j), (∀ i : Fin m, 0 < b i) ∧
      let _ : Module (radicalSubring m (fun _ : Fin 1 ↦ d j))
          (RestrictedModule (radicalSubring m (fun _ : Fin 1 ↦ d j)) (radicalSubring m d) M) :=
        restrictedModule (singleRadicalInclusion d j)
      AreZPlusIso (radicalSubring m (fun _ : Fin 1 ↦ d j))
        (restrictedBasis bM : Module.Basis κ ℤ
          (RestrictedModule (radicalSubring m (fun _ : Fin 1 ↦ d j)) (radicalSubring m d) M))
        (Pi.basis fun _ : Fin (m ^ (r - 1)) ↦ singleRadicalBasis hm (hd j) hprod) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : NeZero m := ⟨hm.ne'⟩
  let S := radicalSubring m (fun _ : Fin 1 ↦ d j)
  let R := radicalSubring m d
  let instMod : Module S (RestrictedModule S R M) := restrictedModule (singleRadicalInclusion d j)
  let _ : Module S (RestrictedModule S R M) := instMod
  let hcop1 : Pairwise (fun _ _ : Fin 1 ↦ Nat.Coprime (d j) (d j)) := fun ⦃_ _ : Fin 1⦄ h ↦
    absurd (Subsingleton.elim _ _) h
  let bS := radicalBasis hm (fun _ ↦ hd j) hcop1
  let αj : R := ⟨radicalRoot m (d j), radicalRoot_mem_subring m d j⟩
  let αS : S := ⟨radicalRoot m (d j), radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d j) 0⟩
  have hα_nonneg : ∀ a c : κ, 0 ≤ bM.repr (αj • bM a) c :=
    alpha_smul_nonneg_multi hm hd hcop hbM j
  let n : ℕ := Fintype.card κ
  let eκ : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let bM' := bM.reindex eκ.symm
  have hα_nonneg' : ∀ a c : Fin n, 0 ≤ bM'.repr (αj • bM' c) a := fun a c ↦ by
    simpa [bM', Module.Basis.reindex_apply, Module.Basis.repr_reindex] using
      hα_nonneg (eκ c) (eκ a)
  have hpow_α : αj ^ m = (d j : R) := by
    apply Subtype.ext
    change (radicalRoot m (d j)) ^ m = (d j : ℝ)
    exact radicalRoot_pow_m hm
  have hmat := natActionMatrix_pow_eq_smul_one hα_nonneg' hpow_α
  obtain ⟨t, hnt, π, blocks, hblocks_prod, hconj⟩ := pow_eq_smul_one_decomp hm (hd j) hmat
  have hcard : n = m ^ r := irreducible_multi_radical_card_eq hm hd hcop hbM hirr
  have hr_pos : 0 < r := Fin.pos j
  have hm_pow : m ^ (r - 1) * m = m ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ]
  have ht_eq : t = m ^ (r - 1) := by
    have hmul : t * m = m ^ (r - 1) * m := by rw [← hnt, hcard, hm_pow]
    exact Nat.mul_right_cancel hm hmul
  have ht_pos : 0 < t := by
    rw [ht_eq]
    exact Nat.pow_pos hm
  let q₀ : Fin t := ⟨0, ht_pos⟩
  let b : Fin m → ℕ := blocks q₀
  have hprod : ∏ i : Fin m, b i = d j := hblocks_prod q₀
  have hb_pos : ∀ i : Fin m, 0 < b i := fun i ↦
    Nat.pos_of_dvd_of_pos (hprod ▸ Finset.dvd_prod_of_mem b (Finset.mem_univ i)) (hd j).1
  refine ⟨b, hprod, hb_pos, ?_⟩
  let cCast : Fin (t * m) ≃ Fin n := (Fin.castOrderIso hnt).toEquiv.symm
  let eBlock : Fin (t * m) ≃ κ := (cCast.trans (π : Equiv.Perm (Fin n)).symm).trans eκ
  have hshifts : ∀ q : Fin t, ∃ s : Fin m, ∀ i : Fin m, blocks q₀ i = blocks q (i + s) :=
    cyclic_shift_blocks_all_equiv hm hd hcop hbM hirr j eκ hnt π blocks hblocks_prod hconj q₀
  choose shift hshift using hshifts
  let e_t : Fin t ≃ Fin (m ^ (r - 1)) := (Fin.castOrderIso ht_eq).toEquiv
  let ψκ : κ ≃ (Fin (m ^ (r - 1)) × Fin m) :=
    eBlock.symm.trans (finProdFinEquiv.symm.trans
      ⟨fun ⟨q, u⟩ ↦ (e_t q, u - shift q),
       fun ⟨q', u'⟩ ↦ (e_t.symm q', u' + shift (e_t.symm q')),
       fun ⟨q, u⟩ ↦ by simp,
       fun ⟨q', u'⟩ ↦ by simp⟩)
  let φ_idx : κ ≃ Σ _ : Fin (m ^ (r - 1)), Fin m :=
    ψκ.trans (Equiv.sigmaEquivProd (Fin (m ^ (r - 1))) (Fin m)).symm
  have hα_incl : singleRadicalInclusion d j αS = αj := Subtype.ext rfl
  let bM_res : Module.Basis κ ℤ (RestrictedModule S R M) := restrictedBasis bM
  let B := Pi.basis fun _ : Fin (m ^ (r - 1)) ↦ singleRadicalBasis hm (hd j) hprod
  have hiso_perm : AreZPlusIso S bM_res B := by
    rw [areZPlusIso_iff_perm bS bM_res B]
    refine ⟨φ_idx, fun e₁ k l ↦ ?_⟩
    have he_pow : bS e₁ = αS ^ (e₁ 0 : ℕ) := by
      apply Subtype.ext
      change ((bS e₁ : S) : ℝ) = (radicalRoot m (d j)) ^ (e₁ 0 : ℕ)
      rw [radicalBasis_apply, radicalMonomial_eq_prod_pow, Fintype.prod_unique]
      rfl
    have hpow_comm : ∀ (n₀ : ℕ) (k₀ l₀ : κ),
        bM_res.repr ((αS ^ n₀) • bM_res k₀) l₀ =
          B.repr ((αS ^ n₀) • B (φ_idx k₀)) (φ_idx l₀) := by
      intro n₀
      induction n₀ with
      | zero =>
        intro k₀ l₀
        simp only [pow_zero, one_smul, Module.Basis.repr_self_apply]
        by_cases hkl : k₀ = l₀
        · subst hkl; simp
        · have hne : φ_idx k₀ ≠ φ_idx l₀ := fun h ↦ hkl (φ_idx.injective h)
          simp [hkl, hne]
      | succ n₀ ih =>
        intro k₀ l₀
        rw [pow_succ', mul_smul, mul_smul]
        have hstep_α : ∀ a c : κ,
            bM_res.repr (αS • bM_res a) c = B.repr (αS • B (φ_idx a)) (φ_idx c) := by
          intro a c
          obtain ⟨⟨qa, ua⟩, hqa⟩ := finProdFinEquiv.surjective (eBlock.symm a)
          obtain ⟨⟨qc, uc⟩, hqc⟩ := finProdFinEquiv.surjective (eBlock.symm c)
          have hφa : φ_idx a = ⟨e_t qa, ua - shift qa⟩ := by
            simp [φ_idx, ψκ, ← hqa]
          have hφc : φ_idx c = ⟨e_t qc, uc - shift qc⟩ := by
            simp [φ_idx, ψκ, ← hqc]
          have hconj_e := congrFun (congrFun hconj (eBlock.symm c)) (eBlock.symm a)
          rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hqc, ← hqa, blockDiagCyclic_apply,
            hqc, hqa] at hconj_e
          change ((Equiv.Perm.permMatrix ℕ π⁻¹ * natActionMatrix (bM.reindex eκ.symm) αj *
              Equiv.Perm.permMatrix ℕ π) (cCast (eBlock.symm c))) (cCast (eBlock.symm a)) =
            if qc = qa then cyclicMatrix (blocks qc) uc ua else 0 at hconj_e
          rw [permMatrix_conj_nat_apply_multi] at hconj_e
          have hπ₁ : π.symm (cCast (eBlock.symm c)) = eκ.symm c := by
            rw [Equiv.symm_apply_eq]; rfl
          have hπ₂ : π.symm (cCast (eBlock.symm a)) = eκ.symm a := by
            rw [Equiv.symm_apply_eq]; rfl
          rw [hπ₁, hπ₂, natActionMatrix_apply] at hconj_e
          have hrepr_eq :
              (bM.reindex eκ.symm).repr (αj • (bM.reindex eκ.symm) (eκ.symm a)) (eκ.symm c) =
                bM.repr (αj • bM a) c := by
            simp [Module.Basis.reindex_apply, Module.Basis.repr_reindex]
          rw [hrepr_eq] at hconj_e
          have hnon := hα_nonneg a c
          have hLHS : bM_res.repr (αS • bM_res a) c =
              if qc = qa then (cyclicMatrix (blocks qc) uc ua : ℤ) else 0 := by
            have hact : bM_res.repr (αS • bM_res a) c = bM.repr (αj • bM a) c := by
              change bM.repr ((singleRadicalInclusion d j αS) • bM a) c = bM.repr (αj • bM a) c
              rw [hα_incl]
            rw [hact]
            have hnat_eq : (bM.repr (αj • bM a) c : ℤ) =
                ((bM.repr (αj • bM a) c).toNat : ℤ) := (Int.toNat_of_nonneg hnon).symm
            rw [hnat_eq, hconj_e]
            split_ifs <;> simp
          have hRHS : B.repr (αS • B (φ_idx a)) (φ_idx c) =
              if qc = qa then (cyclicMatrix b (uc - shift qc) (ua - shift qa) : ℤ) else 0 := by
            rw [hφa, hφc]
            dsimp only [B]
            rw [Pi.basis_apply]
            let vSingle : singleRadicalSubmodule hm (hd j).1 hprod :=
              singleRadicalBasis hm (hd j) hprod (ua - shift qa)
            have hsm_pi :
                αS • Pi.single (M := fun _ : Fin (m ^ (r - 1)) ↦
                    singleRadicalSubmodule hm (hd j).1 hprod) (e_t qa) vSingle =
                  Pi.single (M := fun _ : Fin (m ^ (r - 1)) ↦
                    singleRadicalSubmodule hm (hd j).1 hprod) (e_t qa) (αS • vSingle) := by
              ext q'
              by_cases hq' : q' = e_t qa
              · subst hq'; simp
              · simp [hq']
            rw [hsm_pi, Pi.basis_repr]
            have h_single_act :
                αS • vSingle =
                  (b (ua - shift qa - 1) : ℤ) •
                    singleRadicalBasis hm (hd j) hprod (ua - shift qa - 1) := by
              apply Subtype.ext
              change radicalRoot m (d j) *
                  ((vSingle : singleRadicalSubmodule hm (hd j).1 hprod) : ℝ) =
                ((b (ua - shift qa - 1) : ℤ) •
                  ((singleRadicalBasis hm (hd j) hprod (ua - shift qa - 1) :
                    singleRadicalSubmodule hm (hd j).1 hprod) : ℝ))
              dsimp only [vSingle]
              rw [singleRadicalBasis_apply, singleRadicalBasis_apply,
                radicalRoot_mul_cyclicProdVector hm hprod (hd j).1 (ua - shift qa)]
              simp [zsmul_eq_mul]
            by_cases hqq : qc = qa
            · subst hqq
              simp only [↓reduceIte, Pi.single_eq_same, h_single_act, map_zsmul,
                Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                (singleRadicalBasis hm (hd j) hprod).repr_self_apply, cyclicMatrix_apply]
              have heq_iff : ua - shift qc - 1 = uc - shift qc ↔
                  ua - shift qc = (uc - shift qc) + 1 :=
                ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
              by_cases h : ua - shift qc - 1 = uc - shift qc
              · have h' : ua - shift qc = (uc - shift qc) + 1 := heq_iff.mp h
                simp [h']
              · have h' : ua - shift qc ≠ (uc - shift qc) + 1 := fun h1 ↦ h (heq_iff.mpr h1)
                simp [h, h']
            · have hne_t : e_t qc ≠ e_t qa := fun h ↦ hqq (e_t.injective h)
              simp [hqq]
          rw [hLHS, hRHS]
          by_cases hqq : qc = qa
          · subst hqq
            simp only [↓reduceIte, cyclicMatrix_apply]
            have hu_iff : ua = uc + 1 ↔ ua - shift qc = (uc - shift qc) + 1 := by
              constructor
              · intro h; rw [h]; abel
              · intro h; calc ua = (ua - shift qc) + shift qc := (sub_add_cancel _ _).symm
                  _ = ((uc - shift qc) + 1) + shift qc := by rw [h]
                  _ = uc + 1 := by abel
            by_cases hu : ua = uc + 1
            · have hu' : ua - shift qc = (uc - shift qc) + 1 := hu_iff.mp hu
              have hshift_u := (hshift qc (uc - shift qc)).symm
              rw [sub_add_cancel] at hshift_u
              split_ifs
              exact congrArg Int.ofNat hshift_u
            · have hu' : ua - shift qc ≠ (uc - shift qc) + 1 := fun h ↦ hu (hu_iff.mpr h)
              simp [hu, hu']
          · simp [hqq]
        have hsumM : (αS ^ n₀) • bM_res k₀ =
            ∑ a : κ, bM_res.repr ((αS ^ n₀) • bM_res k₀) a • bM_res a := (bM_res.sum_repr _).symm
        have hsumB : (αS ^ n₀) • B (φ_idx k₀) =
            ∑ a : κ, B.repr ((αS ^ n₀) • B (φ_idx k₀)) (φ_idx a) • B (φ_idx a) := by
          conv_lhs => rw [← B.sum_repr ((αS ^ n₀) • B (φ_idx k₀))]
          exact (Equiv.sum_comp φ_idx fun x ↦
            B.repr ((αS ^ n₀) • B (φ_idx k₀)) x • B x).symm
        rw [hsumM, Finset.smul_sum, map_sum, Finset.sum_apply']
        rw [hsumB, Finset.smul_sum, map_sum, Finset.sum_apply']
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hrepr_smul_M :
            (bM_res.repr (αS • (bM_res.repr (αS ^ n₀ • bM_res k₀) a • bM_res a))) l₀ =
              bM_res.repr (αS ^ n₀ • bM_res k₀) a * bM_res.repr (αS • bM_res a) l₀ := by
          rw [smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hrepr_smul_B :
            (B.repr (αS • (B.repr (αS ^ n₀ • B (φ_idx k₀)) (φ_idx a) • B (φ_idx a))))
                (φ_idx l₀) =
              B.repr (αS ^ n₀ • B (φ_idx k₀)) (φ_idx a) * B.repr (αS • B (φ_idx a)) (φ_idx l₀) := by
          rw [smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [hrepr_smul_M, hrepr_smul_B, ih k₀ a, hstep_α a l₀]
    rw [he_pow]
    exact hpow_comm (e₁ 0 : ℕ) k l
  exact hiso_perm

/-- Repaired `Theorem 3.4`: combined rank and restriction-decomposition classification of
irreducible $\mathbb{Z}_+$-modules over `ℤ[d₁^(1/m), ..., dᵣ^(1/m)]`. -/
theorem irreducible_multi_radical_classification {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    {M κ : Type*} [AddCommGroup M] [Module (radicalSubring m d) M] [Finite κ]
    {bM : Module.Basis κ ℤ M} (hbM : IsZPlusModuleBasis (radicalBasis hm hd hcop) bM)
    (hirr : IsIrreducibleZPlusModule (radicalSubring m d) bM) :
    let _ : Fintype κ := Fintype.ofFinite κ
    Fintype.card κ = m ^ r ∧
      ∀ j : Fin r, ∃ (b : Fin m → ℕ) (hprod : ∏ i : Fin m, b i = d j), (∀ i : Fin m, 0 < b i) ∧
        let _ : Module (radicalSubring m (fun _ : Fin 1 ↦ d j))
            (RestrictedModule (radicalSubring m (fun _ : Fin 1 ↦ d j)) (radicalSubring m d) M) :=
          restrictedModule (singleRadicalInclusion d j)
        AreZPlusIso (radicalSubring m (fun _ : Fin 1 ↦ d j))
          (restrictedBasis bM : Module.Basis κ ℤ
            (RestrictedModule (radicalSubring m (fun _ : Fin 1 ↦ d j)) (radicalSubring m d) M))
          (Pi.basis fun _ : Fin (m ^ (r - 1)) ↦ singleRadicalBasis hm (hd j) hprod) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  exact ⟨irreducible_multi_radical_card_eq hm hd hcop hbM hirr,
   irreducible_multi_radical_restrict_decomp hm hd hcop hbM hirr⟩

end MultiRadicalTheory

end Papers.arxiv_2609_36904
