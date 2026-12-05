module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bhat, Enrico Carlini,
   Shreedevi K. Masuti, Ronnie Sebastian, "Waring rank of certain complete intersection forms",
   arXiv:2610.18346 (v1), https://arxiv.org/abs/2610.18346. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18346.CompleteIntersectionRank
public import PaperLib.RingTheory.GradedAlgebra.CompleteIntersectionHilbert
public import PaperLib.RingTheory.MvPolynomial.Apolarity

import PaperLib.RingTheory.Regular.Permutability
import PaperLib.RingTheory.Regular.Transformation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Disjoint-Variable Apolar Annihilator Decomposition, Regularity, and Radicality

Disjoint-variable foundation for Sections 4 and 5 of Bhat–Carlini–Masuti–Sebastian
(`arXiv:2610.18346v1`), proved unconditionally under standard Lean axioms:

1. **Disjoint-variable apolar annihilator decomposition (Equation (4.1) & Section 5)**:
   for forms `F₁` and `F₂` in disjoint variable sets `σ₁` and `σ₂`,
   `apolarAnnihilator (disjointProd F₁ F₂)` equals the ideal sum
   `(apolarAnnihilator F₁).map (rename Sum.inl) ⊔ (apolarAnnihilator F₂).map (rename Sum.inr)`,
   with `Fin (m + n)` specializations via `finSumFinEquiv` and Waring-rank invariance under
   variable reindexing (`waringRank_rename_equiv`, `waringRank_disjointProdFin`).
2. **Regularity of concatenated disjoint-variable regular sequences**:
   over any field `K`, concatenating regular sequences `l₁` in `σ₁` and `l₂` in `σ₂` yields a
   regular sequence `l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)` in
   `MvPolynomial (σ₁ ⊕ σ₂) K` (`isRegular_append_disjoint`).
3. **Radicality of disjoint squarefree principal complete intersections**:
   over a characteristic-zero field `K`, if `g₀` and `h₀` are squarefree in disjoint variable sets
   `σ₁` and `σ₂`, then `Ideal.ofList [rename Sum.inl g₀, rename Sum.inr h₀]` is radical
   (`isRadical_ofList_disjoint_of_squarefree`).

## Main declarations

* `Papers.«arxiv-2610.18346».disjointProd`, `Papers.«arxiv-2610.18346».disjointProd_def`,
  `Papers.«arxiv-2610.18346».isHomogeneous_disjointProd`,
  `Papers.«arxiv-2610.18346».apolarAnnihilator_disjointProd`.
* `Papers.«arxiv-2610.18346».disjointProdFin`, `Papers.«arxiv-2610.18346».disjointProdFin_def`,
  `Papers.«arxiv-2610.18346».isHomogeneous_disjointProdFin`,
  `Papers.«arxiv-2610.18346».apolarAnnihilator_disjointProdFin`,
  `Papers.«arxiv-2610.18346».waringRank_rename_equiv`,
  `Papers.«arxiv-2610.18346».waringRank_disjointProdFin`.
* `Papers.«arxiv-2610.18346».isRegular_append_disjoint`,
  `Papers.«arxiv-2610.18346».isRadical_ofList_disjoint_of_squarefree`.

## Source correspondence

* `main.tex` (`arXiv:2610.18346v1`), Sections 4–5:
  * `\label{EQ:SumofPerp}` (line 368) and Section 5 (line 570): `disjointProd`,
    `apolarAnnihilator_disjointProd`, `disjointProdFin`, `apolarAnnihilator_disjointProdFin`.
  * Complete-intersection regularity and reducedness lemmas used in `\label{EQ:rkFormula}`
    (lines 452–484) and `\label{Thm:ProductBinary}` (lines 579–656):
    `isRegular_append_disjoint`, `isRadical_ofList_disjoint_of_squarefree`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18346

open Finset MvPolynomial RingTheory.Sequence
open scoped TensorProduct

/-! ### 1. Disjoint-variable products, `diffOp` factorization, and Equation (4.1) -/

section DisjointProducts

/-- Product `rename Sum.inl F₁ * rename Sum.inr F₂` of polynomials in disjoint variable sets. -/
noncomputable def disjointProd {σ₁ σ₂ R : Type*} [CommSemiring R]
    (F₁ : MvPolynomial σ₁ R) (F₂ : MvPolynomial σ₂ R) : MvPolynomial (σ₁ ⊕ σ₂) R :=
  rename Sum.inl F₁ * rename Sum.inr F₂

/-- Definitional expansion of `disjointProd`. -/
theorem disjointProd_def {σ₁ σ₂ R : Type*} [CommSemiring R]
    (F₁ : MvPolynomial σ₁ R) (F₂ : MvPolynomial σ₂ R) :
    disjointProd F₁ F₂ = rename Sum.inl F₁ * rename Sum.inr F₂ := rfl

/-- `disjointProd 0 F₂ = 0`. -/
@[simp, grind =]
theorem disjointProd_zero_left {σ₁ σ₂ R : Type*} [CommSemiring R] (F₂ : MvPolynomial σ₂ R) :
    disjointProd (0 : MvPolynomial σ₁ R) F₂ = 0 := by
  simp [disjointProd_def]

/-- `disjointProd F₁ 0 = 0`. -/
@[simp, grind =]
theorem disjointProd_zero_right {σ₁ σ₂ R : Type*} [CommSemiring R] (F₁ : MvPolynomial σ₁ R) :
    disjointProd F₁ (0 : MvPolynomial σ₂ R) = 0 := by
  simp [disjointProd_def]

private lemma isHomogeneous_rename_inj {σ₁ σ₂ R : Type*} [CommSemiring R]
    {f : σ₁ → σ₂} (hf : Function.Injective f) {p : MvPolynomial σ₁ R} {d : ℕ}
    (hp : p.IsHomogeneous d) : (rename f p).IsHomogeneous d := by
  classical
  intro s hs
  by_contra hdeg
  apply hs
  rw [coeff_rename_eq_zero]
  intro m hms
  subst hms
  rw [coeff_rename_mapDomain f hf] at hs
  have hm_deg := hp hs
  simp only [Finsupp.weight_apply, smul_eq_mul] at hdeg hm_deg
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)] at hdeg
  exact (hdeg hm_deg).elim

/-- `disjointProd F₁ F₂` is homogeneous of degree `d₁ + d₂` when `F₁, F₂` are homogeneous of
degrees `d₁, d₂`. -/
theorem isHomogeneous_disjointProd {σ₁ σ₂ R : Type*} [CommSemiring R]
    {F₁ : MvPolynomial σ₁ R} {F₂ : MvPolynomial σ₂ R} {d₁ d₂ : ℕ}
    (h₁ : F₁.IsHomogeneous d₁) (h₂ : F₂.IsHomogeneous d₂) :
    (disjointProd F₁ F₂).IsHomogeneous (d₁ + d₂) :=
  (isHomogeneous_rename_inj Sum.inl_injective h₁).mul
    (isHomogeneous_rename_inj Sum.inr_injective h₂)

private lemma pderiv_inl_rename_inr {σ₁ σ₂ R : Type*} [CommSemiring R] (i : σ₁)
    (F₂ : MvPolynomial σ₂ R) :
    pderiv (Sum.inl i) (rename (R := R) Sum.inr F₂) = 0 := by
  induction F₂ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private lemma pderiv_inr_rename_inl {σ₁ σ₂ R : Type*} [CommSemiring R] (j : σ₂)
    (F₁ : MvPolynomial σ₁ R) :
    pderiv (Sum.inr j) (rename (R := R) Sum.inl F₁) = 0 := by
  induction F₁ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma diffOp_rename_inl_disjointProd {σ₁ σ₂ R : Type*} [CommSemiring R]
    (g₁ F₁ : MvPolynomial σ₁ R) (F₂ : MvPolynomial σ₂ R) :
    diffOp (rename Sum.inl g₁) (disjointProd F₁ F₂) =
      disjointProd (diffOp g₁ F₁) F₂ := by
  induction g₁ using MvPolynomial.induction_on generalizing F₁ with
  | C a =>
    rw [rename_C, diffOp_C, diffOp_C]
    ext β; simp [disjointProd_def, smul_eq_mul]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, hp, hq, map_add, LinearMap.add_apply,
      disjointProd_def, disjointProd_def, disjointProd_def, map_add, add_mul]
  | mul_X p i hp =>
    rw [map_mul, rename_X, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe,
      disjointProd_def, Derivation.leibniz, pderiv_inl_rename_inr, smul_zero, zero_add,
      pderiv_rename Sum.inl_injective, smul_eq_mul, mul_comm, ← disjointProd_def,
      hp, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]

private lemma diffOp_rename_inr_disjointProd {σ₁ σ₂ R : Type*} [CommSemiring R]
    (g₂ : MvPolynomial σ₂ R) (F₁ : MvPolynomial σ₁ R) (F₂ : MvPolynomial σ₂ R) :
    diffOp (rename Sum.inr g₂) (disjointProd F₁ F₂) =
      disjointProd F₁ (diffOp g₂ F₂) := by
  induction g₂ using MvPolynomial.induction_on generalizing F₂ with
  | C a =>
    rw [rename_C, diffOp_C, diffOp_C]
    ext β; simp [disjointProd_def, smul_eq_mul]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, hp, hq, map_add, LinearMap.add_apply,
      disjointProd_def, disjointProd_def, disjointProd_def, map_add, mul_add]
  | mul_X p j hp =>
    rw [map_mul, rename_X, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe,
      disjointProd_def, Derivation.leibniz, pderiv_inr_rename_inl, smul_zero, add_zero,
      pderiv_rename Sum.inr_injective, smul_eq_mul, ← disjointProd_def, hp, diffOp_mul,
      mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]

/-- Differential operators in disjoint variables factor across `disjointProd`. -/
theorem diffOp_disjointProd {σ₁ σ₂ R : Type*} [CommSemiring R]
    (g₁ F₁ : MvPolynomial σ₁ R) (g₂ F₂ : MvPolynomial σ₂ R) :
    diffOp (disjointProd g₁ g₂) (disjointProd F₁ F₂) =
      disjointProd (diffOp g₁ F₁) (diffOp g₂ F₂) := by
  rw [disjointProd_def g₁ g₂, diffOp_mul, mul_apply_eq_comp,
    diffOp_rename_inr_disjointProd, diffOp_rename_inl_disjointProd]

private lemma disjointProd_injective_of_ne_zero {σ₁ σ₂ K : Type*} [Field K]
    {F₁ : MvPolynomial σ₁ K} (hF₁ : F₁ ≠ 0) :
    Function.Injective (disjointProd F₁ : MvPolynomial σ₂ K → MvPolynomial (σ₁ ⊕ σ₂) K) := by
  intro q₁ q₂ hq
  have hmul : rename (Sum.inl : σ₁ → σ₁ ⊕ σ₂) F₁ *
      (rename (Sum.inr : σ₂ → σ₁ ⊕ σ₂) q₁ - rename (Sum.inr : σ₂ → σ₁ ⊕ σ₂) q₂) = 0 := by
    rw [mul_sub, ← disjointProd_def, ← disjointProd_def, hq, sub_self]
  have hF₁_ne : (rename (R := K) (Sum.inl : σ₁ → σ₁ ⊕ σ₂) F₁) ≠ 0 :=
    fun h0 ↦ hF₁ (rename_injective Sum.inl Sum.inl_injective (h0.trans (map_zero _).symm))
  have hsub0 := (mul_eq_zero.mp hmul).resolve_left hF₁_ne
  rw [← map_sub] at hsub0
  exact sub_eq_zero.mp (rename_injective Sum.inr Sum.inr_injective (hsub0.trans (map_zero _).symm))

private lemma exists_sum_disjointProd {σ₁ σ₂ R : Type*} [CommSemiring R]
    (g : MvPolynomial (σ₁ ⊕ σ₂) R) :
    ∃ (N : ℕ) (u : Fin N → MvPolynomial σ₁ R) (v : Fin N → MvPolynomial σ₂ R),
      g = ∑ k : Fin N, disjointProd (u k) (v k) := by
  induction g using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨N₁, u₁, v₁, rfl⟩ := hp
    obtain ⟨N₂, u₂, v₂, rfl⟩ := hq
    refine ⟨N₁ + N₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
    rw [Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i _ ↦ ?_)
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  | monomial m c =>
    induction m using Finsupp.induction with
    | zero =>
      refine ⟨1, fun _ ↦ C c, fun _ ↦ 1, ?_⟩
      simp [disjointProd_def]
    | single_add s a m' _ _ ih =>
      obtain ⟨N, u, v, hm'⟩ := ih
      have hsplit : monomial (Finsupp.single s a + m') c =
          monomial m' c * X s ^ a := by
        rw [add_comm, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      rw [hsplit, hm', Finset.sum_mul]
      cases s with
      | inl i =>
        refine ⟨N, fun k ↦ u k * X i ^ a, v, Finset.sum_congr rfl fun k _ ↦ ?_⟩
        simp only [disjointProd_def, map_mul, map_pow, rename_X]; ring
      | inr j =>
        refine ⟨N, u, fun k ↦ v k * X j ^ a, Finset.sum_congr rfl fun k _ ↦ ?_⟩
        simp only [disjointProd_def, map_mul, map_pow, rename_X]; ring

private noncomputable def extractRightCoeff {σ₁ σ₂ K : Type*} [Field K] (β : σ₂ →₀ ℕ) :
    MvPolynomial (σ₁ ⊕ σ₂) K →ₗ[K] MvPolynomial σ₁ K :=
  ((MvPolynomial.lcoeff (MvPolynomial σ₁ K) β).restrictScalars K).comp
    ((MvPolynomial.sumAlgEquiv K σ₂ σ₁).toLinearMap.comp
      (rename (R := K) (Equiv.sumComm σ₁ σ₂)).toLinearMap)

private lemma extractRightCoeff_disjointProd {σ₁ σ₂ K : Type*} [Field K] (β : σ₂ →₀ ℕ)
    (u : MvPolynomial σ₁ K) (v : MvPolynomial σ₂ K) :
    extractRightCoeff β (disjointProd u v) = v.coeff β • u := by
  have hcomm : rename (R := K) (Equiv.sumComm σ₁ σ₂) (disjointProd u v) =
      rename (Sum.inr : σ₁ → σ₂ ⊕ σ₁) u * rename (Sum.inl : σ₂ → σ₂ ⊕ σ₁) v := by
    rw [disjointProd_def, map_mul, rename_rename, rename_rename]; rfl
  have h1 : (MvPolynomial.sumAlgEquiv K σ₂ σ₁) (rename (Sum.inr : σ₁ → σ₂ ⊕ σ₁) u) = C u :=
    AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr K σ₂ σ₁) u
  have h2 : (MvPolynomial.sumAlgEquiv K σ₂ σ₁) (rename (Sum.inl : σ₂ → σ₂ ⊕ σ₁) v) =
      MvPolynomial.map (C : K →+* MvPolynomial σ₁ K) v :=
    AlgHom.congr_fun (sumAlgEquiv_comp_rename_inl K σ₂ σ₁) v
  change (MvPolynomial.lcoeff (MvPolynomial σ₁ K) β)
    ((MvPolynomial.sumAlgEquiv K σ₂ σ₁)
      (rename (R := K) (Equiv.sumComm σ₁ σ₂) (disjointProd u v))) =
    v.coeff β • u
  rw [hcomm, map_mul, h1, h2, lcoeff_apply, coeff_C_mul, coeff_map, smul_eq_C_mul, mul_comm]

private lemma eq_zero_of_sum_disjointProd_eq_zero {σ₁ σ₂ K : Type*} [Field K] {r : ℕ}
    {e : Fin r → MvPolynomial σ₁ K} (he : LinearIndependent K e)
    (h : Fin r → MvPolynomial σ₂ K)
    (hsum : ∑ j : Fin r, disjointProd (e j) (h j) = 0) : ∀ j : Fin r, h j = 0 := by
  intro j; ext β
  have h0 := congrArg (extractRightCoeff β) hsum
  rw [map_zero, map_sum] at h0
  simp_rw [extractRightCoeff_disjointProd] at h0
  exact Fintype.linearIndependent_iff.mp he (fun i ↦ (h i).coeff β) h0 j

/-- **Disjoint-variable apolar annihilator decomposition (Equation (4.1) & Section 5)**:
for polynomials `F₁ : MvPolynomial σ₁ K` and `F₂ : MvPolynomial σ₂ K` over a field `K`,
`apolarAnnihilator (disjointProd F₁ F₂)` equals
`(apolarAnnihilator F₁).map (rename Sum.inl) ⊔ (apolarAnnihilator F₂).map (rename Sum.inr)`. -/
theorem apolarAnnihilator_disjointProd {σ₁ σ₂ K : Type*} [Field K]
    (F₁ : MvPolynomial σ₁ K) (F₂ : MvPolynomial σ₂ K) :
    apolarAnnihilator (disjointProd F₁ F₂) =
      (apolarAnnihilator F₁).map (rename Sum.inl) ⊔
        (apolarAnnihilator F₂).map (rename Sum.inr) := by
  classical
  refine le_antisymm (fun g hg ↦ ?_) (sup_le (Ideal.map_le_iff_le_comap.mpr fun g₁ hg₁ ↦ ?_)
    (Ideal.map_le_iff_le_comap.mpr fun g₂ hg₂ ↦ ?_))
  · obtain ⟨N, u, v, rfl⟩ := exists_sum_disjointProd g
    let U₁ : Submodule K (MvPolynomial σ₁ K) := Submodule.span K (Set.range u)
    let W₁ : Submodule K U₁ := ((apolarAnnihilator F₁).restrictScalars K).comap U₁.subtype
    obtain ⟨C₁, hcompl⟩ := Submodule.exists_isCompl W₁
    have : Module.Finite K U₁ := Module.Finite.span_of_finite K (Set.finite_range u)
    let b := Module.finBasis K C₁
    let r := Module.finrank K C₁
    have hu_mem : ∀ k : Fin N, u k ∈ U₁ := fun k ↦ Submodule.subset_span ⟨k, rfl⟩
    have hsplit_u : ∀ k : Fin N,
        ∃ (wk : W₁) (ck : C₁), (wk : U₁) + (ck : U₁) = ⟨u k, hu_mem k⟩ := fun k ↦ by
      obtain ⟨w0, hw0, c0, hc0, hwc⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : ⟨u k, hu_mem k⟩ ∈ W₁ ⊔ C₁)
      exact ⟨⟨w0, hw0⟩, ⟨c0, hc0⟩, hwc⟩
    choose w c hwc using hsplit_u
    have hu_decomp : ∀ k : Fin N,
        u k = (w k : MvPolynomial σ₁ K) +
          ∑ j : Fin r, b.repr (c k) j • (b j : MvPolynomial σ₁ K) := fun k ↦ by
      have hval := congrArg Subtype.val (hwc k)
      rw [Submodule.coe_add, ← b.sum_repr (c k), Submodule.coe_sum] at hval
      simpa [SetLike.val_smul] using hval.symm
    let g₁ : MvPolynomial (σ₁ ⊕ σ₂) K :=
      ∑ k : Fin N, disjointProd (w k : MvPolynomial σ₁ K) (v k)
    let q : Fin r → MvPolynomial σ₂ K := fun j ↦ ∑ k : Fin N, b.repr (c k) j • v k
    have hg_split : (∑ k : Fin N, disjointProd (u k) (v k)) =
        g₁ + ∑ j : Fin r, disjointProd (b j : MvPolynomial σ₁ K) (q j) := by
      have hterm : ∀ k : Fin N, disjointProd (u k) (v k) =
          disjointProd (w k : MvPolynomial σ₁ K) (v k) +
            ∑ j : Fin r, b.repr (c k) j • disjointProd (b j : MvPolynomial σ₁ K) (v k) :=
        fun k ↦ by
          rw [hu_decomp k, disjointProd_def, map_add, add_mul, ← disjointProd_def]
          congr 1
          simp only [disjointProd_def, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [q, disjointProd_def, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    have hg₁_mem : g₁ ∈ (apolarAnnihilator F₁).map (rename Sum.inl) :=
      Submodule.sum_mem _ fun k _ ↦
        Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (w k).2)
    have hg₁_ann : g₁ ∈ apolarAnnihilator (disjointProd F₁ F₂) := by
      rw [mem_apolarAnnihilator_iff, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hwk : diffOp ((w k : U₁) : MvPolynomial σ₁ K) F₁ = 0 :=
        mem_apolarAnnihilator_iff.mp (w k).2
      rw [diffOp_disjointProd, hwk, disjointProd_zero_left]
    have hrem_ann : (∑ j : Fin r, disjointProd (b j : MvPolynomial σ₁ K) (q j)) ∈
        apolarAnnihilator (disjointProd F₁ F₂) := by
      have hsub := sub_mem hg hg₁_ann
      rwa [hg_split, add_sub_cancel_left] at hsub
    rw [mem_apolarAnnihilator_iff, map_sum, LinearMap.sum_apply] at hrem_ann
    simp_rw [diffOp_disjointProd] at hrem_ann
    let L : C₁ →ₗ[K] MvPolynomial σ₁ K :=
      { toFun x := diffOp (x : MvPolynomial σ₁ K) F₁
        map_add' x y := by simp
        map_smul' a x := by simp }
    have he_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]; intro x hx
      have hxW : (x : U₁) ∈ W₁ := mem_apolarAnnihilator_iff.mpr hx
      have hx_bot : (x : U₁) ∈ W₁ ⊓ C₁ := ⟨hxW, x.2⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hx_bot
      exact Subtype.ext hx_bot
    have he_li : LinearIndependent K fun j : Fin r ↦ diffOp (b j : MvPolynomial σ₁ K) F₁ :=
      b.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr he_inj)
    have hq_ann := eq_zero_of_sum_disjointProd_eq_zero he_li _ hrem_ann
    rw [hg_split]
    refine Submodule.add_mem_sup hg₁_mem (Submodule.sum_mem _ fun j _ ↦ ?_)
    rw [disjointProd_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (mem_apolarAnnihilator_iff.mpr (hq_ann j)))
  · rw [Ideal.mem_comap, mem_apolarAnnihilator_iff, ← mul_one (rename Sum.inl g₁),
      ← map_one (rename (R := K) Sum.inr), ← disjointProd_def, diffOp_disjointProd,
      mem_apolarAnnihilator_iff.mp hg₁, disjointProd_zero_left]
  · rw [Ideal.mem_comap, mem_apolarAnnihilator_iff, ← one_mul (rename Sum.inr g₂),
      ← map_one (rename (R := K) Sum.inl), ← disjointProd_def, diffOp_disjointProd,
      mem_apolarAnnihilator_iff.mp hg₂, disjointProd_zero_right]

/-- Disjoint-variable product on `Fin (m + n)` via `finSumFinEquiv`. -/
noncomputable def disjointProdFin {m n : ℕ} {R : Type*} [CommSemiring R]
    (F₁ : MvPolynomial (Fin m) R) (F₂ : MvPolynomial (Fin n) R) : MvPolynomial (Fin (m + n)) R :=
  rename finSumFinEquiv (disjointProd F₁ F₂)

/-- Definitional expansion of `disjointProdFin`. -/
theorem disjointProdFin_def {m n : ℕ} {R : Type*} [CommSemiring R]
    (F₁ : MvPolynomial (Fin m) R) (F₂ : MvPolynomial (Fin n) R) :
    disjointProdFin F₁ F₂ = rename finSumFinEquiv (disjointProd F₁ F₂) := rfl

/-- `disjointProdFin F₁ F₂` is homogeneous of degree `d₁ + d₂`. -/
theorem isHomogeneous_disjointProdFin {m n d₁ d₂ : ℕ} {R : Type*} [CommSemiring R]
    {F₁ : MvPolynomial (Fin m) R} {F₂ : MvPolynomial (Fin n) R}
    (h₁ : F₁.IsHomogeneous d₁) (h₂ : F₂.IsHomogeneous d₂) :
    (disjointProdFin F₁ F₂).IsHomogeneous (d₁ + d₂) :=
  isHomogeneous_rename_inj finSumFinEquiv.injective (isHomogeneous_disjointProd h₁ h₂)

private lemma rename_equiv_linearForm {σ₁ σ₂ R : Type*} [CommSemiring R] [Fintype σ₁] [Fintype σ₂]
    (e : σ₁ ≃ σ₂) (v : σ₁ → R) :
    rename e (linearForm v) = linearForm (v ∘ e.symm) := by
  simp only [linearForm_def, map_sum, map_mul, rename_C, rename_X, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i ↦ by simp

/-- Reindexing variables along an equivalence `σ₁ ≃ σ₂` preserves `HasWaringDecomp`. -/
theorem hasWaringDecomp_rename_equiv {σ₁ σ₂ K : Type*} [Field K] [Fintype σ₁] [Fintype σ₂]
    (e : σ₁ ≃ σ₂) {F : MvPolynomial σ₁ K} {d r : ℕ} :
    HasWaringDecomp (rename e F) d r ↔ HasWaringDecomp F d r := by
  refine ⟨?_, ?_⟩
  · rintro ⟨α, v, hv, hF⟩
    refine ⟨α, fun i ↦ v i ∘ e, fun i h0 ↦ hv i (funext fun x ↦ ?_), ?_⟩
    · simpa using congrFun h0 (e.symm x)
    · have hF' := congrArg (rename e.symm) hF
      simp only [rename_rename, Equiv.symm_comp_self, rename_id, map_sum, map_mul, rename_C,
        map_pow, rename_equiv_linearForm, Equiv.symm_symm] at hF'
      exact hF'
  · rintro ⟨α, v, hv, hF⟩
    refine ⟨α, fun i ↦ v i ∘ e.symm, fun i h0 ↦ hv i (funext fun x ↦ ?_), ?_⟩
    · simpa using congrFun h0 (e x)
    · rw [hF]; simp [map_sum, map_mul, map_pow, rename_equiv_linearForm]

/-- Reindexing variables along an equivalence `σ₁ ≃ σ₂` preserves `waringRank`. -/
theorem waringRank_rename_equiv {σ₁ σ₂ K : Type*} [Field K] [Fintype σ₁] [Fintype σ₂]
    (e : σ₁ ≃ σ₂) (F : MvPolynomial σ₁ K) (d : ℕ) :
    waringRank (rename e F) d = waringRank F d := by
  simp only [waringRank_def, hasWaringDecomp_rename_equiv]

/-- `waringRank (disjointProdFin F₁ F₂) d = waringRank (disjointProd F₁ F₂) d`. -/
theorem waringRank_disjointProdFin {m n : ℕ} {K : Type*} [Field K]
    (F₁ : MvPolynomial (Fin m) K) (F₂ : MvPolynomial (Fin n) K) (d : ℕ) :
    waringRank (disjointProdFin F₁ F₂) d = waringRank (disjointProd F₁ F₂) d :=
  waringRank_rename_equiv finSumFinEquiv (disjointProd F₁ F₂) d

private lemma diffOp_rename_equiv {τ₁ τ₂ K : Type*} [Field K] (e : τ₁ ≃ τ₂)
    (q G : MvPolynomial τ₁ K) :
    diffOp (rename e q) (rename e G) = rename e (diffOp q G) := by
  induction q using MvPolynomial.induction_on generalizing G with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha =>
    rw [map_mul, rename_X, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe,
      pderiv_rename e.injective, ha, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]

/-- Apolar annihilator decomposition for `disjointProdFin` on `Fin (m + n)`. -/
theorem apolarAnnihilator_disjointProdFin {m n : ℕ} {K : Type*} [Field K]
    (F₁ : MvPolynomial (Fin m) K) (F₂ : MvPolynomial (Fin n) K) :
    apolarAnnihilator (disjointProdFin F₁ F₂) =
      (apolarAnnihilator F₁).map (rename (finSumFinEquiv ∘ Sum.inl)) ⊔
        (apolarAnnihilator F₂).map (rename (finSumFinEquiv ∘ Sum.inr)) := by
  have hmap_equiv : ∀ (e : (Fin m ⊕ Fin n) ≃ Fin (m + n)) (G : MvPolynomial (Fin m ⊕ Fin n) K),
      apolarAnnihilator (rename e G) = (apolarAnnihilator G).map (rename e) := by
    intro e G
    ext p; constructor
    · intro hp
      have hp' : rename e.symm p ∈ apolarAnnihilator G := by
        rw [mem_apolarAnnihilator_iff] at hp ⊢
        have h1 := diffOp_rename_equiv e.symm p (rename e G)
        rw [rename_rename, Equiv.symm_comp_self, rename_id, hp, map_zero] at h1
        exact h1
      have hmem := Ideal.mem_map_of_mem (rename (R := K) e) hp'
      rwa [rename_rename, Equiv.self_comp_symm, rename_id] at hmem
    · intro hp
      obtain ⟨q, hq, rfl⟩ := (Ideal.mem_map_iff_of_surjective (rename e)
        (rename_surjective e e.surjective)).mp hp
      rw [mem_apolarAnnihilator_iff] at hq ⊢
      rw [diffOp_rename_equiv, hq, map_zero]
  have hcomp_inl : ∀ p : MvPolynomial (Fin m) K,
      rename (R := K) (finSumFinEquiv (m := m) (n := n)) (rename Sum.inl p) =
        rename (R := K) ((finSumFinEquiv (m := m) (n := n)) ∘ Sum.inl) p := fun p ↦ by
    rw [rename_rename]
  have hcomp_inr : ∀ q : MvPolynomial (Fin n) K,
      rename (R := K) (finSumFinEquiv (m := m) (n := n)) (rename Sum.inr q) =
        rename (R := K) ((finSumFinEquiv (m := m) (n := n)) ∘ Sum.inr) q := fun q ↦ by
    rw [rename_rename]
  rw [disjointProdFin_def, hmap_equiv finSumFinEquiv _, apolarAnnihilator_disjointProd,
    Ideal.map_sup]
  refine le_antisymm
    (sup_le
      (Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr fun p hp ↦
        Ideal.mem_comap.mpr (Ideal.mem_comap.mpr
          (hcomp_inl p ▸ Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp)))))
      (Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr fun q hq ↦
        Ideal.mem_comap.mpr (Ideal.mem_comap.mpr
          (hcomp_inr q ▸ Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hq))))))
    (sup_le
      (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ Ideal.mem_comap.mpr
        (Ideal.mem_sup_left (hcomp_inl p ▸ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hp))))
      (Ideal.map_le_iff_le_comap.mpr fun q hq ↦ Ideal.mem_comap.mpr
        (Ideal.mem_sup_right (hcomp_inr q ▸ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hq)))))

private lemma mem_ofList_map_C_iff {σ A : Type*} [CommRing A] (l : List A)
    (f : MvPolynomial σ A) :
    f ∈ Ideal.ofList (l.map (C : A →+* MvPolynomial σ A)) ↔
      ∀ β : σ →₀ ℕ, f.coeff β ∈ Ideal.ofList l := by
  classical
  have hmap : Ideal.ofList (l.map (C : A →+* MvPolynomial σ A)) =
      (Ideal.ofList l).map (C : A →+* MvPolynomial σ A) := by
    rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext x; simp
  rw [hmap]
  refine ⟨fun hf β ↦ ?_, fun hf ↦ ?_⟩
  · revert β
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨a, ha, rfl⟩ β; rw [coeff_C]; split_ifs; exacts [ha, (Ideal.ofList l).zero_mem]
    · intro β; simp
    · intro p q _ _ hp hq β
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact (Ideal.ofList l).add_mem (hp β) (hq β)
    · intro p q _ hq β; rw [smul_eq_mul, coeff_mul]
      exact (Ideal.ofList l).sum_mem fun c _ ↦ (Ideal.ofList l).mul_mem_left (p.coeff c.1) (hq c.2)
  · rw [f.as_sum]
    refine ((Ideal.ofList l).map (C : A →+* MvPolynomial σ A)).sum_mem fun β _ ↦ ?_
    rw [← mul_one (f.coeff β), ← C_mul_monomial]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hf β))

private lemma isWeaklyRegular_map_C {σ A : Type*} [CommRing A] (l : List A)
    (hl : IsWeaklyRegular A l) :
    IsWeaklyRegular (MvPolynomial σ A) (l.map (C : A →+* MvPolynomial σ A)) := by
  rw [isWeaklyRegular_iff] at hl ⊢
  intro i hi
  have hi_l : i < l.length := by simpa using hi
  rw [List.getElem_map, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro f hf
  have htake : List.take i (l.map (C : A →+* MvPolynomial σ A)) =
      (l.take i).map (C : A →+* MvPolynomial σ A) := List.map_take.symm
  rw [Ideal.smul_eq_mul, Ideal.mul_top, htake, mem_ofList_map_C_iff] at hf ⊢
  intro β
  have hreg_i : IsSMulRegular (A ⧸ Ideal.ofList (l.take i)) l[i] := by
    have h0 := hl i hi_l; rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h0
  have hβ := hf β
  rw [smul_eq_mul, coeff_C_mul] at hβ
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hreg_i (f.coeff β) hβ

private noncomputable def mapCoeffFun {σ K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (φ : A →ₗ[K] K) (f : MvPolynomial σ A) : MvPolynomial σ K := by
  classical
  exact ∑ β ∈ f.support, monomial β (φ (f.coeff β))

private lemma coeff_mapCoeffFun {σ K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (φ : A →ₗ[K] K) (f : MvPolynomial σ A) (β : σ →₀ ℕ) :
    (mapCoeffFun φ f).coeff β = φ (f.coeff β) := by
  classical
  change (∑ x ∈ f.support, monomial x (φ (f.coeff x))).coeff β = φ (f.coeff β)
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hβ : β ∈ f.support
  · rw [Finset.sum_eq_single β (fun γ _ hγβ ↦ ite_eq_right hγβ)
      (fun h ↦ (h hβ).elim), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right (fun h ↦ hβ (by subst h; exact hγ)),
      notMem_support_iff.mp hβ, map_zero]

private noncomputable def mapCoeff {σ K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (φ : A →ₗ[K] K) : MvPolynomial σ A →ₗ[K] MvPolynomial σ K where
  toFun := mapCoeffFun φ
  map_add' f g := by
    ext β
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mapCoeffFun, coeff_mapCoeffFun,
      coeff_mapCoeffFun, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  map_smul' c f := by
    ext β
    rw [coeff_smul, coeff_mapCoeffFun, coeff_mapCoeffFun, coeff_smul, map_smul, RingHom.id_apply]

@[simp]
private lemma coeff_mapCoeff {σ K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (φ : A →ₗ[K] K) (f : MvPolynomial σ A) (β : σ →₀ ℕ) :
    (mapCoeff φ f).coeff β = φ (f.coeff β) :=
  coeff_mapCoeffFun φ f β

private lemma mem_map_algebraMap_iff_forall_dual {σ K A : Type*} [Field K] [CommRing A]
    [Algebra K A] (J : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ A) :
    f ∈ J.map (MvPolynomial.map (algebraMap K A)) ↔
      ∀ φ : Module.Dual K A, mapCoeff φ f ∈ J := by
  classical
  have hmapRange_map : ∀ (φ : Module.Dual K A) (q : MvPolynomial σ K),
      mapCoeff φ (MvPolynomial.map (algebraMap K A) q) = φ 1 • q := by
    intro φ q; ext β
    rw [coeff_mapCoeff, coeff_map, Algebra.algebraMap_eq_smul_one, map_smul, coeff_smul,
      smul_eq_mul, smul_eq_mul, mul_comm]
  have hmapRange_mul : ∀ (φ : Module.Dual K A) (q : MvPolynomial σ K) (g : MvPolynomial σ A),
      mapCoeff φ (MvPolynomial.map (algebraMap K A) q * g) = q * mapCoeff φ g := by
    intro φ q g; ext β
    rw [coeff_mapCoeff, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    rw [coeff_map, ← Algebra.smul_def, map_smul, coeff_mapCoeff, smul_eq_mul]
  refine ⟨fun hf φ ↦ ?_, fun hall ↦ ?_⟩
  · revert φ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨q, hq, rfl⟩ φ
      rw [hmapRange_map, smul_eq_C_mul]
      exact Ideal.mul_mem_left J (C (φ 1)) hq
    · intro φ; simp
    · intro p q _ _ hp hq φ; rw [map_add]; exact J.add_mem (hp φ) (hq φ)
    · intro p q _ hq φ
      rw [smul_eq_mul, p.as_sum, Finset.sum_mul, map_sum]
      refine J.sum_mem fun α _ ↦ ?_
      have hterm : monomial α (p.coeff α) * q =
          MvPolynomial.map (algebraMap K A) (monomial α 1) * (p.coeff α • q) := by
        ext β
        simp only [coeff_mul, coeff_monomial, MvPolynomial.map_monomial, map_one, coeff_smul,
          smul_eq_mul, ite_mul, zero_mul, one_mul]
      rw [hterm, hmapRange_mul]
      refine J.mul_mem_left _ ?_
      let ψ : Module.Dual K A :=
        { toFun a := φ (p.coeff α * a)
          map_add' a b := by rw [mul_add, map_add]
          map_smul' c a := by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
      have hψ_eq : mapCoeff φ (p.coeff α • q) = mapCoeff ψ q := by
        ext β; simp [ψ, smul_eq_mul]
      rw [hψ_eq]
      exact hq ψ
  · let V : Submodule K A := Submodule.span K (Set.range fun β : f.support ↦ f.coeff β.1)
    have : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range _)
    let b := Module.finBasis K V
    let r := Module.finrank K V
    choose φ hφ using fun j : Fin r ↦ (b.coord j).exists_extend
    have hf_decomp : f = ∑ j : Fin r,
        C (b j : A) * MvPolynomial.map (algebraMap K A) (mapCoeff (φ j) f) := by
      ext β
      rw [coeff_sum]
      simp_rw [coeff_C_mul, coeff_map, coeff_mapCoeff]
      by_cases hβ : β ∈ f.support
      · let vβ : V := ⟨f.coeff β, Submodule.subset_span ⟨⟨β, hβ⟩, rfl⟩⟩
        have hv_eq : (vβ : A) = ∑ j : Fin r, (φ j) (f.coeff β) • (b j : A) := by
          conv_lhs => rw [← b.sum_repr vβ, Submodule.coe_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [SetLike.val_smul, ← b.coord_apply, ← LinearMap.congr_fun (hφ j) vβ]; rfl
        change (vβ : A) = _
        rw [hv_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def]
        exact mul_comm ((algebraMap K A) ((φ j) (f.coeff β))) (b j : A)
      · have h0 : f.coeff β = 0 := notMem_support_iff.mp hβ
        rw [h0]
        simp [map_zero]
    rw [hf_decomp]
    exact (J.map (MvPolynomial.map (algebraMap K A))).sum_mem fun j _ ↦
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hall (φ j)))

private lemma isWeaklyRegular_map_algebraMap {σ K A : Type*} [Field K] [CommRing A]
    [Algebra K A] (l : List (MvPolynomial σ K))
    (hl : IsWeaklyRegular (MvPolynomial σ K) l) :
    IsWeaklyRegular (MvPolynomial σ A) (l.map (MvPolynomial.map (algebraMap K A))) := by
  classical
  rw [isWeaklyRegular_iff] at hl ⊢
  intro i hi
  have hi_l : i < l.length := by simpa using hi
  rw [List.getElem_map, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro f hf
  have htake : List.take i (l.map (MvPolynomial.map (algebraMap K A))) =
      (l.take i).map (MvPolynomial.map (algebraMap K A)) := List.map_take.symm
  have hmap_ideal : ∀ J : List (MvPolynomial σ K),
      Ideal.ofList (J.map (MvPolynomial.map (algebraMap K A))) =
        (Ideal.ofList J).map (MvPolynomial.map (algebraMap K A)) := fun J ↦ by
    rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext x; simp
  rw [Ideal.smul_eq_mul, Ideal.mul_top, htake, hmap_ideal,
    mem_map_algebraMap_iff_forall_dual] at hf ⊢
  intro φ
  have hreg_i : IsSMulRegular (MvPolynomial σ K ⧸ Ideal.ofList (l.take i)) l[i] := by
    have h0 := hl i hi_l; rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h0
  have hmul : mapCoeff φ (MvPolynomial.map (algebraMap K A) l[i] * f) =
      l[i] * mapCoeff φ f := by
    ext β
    rw [coeff_mapCoeff, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    rw [coeff_map, ← Algebra.smul_def, map_smul, coeff_mapCoeff, smul_eq_mul]
  have hφ := hf φ
  rw [smul_eq_mul, hmul, ← smul_eq_mul] at hφ
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hreg_i _ hφ

/-- Appending regular sequences in disjoint variables over a field `K` yields a regular sequence
in `MvPolynomial (σ₁ ⊕ σ₂) K`. -/
theorem isRegular_append_disjoint {σ₁ σ₂ K : Type*} [Field K]
    {l₁ : List (MvPolynomial σ₁ K)} {l₂ : List (MvPolynomial σ₂ K)}
    (hreg₁ : IsRegular (MvPolynomial σ₁ K) l₁) (hreg₂ : IsRegular (MvPolynomial σ₂ K) l₂) :
    IsRegular (MvPolynomial (σ₁ ⊕ σ₂) K)
      (l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)) := by
  classical
  let e : MvPolynomial (σ₁ ⊕ σ₂) K ≃+* MvPolynomial σ₂ (MvPolynomial σ₁ K) :=
    ((MvPolynomial.renameEquiv K (Equiv.sumComm σ₁ σ₂)).trans
      (MvPolynomial.sumAlgEquiv K σ₂ σ₁)).toRingEquiv
  let cK : K →+* MvPolynomial σ₁ K := C
  have he_inl : ∀ p : MvPolynomial σ₁ K, e (rename Sum.inl p) = C p := fun p ↦ by
    have h1 : MvPolynomial.renameEquiv K (Equiv.sumComm σ₁ σ₂) (rename Sum.inl p) =
        rename Sum.inr p := by
      change rename (Equiv.sumComm σ₁ σ₂) (rename Sum.inl p) = rename Sum.inr p
      rw [rename_rename]; rfl
    change (MvPolynomial.sumAlgEquiv K σ₂ σ₁)
      (MvPolynomial.renameEquiv K (Equiv.sumComm σ₁ σ₂) (rename Sum.inl p)) = C p
    rw [h1]
    exact AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr K σ₂ σ₁) p
  have he_inr : ∀ q : MvPolynomial σ₂ K,
      e (rename Sum.inr q) = MvPolynomial.map cK q := fun q ↦ by
    have h1 : MvPolynomial.renameEquiv K (Equiv.sumComm σ₁ σ₂) (rename Sum.inr q) =
        rename Sum.inl q := by
      change rename (Equiv.sumComm σ₁ σ₂) (rename Sum.inr q) = rename Sum.inl q
      rw [rename_rename]; rfl
    change (MvPolynomial.sumAlgEquiv K σ₂ σ₁)
      (MvPolynomial.renameEquiv K (Equiv.sumComm σ₁ σ₂) (rename Sum.inr q)) =
        MvPolynomial.map cK q
    rw [h1]
    exact AlgHom.congr_fun (sumAlgEquiv_comp_rename_inl K σ₂ σ₁) q
  let A := MvPolynomial σ₁ K ⧸ Ideal.ofList l₁
  have hI₁_ne_top : Ideal.ofList l₁ ≠ ⊤ := fun htop ↦
    hreg₁.top_ne_smul (by rw [htop, Ideal.smul_eq_mul, Ideal.mul_top])
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI₁_ne_top
  let πA : MvPolynomial σ₁ K →+* A := Ideal.Quotient.mk (Ideal.ofList l₁)
  let φ : MvPolynomial σ₂ (MvPolynomial σ₁ K) →+* MvPolynomial σ₂ A := MvPolynomial.map πA
  have hφ_surj : Function.Surjective φ :=
    MvPolynomial.map_surjective πA Ideal.Quotient.mk_surjective
  have hφ_ker : RingHom.ker φ = Ideal.ofList (l₁.map (C : MvPolynomial σ₁ K →+* _)) := by
    ext f; rw [RingHom.mem_ker, mem_ofList_map_C_iff]
    simp only [φ, MvPolynomial.ext_iff, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      πA]
    exact forall_congr' fun _ ↦ Ideal.Quotient.eq_zero_iff_mem
  have hw₁ : IsWeaklyRegular (MvPolynomial σ₂ (MvPolynomial σ₁ K))
      (l₁.map (C : MvPolynomial σ₁ K →+* _)) :=
    isWeaklyRegular_map_C l₁ hreg₁.toIsWeaklyRegular
  have hw₂_A : IsWeaklyRegular (MvPolynomial σ₂ A)
      (l₂.map (MvPolynomial.map (algebraMap K A))) :=
    isWeaklyRegular_map_algebraMap l₂ hreg₂.toIsWeaklyRegular
  have hcomp_map : φ.comp (MvPolynomial.map cK) =
      MvPolynomial.map (algebraMap K A) := by
    ext x
    · rfl
    · simp [φ]
  have hmap_ideal_C : ∀ J : List (MvPolynomial σ₂ K),
      Ideal.ofList (J.map (MvPolynomial.map cK)) =
        (Ideal.ofList J).map (MvPolynomial.map cK) := fun J ↦ by
    change Ideal.span _ = Ideal.map _ (Ideal.span _); rw [Ideal.map_span]; congr 1; ext x; simp
  have hmap_ideal_A : ∀ J : List (MvPolynomial σ₂ K),
      Ideal.ofList (J.map (MvPolynomial.map (algebraMap K A))) =
        (Ideal.ofList J).map (MvPolynomial.map (algebraMap K A)) := fun J ↦ by
    change Ideal.span _ = Ideal.map _ (Ideal.span _); rw [Ideal.map_span]; congr 1; ext x; simp
  have hφ_mem : ∀ (J : List (MvPolynomial σ₂ K)) (g : MvPolynomial σ₂ (MvPolynomial σ₁ K)),
      g ∈ Ideal.ofList (l₁.map (C : MvPolynomial σ₁ K →+* _)) ⊔
          Ideal.ofList (J.map (MvPolynomial.map cK)) ↔
        φ g ∈ Ideal.ofList (J.map (MvPolynomial.map (algebraMap K A))) := by
    intro J g
    rw [hmap_ideal_C, hmap_ideal_A]
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · rcases Submodule.mem_sup.mp hg with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      have hu0 : φ u = 0 := by rw [← RingHom.mem_ker, hφ_ker]; exact hu
      rw [hu0, zero_add]
      have h1 := Ideal.mem_map_of_mem φ hv
      rwa [Ideal.map_map, hcomp_map] at h1
    · have h1 : (Ideal.ofList J).map (MvPolynomial.map (algebraMap K A)) =
          ((Ideal.ofList J).map (MvPolynomial.map cK)).map φ := by
        rw [Ideal.map_map, hcomp_map]
      rw [h1, Ideal.mem_map_iff_of_surjective φ hφ_surj] at hg
      obtain ⟨g₀, hg₀, hφg₀⟩ := hg
      have hsub_ker : g - g₀ ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker, map_sub, hφg₀, sub_self]
      rw [hφ_ker] at hsub_ker
      exact (show g = (g - g₀) + g₀ by ring) ▸ Submodule.add_mem_sup hsub_ker hg₀
  have hw_app : IsWeaklyRegular (MvPolynomial σ₂ (MvPolynomial σ₁ K))
      (l₁.map (C : MvPolynomial σ₁ K →+* _) ++ l₂.map (MvPolynomial.map cK)) := by
    rw [isWeaklyRegular_append_iff]
    refine ⟨hw₁, ?_⟩
    rw [isWeaklyRegular_iff] at hw₂_A ⊢
    intro i hi
    have hi_l2 : i < l₂.length := by simpa using hi
    have hi_A : i < (l₂.map (MvPolynomial.map (algebraMap K A))).length := by simpa using hi_l2
    rw [List.getElem_map, isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro f hf
    refine Quotient.inductionOn' f (fun f₀ hf ↦ ?_) hf
    have htake_i : List.take i (l₂.map (MvPolynomial.map cK)) =
        (l₂.take i).map (MvPolynomial.map cK) := List.map_take.symm
    have htake_A : List.take i (l₂.map (MvPolynomial.map (algebraMap K A))) =
        (l₂.take i).map (MvPolynomial.map (algebraMap K A)) := List.map_take.symm
    rw [htake_i] at hf ⊢
    have hreg_i : IsSMulRegular (MvPolynomial σ₂ A ⧸
        Ideal.ofList ((l₂.take i).map (MvPolynomial.map (algebraMap K A))))
        (MvPolynomial.map (algebraMap K A) l₂[i]) := by
      have h0 := hw₂_A i hi_A
      rwa [List.getElem_map, htake_A, Ideal.smul_eq_mul, Ideal.mul_top] at h0
    let I_C : Ideal (MvPolynomial σ₂ (MvPolynomial σ₁ K)) :=
      Ideal.ofList (l₁.map (C : MvPolynomial σ₁ K →+* MvPolynomial σ₂ (MvPolynomial σ₁ K)))
    let K_i : Ideal (MvPolynomial σ₂ (MvPolynomial σ₁ K)) :=
      Ideal.ofList ((l₂.take i).map (MvPolynomial.map cK))
    let S_C : Submodule (MvPolynomial σ₂ (MvPolynomial σ₁ K))
        (MvPolynomial σ₂ (MvPolynomial σ₁ K)) := I_C • ⊤
    have hmk_iff : ∀ x : MvPolynomial σ₂ (MvPolynomial σ₁ K),
        (Submodule.Quotient.mk x : MvPolynomial σ₂ (MvPolynomial σ₁ K) ⧸ S_C) ∈ K_i • ⊤ ↔
          x ∈ I_C ⊔ K_i := fun x ↦ by
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hx_map : (Submodule.Quotient.mk x :
            MvPolynomial σ₂ (MvPolynomial σ₁ K) ⧸ S_C) ∈
            (I_C ⊔ K_i).map S_C.mkQ := by
          refine Submodule.smul_induction_on hx ?_ ?_
          · intro v hv t _
            refine Quotient.inductionOn' t fun y ↦ ?_
            exact Ideal.mem_map_of_mem S_C.mkQ
              (Ideal.mem_sup_right (K_i.mul_mem_right y hv))
          · intro _ _ ha hb
            exact ((I_C ⊔ K_i).map S_C.mkQ).add_mem ha hb
        obtain ⟨z, hz, hzx⟩ : ∃ z ∈ I_C ⊔ K_i, S_C.mkQ z =
            (Submodule.Quotient.mk x : MvPolynomial σ₂ (MvPolynomial σ₁ K) ⧸ S_C) := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_map
          · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
          · exact ⟨0, (I_C ⊔ K_i).zero_mem, map_zero _⟩
          · rintro _ _ _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
            exact ⟨z₁ + z₂, (I_C ⊔ K_i).add_mem hz₁ hz₂, map_add _ _ _⟩
          · rintro r _ _ ⟨z, hz, rfl⟩
            refine Quotient.inductionOn' r fun r₀ ↦ ?_
            exact ⟨r₀ • z, (I_C ⊔ K_i).smul_mem r₀ hz, rfl⟩
        have hsub : x - z ∈ I_C := by
          have h0 : (Submodule.Quotient.mk (x - z) :
              MvPolynomial σ₂ (MvPolynomial σ₁ K) ⧸ S_C) =
              Submodule.Quotient.mk 0 :=
            sub_eq_zero.mpr hzx.symm
          have h1 := (Submodule.Quotient.eq S_C).mp h0
          rw [sub_zero] at h1
          dsimp only [S_C] at h1
          rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h1
        exact (show x = (x - z) + z by ring) ▸
          (I_C ⊔ K_i).add_mem (Ideal.mem_sup_left hsub) hz
      · rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
        have hu0 : (Submodule.Quotient.mk u :
            MvPolynomial σ₂ (MvPolynomial σ₁ K) ⧸ S_C) =
            Submodule.Quotient.mk 0 :=
          (Submodule.Quotient.eq S_C).mpr
            (by rw [sub_zero]; dsimp only [S_C]; rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact hu)
        rw [Submodule.Quotient.mk_add, hu0, Submodule.Quotient.mk_zero, zero_add]
        have hsmul1 : (Submodule.Quotient.mk v :
            MvPolynomial σ₂ (MvPolynomial σ₁ K) ⧸ S_C) =
            v • (1 : MvPolynomial σ₂ (MvPolynomial σ₁ K) ⧸ S_C) := by
          change Submodule.Quotient.mk v = Submodule.Quotient.mk (v * 1)
          rw [mul_one]
        rw [hsmul1]
        exact Submodule.smul_mem_smul hv Submodule.mem_top
    have hmem_I : MvPolynomial.map cK l₂[i] * f₀ ∈ I_C ⊔ K_i :=
      (hmk_iff _).mp hf
    rw [hφ_mem] at hmem_I
    have hφ_li : φ (MvPolynomial.map cK l₂[i]) = MvPolynomial.map (algebraMap K A) l₂[i] :=
      RingHom.congr_fun hcomp_map l₂[i]
    rw [map_mul, hφ_li, ← smul_eq_mul] at hmem_I
    exact (hmk_iff f₀).mpr
      ((hφ_mem (l₂.take i) f₀).mpr
        ((isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hreg_i _ hmem_I))
  have hmap_eq : (l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)).map e =
      l₁.map (C : MvPolynomial σ₁ K →+* _) ++ l₂.map (MvPolynomial.map cK) := by
    rw [List.map_append, List.map_map, List.map_map]; congr 1
    · exact List.map_congr_left fun p _ ↦ he_inl p
    · exact List.map_congr_left fun q _ ↦ he_inr q
  have hofList_map_e : ∀ J : List (MvPolynomial (σ₁ ⊕ σ₂) K),
      Ideal.ofList (J.map e) = (Ideal.ofList J).map e.toRingHom := fun J ↦ by
    rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext x; simp
  have hw_orig : IsWeaklyRegular (MvPolynomial (σ₁ ⊕ σ₂) K)
      (l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)) := by
    rw [isWeaklyRegular_iff]
    intro i hi
    have hi' : i < ((l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)).map e).length := by
      simpa using hi
    have hreg_e : IsSMulRegular (MvPolynomial σ₂ (MvPolynomial σ₁ K) ⧸
        Ideal.ofList (((l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)).map e).take i))
        (((l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)).map e)[i]) := by
      have h0 := (isWeaklyRegular_iff _ _).mp (hmap_eq ▸ hw_app) i hi'
      rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h0
    rw [List.map_take.symm, hofList_map_e, List.getElem_map] at hreg_e
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro f hf
    have he_mem : e (f * (l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr))[i]) ∈
        (Ideal.ofList ((l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)).take i)).map
          e.toRingHom :=
      Ideal.mem_map_of_mem e.toRingHom (by simpa [smul_eq_mul, mul_comm] using hf)
    rw [map_mul, mul_comm, ← smul_eq_mul] at he_mem
    have hmem := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hreg_e (e f) he_mem
    obtain ⟨g, hg, heg⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hmem
    rw [← e.injective heg, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hg
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨hw_orig, fun htop ↦ ?_⟩
  have htop_ideal : Ideal.ofList (l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (by
      have h1 : (1 : MvPolynomial (σ₁ ⊕ σ₂) K) ∈
          Ideal.ofList (l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)) • ⊤ :=
        htop ▸ Submodule.mem_top
      rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h1) isUnit_one
  have htop_e : Ideal.ofList ((l₁.map (rename Sum.inl) ++ l₂.map (rename Sum.inr)).map e) = ⊤ := by
    rw [hofList_map_e, htop_ideal, Ideal.map_top]
  rw [hmap_eq, Ideal.ofList_append] at htop_e
  have h1_mem : (1 : MvPolynomial σ₂ A) ∈
      Ideal.ofList (l₂.map (MvPolynomial.map (algebraMap K A))) := by
    have h1 := Ideal.mem_map_of_mem φ (htop_e ▸ Submodule.mem_top :
      (1 : MvPolynomial σ₂ (MvPolynomial σ₁ K)) ∈ _)
    rw [map_one, Ideal.map_sup] at h1
    have hker0 : (Ideal.ofList (l₁.map (C : MvPolynomial σ₁ K →+* _))).map φ = ⊥ :=
      (Ideal.map_eq_bot_iff_le_ker _).mpr (le_of_eq hφ_ker.symm)
    have hmap2 : (Ideal.ofList (l₂.map (MvPolynomial.map cK))).map φ =
        Ideal.ofList (l₂.map (MvPolynomial.map (algebraMap K A))) := by
      rw [hmap_ideal_C, hmap_ideal_A, Ideal.map_map, hcomp_map]
    rw [hker0, bot_sup_eq, hmap2] at h1
    exact h1
  have hA_top : Ideal.ofList (l₂.map (MvPolynomial.map (algebraMap K A))) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one
  have h1_l2 : (1 : MvPolynomial σ₂ K) ∈ Ideal.ofList l₂ := by
    have h1A : (1 : MvPolynomial σ₂ A) ∈
        (Ideal.ofList l₂).map (MvPolynomial.map (algebraMap K A)) := by
      rw [← hmap_ideal_A, hA_top]; exact Submodule.mem_top
    let bA := Module.Free.chooseBasis K A
    have h1_supp : (bA.repr 1).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (by simp)
    obtain ⟨i₀, hi₀⟩ := h1_supp
    have hi₀_ne : bA.repr 1 i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
    let ψ : A →ₗ[K] K := (bA.repr 1 i₀)⁻¹ • bA.coord i₀
    have hψ1 : ψ 1 = 1 := by
      simp [ψ, inv_mul_cancel₀ hi₀_ne]
    have h1_mapped := (mem_map_algebraMap_iff_forall_dual (Ideal.ofList l₂) 1).mp h1A ψ
    have h1_eq : mapCoeff ψ (1 : MvPolynomial σ₂ A) = (1 : MvPolynomial σ₂ K) := by
      ext β
      rw [coeff_mapCoeff, coeff_one, coeff_one]; split_ifs
      · exact hψ1
      · exact map_zero ψ
    exact h1_eq ▸ h1_mapped
  exact hreg₂.top_ne_smul (by
    rw [Ideal.eq_top_of_isUnit_mem _ h1_l2 isUnit_one, Ideal.smul_eq_mul, Ideal.mul_top])

/-- Over a characteristic-zero field `K`, if `g₀` and `h₀` are squarefree polynomials in disjoint
variable sets `σ₁` and `σ₂`, then `Ideal.ofList [rename Sum.inl g₀, rename Sum.inr h₀]` is
radical in `MvPolynomial (σ₁ ⊕ σ₂) K`. -/
theorem isRadical_ofList_disjoint_of_squarefree {σ₁ σ₂ K : Type*} [Field K] [CharZero K]
    {g₀ : MvPolynomial σ₁ K} {h₀ : MvPolynomial σ₂ K}
    (hg₀ : Squarefree g₀) (hh₀ : Squarefree h₀) :
    (Ideal.ofList [rename (R := K) Sum.inl g₀, rename (R := K) Sum.inr h₀]).IsRadical := by
  let A := MvPolynomial σ₁ K ⧸ Ideal.span {g₀}
  let B := MvPolynomial σ₂ K ⧸ Ideal.span {h₀}
  have : IsReduced A := (Ideal.isRadical_iff_quotient_reduced (Ideal.span {g₀})).mp
    (isRadical_iff_span_singleton.mp hg₀.isRadical)
  have : IsReduced B := (Ideal.isRadical_iff_quotient_reduced (Ideal.span {h₀})).mp
    (isRadical_iff_span_singleton.mp hh₀.isRadical)
  have : IsReduced (A ⊗[K] B) := inferInstance
  let eTensor : MvPolynomial (σ₁ ⊕ σ₂) K ≃ₐ[K] MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K :=
    (MvPolynomial.sumAlgEquiv K σ₁ σ₂).trans
      (((MvPolynomial.algebraTensorAlgEquiv (σ := σ₁) K
        (MvPolynomial σ₂ K)).restrictScalars K).symm.trans
        (Algebra.TensorProduct.comm K (MvPolynomial σ₂ K) (MvPolynomial σ₁ K)))
  have he_inl : eTensor (rename Sum.inl g₀) = g₀ ⊗ₜ[K] 1 := by
    have h1 : (MvPolynomial.sumAlgEquiv K σ₁ σ₂) (rename Sum.inl g₀) =
        MvPolynomial.map (C : K →+* MvPolynomial σ₂ K) g₀ :=
      AlgHom.congr_fun (sumAlgEquiv_comp_rename_inl K σ₁ σ₂) g₀
    have h2 :
        ((MvPolynomial.algebraTensorAlgEquiv (σ := σ₁) K (MvPolynomial σ₂ K)).restrictScalars K)
          (1 ⊗ₜ[K] g₀) = MvPolynomial.map (C : K →+* MvPolynomial σ₂ K) g₀ := by
      simp [algebraTensorAlgEquiv_tmul, algebraMap_eq]
    have h3 :
        ((MvPolynomial.algebraTensorAlgEquiv (σ := σ₁) K
          (MvPolynomial σ₂ K)).restrictScalars K).symm
          (MvPolynomial.map (C : K →+* MvPolynomial σ₂ K) g₀) =
        1 ⊗ₜ[K] g₀ := (AlgEquiv.symm_apply_eq _).mpr h2.symm
    change (Algebra.TensorProduct.comm K (MvPolynomial σ₂ K) (MvPolynomial σ₁ K))
      (((MvPolynomial.algebraTensorAlgEquiv (σ := σ₁) K (MvPolynomial σ₂ K)).restrictScalars K).symm
        ((MvPolynomial.sumAlgEquiv K σ₁ σ₂) (rename Sum.inl g₀))) = g₀ ⊗ₜ[K] 1
    rw [h1, h3, Algebra.TensorProduct.comm_tmul]
  have he_inr : eTensor (rename Sum.inr h₀) = 1 ⊗ₜ[K] h₀ := by
    have h1 : (MvPolynomial.sumAlgEquiv K σ₁ σ₂) (rename Sum.inr h₀) = C h₀ :=
      AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr K σ₁ σ₂) h₀
    have h2 :
        ((MvPolynomial.algebraTensorAlgEquiv (σ := σ₁) K (MvPolynomial σ₂ K)).restrictScalars K)
          (h₀ ⊗ₜ[K] 1) = C h₀ := by
      rw [AlgEquiv.restrictScalars_apply, algebraTensorAlgEquiv_tmul, map_one,
        Algebra.smul_def, mul_one]
      rfl
    have h3 :
        ((MvPolynomial.algebraTensorAlgEquiv (σ := σ₁) K
          (MvPolynomial σ₂ K)).restrictScalars K).symm
          (C h₀) = h₀ ⊗ₜ[K] 1 := (AlgEquiv.symm_apply_eq _).mpr h2.symm
    change (Algebra.TensorProduct.comm K (MvPolynomial σ₂ K) (MvPolynomial σ₁ K))
      (((MvPolynomial.algebraTensorAlgEquiv (σ := σ₁) K (MvPolynomial σ₂ K)).restrictScalars K).symm
        ((MvPolynomial.sumAlgEquiv K σ₁ σ₂) (rename Sum.inr h₀))) =
      (1 : MvPolynomial σ₁ K) ⊗ₜ[K] h₀
    rw [h1, h3]
    rfl
  let J := Ideal.ofList [rename (R := K) Sum.inl g₀, rename (R := K) Sum.inr h₀]
  let J' : Ideal (MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K) :=
    (Ideal.span {g₀}).map
        (Algebra.TensorProduct.includeLeft :
          MvPolynomial σ₁ K →ₐ[K] MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K) ⊔
      (Ideal.span {h₀}).map
        (Algebra.TensorProduct.includeRight :
          MvPolynomial σ₂ K →ₐ[K] MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K)
  have hJ_map : J.map eTensor.toRingHom = J' := by
    change (Ideal.span _).map eTensor.toRingHom = J'
    rw [Ideal.map_span]
    have hL : (Ideal.span {g₀}).map
        (Algebra.TensorProduct.includeLeft :
          MvPolynomial σ₁ K →ₐ[K] MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K) =
        Ideal.span {g₀ ⊗ₜ[K] (1 : MvPolynomial σ₂ K)} := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    have hR : (Ideal.span {h₀}).map
        (Algebra.TensorProduct.includeRight :
          MvPolynomial σ₂ K →ₐ[K] MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K) =
        Ideal.span {(1 : MvPolynomial σ₁ K) ⊗ₜ[K] h₀} := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    have hJ'_eq : J' = Ideal.span {g₀ ⊗ₜ[K] (1 : MvPolynomial σ₂ K),
        (1 : MvPolynomial σ₁ K) ⊗ₜ[K] h₀} := by
      dsimp only [J']
      rw [hL, hR]
      refine le_antisymm (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_))
        (Ideal.span_le.mpr ?_)
      · rintro _ rfl; exact Ideal.subset_span (Or.inl rfl)
      · rintro _ rfl; exact Ideal.subset_span (Or.inr rfl)
      · rintro _ (rfl | rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
        · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    rw [hJ'_eq]
    congr 1
    ext u
    simp [he_inl, he_inr, eq_comm]
  let πAB : (MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K) →ₐ[K] (A ⊗[K] B) :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (Ideal.span {g₀}))
      (Ideal.Quotient.mkₐ K (Ideal.span {h₀}))
  have hJ'_le : J' ≤ RingHom.ker πAB.toRingHom := by
    have hg₀0 : Ideal.Quotient.mkₐ K (Ideal.span {g₀}) g₀ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g₀))
    have hh₀0 : Ideal.Quotient.mkₐ K (Ideal.span {h₀}) h₀ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h₀))
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
    · rw [Ideal.span_singleton_le_iff_mem]
      simp [πAB, hg₀0]
    · rw [Ideal.span_singleton_le_iff_mem]
      simp [πAB, hh₀0]
  let πQuot : ((MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K) ⧸ J') →+* (A ⊗[K] B) :=
    Ideal.Quotient.lift J' πAB.toRingHom hJ'_le
  obtain ⟨sA, hsA⟩ := ((Ideal.span {g₀}).restrictScalars K).mkQ
    |>.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  obtain ⟨sB, hsB⟩ := ((Ideal.span {h₀}).restrictScalars K).mkQ
    |>.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  let secAB : (A ⊗[K] B) →ₗ[K] (MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K) :=
    TensorProduct.map sA sB
  have hsec_sub : ∀ u : MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K,
      u - secAB (πAB u) ∈ J' := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul r s₀ =>
      have hr_mem : r - sA (Ideal.Quotient.mk (Ideal.span {g₀}) r) ∈ Ideal.span {g₀} := by
        have h0 : ((Ideal.span {g₀}).restrictScalars K).mkQ
            (sA (Ideal.Quotient.mk (Ideal.span {g₀}) r)) =
            ((Ideal.span {g₀}).restrictScalars K).mkQ r :=
          LinearMap.congr_fun hsA (Ideal.Quotient.mk (Ideal.span {g₀}) r)
        exact Ideal.Quotient.eq.mp h0.symm
      have hs_mem : s₀ - sB (Ideal.Quotient.mk (Ideal.span {h₀}) s₀) ∈ Ideal.span {h₀} := by
        have h0 : ((Ideal.span {h₀}).restrictScalars K).mkQ
            (sB (Ideal.Quotient.mk (Ideal.span {h₀}) s₀)) =
            ((Ideal.span {h₀}).restrictScalars K).mkQ s₀ :=
          LinearMap.congr_fun hsB (Ideal.Quotient.mk (Ideal.span {h₀}) s₀)
        exact Ideal.Quotient.eq.mp h0.symm
      have hdecomp : r ⊗ₜ[K] s₀ - secAB (πAB (r ⊗ₜ[K] s₀)) =
          (r - sA (Ideal.Quotient.mk (Ideal.span {g₀}) r)) ⊗ₜ[K] s₀ +
            sA (Ideal.Quotient.mk (Ideal.span {g₀}) r) ⊗ₜ[K]
              (s₀ - sB (Ideal.Quotient.mk (Ideal.span {h₀}) s₀)) := by
        simp only [secAB, πAB, Algebra.TensorProduct.map_tmul,
          TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      rw [hdecomp]
      refine J'.add_mem (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
      · have h1 := Ideal.mul_mem_right ((1 : MvPolynomial σ₁ K) ⊗ₜ[K] s₀) _
          (Ideal.mem_map_of_mem
            (Algebra.TensorProduct.includeLeft :
              MvPolynomial σ₁ K →ₐ[K] MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K)
            hr_mem)
        simpa [Algebra.TensorProduct.tmul_mul_tmul] using h1
      · have h2 := Ideal.mul_mem_left _
          (sA (Ideal.Quotient.mk (Ideal.span {g₀}) r) ⊗ₜ[K] (1 : MvPolynomial σ₂ K))
          (Ideal.mem_map_of_mem
            (Algebra.TensorProduct.includeRight :
              MvPolynomial σ₂ K →ₐ[K] MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K)
            hs_mem)
        simpa [Algebra.TensorProduct.tmul_mul_tmul] using h2
    | add u₁ u₂ hu₁ hu₂ =>
      have hlin : (u₁ + u₂) - secAB (πAB (u₁ + u₂)) =
          (u₁ - secAB (πAB u₁)) + (u₂ - secAB (πAB u₂)) := by
        rw [map_add, map_add]; abel
      rw [hlin]
      exact J'.add_mem hu₁ hu₂
  have hπQuot_inj : Function.Injective πQuot := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro q hq
    refine Quotient.inductionOn' q (fun u hq ↦ ?_) hq
    rw [RingHom.mem_ker] at hq
    have h0 : secAB (πAB u) = 0 := by
      have : πAB u = 0 := hq
      rw [this, map_zero]
    have huJ' : u ∈ J' := by
      have h := hsec_sub u
      rwa [h0, sub_zero] at h
    exact (Submodule.mem_bot K).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr huJ')
  let eJ : (MvPolynomial (σ₁ ⊕ σ₂) K ⧸ J) ≃+*
      ((MvPolynomial σ₁ K ⊗[K] MvPolynomial σ₂ K) ⧸ J') :=
    Ideal.quotientEquiv J J' eTensor.toRingEquiv hJ_map.symm
  let fInj : (MvPolynomial (σ₁ ⊕ σ₂) K ⧸ J) →+* (A ⊗[K] B) :=
    πQuot.comp eJ.toRingHom
  have hredJ : IsReduced (MvPolynomial (σ₁ ⊕ σ₂) K ⧸ J) :=
    isReduced_of_injective fInj (hπQuot_inj.comp eJ.injective)
  exact (Ideal.isRadical_iff_quotient_reduced J).mpr hredJ

end DisjointProducts

end Papers.arxiv_2610_18346
