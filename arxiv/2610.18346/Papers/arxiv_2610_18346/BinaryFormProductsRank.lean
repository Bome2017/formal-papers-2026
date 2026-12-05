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

public import Papers.arxiv_2610_18346.BinaryDivisibility
public import Papers.arxiv_2610_18346.BinaryFormsAndProducts

import PaperLib.RingTheory.Regular.Permutability
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Waring Rank of Binary–Monomial Products and Binary Form Products

Sections 4.2 and 5 of Bhat–Carlini–Masuti–Sebastian (`arXiv:2610.18346v1`), proved unconditionally
under standard Lean axioms:

1. **Waring rank of a binary form times a monomial (`\label{EQ:rkFormula}`)**:
   for `m ≥ 0` (i.e. `n = m + 2 ≥ 2`), a nonzero homogeneous binary form `F₁` of degree `d ≥ 1`,
   and a monomial `∏ j : Fin (m + 1), X j ^ a j` in `m + 1` disjoint variables with
   `1 ≤ a 0 ≤ a 1 ≤ ... ≤ a m`, the Waring rank of `F = disjointProdFin F₁ (∏ j, X j ^ a j)` is
   `waringRank F₁ d * max (a 0 + 1) (d + 2 - waringRank F₁ d) * ∏ j : Fin m, (a j.succ + 1)`
   (`waringRank_binary_mul_monomial`), together with a sharpness witness showing that the formula
   fails when `a 0 = 0` (`waringRank_sharpness_a2_eq_zero`).
2. **Waring rank of a product of two binary forms (`\label{Thm:ProductBinary}`)**:
   for nonzero homogeneous binary forms `F₁, F₂` of degrees `d₁, d₂ ≥ 1` in disjoint variables,
   `waringRank (disjointProd F₁ F₂) (d₁ + d₂)` equals
   `waringRank F₁ d₁ * waringRank F₂ d₂ *`
   `max (d₁ + 2 - waringRank F₁ d₁) (d₂ + 2 - waringRank F₂ d₂)`
   (`waringRank_disjointProd_binary`, `waringRank_disjointProdFin_binary`).

## Main declarations

* `Papers.«arxiv-2610.18346».apolarAnnihilator_prod_X_pow`,
  `Papers.«arxiv-2610.18346».waringRank_binary_mul_monomial`,
  `Papers.«arxiv-2610.18346».waringRank_sharpness_a2_eq_zero`.
* `Papers.«arxiv-2610.18346».waringRank_disjointProd_binary`,
  `Papers.«arxiv-2610.18346».waringRank_disjointProdFin_binary`.

## Source correspondence

* `main.tex` (`arXiv:2610.18346v1`), Sections 4.2 and 5:
  * `\label{EQ:rkFormula}` (lines 452–484): `waringRank_binary_mul_monomial`,
    `waringRank_sharpness_a2_eq_zero`.
  * `\label{Thm:ProductBinary}` (lines 579–656): `waringRank_disjointProd_binary`,
    `waringRank_disjointProdFin_binary`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18346

open Finset MvPolynomial RingTheory.Sequence

attribute [local instance] MvPolynomial.gradedAlgebra

section MonomialAnnihilator

private lemma apolarAnnihilator_X_pow_finOne {K : Type*} [Field K] [CharZero K] (a : ℕ) :
    apolarAnnihilator ((X 0 : MvPolynomial (Fin 1) K) ^ a) =
      Ideal.ofList [X 0 ^ (a + 1)] := by
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [mem_apolarAnnihilator_iff] at hp
    have hdvd : (X 0 : MvPolynomial (Fin 1) K) ^ (a + 1) ∣ p := by
      refine ⟨∑ i ∈ Finset.filter (fun i ↦ a + 1 ≤ i) (Finset.range (p.totalDegree + 1)),
        C (p.coeff (Finsupp.single 0 i)) * X 0 ^ (i - (a + 1)), ?_⟩
      ext e
      have he_eq : e = Finsupp.single 0 (e 0) :=
        Finsupp.ext fun j ↦ by fin_cases j; simp
      by_cases hea : a + 1 ≤ e 0
      · by_cases hce : p.coeff e = 0
        · rw [hce, Finset.mul_sum, coeff_sum]
          symm
          refine Finset.sum_eq_zero
            (s := Finset.filter (fun i ↦ a + 1 ≤ i) (Finset.range (p.totalDegree + 1)))
            (f := fun i ↦ ((X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ (a + 1) *
              (C (p.coeff (Finsupp.single 0 i)) * X 0 ^ (i - (a + 1)))).coeff e)
            fun i hi ↦ ?_
          have hi_ge : a + 1 ≤ i := (Finset.mem_filter.mp hi).2
          rw [← mul_assoc, mul_comm (X 0 ^ (a + 1)), mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hi_ge, X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
          split_ifs with h1
          · rw [h1, hce, mul_one]
          · rfl
        · have hle_tot : e 0 ≤ p.totalDegree := by
            have h1 := le_totalDegree (mem_support_iff.mpr hce)
            simpa [Finsupp.sum_fintype] using h1
          rw [Finset.mul_sum, coeff_sum]
          rw [Finset.sum_eq_single (e 0)]
          · rw [← mul_assoc, mul_comm (X 0 ^ (a + 1)), mul_assoc, ← pow_add,
              Nat.add_sub_cancel' hea, X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
            split_ifs with h
            · rw [← he_eq, mul_one]
            · exact absurd he_eq.symm h
          · intro i hi hne
            have hi_ge : a + 1 ≤ i := (Finset.mem_filter.mp hi).2
            rw [← mul_assoc, mul_comm (X 0 ^ (a + 1)), mul_assoc, ← pow_add,
              X_pow_eq_monomial, C_mul_monomial, coeff_monomial, ite_eq_right]
            intro h1; have h0 := congrArg (· 0) h1; simp only [Finsupp.single_eq_same] at h0
            rw [Nat.add_sub_cancel' hi_ge] at h0; exact hne h0
          · intro hnot
            exfalso; apply hnot
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hea⟩
      · have hce0 : p.coeff e = 0 := by
          have hc0 : AddMonoidAlgebra.coeff (diffOp p (X 0 ^ a))
              (Finsupp.single (0 : Fin 1) (a - e 0)) = 0 := by rw [hp]; rfl
          conv_lhs at hc0 => rw [p.as_sum]
          rw [map_sum, LinearMap.sum_apply, coeff_sum] at hc0
          rw [Finset.sum_eq_single e] at hc0
          · rw [monomial_eq, map_mul, diffOp_C, mul_apply_eq_comp, LinearMap.smul_apply,
              one_apply_eq_self, coeff_smul, Finsupp.prod_fintype, Fin.prod_univ_one,
              X_pow_eq_monomial, diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply,
              X_pow_eq_monomial (e := a), hasseDeriv_monomial, coeff_smul, coeff_smul,
              coeff_monomial, Finsupp.prod_fintype _ _
                (fun j : Fin 1 ↦ Nat.choose_zero_right ((Finsupp.single (0 : Fin 1) a) j)),
              Fin.prod_univ_one, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul,
              nsmul_eq_mul] at hc0
            · have hsub_eq : Finsupp.single (0 : Fin 1) a - Finsupp.single 0 (e 0) =
                  Finsupp.single 0 (a - e 0) :=
                Finsupp.ext fun j ↦ by fin_cases j; simp
              simp only [hsub_eq, ↓reduceIte, multiFactorial_single, Finsupp.single_eq_same] at hc0
              have hch_ne : ((a.choose (e 0) : ℕ) : K) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
              have hfac_ne : (((e 0).factorial : ℕ) : K) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
              exact (mul_eq_zero.mp hc0).resolve_right
                (mul_ne_zero one_ne_zero (mul_ne_zero hfac_ne (mul_ne_zero hch_ne one_ne_zero)))
            · intro i; simp
          · intro m _ hne
            have hm0_ne : m 0 ≠ e 0 := fun h0 ↦ hne (Finsupp.ext fun j ↦ by fin_cases j; exact h0)
            have he_le : e 0 ≤ a := by omega
            rw [monomial_eq, map_mul, diffOp_C, mul_apply_eq_comp, LinearMap.smul_apply,
              one_apply_eq_self, coeff_smul, Finsupp.prod_fintype, Fin.prod_univ_one,
              X_pow_eq_monomial, diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply,
              X_pow_eq_monomial (e := a), hasseDeriv_monomial, coeff_smul, coeff_smul,
              coeff_monomial]
            · split_ifs with hsub
              · by_cases hma : m 0 ≤ a
                · have h0 := congrArg (· 0) hsub
                  simp at h0; omega
                · simp [Finsupp.prod_fintype _ _
                      (fun j : Fin 1 ↦ Nat.choose_zero_right ((Finsupp.single (0 : Fin 1) a) j)),
                    Nat.choose_eq_zero_of_lt (by omega : a < m 0)]
              · simp
            · intro i; simp
          · intro hnot
            rw [notMem_support_iff.mp hnot, map_zero, map_zero, LinearMap.zero_apply]
            rfl
        rw [hce0, Finset.mul_sum, coeff_sum]
        symm
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_ge : a + 1 ≤ i := (Finset.mem_filter.mp hi).2
        rw [← mul_assoc, mul_comm (X 0 ^ (a + 1)), mul_assoc, ← pow_add,
          X_pow_eq_monomial, C_mul_monomial, coeff_monomial, ite_eq_right]
        intro h1; have h0 := congrArg (· 0) h1; simp at h0; omega
    obtain ⟨q, rfl⟩ := hdvd
    rw [Ideal.ofList]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span (by simp))
  · rintro _ hx
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rw [SetLike.mem_coe, mem_apolarAnnihilator_iff, X_pow_eq_monomial, X_pow_eq_monomial,
      diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply, hasseDeriv_monomial,
      Finsupp.prod_single_index (by simp), Finsupp.single_eq_same,
      Nat.choose_eq_zero_of_lt (by omega : a < a + 1)]
    simp

private lemma apolarAnnihilator_rename_equiv {σ₁ σ₂ K : Type*} [Field K]
    (e : σ₁ ≃ σ₂) (G : MvPolynomial σ₁ K) :
    apolarAnnihilator (rename e G) = (apolarAnnihilator G).map (rename e) := by
  ext p; constructor
  · intro hp
    have hdiff : ∀ (p₀ : MvPolynomial σ₂ K) (G₀ : MvPolynomial σ₁ K),
        diffOp (rename e.symm p₀) G₀ = rename e.symm (diffOp p₀ (rename e G₀)) := by
      intro p₀
      induction p₀ using MvPolynomial.induction_on with
      | C c => intro G₀; simp
      | add x y hx hy =>
        intro G₀
        rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hx, hy, map_add]
      | mul_X x i hx =>
        intro G₀
        have hcomp : rename e.symm (rename e G₀) = G₀ := by
          rw [rename_rename, Equiv.symm_comp_self, rename_id]; rfl
        rw [map_mul, rename_X, diffOp_mul, diffOp_mul, mul_apply_eq_comp,
          mul_apply_eq_comp, diffOp_X, diffOp_X, Derivation.coeFn_coe, Derivation.coeFn_coe]
        conv_lhs => rw [← hcomp]
        rw [pderiv_rename e.symm.injective i (rename e G₀), hx,
          rename_rename, Equiv.self_comp_symm, rename_id]
        rfl
    have hp' : rename e.symm p ∈ apolarAnnihilator G := by
      rw [mem_apolarAnnihilator_iff] at hp ⊢
      ext β
      have h0 : AddMonoidAlgebra.coeff (diffOp p (rename e G))
          (Finsupp.mapDomain e β) = 0 := by
        rw [hp]; rfl
      have hcoeff_eq : ((rename e.symm) ((diffOp p) ((rename e) G))).coeff β =
          ((diffOp p) ((rename e) G)).coeff (Finsupp.mapDomain e β) := by
        have h1 := coeff_rename_mapDomain e.symm e.symm.injective
          ((diffOp p) ((rename e) G)) (Finsupp.mapDomain e β)
        rwa [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id] at h1
      rw [hdiff, hcoeff_eq]
      exact h0
    have hmem := Ideal.mem_map_of_mem (rename (R := K) e) hp'
    rwa [rename_rename, Equiv.self_comp_symm, rename_id] at hmem
  · intro hp
    obtain ⟨q, hq, rfl⟩ := (Ideal.mem_map_iff_of_surjective (rename e)
      (rename_surjective e e.surjective)).mp hp
    have hdiff : ∀ (q₀ : MvPolynomial σ₁ K) (G₀ : MvPolynomial σ₁ K),
        diffOp (rename e q₀) (rename e G₀) = rename e (diffOp q₀ G₀) := by
      intro q₀
      induction q₀ using MvPolynomial.induction_on with
      | C c => intro G₀; simp
      | add x y hx hy =>
        intro G₀
        rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hx, hy, map_add]
      | mul_X x i hx =>
        intro G₀
        rw [map_mul, rename_X, diffOp_mul, diffOp_mul, mul_apply_eq_comp,
          mul_apply_eq_comp, diffOp_X, diffOp_X, Derivation.coeFn_coe, Derivation.coeFn_coe,
          pderiv_rename e.injective i G₀, hx]
    rw [mem_apolarAnnihilator_iff] at hq ⊢
    rw [hdiff, hq, map_zero]

/-- Over a characteristic-zero field `K`, the apolar annihilator of a monomial `∏ j, X j ^ a j`
in `K[X_0, ..., X_{m-1}]` is `(X_0^{a_0 + 1}, ..., X_{m-1}^{a_{m-1} + 1})`. -/
theorem apolarAnnihilator_prod_X_pow {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (a : Fin m → ℕ) :
    apolarAnnihilator (∏ j : Fin m, (X j : MvPolynomial (Fin m) K) ^ a j) =
      Ideal.ofList (List.ofFn fun j : Fin m ↦ (X j : MvPolynomial (Fin m) K) ^ (a j + 1)) := by
  induction m with
  | zero =>
    ext p; simp only [Finset.univ_eq_empty, Finset.prod_empty, List.ofFn_zero, Ideal.ofList,
      List.not_mem_nil, Set.ofPred_false, Ideal.span_empty, Submodule.mem_bot,
      mem_apolarAnnihilator_iff]
    constructor
    · intro hp
      have hpC : p = C (p.coeff 0) := by
        ext e
        have he0 : e = 0 := Finsupp.ext fun j ↦ j.elim0
        subst he0; simp
      have h0 := congrArg (fun q : MvPolynomial (Fin 0) K ↦ q.coeff 0) hp
      rw [hpC] at h0
      simp only [diffOp_C, LinearMap.smul_apply, coeff_smul, smul_eq_mul] at h0
      have hp0 : p.coeff 0 = 0 := by simpa using h0
      rw [hpC, hp0, map_zero]
    · rintro rfl; simp
  | succ m ih =>
    let e : (Fin 1 ⊕ Fin m) ≃ Fin (m + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
    have he0 : e (Sum.inl 0) = 0 := rfl
    have he_succ : ∀ j : Fin m, e (Sum.inr j) = j.succ := fun j ↦ Fin.ext (by
      simp [e, finSumFinEquiv])
    have hprod : (∏ j : Fin (m + 1), (X j : MvPolynomial (Fin (m + 1)) K) ^ a j) =
        rename e (disjointProd ((X 0 : MvPolynomial (Fin 1) K) ^ a 0)
          (∏ j : Fin m, (X j : MvPolynomial (Fin m) K) ^ a j.succ)) := by
      rw [Fin.prod_univ_succ, disjointProd_def, map_mul, rename_rename, rename_rename, map_pow,
        rename_X, Function.comp_apply, he0]
      congr 1
      simp only [map_prod, map_pow, rename_X, Function.comp_apply, he_succ]
    have hmap_ofList : ∀ {σ₁ σ₂ : Type} (L : List (MvPolynomial σ₁ K))
        (f : σ₁ → σ₂),
        (Ideal.ofList L).map (rename (R := K) f) =
          Ideal.ofList (L.map (rename (R := K) f)) := fun L f ↦ by
      have hset : {r | r ∈ L.map (rename (R := K) f)} =
          (rename (R := K) f) '' {r | r ∈ L} := by
        ext x; simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image, eq_comm]
      rw [Ideal.ofList, Ideal.ofList, hset, Ideal.map_span]
    rw [hprod, apolarAnnihilator_rename_equiv, apolarAnnihilator_disjointProd,
      apolarAnnihilator_X_pow_finOne, ih (fun j : Fin m ↦ a j.succ), Ideal.map_sup,
      hmap_ofList, hmap_ofList, hmap_ofList, hmap_ofList, List.map_map, List.map_map,
      ← Ideal.ofList_append, List.map_cons, List.map_nil, List.map_ofFn,
      Function.comp_apply, rename_rename, map_pow, rename_X, Function.comp_apply, he0,
      List.ofFn_succ, List.singleton_append]
    congr 2
    simp only [Function.comp_def, rename_rename, map_pow, rename_X, he_succ]

end MonomialAnnihilator

section BinaryMulMonomial

private lemma isRegular_and_ideal_sort_gen {K : Type*} [Field K] {n : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {d : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f)) :
    IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn (f ∘ Tuple.sort d)) ∧
      Ideal.ofList (List.ofFn f) = Ideal.ofList (List.ofFn (f ∘ Tuple.sort d)) := by
  let σ := Tuple.sort d
  have hperm : (List.ofFn f).Perm (List.ofFn (f ∘ σ)) := by
    have hfin : (List.finRange (n + 1)).Perm ((List.finRange (n + 1)).map σ) :=
      (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
        ((List.nodup_finRange _).map σ.injective)).mpr fun i ↦ by
          simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
          exact ⟨σ.symm i, σ.apply_symm_apply i⟩
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    simpa [List.map_map, Function.comp_def] using hfin.map f
  have hpos := pos_deg_of_isRegular_mvPolynomial hreg hf
  exact ⟨hreg.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K) hperm fun r hr ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d i, (hpos i).2, hf i⟩,
    Ideal.ofList_eq_of_perm hperm⟩

private lemma isHomogeneous_rename_inj_gen {σ₁ σ₂ R : Type*} [CommSemiring R]
    {f : σ₁ → σ₂} (hf : Function.Injective f) {p : MvPolynomial σ₁ R} {d : ℕ}
    (hp : p.IsHomogeneous d) : (rename f p).IsHomogeneous d := by
  intro s hs; by_contra hd; apply hs
  rw [coeff_rename_eq_zero]; intro m hm; subst hm
  rw [coeff_rename_mapDomain f hf] at hs
  have h1 := hp hs; simp only [Finsupp.weight_apply, smul_eq_mul] at hd h1
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)] at hd
  exact False.elim (hd h1)

private lemma not_squarefree_rename_inj {n₁ n₂ : ℕ} {K : Type*} [Field K]
    {f : Fin (n₁ + 1) → Fin (n₂ + 1)} (hf : Function.Injective f)
    {p : MvPolynomial (Fin (n₁ + 1)) K} {d : ℕ}
    (hp : p.IsHomogeneous d) (hnsq : ¬ Squarefree p) :
    ¬ Squarefree (rename (R := K) f p) := by
  obtain ⟨c, ℓ, q, hℓ, hdeg, hp_eq⟩ :=
    (not_squarefree_iff_exists_isHomogeneous_sq_mul hp).mp hnsq
  rw [not_squarefree_iff_exists_isHomogeneous_sq_mul (isHomogeneous_rename_inj_gen hf hp)]
  refine ⟨c, rename f ℓ, rename f q, isHomogeneous_rename_inj_gen hf hℓ, hdeg, ?_⟩
  rw [hp_eq, map_mul, map_pow]

private lemma squarefree_rename_inj {σ₁ σ₂ K : Type*} [Field K]
    {f : σ₁ → σ₂} (hf : Function.Injective f) {p : MvPolynomial σ₁ K}
    (hp : Squarefree p) : Squarefree (rename (R := K) f p) := by
  classical
  have hp_ne : p ≠ 0 := fun h0 ↦ by subst h0; exact not_isUnit_zero (hp 0 ⟨0, by simp⟩)
  let P := fun s : σ₂ ↦ s ∈ Set.range f
  let eSplit : σ₂ ≃ ({s : σ₂ // ¬ P s} ⊕ {s : σ₂ // P s}) :=
    (Equiv.sumCompl P).symm.trans (Equiv.sumComm _ _)
  let Ψ : MvPolynomial σ₂ K ≃ₐ[K]
      MvPolynomial {s : σ₂ // ¬ P s} (MvPolynomial {s : σ₂ // P s} K) :=
    (renameEquiv K eSplit).trans (MvPolynomial.sumAlgEquiv K _ _)
  let eRange : σ₁ ≃ {s : σ₂ // P s} := Equiv.ofInjective f hf
  have hΨ_rename : ∀ q₀ : MvPolynomial σ₁ K,
      Ψ (rename f q₀) = C (rename eRange q₀) := fun q₀ ↦ by
    induction q₀ using MvPolynomial.induction_on with
    | C c => simp [Ψ]
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha =>
      have hsp : eSplit (f i) = Sum.inr (eRange i) := by
        apply eSplit.symm.injective
        simp [eSplit, eRange, P]
      have h1 : (renameEquiv K eSplit) (rename f (X i)) =
          rename (Sum.inr : {s : σ₂ // P s} → _) (X (eRange i)) := by
        simp [renameEquiv_apply, rename_X, hsp]
      have hX : Ψ (rename f (X i)) = C (X (eRange i)) := by
        change (MvPolynomial.sumAlgEquiv K _ _) ((renameEquiv K eSplit) (rename f (X i))) = _
        rw [h1]
        exact AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr K _ _) (X (eRange i))
      rw [map_mul, map_mul, ha, hX, map_mul, rename_X]
      exact (map_mul (C : MvPolynomial { s // P s } K →+*
        MvPolynomial { s // ¬P s } (MvPolynomial { s // P s } K))
        (rename eRange a) (X (eRange i))).symm
  intro q ⟨u, hu⟩
  have hΨ_eq : C (rename eRange p) = Ψ q * Ψ q * Ψ u := by
    rw [← hΨ_rename, hu, map_mul, map_mul]
  have hp_range_ne : rename eRange p ≠ 0 :=
    (rename_injective eRange eRange.injective).ne hp_ne
  have hq_dvd : Ψ q ∣ C (rename eRange p) := ⟨Ψ q * Ψ u, by rw [hΨ_eq]; ring⟩
  obtain ⟨q₁, -, hΨq_C⟩ :=
    (MvPolynomial.dvd_C_iff_exists (σ := {s : σ₂ // ¬ P s})
      (R := MvPolynomial {s : σ₂ // P s} K) hp_range_ne).mp hq_dvd
  let q₀ : MvPolynomial σ₁ K := rename eRange.symm q₁
  have hq_eq : q = rename f q₀ := by
    apply Ψ.injective
    rw [hΨq_C, hΨ_rename]
    dsimp only [q₀]
    rw [rename_rename, Equiv.self_comp_symm, rename_id]; rfl
  have hu_dvd : Ψ u ∣ C (rename eRange p) := ⟨Ψ q * Ψ q, by rw [hΨ_eq]; ring⟩
  obtain ⟨u₁, -, hΨu_C⟩ :=
    (MvPolynomial.dvd_C_iff_exists (σ := {s : σ₂ // ¬ P s})
      (R := MvPolynomial {s : σ₂ // P s} K) hp_range_ne).mp hu_dvd
  let u₀ : MvPolynomial σ₁ K := rename eRange.symm u₁
  have hu_eq : u = rename f u₀ := by
    apply Ψ.injective
    rw [hΨu_C, hΨ_rename]
    dsimp only [u₀]
    rw [rename_rename, Equiv.self_comp_symm, rename_id]; rfl
  have hp_dvd : p = q₀ * q₀ * u₀ := rename_injective f hf (by
    rw [hu, hq_eq, hu_eq, map_mul, map_mul])
  rw [hq_eq]
  exact (hp q₀ ⟨u₀, hp_dvd⟩).map (rename (R := K) f)

/-- A list of pure variable powers `X_j ^ b_j` with `b_j ≥ 1` forms a regular sequence in
`MvPolynomial (Fin r) K`. -/
lemma isRegular_list_X_pow {K : Type*} [Field K] {r : ℕ} (b : Fin r → ℕ)
    (hb : ∀ j, 1 ≤ b j) :
    IsRegular (MvPolynomial (Fin r) K)
      (List.ofFn fun j : Fin r ↦ (X j : MvPolynomial (Fin r) K) ^ b j) := by
  let L : List (MvPolynomial (Fin r) K) :=
    List.ofFn fun j : Fin r ↦ (X j : MvPolynomial (Fin r) K) ^ b j
  refine (isRegular_iff_isWeaklyRegular_of_gradedRing (homogeneousSubmodule (Fin r) K)
    fun p hp ↦ ?_).mpr ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨b j, hb j, isHomogeneous_X_pow j (b j)⟩
  · rw [isWeaklyRegular_iff]
    intro i hi
    have hi_r : i < r := by simpa [L] using hi
    have hget : L[i] = (X (⟨i, hi_r⟩ : Fin r) : MvPolynomial (Fin r) K) ^ b ⟨i, hi_r⟩ := by
      simp [L]
    rw [hget, isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro f hf
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at hf ⊢
    let S : Set (Fin r →₀ ℕ) := {s | ∃ (u : Fin r) (_ : u.1 < i), s = Finsupp.single u (b u)}
    have htake_eq : Ideal.ofList (L.take i) =
        Ideal.span ((fun s : Fin r →₀ ℕ ↦ monomial s (1 : K)) '' S) := by
      rw [Ideal.ofList]
      congr 1; ext p; constructor
      · intro hp
        rw [Set.mem_ofPred_eq, List.mem_take_iff_getElem] at hp
        obtain ⟨k, hk_lt, rfl⟩ := hp
        have hk_i : k < i := lt_of_lt_of_le hk_lt (by simp)
        have hk_r : k < r := lt_trans hk_i hi_r
        refine ⟨Finsupp.single ⟨k, hk_r⟩ (b ⟨k, hk_r⟩), ⟨⟨k, hk_r⟩, hk_i, rfl⟩, ?_⟩
        simp [L, X_pow_eq_monomial]
      · rintro ⟨s, ⟨u, hu_lt, rfl⟩, rfl⟩
        rw [Set.mem_ofPred_eq, List.mem_take_iff_getElem]
        refine ⟨u.1, ?_, ?_⟩
        · simp [L]; omega
        · simp [L, X_pow_eq_monomial]
    rw [htake_eq, mem_ideal_span_monomial_image] at hf ⊢
    intro m hm
    have hsupp : m + Finsupp.single (⟨i, hi_r⟩ : Fin r) (b ⟨i, hi_r⟩) ∈
        ((X (⟨i, hi_r⟩ : Fin r) : MvPolynomial (Fin r) K) ^ b ⟨i, hi_r⟩ * f).support := by
      rw [mem_support_iff, X_pow_eq_monomial, add_comm, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hm
    obtain ⟨s, ⟨u, hu_lt, rfl⟩, hs_le⟩ := hf _ hsupp
    refine ⟨Finsupp.single u (b u), ⟨u, hu_lt, rfl⟩, ?_⟩
    rw [Finsupp.single_le_iff] at hs_le ⊢
    have hne : (⟨i, hi_r⟩ : Fin r) ≠ u := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp at hval; omega
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hs_le
    split_ifs at hs_le with heq
    · exact absurd heq hne
    · simpa using hs_le

private lemma isRegular_rename_equiv {σ₁ σ₂ K : Type*} [Field K] (e : σ₁ ≃ σ₂)
    {l : List (MvPolynomial σ₁ K)} (hl : IsRegular (MvPolynomial σ₁ K) l) :
    IsRegular (MvPolynomial σ₂ K) (l.map (rename e)) := by
  classical
  have htake_map : ∀ i : ℕ,
      Ideal.ofList ((l.take i).map (rename (R := K) e)) =
        (Ideal.ofList (l.take i)).map (rename (R := K) e) := fun i ↦ by
    rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext x
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image, eq_comm]
  refine ⟨?_, ?_⟩
  · have hwl := hl.1
    rw [isWeaklyRegular_iff] at hwl ⊢
    intro i hi
    have hi_l : i < l.length := by simpa using hi
    rw [List.getElem_map, isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro f hf
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← List.map_take, htake_map] at hf ⊢
    obtain ⟨g, hg, hfg⟩ := (Ideal.mem_map_iff_of_surjective (rename (R := K) e)
      (rename_surjective e e.surjective)).mp hf
    have hpre : l[i] * rename e.symm f = g := by
      apply rename_injective e e.injective
      rw [map_mul, rename_rename, Equiv.self_comp_symm, rename_id, hfg]; rfl
    have hreg_i : IsSMulRegular (MvPolynomial σ₁ K ⧸ Ideal.ofList (l.take i)) l[i] := by
      have h0 := hwl i hi_l; rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h0
    have hmem_pre : rename e.symm f ∈ Ideal.ofList (l.take i) :=
      (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hreg_i _ (by
        rw [smul_eq_mul, hpre]; exact hg)
    have hmem := Ideal.mem_map_of_mem (rename (R := K) e) hmem_pre
    rwa [rename_rename, Equiv.self_comp_symm, rename_id] at hmem
  · intro htop
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
    have h1 : (1 : MvPolynomial σ₂ K) ∈ Ideal.ofList (l.map (rename e)) := by
      rw [← Ideal.eq_top_iff_one]; exact htop.symm
    have hset : {r | r ∈ List.map (rename (R := K) e) l} =
        (rename (R := K) e) '' {r | r ∈ l} := by
      ext x; simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image, eq_comm]
    rw [Ideal.ofList, hset, ← Ideal.map_span] at h1
    obtain ⟨g, hg, hg1⟩ := (Ideal.mem_map_iff_of_surjective (rename (R := K) e)
      (rename_surjective e e.surjective)).mp h1
    have hg_eq : g = 1 := rename_injective e e.injective (hg1.trans (map_one _).symm)
    exact hl.2 (by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      symm
      rw [Ideal.eq_top_iff_one, ← hg_eq]
      exact hg)

/-- **Waring rank of a binary form times a monomial (`\label{EQ:rkFormula}`)**:
over an algebraically closed field `K` of characteristic zero, for `m ≥ 0` (corresponding to
`n = m + 2 ≥ 2` in the paper), a nonzero homogeneous binary form `F₁` of degree `d ≥ 1`, and
monotone exponents `1 ≤ a 0 ≤ a 1 ≤ ... ≤ a m`, the Waring rank of
`F = disjointProdFin F₁ (∏ j : Fin (m + 1), X j ^ a j)` is
`waringRank F₁ d * max (a 0 + 1) (d + 2 - waringRank F₁ d) * ∏ j : Fin m, (a j.succ + 1)`. -/
theorem waringRank_binary_mul_monomial {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {m d : ℕ} {F₁ : MvPolynomial (Fin 2) K} {a : Fin (m + 1) → ℕ}
    (hd : 1 ≤ d) (hF₁ : F₁.IsHomogeneous d) (hF₁_ne : F₁ ≠ 0)
    (ha₀ : 1 ≤ a 0) (ha_mono : Monotone a) :
    waringRank (disjointProdFin F₁ (∏ j : Fin (m + 1), X j ^ a j)) (d + ∑ j, a j) =
      waringRank F₁ d * max (a 0 + 1) (d + 2 - waringRank F₁ d) *
        ∏ j : Fin m, (a j.succ + 1) := by
  obtain ⟨g₀, g₁, d₀, d₁, hg₀, hg₁, hd₀, hd₀₁, hsum, hreg1, hF₁perp, hg₁_nsq⟩ :=
    exists_not_squarefree_generators_apolarAnnihilator_binary hF₁ hF₁_ne hd
  have hrk1 : waringRank F₁ d = @ite _ (Squarefree g₀) (Classical.dec _) d₀ d₁ :=
    waringRank_binary_eq_of_generators hF₁ hg₀ hg₁ hd₀₁ hreg1 hF₁perp
  let M : MvPolynomial (Fin (m + 1)) K := ∏ j : Fin (m + 1), X j ^ a j
  have hM_hom : M.IsHomogeneous (∑ j, a j) :=
    IsHomogeneous.prod Finset.univ (fun j : Fin (m + 1) ↦
      (X j : MvPolynomial (Fin (m + 1)) K) ^ a j) (fun j : Fin (m + 1) ↦ a j) fun j _ ↦
        isHomogeneous_X_pow j (a j)
  have hF_hom : (disjointProdFin F₁ M).IsHomogeneous (d + ∑ j, a j) :=
    isHomogeneous_disjointProdFin hF₁ hM_hom
  let embL : Fin 2 → Fin (2 + (m + 1)) := finSumFinEquiv ∘ Sum.inl
  let embR : Fin (m + 1) → Fin (2 + (m + 1)) := finSumFinEquiv ∘ Sum.inr
  let f : Fin (2 + (m + 1)) → MvPolynomial (Fin (2 + (m + 1))) K :=
    Fin.append ![rename embL g₀, rename embL g₁]
      (fun j : Fin (m + 1) ↦ (X (embR j) : MvPolynomial (Fin (2 + (m + 1))) K) ^ (a j + 1))
  let degs : Fin (2 + (m + 1)) → ℕ :=
    Fin.append ![d₀, d₁] (fun j : Fin (m + 1) ↦ a j + 1)
  have hf_hom : ∀ i, (f i).IsHomogeneous (degs i) := fun i ↦ by
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) i
    · fin_cases i₁
      · simp only [f, degs, Fin.append_left]
        exact isHomogeneous_rename_inj_gen
          (finSumFinEquiv.injective.comp Sum.inl_injective) hg₀
      · simp only [f, degs, Fin.append_left]
        exact isHomogeneous_rename_inj_gen
          (finSumFinEquiv.injective.comp Sum.inl_injective) hg₁
    · simp only [f, degs, Fin.append_right]
      exact isHomogeneous_X_pow (embR j) (a j + 1)
  have hreg_disj := isRegular_append_disjoint hreg1
    (isRegular_list_X_pow (K := K) (fun j : Fin (m + 1) ↦ a j + 1) fun j ↦ by omega)
  have hofFn_f : List.ofFn f =
      ([rename embL g₀, rename embL g₁] ++
        List.ofFn fun j : Fin (m + 1) ↦
          (X (embR j) : MvPolynomial (Fin (2 + (m + 1))) K) ^ (a j + 1)) := by
    rw [List.ofFn_add]
    simp [f, List.ofFn_succ, embL, embR]
  have hreg_f : IsRegular (MvPolynomial (Fin (2 + (m + 1))) K) (List.ofFn f) := by
    rw [hofFn_f]
    have hmap_eq : ([g₀, g₁].map (rename Sum.inl) ++
        (List.ofFn fun j : Fin (m + 1) ↦ (X j : MvPolynomial (Fin (m + 1)) K) ^ (a j + 1)).map
          (rename Sum.inr)).map (rename finSumFinEquiv) =
        [rename embL g₀, rename embL g₁] ++
          List.ofFn fun j : Fin (m + 1) ↦
            (X (embR j) : MvPolynomial (Fin (2 + (m + 1))) K) ^ (a j + 1) := by
      simp [embL, embR, rename_rename, List.map_ofFn, Function.comp_def]
    rw [← hmap_eq]
    exact isRegular_rename_equiv finSumFinEquiv hreg_disj
  have hFperp : apolarAnnihilator (disjointProdFin F₁ M) = Ideal.ofList (List.ofFn f) := by
    rw [apolarAnnihilator_disjointProdFin, hF₁perp, apolarAnnihilator_prod_X_pow, hofFn_f]
    have hspan01 : Ideal.span ({g₀, g₁} : Set (MvPolynomial (Fin 2) K)) =
        Ideal.ofList [g₀, g₁] := by
      rw [Ideal.ofList]; congr 1; ext x; simp
    have hmapL : (Ideal.ofList [g₀, g₁]).map (rename (R := K) embL) =
        Ideal.ofList [rename embL g₀, rename embL g₁] := by
      rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext x; simp [embL, eq_comm]
    have hmapR : (Ideal.ofList (List.ofFn fun j : Fin (m + 1) ↦
          (X j : MvPolynomial (Fin (m + 1)) K) ^ (a j + 1))).map (rename (R := K) embR) =
        Ideal.ofList (List.ofFn fun j : Fin (m + 1) ↦
          (X (embR j) : MvPolynomial (Fin (2 + (m + 1))) K) ^ (a j + 1)) := by
      rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext x
      simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, by simp [embR]⟩
      · rintro ⟨j, rfl⟩; exact ⟨X j ^ (a j + 1), ⟨j, rfl⟩, by simp [embR]⟩
    rw [hspan01, hmapL, hmapR, ← Ideal.ofList_append]
  obtain ⟨hreg_sort, hideal_sort⟩ := isRegular_and_ideal_sort_gen hf_hom hreg_f
  let σ := Tuple.sort degs
  have hmono_sort : Monotone (degs ∘ σ) := Tuple.monotone_sort degs
  have hprod_degs : ∏ i : Fin (2 + (m + 1)), degs (σ i) =
      d₀ * d₁ * (a 0 + 1) * ∏ j : Fin m, (a j.succ + 1) := by
    rw [Equiv.prod_comp σ degs, Fin.prod_univ_add, Fin.prod_univ_two, Fin.prod_univ_succ]
    simp only [degs, Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hg₁'_nsq : ¬ Squarefree (rename embL g₁) :=
    not_squarefree_rename_inj (f := embL)
      (finSumFinEquiv.injective.comp Sum.inl_injective) hg₁ hg₁_nsq
  have hX_nsq : ∀ j : Fin (m + 1),
      ¬ Squarefree ((X (embR j) : MvPolynomial (Fin (2 + (m + 1))) K) ^ (a j + 1)) := fun j ↦ by
    have ha_j : 1 ≤ a j := ha₀.trans (ha_mono (Fin.zero_le j))
    exact (not_squarefree_iff_exists_isHomogeneous_sq_mul (isHomogeneous_X_pow _ _)).mpr
      ⟨1, X (embR j), X (embR j) ^ (a j - 1), isHomogeneous_X K _, le_rfl, by
        rw [← pow_add, show 2 + (a j - 1) = a j + 1 by omega]⟩
  have hmin_all : degs (σ 0) = min d₀ (a 0 + 1) := by
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · simpa [Function.comp_apply, degs, Fin.append_left] using
          hmono_sort (Fin.zero_le (σ.symm (Fin.castAdd (m + 1) 0)))
      · simpa [Function.comp_apply, degs, Fin.append_right] using
          hmono_sort (Fin.zero_le (σ.symm (Fin.natAdd 2 0)))
    · refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) (σ 0)
      · fin_cases i₁
        · simp only [degs, Fin.append_left]; exact min_le_left _ _
        · simp only [degs, Fin.append_left]; exact (min_le_left _ _).trans hd₀₁
      · simp only [degs, Fin.append_right]
        exact (min_le_right _ _).trans (Nat.add_le_add_right (ha_mono (Fin.zero_le j)) 1)
  have hmax_mul_min : ∀ A B : ℕ, 1 ≤ A → 1 ≤ B → (A * B) / min A B = max A B := fun A B hA hB ↦ by
    by_cases hAB : A ≤ B
    · rw [min_eq_left hAB, max_eq_right hAB, Nat.mul_div_right _ hA]
    · rw [min_eq_right (by omega), max_eq_left (by omega), Nat.mul_div_left _ hB]
  by_cases hsq0 : Squarefree g₀
  · rw [ite_eq_left hsq0] at hrk1
    have hdeg_diff : d + 2 - waringRank F₁ d = d₁ := by omega
    rw [hrk1] at hdeg_diff ⊢
    rw [hdeg_diff]
    by_cases hsq_sort0 : Squarefree ((f ∘ σ) 0)
    · have hσ0 : σ 0 = Fin.castAdd (m + 1) 0 := by
        have hsq' : Squarefree (f (σ 0)) := hsq_sort0
        revert hsq'
        refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) (σ 0)
        · fin_cases i₁
          · intro _; rfl
          · simp only [f, Fin.append_left]; intro h; exact absurd h hg₁'_nsq
        · simp only [f, Fin.append_right]; intro h; exact absurd h (hX_nsq j)
      have hnsq_sort1 : ¬ Squarefree ((f ∘ σ) ⟨1, by omega⟩) := by
        simp only [Function.comp_apply]
        have hne_zero : σ ⟨1, by omega⟩ ≠ Fin.castAdd (m + 1) 0 := by
          rw [← hσ0]; exact σ.injective.ne (by intro h; cases h)
        revert hne_zero
        refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) (σ ⟨1, by omega⟩)
        · fin_cases i₁
          · intro h; exact absurd rfl h
          · intro _; simp only [f, Fin.append_left]; exact hg₁'_nsq
        · intro _; simp only [f, Fin.append_right]; exact hX_nsq j
      have hmin_tail : degs (σ ⟨1, by omega⟩) = min (a 0 + 1) d₁ := by
        refine le_antisymm ?_ ?_
        · refine le_min ?_ ?_
          · have hne0 : (σ.symm (Fin.natAdd 2 0)).1 ≠ 0 := fun h0 ↦ by
              have h1 : σ.symm (Fin.natAdd 2 0) = 0 := Fin.ext h0
              have h2 := congrArg σ h1
              rw [Equiv.apply_symm_apply, hσ0] at h2
              cases h2
            have hle1 : (⟨1, by omega⟩ : Fin (2 + (m + 1))) ≤ σ.symm (Fin.natAdd 2 0) :=
              Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero hne0)
            simpa [Function.comp_apply, degs, Fin.append_right] using hmono_sort hle1
          · have hne0 : (σ.symm (Fin.castAdd (m + 1) 1)).1 ≠ 0 := fun h0 ↦ by
              have h1 : σ.symm (Fin.castAdd (m + 1) 1) = 0 := Fin.ext h0
              have h2 := congrArg σ h1
              rw [Equiv.apply_symm_apply, hσ0] at h2
              cases h2
            have hle1 : (⟨1, by omega⟩ : Fin (2 + (m + 1))) ≤ σ.symm (Fin.castAdd (m + 1) 1) :=
              Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero hne0)
            simpa [Function.comp_apply, degs, Fin.append_left] using hmono_sort hle1
        · have hne_zero : σ ⟨1, by omega⟩ ≠ Fin.castAdd (m + 1) 0 := by
            rw [← hσ0]; exact σ.injective.ne (by intro h; cases h)
          revert hne_zero
          refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) (σ ⟨1, by omega⟩)
          · fin_cases i₁
            · intro h; exact absurd rfl h
            · intro _; simp only [degs, Fin.append_left]; exact min_le_right _ _
          · intro _; simp only [degs, Fin.append_right]
            exact (min_le_left _ _).trans (Nat.add_le_add_right (ha_mono (Fin.zero_le j)) 1)
      have h1lt : 1 < 2 + (m + 1) := by omega
      obtain ⟨-, hrk⟩ := waringRank_eq_prod_div_of_completeIntersection
        (f := f ∘ σ) hF_hom (fun i ↦ hf_hom (σ i)) hmono_sort hreg_sort
        (hFperp.trans hideal_sort) (k := ⟨1, h1lt⟩) hnsq_sort1
        (isReduced_proj_prefixHomogIdeal_one_of_squarefree (by omega : 1 ≤ 2 + m)
          (fun i ↦ hf_hom (σ i)) hreg_sort hsq_sort0)
      rw [hrk]
      change (∏ i : Fin (2 + (m + 1)), degs (σ i)) / degs (σ ⟨1, by omega⟩) = _
      rw [hprod_degs, hmin_tail]
      have hdvd_min : min (a 0 + 1) d₁ ∣ (a 0 + 1) * d₁ := by
        cases min_cases (a 0 + 1) d₁ with
        | inl h => rw [h.1]; exact dvd_mul_right _ _
        | inr h => rw [h.1]; exact dvd_mul_left _ _
      calc d₀ * d₁ * (a 0 + 1) * (∏ j : Fin m, (a j.succ + 1)) / min (a 0 + 1) d₁
          = (∏ j : Fin m, (a j.succ + 1)) * (d₀ * ((a 0 + 1) * d₁)) / min (a 0 + 1) d₁ := by
            congr 1; ring
        _ = (∏ j : Fin m, (a j.succ + 1)) * (d₀ * ((a 0 + 1) * d₁) / min (a 0 + 1) d₁) :=
            Nat.mul_div_assoc _ (dvd_mul_of_dvd_right hdvd_min _)
        _ = d₀ * ((a 0 + 1) * d₁ / min (a 0 + 1) d₁) * ∏ j : Fin m, (a j.succ + 1) := by
            rw [Nat.mul_div_assoc _ hdvd_min]; ring
        _ = d₀ * max (a 0 + 1) d₁ * ∏ j : Fin m, (a j.succ + 1) := by
            rw [hmax_mul_min (a 0 + 1) d₁ (by omega) (by omega)]
    · have hσ0_ne : σ 0 ≠ Fin.castAdd (m + 1) 0 := fun heq ↦ hsq_sort0 (by
        simp only [Function.comp_apply, heq, f, Fin.append_left]
        exact squarefree_rename_inj (finSumFinEquiv.injective.comp Sum.inl_injective) hsq0)
      have hge_other : min d₁ (a 0 + 1) ≤ degs (σ 0) := by
        revert hσ0_ne
        refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) (σ 0)
        · fin_cases i₁
          · intro h; exact absurd rfl h
          · intro _; simp only [degs, Fin.append_left]; exact min_le_left _ _
        · intro _; simp only [degs, Fin.append_right]
          exact (min_le_right _ _).trans (Nat.add_le_add_right (ha_mono (Fin.zero_le j)) 1)
      have h0_eq : degs (σ 0) = a 0 + 1 ∨ degs (σ 0) = d₁ := by
        rw [hmin_all] at hge_other ⊢
        cases min_cases d₀ (a 0 + 1) with
        | inl hm1 =>
          rw [hm1.1] at hge_other ⊢
          cases min_cases d₁ (a 0 + 1) with
          | inl hm2 => rw [hm2.1] at hge_other; exact Or.inr (le_antisymm hd₀₁ hge_other)
          | inr hm2 => rw [hm2.1] at hge_other; exact Or.inl (le_antisymm hm1.2 hge_other)
        | inr hm1 =>
          rw [hm1.1]; exact Or.inl rfl
      obtain ⟨-, hrk⟩ := waringRank_eq_prod_div_of_completeIntersection
        (f := f ∘ σ) hF_hom (fun i ↦ hf_hom (σ i)) hmono_sort hreg_sort
        (hFperp.trans hideal_sort) (k := 0) hsq_sort0
        (isReduced_proj_prefixHomogIdeal_zero (fun i ↦ hf_hom (σ i)) hreg_sort)
      rw [hrk]
      change (∏ i : Fin (2 + (m + 1)), degs (σ i)) / degs (σ 0) = _
      rw [hprod_degs]
      rcases h0_eq with h0_a | h0_d1
      · rw [h0_a, max_eq_right (by omega : a 0 + 1 ≤ d₁)]
        calc d₀ * d₁ * (a 0 + 1) * (∏ j : Fin m, (a j.succ + 1)) / (a 0 + 1)
            = ((d₀ * d₁ * ∏ j : Fin m, (a j.succ + 1)) * (a 0 + 1)) / (a 0 + 1) := by
              congr 1; ring
          _ = d₀ * d₁ * ∏ j : Fin m, (a j.succ + 1) := Nat.mul_div_cancel _ (by omega)
      · rw [h0_d1, max_eq_left (by omega : d₁ ≤ a 0 + 1)]
        calc d₀ * d₁ * (a 0 + 1) * (∏ j : Fin m, (a j.succ + 1)) / d₁
            = ((d₀ * (a 0 + 1) * ∏ j : Fin m, (a j.succ + 1)) * d₁) / d₁ := by
              congr 1; ring
          _ = d₀ * (a 0 + 1) * ∏ j : Fin m, (a j.succ + 1) := Nat.mul_div_cancel _ (by omega)
  · rw [ite_eq_right hsq0] at hrk1
    have hdeg_diff : d + 2 - waringRank F₁ d = d₀ := by omega
    rw [hrk1] at hdeg_diff ⊢
    rw [hdeg_diff]
    have hg₀'_nsq : ¬ Squarefree (rename embL g₀) :=
      not_squarefree_rename_inj (f := embL)
        (finSumFinEquiv.injective.comp Sum.inl_injective) hg₀ hsq0
    have hnsq_sort0 : ¬ Squarefree ((f ∘ σ) 0) := by
      simp only [Function.comp_apply]
      refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) (σ 0)
      · fin_cases i₁
        · simp only [f, Fin.append_left]; exact hg₀'_nsq
        · simp only [f, Fin.append_left]; exact hg₁'_nsq
      · simp only [f, Fin.append_right]; exact hX_nsq j
    obtain ⟨-, hrk⟩ := waringRank_eq_prod_div_of_completeIntersection
      (f := f ∘ σ) hF_hom (fun i ↦ hf_hom (σ i)) hmono_sort hreg_sort
      (hFperp.trans hideal_sort) (k := 0) hnsq_sort0
      (isReduced_proj_prefixHomogIdeal_zero (fun i ↦ hf_hom (σ i)) hreg_sort)
    rw [hrk]
    change (∏ i : Fin (2 + (m + 1)), degs (σ i)) / degs (σ 0) = _
    rw [hprod_degs, hmin_all]
    have hdvd_min : min (a 0 + 1) d₀ ∣ (a 0 + 1) * d₀ := by
      cases min_cases (a 0 + 1) d₀ with
      | inl h => rw [h.1]; exact dvd_mul_right _ _
      | inr h => rw [h.1]; exact dvd_mul_left _ _
    calc d₀ * d₁ * (a 0 + 1) * (∏ j : Fin m, (a j.succ + 1)) / min d₀ (a 0 + 1)
        = (∏ j : Fin m, (a j.succ + 1)) * (d₁ * ((a 0 + 1) * d₀)) / min (a 0 + 1) d₀ := by
          rw [min_comm]; congr 1; ring
      _ = (∏ j : Fin m, (a j.succ + 1)) * (d₁ * ((a 0 + 1) * d₀) / min (a 0 + 1) d₀) :=
          Nat.mul_div_assoc _ (dvd_mul_of_dvd_right hdvd_min _)
      _ = d₁ * ((a 0 + 1) * d₀ / min (a 0 + 1) d₀) * ∏ j : Fin m, (a j.succ + 1) := by
          rw [Nat.mul_div_assoc _ hdvd_min]; ring
      _ = d₁ * max (a 0 + 1) d₀ * ∏ j : Fin m, (a j.succ + 1) := by
          rw [hmax_mul_min (a 0 + 1) d₀ (by omega) hd₀]

/-- **Sharpness witness for `\label{EQ:rkFormula}` when `a 0 = 0`**:
for `F₁ = X_0^2 + X_1^2 ∈ ℂ[X_0, X_1]_2` (`waringRank F₁ 2 = 2`) and `a = ![0, 0]`,
`disjointProdFin F₁ (∏ j : Fin 2, X j ^ a j)` has Waring rank `2`, whereas
`waringRank F₁ 2 * max (a 0 + 1) (2 + 2 - waringRank F₁ 2) * (a 1 + 1) = 4`. -/
theorem waringRank_sharpness_a2_eq_zero :
    let F₁ : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + X 1 ^ 2
    let a : Fin 2 → ℕ := ![0, 0]
    waringRank (disjointProdFin F₁ (∏ j : Fin 2, X j ^ a j)) (2 + ∑ j, a j) = 2 ∧
      waringRank F₁ 2 * max (a 0 + 1) (2 + 2 - waringRank F₁ 2) *
        ∏ j : Fin 1, (a j.succ + 1) = 4 := by
  let F₁ : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + X 1 ^ 2
  let a : Fin 2 → ℕ := ![0, 0]
  have hF₁_hom : F₁.IsHomogeneous 2 :=
    (isHomogeneous_X_pow (0 : Fin 2) 2).add (isHomogeneous_X_pow (1 : Fin 2) 2)
  have hrkF₁ : waringRank F₁ 2 = 2 := by
    have hle : waringRank F₁ 2 ≤ 2 := by
      refine waringRank_le_of_hasWaringDecomp ⟨![(1 / 2 : ℂ), (1 / 2 : ℂ)],
        ![![1, 1], ![1, -1]], fun i h0 ↦ ?_, ?_⟩
      · fin_cases i
        · exact one_ne_zero (congrFun h0 0)
        · exact one_ne_zero (congrFun h0 0)
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, linearForm_def,
          F₁, map_one, one_mul, map_neg]
        have hhalf2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
          rw [← map_ofNat C 2, ← map_mul]
          norm_num
        calc (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 2 + X 1 ^ 2
            = (C (1 / 2 : ℂ) * 2) * X 0 ^ 2 + (C (1 / 2 : ℂ) * 2) * X 1 ^ 2 := by
              simp only [hhalf2]; ring
          _ = C (1 / 2 : ℂ) * (X 0 + X 1) ^ 2 + C (1 / 2 : ℂ) * (X 0 + -1 * X 1) ^ 2 := by ring
    have hge : 2 ≤ waringRank F₁ 2 := by
      by_contra hlt
      have hex := hasWaringDecomp_waringRank hF₁_hom
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : waringRank F₁ 2 ≤ 1) with h0 | h1
      · rw [h0] at hex
        obtain ⟨α, v, _, hF⟩ := hex
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hF
        have := congrArg (eval ![1, 0]) hF; simp [F₁] at this
      · rw [h1] at hex
        obtain ⟨α, v, _, hF⟩ := hex
        simp only [Fin.sum_univ_one, linearForm_def, Fin.sum_univ_two] at hF
        have h10 := congrArg (eval ![1, 0]) hF
        have h1I := congrArg (eval ![1, Complex.I]) hF
        have h1mI := congrArg (eval ![1, -Complex.I]) hF
        simp only [F₁, map_add, map_mul, map_pow, eval_X, eval_C, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_pow, mul_one, mul_zero, add_zero] at h10 h1I h1mI
        rw [Complex.I_sq, add_neg_cancel] at h1I
        rw [neg_sq, Complex.I_sq, add_neg_cancel] at h1mI
        have hα_ne : α 0 ≠ 0 := fun hα0 ↦ by simp [hα0] at h10
        have hv1 : v 0 0 + v 0 1 * Complex.I = 0 :=
          mul_self_eq_zero.mp (by rw [← sq]; exact (mul_eq_zero.mp h1I.symm).resolve_left hα_ne)
        have hv2 : v 0 0 + v 0 1 * (-Complex.I) = 0 :=
          mul_self_eq_zero.mp (by rw [← sq]; exact (mul_eq_zero.mp h1mI.symm).resolve_left hα_ne)
        have hv00 : v 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * hv1 + (1 / 2 : ℂ) * hv2
        simp [hv00] at h10
    omega
  have hprod_eq : disjointProdFin F₁ (∏ j : Fin 2, X j ^ a j) =
      rename (finSumFinEquiv ∘ Sum.inl) F₁ := by
    have hM1 : (∏ j : Fin 2, (X j : MvPolynomial (Fin 2) ℂ) ^ a j) = 1 := by
      simp [Fin.prod_univ_two, a]
    rw [hM1, disjointProdFin_def, disjointProd_def, map_one, mul_one, rename_rename]
  have hrk_prod :
      waringRank (disjointProdFin F₁ (∏ j : Fin 2, X j ^ a j)) (2 + ∑ j : Fin 2, a j) =
        waringRank F₁ 2 := by
    rw [show (2 + ∑ j : Fin 2, a j) = 2 by simp [a], hprod_eq]
    refine le_antisymm ?_ ?_
    · obtain ⟨α, v, hv, hF⟩ := hasWaringDecomp_waringRank hF₁_hom
      refine waringRank_le_of_hasWaringDecomp ⟨α,
        fun i k ↦ Sum.elim (v i) (fun _ : Fin 2 ↦ 0) (finSumFinEquiv.symm k),
        fun i h0 ↦ hv i (funext fun x ↦ ?_), ?_⟩
      · have h1 := congrFun h0 (finSumFinEquiv (Sum.inl x))
        simpa using h1
      · conv_lhs => rw [hF]
        simp only [map_sum, map_mul, rename_C, map_pow, linearForm_def, rename_X]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        rw [← Fintype.sum_equiv (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
          (fun s : Fin 2 ⊕ Fin 2 ↦
            C (Sum.elim (v i) (fun _ : Fin 2 ↦ 0) s) * X (finSumFinEquiv s))
          (fun k : Fin 4 ↦
            C (Sum.elim (v i) (fun _ : Fin 2 ↦ 0) (finSumFinEquiv.symm k)) * X k)
          (fun s ↦ by simp), Fintype.sum_sum_type]
        simp
    · by_contra hlt
      have hex := hasWaringDecomp_waringRank
        (isHomogeneous_rename_inj_gen (f := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) ∘ Sum.inl)
          (finSumFinEquiv.injective.comp Sum.inl_injective) hF₁_hom)
      have hproj : ∀ p : MvPolynomial (Fin 2) ℂ,
          aeval (fun k : Fin 4 ↦ Sum.elim X (fun _ : Fin 2 ↦ (0 : MvPolynomial (Fin 2) ℂ))
            (finSumFinEquiv.symm k))
            (rename ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) ∘ Sum.inl) p) = p := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add x y hx hy => simp [hx, hy]
        | mul_X x i hx => simp [hx]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
          (by omega : waringRank (rename (finSumFinEquiv ∘ Sum.inl) F₁) 2 ≤ 1) with h0 | h1
      · rw [h0] at hex
        obtain ⟨α, v, _, hF⟩ := hex
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hF
        have := congrArg (eval ![1, 0, 0, 0]) hF; simp [F₁, finSumFinEquiv] at this
      · rw [h1] at hex
        obtain ⟨α, v, _, hF⟩ := hex
        have hF' := congrArg (aeval (fun k : Fin 4 ↦
          Sum.elim X (fun _ : Fin 2 ↦ (0 : MvPolynomial (Fin 2) ℂ))
            (finSumFinEquiv.symm k))) hF
        rw [hproj] at hF'
        have hF0 : F₁ = 0 := by
          have h10 := congrArg (eval ![1, 0]) hF'
          have h1I := congrArg (eval ![1, Complex.I]) hF'
          have h1mI := congrArg (eval ![1, -Complex.I]) hF'
          simp only [Fin.sum_univ_one, linearForm_def, Fin.sum_univ_add, Fin.sum_univ_two,
            map_mul, aeval_C, aeval_X, map_pow, algebraMap_eq, eval_C, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one,
            finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
            Sum.elim_inl, Sum.elim_inr, mul_zero, add_zero, one_pow, mul_one,
            F₁, map_add] at h10 h1I h1mI
          rw [Complex.I_sq, add_neg_cancel] at h1I
          rw [neg_sq, Complex.I_sq, add_neg_cancel] at h1mI
          exfalso
          have hα_ne : α 0 ≠ 0 := fun hα0 ↦ by simp [hα0] at h10
          have hv1 : v 0 0 + v 0 (Fin.castAdd 2 1) * Complex.I = 0 :=
            mul_self_eq_zero.mp (by rw [← sq]; exact (mul_eq_zero.mp h1I.symm).resolve_left hα_ne)
          have hv2 : v 0 0 + v 0 (Fin.castAdd 2 1) * (-Complex.I) = 0 :=
            mul_self_eq_zero.mp (by rw [← sq]; exact (mul_eq_zero.mp h1mI.symm).resolve_left hα_ne)
          have hv00 : v 0 0 = 0 := by
            linear_combination (1 / 2 : ℂ) * hv1 + (1 / 2 : ℂ) * hv2
          simp [hv00] at h10
        have := congrArg (eval ![1, 0]) hF0; simp [F₁] at this
  refine ⟨hrk_prod.trans hrkF₁, ?_⟩
  rw [hrkF₁]
  simp

end BinaryMulMonomial

section BinaryProduct

private lemma waringRank_disjointProd_binary_core {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {F₁ F₂ g₀ g₁ h₀ h₁ : MvPolynomial (Fin 2) K} {d₁ d₂ e₀ e₁ f₀ f₁ : ℕ}
    (hF₁ : F₁.IsHomogeneous d₁) (hF₂ : F₂.IsHomogeneous d₂)
    (hg₀ : g₀.IsHomogeneous e₀) (hg₁ : g₁.IsHomogeneous e₁)
    (he₀ : 1 ≤ e₀) (he₀₁ : e₀ ≤ e₁) (hsum1 : e₀ + e₁ = d₁ + 2)
    (hreg1 : IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁])
    (hF₁perp : apolarAnnihilator F₁ = Ideal.span {g₀, g₁}) (hg₁_nsq : ¬ Squarefree g₁)
    (hh₀ : h₀.IsHomogeneous f₀) (hh₁ : h₁.IsHomogeneous f₁)
    (hf₀ : 1 ≤ f₀) (hf₀₁ : f₀ ≤ f₁) (hsum2 : f₀ + f₁ = d₂ + 2)
    (hreg2 : IsRegular (MvPolynomial (Fin 2) K) [h₀, h₁])
    (hF₂perp : apolarAnnihilator F₂ = Ideal.span {h₀, h₁}) (hh₁_nsq : ¬ Squarefree h₁)
    (hef : e₀ ≤ f₀) :
    waringRank (disjointProd F₁ F₂) (d₁ + d₂) =
      waringRank F₁ d₁ * waringRank F₂ d₂ *
        max (d₁ + 2 - waringRank F₁ d₁) (d₂ + 2 - waringRank F₂ d₂) := by
  rw [← waringRank_disjointProdFin F₁ F₂ (d₁ + d₂)]
  have hF_hom : (disjointProdFin F₁ F₂).IsHomogeneous (d₁ + d₂) :=
    isHomogeneous_disjointProdFin hF₁ hF₂
  have hrk1 : waringRank F₁ d₁ = @ite _ (Squarefree g₀) (Classical.dec _) e₀ e₁ :=
    waringRank_binary_eq_of_generators hF₁ hg₀ hg₁ he₀₁ hreg1 hF₁perp
  have hrk2 : waringRank F₂ d₂ = @ite _ (Squarefree h₀) (Classical.dec _) f₀ f₁ :=
    waringRank_binary_eq_of_generators hF₂ hh₀ hh₁ hf₀₁ hreg2 hF₂perp
  let embL : Fin 2 → Fin 4 := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) ∘ Sum.inl
  let embR : Fin 2 → Fin 4 := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) ∘ Sum.inr
  let g₀' : MvPolynomial (Fin 4) K := rename embL g₀
  let g₁' : MvPolynomial (Fin 4) K := rename embL g₁
  let h₀' : MvPolynomial (Fin 4) K := rename embR h₀
  let h₁' : MvPolynomial (Fin 4) K := rename embR h₁
  have hg₀'_hom : g₀'.IsHomogeneous e₀ :=
    isHomogeneous_rename_inj_gen (finSumFinEquiv.injective.comp Sum.inl_injective) hg₀
  have hg₁'_hom : g₁'.IsHomogeneous e₁ :=
    isHomogeneous_rename_inj_gen (finSumFinEquiv.injective.comp Sum.inl_injective) hg₁
  have hh₀'_hom : h₀'.IsHomogeneous f₀ :=
    isHomogeneous_rename_inj_gen (finSumFinEquiv.injective.comp Sum.inr_injective) hh₀
  have hh₁'_hom : h₁'.IsHomogeneous f₁ :=
    isHomogeneous_rename_inj_gen (finSumFinEquiv.injective.comp Sum.inr_injective) hh₁
  have hg₁'_nsq : ¬ Squarefree g₁' :=
    not_squarefree_rename_inj (f := embL)
      (finSumFinEquiv.injective.comp Sum.inl_injective) hg₁ hg₁_nsq
  have hh₁'_nsq : ¬ Squarefree h₁' :=
    not_squarefree_rename_inj (f := embR)
      (finSumFinEquiv.injective.comp Sum.inr_injective) hh₁ hh₁_nsq
  have hreg_base : IsRegular (MvPolynomial (Fin 4) K) [g₀', g₁', h₀', h₁'] := by
    have hmap : ([g₀, g₁].map (rename Sum.inl) ++ [h₀, h₁].map (rename Sum.inr)).map
        (rename finSumFinEquiv) = [g₀', g₁', h₀', h₁'] := by
      simp [g₀', g₁', h₀', h₁', embL, embR, rename_rename]
    rw [← hmap]
    exact isRegular_rename_equiv finSumFinEquiv (isRegular_append_disjoint hreg1 hreg2)
  have hFperp_base : apolarAnnihilator (disjointProdFin F₁ F₂) =
      Ideal.ofList [g₀', g₁', h₀', h₁'] := by
    rw [apolarAnnihilator_disjointProdFin, hF₁perp, hF₂perp]
    have h1 : (Ideal.span {g₀, g₁}).map (rename embL) = Ideal.span {g₀', g₁'} := by
      rw [Ideal.map_span]; congr 1; ext x; simp [g₀', g₁']
    have h2 : (Ideal.span {h₀, h₁}).map (rename embR) = Ideal.span {h₀', h₁'} := by
      rw [Ideal.map_span]; congr 1; ext x; simp [h₀', h₁']
    rw [h1, h2, Ideal.ofList]
    apply le_antisymm
    · refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro x (rfl | rfl) <;> exact Ideal.subset_span (by simp)
      · rintro x (rfl | rfl) <;> exact Ideal.subset_span (by simp)
    · refine Ideal.span_le.mpr ?_
      rintro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
  have perm_reg_ideal : ∀ (u : Fin 4 → MvPolynomial (Fin 4) K) (du : Fin 4 → ℕ),
      (List.ofFn u).Perm [g₀', g₁', h₀', h₁'] →
      (∀ i, (u i).IsHomogeneous (du i)) → (∀ i, 1 ≤ du i) →
      IsRegular (MvPolynomial (Fin 4) K) (List.ofFn u) ∧
        apolarAnnihilator (disjointProdFin F₁ F₂) = Ideal.ofList (List.ofFn u) :=
    fun u du hperm hu_hom hdu_pos ↦
      ⟨hreg_base.of_perm_of_gradedRing (homogeneousSubmodule (Fin 4) K) hperm.symm fun r hr ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hperm.mem_iff.mpr hr)
        exact ⟨du i, hdu_pos i, hu_hom i⟩,
       hFperp_base.trans (Ideal.ofList_eq_of_perm hperm.symm)⟩
  have hreduced_two : ∀ (u : Fin 4 → MvPolynomial (Fin 4) K) (du : Fin 4 → ℕ),
      u 0 = g₀' → u 1 = h₀' → Squarefree g₀ → Squarefree h₀ →
      ∀ (hu_hom : ∀ i, (u i).IsHomogeneous (du i)),
      IsRegular (MvPolynomial (Fin 4) K) (List.ofFn u) →
      AlgebraicGeometry.IsReduced
        (AlgebraicGeometry.Proj (prefixHomogIdeal u hu_hom ⟨2, by omega⟩).quotientGrading) :=
    fun u du hu0 hu1 hg₀_sq hh₀_sq hu_hom hreg_u ↦ by
      rw [isReduced_proj_prefixHomogIdeal_iff_isRadical (n := 3) (k := ⟨2, by omega⟩)
        (by omega) hreg_u]
      have htake2 :
          (prefixHomogIdeal u hu_hom ⟨2, by omega⟩).toIdeal = Ideal.ofList [g₀', h₀'] := by
        simp [toIdeal_prefixHomogIdeal, List.ofFn_succ, hu0, hu1]
      rw [htake2]
      have hrad := isRadical_ofList_disjoint_of_squarefree hg₀_sq hh₀_sq
      have hmap_eq : Ideal.ofList [g₀', h₀'] =
          (Ideal.ofList [rename (R := K) Sum.inl g₀, rename (R := K) Sum.inr h₀]).map
            (rename (finSumFinEquiv (m := 2) (n := 2))) := by
        rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]
        congr 1; ext x
        simp [g₀', h₀', embL, embR, rename_rename, eq_comm]
      rw [hmap_eq]
      intro x ⟨m, hm⟩
      have hx_pre : rename (finSumFinEquiv (m := 2) (n := 2)).symm (x ^ m) ∈
          Ideal.ofList [rename (R := K) Sum.inl g₀, rename (R := K) Sum.inr h₀] := by
        obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective
          (rename (finSumFinEquiv (m := 2) (n := 2)))
          (rename_surjective (finSumFinEquiv (m := 2) (n := 2))
            (finSumFinEquiv (m := 2) (n := 2)).surjective)).mp hm
        have hy_eq : rename (finSumFinEquiv (m := 2) (n := 2)).symm (x ^ m) = y := by
          rw [← hxy, rename_rename, Equiv.symm_comp_self, rename_id]; rfl
        rwa [hy_eq]
      rw [map_pow] at hx_pre
      have hx' := hrad (Ideal.mem_radical_iff.mpr ⟨m, hx_pre⟩)
      have hmem := Ideal.mem_map_of_mem (rename (R := K) finSumFinEquiv) hx'
      rwa [rename_rename, Equiv.self_comp_symm, rename_id] at hmem
  by_cases hg₀_sq : Squarefree g₀
  · rw [ite_eq_left hg₀_sq] at hrk1
    have hdiff1 : d₁ + 2 - waringRank F₁ d₁ = e₁ := by omega
    rw [hrk1] at hdiff1 ⊢
    rw [hdiff1]
    by_cases he₁_f₀ : e₁ ≤ f₀
    · -- Case (B): g₀ squarefree and e₁ ≤ f₀
      let u : Fin 4 → MvPolynomial (Fin 4) K := ![g₀', g₁', h₀', h₁']
      let du : Fin 4 → ℕ := ![e₀, e₁, f₀, f₁]
      have hu_hom : ∀ i, (u i).IsHomogeneous (du i) := fun i ↦ by fin_cases i <;> assumption
      have hmono : Monotone du := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp [du] at hij ⊢ <;> omega
      have hofFn_u : List.ofFn u = [g₀', g₁', h₀', h₁'] := by
        simp [u, List.ofFn_succ]
      have hreg_u : IsRegular (MvPolynomial (Fin 4) K) (List.ofFn u) := hofFn_u ▸ hreg_base
      have hFperp_u : apolarAnnihilator (disjointProdFin F₁ F₂) = Ideal.ofList (List.ofFn u) :=
        hofFn_u ▸ hFperp_base
      have hsq_u0 : Squarefree (u 0) :=
        squarefree_rename_inj (finSumFinEquiv.injective.comp Sum.inl_injective) hg₀_sq
      have hrk_ci := waringRank_eq_prod_of_completeIntersection (n := 3) hF_hom hu_hom hmono
        hreg_u hFperp_u (k := ⟨1, by omega⟩) (by simpa [u] using hg₁'_nsq)
        (isReduced_proj_prefixHomogIdeal_one_of_squarefree (by omega) hu_hom hreg_u hsq_u0)
      rw [hrk_ci]
      have hprod3 : ∏ j : Fin 3, du ((⟨1, by omega⟩ : Fin 4).succAbove j) = e₀ * f₀ * f₁ := by
        simp [Fin.prod_univ_three, Fin.succAbove, du]
      rw [hprod3]
      by_cases hh₀_sq : Squarefree h₀
      · rw [ite_eq_left hh₀_sq] at hrk2
        rw [hrk2, show d₂ + 2 - f₀ = f₁ by omega, max_eq_right (by omega : e₁ ≤ f₁)]
      · rw [ite_eq_right hh₀_sq] at hrk2
        rw [hrk2, show d₂ + 2 - f₁ = f₀ by omega, max_eq_right he₁_f₀]
        ring
    · -- f₀ < e₁
      by_cases hh₀_sq : Squarefree h₀
      · -- Case (D): g₀ squarefree, f₀ < e₁, h₀ squarefree
        rw [ite_eq_left hh₀_sq] at hrk2
        rw [hrk2, show d₂ + 2 - f₀ = f₁ by omega]
        by_cases he₁_f₁ : e₁ ≤ f₁
        · let u : Fin 4 → MvPolynomial (Fin 4) K := ![g₀', h₀', g₁', h₁']
          let du : Fin 4 → ℕ := ![e₀, f₀, e₁, f₁]
          have hu_hom : ∀ i, (u i).IsHomogeneous (du i) := fun i ↦ by fin_cases i <;> assumption
          have hperm : (List.ofFn u).Perm [g₀', g₁', h₀', h₁'] := by
            simp only [u, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero]
            exact List.Perm.cons g₀' (List.Perm.swap g₁' h₀' [h₁'])
          obtain ⟨hreg_u, hFperp_u⟩ := perm_reg_ideal u du hperm hu_hom (fun i ↦ by
            fin_cases i <;> simp [du] <;> omega)
          have hmono : Monotone du := fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;> simp [du] at hij ⊢ <;> omega
          have hrk_ci := waringRank_eq_prod_of_completeIntersection (n := 3) hF_hom hu_hom hmono
            hreg_u hFperp_u (k := ⟨2, by omega⟩) (by simpa [u] using hg₁'_nsq)
            (hreduced_two u du rfl rfl hg₀_sq hh₀_sq hu_hom hreg_u)
          rw [hrk_ci, max_eq_right he₁_f₁]
          simp [Fin.prod_univ_three, Fin.succAbove, du]
        · let u : Fin 4 → MvPolynomial (Fin 4) K := ![g₀', h₀', h₁', g₁']
          let du : Fin 4 → ℕ := ![e₀, f₀, f₁, e₁]
          have hu_hom : ∀ i, (u i).IsHomogeneous (du i) := fun i ↦ by fin_cases i <;> assumption
          have hperm : (List.ofFn u).Perm [g₀', g₁', h₀', h₁'] := by
            simp only [u, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero]
            exact List.Perm.cons g₀'
              ((List.Perm.cons h₀' (List.Perm.swap g₁' h₁' [])).trans
                (List.Perm.swap g₁' h₀' [h₁']))
          obtain ⟨hreg_u, hFperp_u⟩ := perm_reg_ideal u du hperm hu_hom (fun i ↦ by
            fin_cases i <;> simp [du] <;> omega)
          have hmono : Monotone du := fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;> simp [du] at hij ⊢ <;> omega
          have hrk_ci := waringRank_eq_prod_of_completeIntersection (n := 3) hF_hom hu_hom hmono
            hreg_u hFperp_u (k := ⟨2, by omega⟩) (by simpa [u] using hh₁'_nsq)
            (hreduced_two u du rfl rfl hg₀_sq hh₀_sq hu_hom hreg_u)
          rw [hrk_ci, max_eq_left (by omega : f₁ ≤ e₁)]
          simp [Fin.prod_univ_three, Fin.succAbove, du]
      · -- Case (C): g₀ squarefree, f₀ < e₁, h₀ non-squarefree
        rw [ite_eq_right hh₀_sq] at hrk2
        rw [hrk2, show d₂ + 2 - f₁ = f₀ by omega]
        have hh₀'_nsq : ¬ Squarefree h₀' :=
          not_squarefree_rename_inj (f := embR)
            (finSumFinEquiv.injective.comp Sum.inr_injective) hh₀ hh₀_sq
        have hg₀'_sq : Squarefree g₀' :=
          squarefree_rename_inj (finSumFinEquiv.injective.comp Sum.inl_injective) hg₀_sq
        by_cases he₁_f₁ : e₁ ≤ f₁
        · let u : Fin 4 → MvPolynomial (Fin 4) K := ![g₀', h₀', g₁', h₁']
          let du : Fin 4 → ℕ := ![e₀, f₀, e₁, f₁]
          have hu_hom : ∀ i, (u i).IsHomogeneous (du i) := fun i ↦ by fin_cases i <;> assumption
          have hperm : (List.ofFn u).Perm [g₀', g₁', h₀', h₁'] := by
            simp only [u, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero]
            exact List.Perm.cons g₀' (List.Perm.swap g₁' h₀' [h₁'])
          obtain ⟨hreg_u, hFperp_u⟩ := perm_reg_ideal u du hperm hu_hom (fun i ↦ by
            fin_cases i <;> simp [du] <;> omega)
          have hmono : Monotone du := fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;> simp [du] at hij ⊢ <;> omega
          have hrk_ci := waringRank_eq_prod_of_completeIntersection (n := 3) hF_hom hu_hom hmono
            hreg_u hFperp_u (k := ⟨1, by omega⟩) (by simpa [u] using hh₀'_nsq)
            (isReduced_proj_prefixHomogIdeal_one_of_squarefree (by omega) hu_hom hreg_u hg₀'_sq)
          rw [hrk_ci, max_eq_left (by omega : f₀ ≤ e₁)]
          simp [Fin.prod_univ_three, Fin.succAbove, du]; ring
        · let u : Fin 4 → MvPolynomial (Fin 4) K := ![g₀', h₀', h₁', g₁']
          let du : Fin 4 → ℕ := ![e₀, f₀, f₁, e₁]
          have hu_hom : ∀ i, (u i).IsHomogeneous (du i) := fun i ↦ by fin_cases i <;> assumption
          have hperm : (List.ofFn u).Perm [g₀', g₁', h₀', h₁'] := by
            simp only [u, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero]
            exact List.Perm.cons g₀'
              ((List.Perm.cons h₀' (List.Perm.swap g₁' h₁' [])).trans
                (List.Perm.swap g₁' h₀' [h₁']))
          obtain ⟨hreg_u, hFperp_u⟩ := perm_reg_ideal u du hperm hu_hom (fun i ↦ by
            fin_cases i <;> simp [du] <;> omega)
          have hmono : Monotone du := fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;> simp [du] at hij ⊢ <;> omega
          have hrk_ci := waringRank_eq_prod_of_completeIntersection (n := 3) hF_hom hu_hom hmono
            hreg_u hFperp_u (k := ⟨1, by omega⟩) (by simpa [u] using hh₀'_nsq)
            (isReduced_proj_prefixHomogIdeal_one_of_squarefree (by omega) hu_hom hreg_u hg₀'_sq)
          rw [hrk_ci, max_eq_left (by omega : f₀ ≤ e₁)]
          simp [Fin.prod_univ_three, Fin.succAbove, du]
  · -- Case (A): g₀ non-squarefree
    rw [ite_eq_right hg₀_sq] at hrk1
    have hdiff1 : d₁ + 2 - waringRank F₁ d₁ = e₀ := by omega
    rw [hrk1] at hdiff1 ⊢
    rw [hdiff1]
    have hg₀'_nsq : ¬ Squarefree g₀' :=
      not_squarefree_rename_inj (f := embL)
        (finSumFinEquiv.injective.comp Sum.inl_injective) hg₀ hg₀_sq
    have hrankA : waringRank (disjointProdFin F₁ F₂) (d₁ + d₂) = e₁ * (f₀ * f₁) := by
      by_cases he₁_f₀ : e₁ ≤ f₀
      · let u : Fin 4 → MvPolynomial (Fin 4) K := ![g₀', g₁', h₀', h₁']
        let du : Fin 4 → ℕ := ![e₀, e₁, f₀, f₁]
        have hu_hom : ∀ i, (u i).IsHomogeneous (du i) := fun i ↦ by fin_cases i <;> assumption
        have hmono : Monotone du := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp [du] at hij ⊢ <;> omega
        have hofFn_u : List.ofFn u = [g₀', g₁', h₀', h₁'] := by simp [u, List.ofFn_succ]
        have hrk_ci := waringRank_eq_prod_of_completeIntersection (n := 3) hF_hom hu_hom hmono
          (hofFn_u ▸ hreg_base) (hofFn_u ▸ hFperp_base) (k := 0) (by simpa [u] using hg₀'_nsq)
          (isReduced_proj_prefixHomogIdeal_zero hu_hom (hofFn_u ▸ hreg_base))
        rw [hrk_ci]; simp [Fin.prod_univ_three, Fin.succAbove, du]; ring
      · by_cases he₁_f₁ : e₁ ≤ f₁
        · let u : Fin 4 → MvPolynomial (Fin 4) K := ![g₀', h₀', g₁', h₁']
          let du : Fin 4 → ℕ := ![e₀, f₀, e₁, f₁]
          have hu_hom : ∀ i, (u i).IsHomogeneous (du i) := fun i ↦ by fin_cases i <;> assumption
          have hperm : (List.ofFn u).Perm [g₀', g₁', h₀', h₁'] := by
            simp only [u, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero]
            exact List.Perm.cons g₀' (List.Perm.swap g₁' h₀' [h₁'])
          obtain ⟨hreg_u, hFperp_u⟩ := perm_reg_ideal u du hperm hu_hom (fun i ↦ by
            fin_cases i <;> simp [du] <;> omega)
          have hmono : Monotone du := fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;> simp [du] at hij ⊢ <;> omega
          have hrk_ci := waringRank_eq_prod_of_completeIntersection (n := 3) hF_hom hu_hom hmono
            hreg_u hFperp_u (k := 0) (by simpa [u] using hg₀'_nsq)
            (isReduced_proj_prefixHomogIdeal_zero hu_hom hreg_u)
          rw [hrk_ci]; simp [Fin.prod_univ_three, Fin.succAbove, du]; ring
        · let u : Fin 4 → MvPolynomial (Fin 4) K := ![g₀', h₀', h₁', g₁']
          let du : Fin 4 → ℕ := ![e₀, f₀, f₁, e₁]
          have hu_hom : ∀ i, (u i).IsHomogeneous (du i) := fun i ↦ by fin_cases i <;> assumption
          have hperm : (List.ofFn u).Perm [g₀', g₁', h₀', h₁'] := by
            simp only [u, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero]
            exact List.Perm.cons g₀'
              ((List.Perm.cons h₀' (List.Perm.swap g₁' h₁' [])).trans
                (List.Perm.swap g₁' h₀' [h₁']))
          obtain ⟨hreg_u, hFperp_u⟩ := perm_reg_ideal u du hperm hu_hom (fun i ↦ by
            fin_cases i <;> simp [du] <;> omega)
          have hmono : Monotone du := fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;> simp [du] at hij ⊢ <;> omega
          have hrk_ci := waringRank_eq_prod_of_completeIntersection (n := 3) hF_hom hu_hom hmono
            hreg_u hFperp_u (k := 0) (by simpa [u] using hg₀'_nsq)
            (isReduced_proj_prefixHomogIdeal_zero hu_hom hreg_u)
          rw [hrk_ci]; simp [Fin.prod_univ_three, Fin.succAbove, du]; ring
    rw [hrankA]
    by_cases hh₀_sq : Squarefree h₀
    · rw [ite_eq_left hh₀_sq] at hrk2
      rw [hrk2, show d₂ + 2 - f₀ = f₁ by omega, max_eq_right (hef.trans hf₀₁)]
      ring
    · rw [ite_eq_right hh₀_sq] at hrk2
      rw [hrk2, show d₂ + 2 - f₁ = f₀ by omega, max_eq_right hef]
      ring

/-- **Waring rank of a product of two binary forms (`\label{Thm:ProductBinary}`)**:
over an algebraically closed field `K` of characteristic zero, for nonzero homogeneous binary
forms `F₁, F₂` of degrees `d₁, d₂ ≥ 1` in disjoint variable sets,
`waringRank (disjointProd F₁ F₂) (d₁ + d₂)` equals
`waringRank F₁ d₁ * waringRank F₂ d₂ *`
`max (d₁ + 2 - waringRank F₁ d₁) (d₂ + 2 - waringRank F₂ d₂)`. -/
theorem waringRank_disjointProd_binary {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F₁ F₂ : MvPolynomial (Fin 2) K} {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hF₁ : F₁.IsHomogeneous d₁) (hF₁_ne : F₁ ≠ 0)
    (hF₂ : F₂.IsHomogeneous d₂) (hF₂_ne : F₂ ≠ 0) :
    waringRank (disjointProd F₁ F₂) (d₁ + d₂) =
      waringRank F₁ d₁ * waringRank F₂ d₂ *
        max (d₁ + 2 - waringRank F₁ d₁) (d₂ + 2 - waringRank F₂ d₂) := by
  obtain ⟨g₀, g₁, e₀, e₁, hg₀, hg₁, he₀, he₀₁, hsum1, hreg1, hF₁perp, hg₁_nsq⟩ :=
    exists_not_squarefree_generators_apolarAnnihilator_binary hF₁ hF₁_ne hd₁
  obtain ⟨h₀, h₁, f₀, f₁, hh₀, hh₁, hf₀, hf₀₁, hsum2, hreg2, hF₂perp, hh₁_nsq⟩ :=
    exists_not_squarefree_generators_apolarAnnihilator_binary hF₂ hF₂_ne hd₂
  by_cases hef : e₀ ≤ f₀
  · exact waringRank_disjointProd_binary_core hF₁ hF₂ hg₀ hg₁ he₀ he₀₁ hsum1 hreg1 hF₁perp hg₁_nsq
      hh₀ hh₁ hf₀ hf₀₁ hsum2 hreg2 hF₂perp hh₁_nsq hef
  · have hswap : rename (Equiv.sumComm (Fin 2) (Fin 2)) (disjointProd F₁ F₂) =
        disjointProd F₂ F₁ := by
      rw [disjointProd_def, disjointProd_def, map_mul, rename_rename, rename_rename, mul_comm]
      rfl
    have hrk_swap : waringRank (disjointProd F₁ F₂) (d₁ + d₂) =
        waringRank (disjointProd F₂ F₁) (d₂ + d₁) := by
      rw [← waringRank_rename_equiv (Equiv.sumComm (Fin 2) (Fin 2)) (disjointProd F₁ F₂) (d₁ + d₂),
        hswap, Nat.add_comm d₁ d₂]
    rw [hrk_swap, waringRank_disjointProd_binary_core hF₂ hF₁ hh₀ hh₁ hf₀ hf₀₁ hsum2 hreg2 hF₂perp
      hh₁_nsq hg₀ hg₁ he₀ he₀₁ hsum1 hreg1 hF₁perp hg₁_nsq (by omega),
      mul_comm (waringRank F₂ d₂), max_comm]

/-- Specialization of `waringRank_disjointProd_binary` to `Fin 4` via `disjointProdFin`. -/
theorem waringRank_disjointProdFin_binary {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F₁ F₂ : MvPolynomial (Fin 2) K} {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hF₁ : F₁.IsHomogeneous d₁) (hF₁_ne : F₁ ≠ 0)
    (hF₂ : F₂.IsHomogeneous d₂) (hF₂_ne : F₂ ≠ 0) :
    waringRank (disjointProdFin F₁ F₂) (d₁ + d₂) =
      waringRank F₁ d₁ * waringRank F₂ d₂ *
        max (d₁ + 2 - waringRank F₁ d₁) (d₂ + 2 - waringRank F₂ d₂) :=
  (waringRank_disjointProdFin F₁ F₂ (d₁ + d₂)).trans
    (waringRank_disjointProd_binary hd₁ hd₂ hF₁ hF₁_ne hF₂ hF₂_ne)

end BinaryProduct

end Papers.arxiv_2610_18346
