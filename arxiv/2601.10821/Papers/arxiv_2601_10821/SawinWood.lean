module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10821.ModulePresentation

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Nakayama
import TauCeti.LinearAlgebra.Quotient.Prod

/-!
# Nakayama Surjection Counting and the Sawin--Wood Distribution

This module formalizes Nakayama surjection counting over finite local rings, the Sawin--Wood
limiting probability weight, the exact finite-$n$ cokernel distribution of Haar random matrices
over a finite local ring, and the asymptotic Sawin--Wood theorem.

## Main declarations

* `natCard_surjective_fin_linearMap`, `sawinWoodWeight`, `hasProd_sawinWoodFactor`,
  `toProbDist_map_haarMatrixPMF_coker`, `tendsto_haarMatrix_coker_prob`.

## Source correspondence

Corresponds to `Main_File.tex` (§1.1, lines 140–163).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

universe u v w

namespace Papers.arxiv_2601_10821

/-! ### 4. Nakayama surjection counting and the Sawin--Wood formula -/

section SurjectionCount

private lemma card_linearMap_fin_field {K : Type u} [Field K] [Finite K]
    (m r : ℕ) :
    Nat.card {f : (Fin m → K) →ₗ[K] (Fin r → K) // Function.Surjective f} =
      if m < r then 0 else ∏ j ∈ Finset.range r, (Nat.card K ^ m - Nat.card K ^ j) := by
  classical
  let _ := Fintype.ofFinite K
  have hfin_hom (a b : ℕ) : Finite ((Fin a → K) →ₗ[K] (Fin b → K)) := by
    let e : ((Fin a → K) →ₗ[K] (Fin b → K)) ≃ (Fin a → Fin b → K) :=
      { toFun := fun f i ↦ f (Pi.single i 1)
        invFun := Fintype.linearCombination K
        left_inv := fun f ↦ (Pi.basisFun K (Fin a)).ext fun i ↦ by simp
        right_inv := fun v ↦ funext fun i ↦ by simp }
    exact Finite.of_equiv _ e.symm
  have hfin_hom1 (a : ℕ) : Finite ((Fin a → K) →ₗ[K] K) := by
    let e : ((Fin a → K) →ₗ[K] K) ≃ (Fin a → K) :=
      { toFun := fun f i ↦ f (Pi.single i 1)
        invFun := Fintype.linearCombination K
        left_inv := fun f ↦ (Pi.basisFun K (Fin a)).ext fun i ↦ by simp
        right_inv := fun v ↦ funext fun i ↦ by simp }
    exact Finite.of_equiv _ e.symm
  induction r with
  | zero =>
    have hfin0 : ¬ m < 0 := Nat.not_lt_zero m
    simp only [hfin0, ↓reduceIte, Finset.range_zero, Finset.prod_empty]
    have hun : Unique {f : (Fin m → K) →ₗ[K] (Fin 0 → K) // Function.Surjective f} :=
      ⟨⟨0, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩, fun ⟨_, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  | succ r ih =>
    let eqv :
        ((Fin m → K) →ₗ[K] (Fin (r + 1) → K)) ≃
          ((Fin m → K) →ₗ[K] (Fin r → K)) × ((Fin m → K) →ₗ[K] K) :=
      { toFun := fun F ↦
          ({ toFun := fun x i ↦ F x i.castSucc
             map_add' := fun x y ↦ funext fun i ↦ congrFun (F.map_add x y) i.castSucc
             map_smul' := fun c x ↦ funext fun i ↦ congrFun (F.map_smul c x) i.castSucc },
           { toFun := fun x ↦ F x (Fin.last r)
             map_add' := fun x y ↦ congrFun (F.map_add x y) (Fin.last r)
             map_smul' := fun c x ↦ congrFun (F.map_smul c x) (Fin.last r) })
        invFun := fun ⟨f, φ⟩ ↦
          { toFun := fun x ↦ Fin.snoc (f x) (φ x)
            map_add' := fun x y ↦ by
              ext i
              induction i using Fin.lastCases with
              | last => simp
              | cast j => simp
            map_smul' := fun c x ↦ by
              ext i
              induction i using Fin.lastCases with
              | last => simp
              | cast j => simp }
        left_inv := fun F ↦ LinearMap.ext fun x ↦ by
          ext i
          induction i using Fin.lastCases with
          | last => simp
          | cast j => simp
        right_inv := fun ⟨f, φ⟩ ↦ Prod.ext
          (LinearMap.ext fun x ↦ funext fun j ↦ by simp)
          (LinearMap.ext fun x ↦ by simp) }
    have hsurj (f : (Fin m → K) →ₗ[K] (Fin r → K)) (φ : (Fin m → K) →ₗ[K] K) :
        Function.Surjective (eqv.symm (f, φ)) ↔
          Function.Surjective f ∧ ¬ ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ f = φ := by
      constructor
      · intro hF
        refine ⟨fun y ↦ ?_, ?_⟩
        · obtain ⟨x, hx⟩ := hF (Fin.snoc y 0)
          refine ⟨x, funext fun j ↦ ?_⟩
          have hj := congrFun hx j.castSucc
          simpa [eqv] using hj
        · rintro ⟨ψ, rfl⟩
          obtain ⟨x, hx⟩ := hF (Fin.snoc 0 1)
          have hf0 : f x = 0 := funext fun j ↦ by
            have hj := congrFun hx j.castSucc
            simpa [eqv] using hj
          have hlast : ψ (f x) = 1 := by
            have hl := congrFun hx (Fin.last r)
            simpa [eqv] using hl
          rw [hf0, map_zero] at hlast
          exact zero_ne_one hlast
      · rintro ⟨hf, hnot⟩ z
        have hker_not : ∃ x ∈ LinearMap.ker f, φ x ≠ 0 := by
          by_contra! hzero
          apply hnot
          have hle : LinearMap.ker f ≤ LinearMap.ker φ := fun x hx ↦ hzero x hx
          obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
          refine ⟨φ ∘ₗ s, LinearMap.ext fun x ↦ ?_⟩
          have hsub : x - s (f x) ∈ LinearMap.ker f := by
            rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply,
              sub_self]
          have := hle hsub
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
          exact this.symm
        obtain ⟨k₀, hk₀, hφk₀⟩ := hker_not
        obtain ⟨x₀, hx₀⟩ := hf (Fin.init z)
        let c : K := (z (Fin.last r) - φ x₀) / φ k₀
        refine ⟨x₀ + c • k₀, ?_⟩
        ext i
        induction i using Fin.lastCases with
        | last =>
          have hs : (eqv.symm (f, φ)) (x₀ + c • k₀) (Fin.last r) =
              Fin.snoc (α := fun _ ↦ K) (f (x₀ + c • k₀)) (φ (x₀ + c • k₀)) (Fin.last r) := rfl
          rw [hs, Fin.snoc_last, map_add, map_smul, smul_eq_mul,
            div_mul_cancel₀ _ hφk₀, add_sub_cancel]
        | cast j =>
          have hs : (eqv.symm (f, φ)) (x₀ + c • k₀) j.castSucc =
              Fin.snoc (α := fun _ ↦ K) (f (x₀ + c • k₀)) (φ (x₀ + c • k₀)) j.castSucc := rfl
          rw [hs, Fin.snoc_castSucc, map_add, map_smul, LinearMap.mem_ker.mp hk₀, smul_zero,
            add_zero, hx₀]
          rfl
    let S := {p : ((Fin m → K) →ₗ[K] (Fin r → K)) × ((Fin m → K) →ₗ[K] K) //
      Function.Surjective p.1 ∧ ¬ ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ p.1 = p.2}
    have hcard_eq :
        Nat.card {F : (Fin m → K) →ₗ[K] (Fin (r + 1) → K) // Function.Surjective F} =
          Nat.card S := by
      refine Nat.card_congr
        { toFun := fun ⟨F, hF⟩ ↦ ⟨eqv F, (hsurj _ _).mp (by simpa using hF)⟩
          invFun := fun ⟨p, hp⟩ ↦ ⟨eqv.symm p, (hsurj p.1 p.2).mpr hp⟩
          left_inv := fun ⟨F, _⟩ ↦ Subtype.ext (eqv.left_inv F)
          right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (eqv.right_inv p) }
    rw [hcard_eq]
    have hcard_all : Nat.card ((Fin m → K) →ₗ[K] K) = Nat.card K ^ m := by
      let b : ((Fin m → K) →ₗ[K] K) ≃ (Fin m → K) :=
        { toFun := fun φ i ↦ φ (Pi.single i 1)
          invFun := Fintype.linearCombination K
          left_inv := fun φ ↦ (Pi.basisFun K (Fin m)).ext fun i ↦ by simp
          right_inv := fun a ↦ funext fun i ↦ by simp }
      rw [Nat.card_congr b, Nat.card_fun, Nat.card_fin]
    have hcard_comp (f : (Fin m → K) →ₗ[K] (Fin r → K)) (hf : Function.Surjective f) :
        Nat.card {φ : (Fin m → K) →ₗ[K] K // ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ f = φ} =
          Nat.card K ^ r := by
      let eψ : ((Fin r → K) →ₗ[K] K) ≃
          {φ : (Fin m → K) →ₗ[K] K // ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ f = φ} :=
        { toFun := fun ψ ↦ ⟨ψ ∘ₗ f, ψ, rfl⟩
          invFun := fun φ ↦ φ.2.choose
          left_inv := fun ψ ↦ LinearMap.ext fun y ↦ by
            obtain ⟨x, rfl⟩ := hf y
            have := LinearMap.congr_fun ((⟨ψ ∘ₗ f, ψ, rfl⟩ :
              {φ : (Fin m → K) →ₗ[K] K // ∃ ψ, ψ ∘ₗ f = φ}).2.choose_spec) x
            simpa using this
          right_inv := fun φ ↦ Subtype.ext φ.2.choose_spec }
      let br : ((Fin r → K) →ₗ[K] K) ≃ (Fin r → K) :=
        { toFun := fun φ i ↦ φ (Pi.single i 1)
          invFun := Fintype.linearCombination K
          left_inv := fun φ ↦ (Pi.basisFun K (Fin r)).ext fun i ↦ by simp
          right_inv := fun a ↦ funext fun i ↦ by simp }
      rw [← Nat.card_congr eψ, Nat.card_congr br, Nat.card_fun, Nat.card_fin]
    have hcard_fiber (f : (Fin m → K) →ₗ[K] (Fin r → K)) (hf : Function.Surjective f) :
        Nat.card {φ : (Fin m → K) →ₗ[K] K // ¬ ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ f = φ} =
          Nat.card K ^ m - Nat.card K ^ r := by
      have _ := hfin_hom1 m
      let _ := Fintype.ofFinite ((Fin m → K) →ₗ[K] K)
      have htot := Fintype.card_subtype_compl
        (fun φ : (Fin m → K) →ₗ[K] K ↦ ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ f = φ)
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card] at htot
      have htot' : Nat.card {φ : (Fin m → K) →ₗ[K] K // ¬ ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ f = φ} =
          Nat.card ((Fin m → K) →ₗ[K] K) -
            Nat.card {φ : (Fin m → K) →ₗ[K] K // ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ f = φ} := htot
      rw [htot', hcard_comp f hf, hcard_all]
    have hS_sigma :
        S ≃ Σ f : {f : (Fin m → K) →ₗ[K] (Fin r → K) // Function.Surjective f},
          {φ : (Fin m → K) →ₗ[K] K // ¬ ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ f.1 = φ} :=
      { toFun := fun ⟨⟨f, φ⟩, hf, hφ⟩ ↦ ⟨⟨f, hf⟩, ⟨φ, hφ⟩⟩
        invFun := fun ⟨⟨f, hf⟩, ⟨φ, hφ⟩⟩ ↦ ⟨⟨f, φ⟩, hf, hφ⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have _ := hfin_hom m r
    have _ := hfin_hom1 m
    have : Finite {f : (Fin m → K) →ₗ[K] (Fin r → K) // Function.Surjective f} :=
      Subtype.finite
    let _ := Fintype.ofFinite {f : (Fin m → K) →ₗ[K] (Fin r → K) // Function.Surjective f}
    have : ∀ f : {f : (Fin m → K) →ₗ[K] (Fin r → K) // Function.Surjective f},
        Finite {φ : (Fin m → K) →ₗ[K] K // ¬ ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ f.1 = φ} :=
      fun _ ↦ Subtype.finite
    rw [Nat.card_congr hS_sigma, Nat.card_sigma]
    have hsum :
        (∑ f : {f : (Fin m → K) →ₗ[K] (Fin r → K) // Function.Surjective f},
          Nat.card {φ : (Fin m → K) →ₗ[K] K // ¬ ∃ ψ : (Fin r → K) →ₗ[K] K, ψ ∘ₗ f.1 = φ}) =
          Nat.card {f : (Fin m → K) →ₗ[K] (Fin r → K) // Function.Surjective f} *
            (Nat.card K ^ m - Nat.card K ^ r) := by
      rw [Finset.sum_congr rfl fun f _ ↦ hcard_fiber f.1 f.2, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, smul_eq_mul]
    rw [hsum, ih]
    by_cases hmr : m < r + 1
    · simp only [hmr, ↓reduceIte]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hmr) with hlt | rfl
      · simp [hlt]
      · simp
    · have hge : r ≤ m := by omega
      simp [hmr, not_lt.mpr hge, Finset.prod_range_succ]

private lemma card_subtype_map_eq {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] (Φ : G →+ H) (hΦ : Function.Surjective Φ)
    (P : G → Prop) (Q : H → Prop) (hPQ : ∀ g : G, P g ↔ Q (Φ g)) :
    Nat.card {g : G // P g} * Nat.card H = Nat.card {h : H // Q h} * Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  have hfib (h : H) : Nat.card {g : G // Φ g = h} = Nat.card (AddMonoidHom.ker Φ) := by
    obtain ⟨g₀, rfl⟩ := hΦ h
    refine Nat.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g - g₀, by simp [AddMonoidHom.mem_ker, hg]⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨g₀ + k, by simp [AddMonoidHom.mem_ker.mp hk]⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (by simp) }
  have hG_eq : Nat.card G = Nat.card H * Nat.card (AddMonoidHom.ker Φ) := by
    have hsplit : G ≃ Σ h : H, {g : G // Φ g = h} :=
      { toFun := fun g ↦ ⟨Φ g, ⟨g, rfl⟩⟩
        invFun := fun x ↦ x.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, hg⟩⟩ ↦ by subst hg; rfl }
    rw [Nat.card_congr hsplit, Nat.card_sigma]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
  have hP_eq :
      Nat.card {g : G // P g} = Nat.card {h : H // Q h} * Nat.card (AddMonoidHom.ker Φ) := by
    have hsplit : {g : G // P g} ≃ Σ h : {h : H // Q h}, {g : G // Φ g = h.1} :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨⟨Φ g, (hPQ g).mp hg⟩, ⟨g, rfl⟩⟩
        invFun := fun ⟨⟨h, hh⟩, ⟨g, hg⟩⟩ ↦ ⟨g, (hPQ g).mpr (hg.symm ▸ hh)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
    rw [Nat.card_congr hsplit, Nat.card_sigma]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
  rw [hP_eq, hG_eq]
  ring

private lemma ideal_smul_top_quot_eq_bot {R : Type u} [CommRing R] (I : Ideal R)
    {M : Type v} [AddCommGroup M] [Module R M] :
    I • (⊤ : Submodule R (M ⧸ (I • (⊤ : Submodule R M)))) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro r hr w _
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ w
    change r • Submodule.Quotient.mk a ∈ (⊥ : Submodule R _)
    rw [Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro a b ha hb
    rw [Submodule.mem_bot] at ha hb ⊢
    rw [ha, hb, add_zero]

/-- Nakayama surjection counting: for any finite $R$-module `A` over a finite local ring `R`
with residue field `k = IsLocalRing.ResidueField R`, the fraction of `R`-linear maps
`(Fin n → R) →ₗ[R] A` that are surjective is `0` if `n < minGenCount R A`, and
`∏ j ∈ Finset.range (minGenCount R A), (1 - (Nat.card k : ℝ) ^ ((j : ℤ) - (n : ℤ)))`
if `minGenCount R A ≤ n`. -/
theorem natCard_surjective_fin_linearMap (R : Type u) (A : Type v)
    [CommRing R] [IsLocalRing R] [Finite R] [AddCommGroup A] [Module R A] [Finite A] (n : ℕ) :
    (Nat.card {f : (Fin n → R) →ₗ[R] A // Function.Surjective f} : ℝ) / (Nat.card A : ℝ) ^ n =
      if n < minGenCount R A then 0
      else ∏ j ∈ Finset.range (minGenCount R A),
        (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ ((j : ℤ) - (n : ℤ))) := by
  classical
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  let k := R ⧸ IsLocalRing.maximalIdeal R
  let m := IsLocalRing.maximalIdeal R
  let V := A ⧸ (m • (⊤ : Submodule R A))
  let π : A →ₗ[R] V := (m • (⊤ : Submodule R A)).mkQ
  have hπ : Function.Surjective π := Submodule.mkQ_surjective _
  let b : Module.Basis (Fin (minGenCount R A)) k V := Module.finBasis k V
  let e : V ≃ₗ[R] (Fin (minGenCount R A) → k) := b.equivFun.restrictScalars R
  let π' : A →ₗ[R] (Fin (minGenCount R A) → k) := e.toLinearMap ∘ₗ π
  have hπ' : Function.Surjective π' := e.surjective.comp hπ
  have hmap_smul_zero (f : (Fin n → R) →ₗ[R] A)
      {v : Fin n → R} (hv : v ∈ m • (⊤ : Submodule R (Fin n → R))) :
      π' (f v) = 0 := by
    have hfv : (π ∘ₗ f) v ∈ m • (⊤ : Submodule R V) := by
      have : (π ∘ₗ f) v ∈ (m • (⊤ : Submodule R (Fin n → R))).map (π ∘ₗ f) := ⟨v, hv, rfl⟩
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    rw [ideal_smul_top_quot_eq_bot m, Submodule.mem_bot] at hfv
    change e ((π ∘ₗ f) v) = 0
    rw [hfv, map_zero]
  let Φ : ((Fin n → R) →ₗ[R] A) →+ ((Fin n → k) →ₗ[k] (Fin (minGenCount R A) → k)) :=
    { toFun := fun f ↦
        { toFun := fun x ↦ π' (f fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (x i))
          map_add' := fun x y ↦ by
            have hsub : (fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (x i + y i)) -
                ((fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (x i)) +
                  (fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (y i))) ∈
                m • (⊤ : Submodule R (Fin n → R)) :=
              smul_single_mem_ideal_smul_top _ fun i ↦ by
                rw [Pi.sub_apply, Pi.add_apply, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add,
                  Function.surjInv_eq Ideal.Quotient.mk_surjective,
                  Function.surjInv_eq Ideal.Quotient.mk_surjective,
                  Function.surjInv_eq Ideal.Quotient.mk_surjective, sub_self]
            have h0 := hmap_smul_zero f hsub
            rw [map_sub, map_sub, map_add, map_add, sub_eq_zero] at h0
            exact h0
          map_smul' := fun c x ↦ by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
            have hsub :
                (fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective
                  (Ideal.Quotient.mk m r * x i)) -
                  r • (fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (x i)) ∈
                  m • (⊤ : Submodule R (Fin n → R)) :=
              smul_single_mem_ideal_smul_top _ fun i ↦ by
                rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← Ideal.Quotient.eq_zero_iff_mem,
                  map_sub, map_mul, Function.surjInv_eq Ideal.Quotient.mk_surjective,
                  Function.surjInv_eq Ideal.Quotient.mk_surjective, sub_self]
            have h0 := hmap_smul_zero f hsub
            rw [map_sub, map_sub, map_smul, map_smul, sub_eq_zero] at h0
            change π' (f fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective
              (Ideal.Quotient.mk m r * x i)) =
              Ideal.Quotient.mk m r •
                π' (f fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (x i))
            rw [h0]
            exact (algebraMap_smul (R := R) k r _).symm }
      map_zero' := LinearMap.ext fun x ↦ by simp
      map_add' := fun f g ↦ LinearMap.ext fun x ↦ by simp }
  have hΦ_apply (f : (Fin n → R) →ₗ[R] A) (y : Fin n → R) :
      Φ f (fun i ↦ Ideal.Quotient.mk m (y i)) = π' (f y) := by
    have hsub :
        (fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (Ideal.Quotient.mk m (y i))) - y ∈
          m • (⊤ : Submodule R (Fin n → R)) :=
      smul_single_mem_ideal_smul_top _ fun i ↦ by
        rw [Pi.sub_apply, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          Function.surjInv_eq Ideal.Quotient.mk_surjective, sub_self]
    have h0 := hmap_smul_zero f hsub
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0
  have hΦ_surj : Function.Surjective Φ := by
    intro g
    let bR := Pi.basisFun R (Fin n)
    choose a ha using fun i : Fin n ↦ hπ' (g (fun j ↦ Ideal.Quotient.mk m (bR i j)))
    refine ⟨Fintype.linearCombination R a, LinearMap.ext fun x ↦ ?_⟩
    have hx : x = ∑ i : Fin n, x i • fun j ↦ Ideal.Quotient.mk m (bR i j) := by
      ext j
      simp [bR, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    have hlhs : Φ (Fintype.linearCombination R a) x = ∑ i : Fin n, x i • π' (a i) := by
      have hx' : (fun j ↦ Ideal.Quotient.mk m ((∑ i : Fin n,
          Function.surjInv Ideal.Quotient.mk_surjective (x i) • bR i) j)) = x := by
        ext j
        simp [bR, Pi.single_apply, Function.surjInv_eq Ideal.Quotient.mk_surjective]
      conv_lhs => rw [← hx', hΦ_apply]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb_eq : (Fintype.linearCombination R a) (bR i) = a i := by
        simp [bR, Pi.basisFun_apply]
      have hmk : Ideal.Quotient.mk m (Function.surjInv Ideal.Quotient.mk_surjective (x i)) = x i :=
        Function.surjInv_eq Ideal.Quotient.mk_surjective (x i)
      rw [map_smul, LinearMap.map_smul, hb_eq]
      calc Function.surjInv Ideal.Quotient.mk_surjective (x i) • π' (a i)
          = algebraMap R k (Function.surjInv Ideal.Quotient.mk_surjective (x i)) • π' (a i) :=
              (algebraMap_smul k _ _).symm
        _ = Ideal.Quotient.mk m (Function.surjInv Ideal.Quotient.mk_surjective (x i)) •
              π' (a i) := rfl
        _ = x i • π' (a i) := by rw [hmk]
    rw [hlhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha i, map_smul]
  have hPQ (f : (Fin n → R) →ₗ[R] A) : Function.Surjective f ↔ Function.Surjective (Φ f) := by
    constructor
    · intro hf w
      obtain ⟨y, hy⟩ := hf (Function.surjInv hπ' w)
      refine ⟨fun i ↦ Ideal.Quotient.mk m (y i), ?_⟩
      rw [hΦ_apply, hy, Function.surjInv_eq hπ' w]
    · intro hΦf
      have : Module.Finite R A := .of_finite
      refine LinearMap.surjective_of_surjective_comp_mkQ f m
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_
      intro w
      obtain ⟨x, hx⟩ := hΦf (e w)
      refine ⟨fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (x i), ?_⟩
      have hx' : (fun i ↦ Ideal.Quotient.mk m
          (Function.surjInv Ideal.Quotient.mk_surjective (x i))) = x :=
        funext fun i ↦ Function.surjInv_eq Ideal.Quotient.mk_surjective (x i)
      have heq : π' (f fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (x i)) = e w := by
        have h1 := hΦ_apply f (fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (x i))
        rw [hx'] at h1
        exact h1.symm.trans hx
      exact e.injective heq
  have : Finite k := _root_.Finite.of_surjective (⇑(Ideal.Quotient.mk m))
    Ideal.Quotient.mk_surjective
  have hfin_res : Finite (IsLocalRing.ResidueField R) := this
  have hcard_dom : Nat.card ((Fin n → R) →ₗ[R] A) = Nat.card A ^ n := by
    let eqvA : ((Fin n → R) →ₗ[R] A) ≃ (Fin n → A) :=
      { toFun := fun f i ↦ f (Pi.single i 1)
        invFun := Fintype.linearCombination R
        left_inv := fun f ↦ (Pi.basisFun R (Fin n)).ext fun i ↦ by simp
        right_inv := fun a ↦ funext fun i ↦ by simp }
    rw [Nat.card_congr eqvA, Nat.card_fun, Nat.card_fin]
  have hcard_cod : Nat.card ((Fin n → k) →ₗ[k] (Fin (minGenCount R A) → k)) =
      Nat.card k ^ (minGenCount R A * n) := by
    let eqvk : ((Fin n → k) →ₗ[k] (Fin (minGenCount R A) → k)) ≃
        (Fin n → Fin (minGenCount R A) → k) :=
      { toFun := fun f i ↦ f (Pi.single i 1)
        invFun := Fintype.linearCombination k
        left_inv := fun f ↦ (Pi.basisFun k (Fin n)).ext fun i ↦ by simp
        right_inv := fun a ↦ funext fun i ↦ by simp }
    rw [Nat.card_congr eqvk, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, ← pow_mul,
      mul_comm]
  have hfin_dom : Finite ((Fin n → R) →ₗ[R] A) := by
    let eqvA : ((Fin n → R) →ₗ[R] A) ≃ (Fin n → A) :=
      { toFun := fun f i ↦ f (Pi.single i 1)
        invFun := Fintype.linearCombination R
        left_inv := fun f ↦ (Pi.basisFun R (Fin n)).ext fun i ↦ by simp
        right_inv := fun a ↦ funext fun i ↦ by simp }
    exact Finite.of_equiv _ eqvA.symm
  have hfin_cod : Finite ((Fin n → k) →ₗ[k] (Fin (minGenCount R A) → k)) := by
    let eqvk : ((Fin n → k) →ₗ[k] (Fin (minGenCount R A) → k)) ≃
        (Fin n → Fin (minGenCount R A) → k) :=
      { toFun := fun f i ↦ f (Pi.single i 1)
        invFun := Fintype.linearCombination k
        left_inv := fun f ↦ (Pi.basisFun k (Fin n)).ext fun i ↦ by simp
        right_inv := fun a ↦ funext fun i ↦ by simp }
    exact Finite.of_equiv _ eqvk.symm
  have hprop := card_subtype_map_eq Φ hΦ_surj
    (fun f ↦ Function.Surjective f) (fun g ↦ Function.Surjective g) hPQ
  rw [hcard_dom, hcard_cod, card_linearMap_fin_field] at hprop
  have hk_card_eq : Nat.card k = Nat.card (IsLocalRing.ResidueField R) := rfl
  rw [hk_card_eq] at hprop
  have hk_pos : (0 : ℝ) < (Nat.card (IsLocalRing.ResidueField R) : ℝ) :=
    Nat.cast_pos.mpr (@Nat.card_pos _ _ hfin_res)
  have hA_pos : (0 : ℝ) < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hprop_real :
      (Nat.card {f : (Fin n → R) →ₗ[R] A // Function.Surjective f} : ℝ) *
          (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (minGenCount R A * n) =
        ((if n < minGenCount R A then 0
          else ∏ j ∈ Finset.range (minGenCount R A),
            (Nat.card (IsLocalRing.ResidueField R) ^ n -
              Nat.card (IsLocalRing.ResidueField R) ^ j) : ℕ) : ℝ) *
          (Nat.card A : ℝ) ^ n := by
    exact_mod_cast hprop
  by_cases hn : n < minGenCount R A
  · simp only [hn, ↓reduceIte] at hprop_real ⊢
    simp only [Nat.cast_zero, zero_mul] at hprop_real
    have hpow_ne : (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (minGenCount R A * n) ≠ 0 := by
      positivity
    have hnum_zero : (Nat.card {f : (Fin n → R) →ₗ[R] A // Function.Surjective f} : ℝ) = 0 :=
      (mul_eq_zero.mp hprop_real).resolve_right hpow_ne
    rw [hnum_zero, zero_div]
  · simp only [hn, ↓reduceIte] at hprop_real ⊢
    have hle : minGenCount R A ≤ n := not_lt.mp hn
    have hpow_ne : (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (minGenCount R A * n) ≠ 0 := by
      positivity
    have hA_ne : (Nat.card A : ℝ) ^ n ≠ 0 := by positivity
    have hdiv :
        (Nat.card {f : (Fin n → R) →ₗ[R] A // Function.Surjective f} : ℝ) / (Nat.card A : ℝ) ^ n =
          ((∏ j ∈ Finset.range (minGenCount R A),
              (Nat.card (IsLocalRing.ResidueField R) ^ n -
                Nat.card (IsLocalRing.ResidueField R) ^ j) : ℕ) : ℝ) /
            (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (minGenCount R A * n) := by
      field_simp [hpow_ne, hA_ne]
      linarith [hprop_real]
    rw [hdiv]
    push_cast
    have hcast (j : ℕ) (hj : j ∈ Finset.range (minGenCount R A)) :
        ((Nat.card (IsLocalRing.ResidueField R) ^ n -
            Nat.card (IsLocalRing.ResidueField R) ^ j : ℕ) : ℝ) =
          (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ n -
            (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ j := by
      have hj_le : j ≤ n := (Finset.mem_range.mp hj).le.trans hle
      have hcard_pos : 0 < Nat.card (IsLocalRing.ResidueField R) := @Nat.card_pos _ _ hfin_res
      rw [Nat.cast_sub (Nat.pow_le_pow_right hcard_pos hj_le), Nat.cast_pow, Nat.cast_pow]
    rw [Finset.prod_congr rfl hcast]
    have hpow_eq : (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (minGenCount R A * n) =
        ∏ _j ∈ Finset.range (minGenCount R A), (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ n := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
    rw [hpow_eq, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hkn_ne : (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ n ≠ 0 := by positivity
    rw [sub_div, div_self hkn_ne, zpow_sub₀ hk_pos.ne', zpow_natCast, zpow_natCast]

end SurjectionCount


/-! ### 5. The Sawin--Wood distribution and asymptotic theorem -/


section SawinWood

/-- The Sawin--Wood limiting probability weight for a finite $R$-module `A` over a finite local
ring `R` at offset $u \in \mathbb{Z}$:
$$\frac{1}{|A|^u |\mathrm{Aut}_R(A)|} \prod_{j=0}^{\infty}
  \left(1 - q^{-(d(A) + u + 1 + j)}\right),$$
where $q = |\mathrm{ResidueField}\,R|$ and $d(A) = \mathrm{minPresDiff}\,R\,A$. -/
noncomputable def sawinWoodWeight (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [Finite A] (u : ℤ) : ℝ :=
  let _ : Module.Finite R A := .of_finite
  ((Nat.card A : ℝ) ^ (-u) / (Nat.card (A ≃ₗ[R] A) : ℝ)) *
    ∏' j : ℕ, (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^
      (-(minPresDiff R A + u + 1 + (j : ℤ))))

/-- Definitional unfolding of `sawinWoodWeight`. -/
lemma sawinWoodWeight_def (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [Finite A] (u : ℤ) :
    sawinWoodWeight R A u =
      let _ : Module.Finite R A := .of_finite
      ((Nat.card A : ℝ) ^ (-u) / (Nat.card (A ≃ₗ[R] A) : ℝ)) *
        ∏' j : ℕ, (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^
          (-(minPresDiff R A + u + 1 + (j : ℤ)))) :=
  rfl

private lemma one_lt_natCard_residueField (R : Type u) [CommRing R] [IsLocalRing R] [Finite R] :
    1 < Nat.card (IsLocalRing.ResidueField R) := by
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  exact Finite.one_lt_card

private lemma zpow_neg_add_nat_eq (q : ℝ) (hq : q ≠ 0) (s : ℤ) (j : ℕ) :
    q ^ (-(s + (j : ℤ))) = q ^ (-s) * (q⁻¹) ^ j := by
  rw [neg_add, zpow_add₀ hq, zpow_neg, zpow_neg, zpow_natCast, inv_pow]

/-- For every finite local ring `R` and all integers `d, u : ℤ`, the Sawin--Wood infinite product
`∏' j : ℕ, (1 - q ^ (-(d + u + 1 + j)))` converges (`HasProd`). -/
theorem hasProd_sawinWoodFactor (R : Type u) [CommRing R] [IsLocalRing R] [Finite R] (d u : ℤ) :
    HasProd (fun j : ℕ ↦
        1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (-(d + u + 1 + (j : ℤ))))
      (∏' j : ℕ,
        (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (-(d + u + 1 + (j : ℤ))))) := by
  have hq : (1 : ℝ) < (Nat.card (IsLocalRing.ResidueField R) : ℝ) := by
    exact_mod_cast one_lt_natCard_residueField R
  have hq0 : (0 : ℝ) < (Nat.card (IsLocalRing.ResidueField R) : ℝ) := by linarith
  have hinv_lt : (Nat.card (IsLocalRing.ResidueField R) : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hq
  have hsum : Summable (fun j : ℕ ↦
      -((Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (-(d + u + 1))) *
        ((Nat.card (IsLocalRing.ResidueField R) : ℝ)⁻¹) ^ j) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le) hinv_lt).mul_left _
  have hmult := Real.multipliable_one_add_of_summable hsum
  have hfun : (fun j : ℕ ↦ 1 + (-((Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (-(d + u + 1))) *
      ((Nat.card (IsLocalRing.ResidueField R) : ℝ)⁻¹) ^ j)) =
      (fun j : ℕ ↦
        1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (-(d + u + 1 + (j : ℤ)))) := by
    ext j
    rw [neg_mul, ← sub_eq_add_neg, zpow_neg_add_nat_eq _ hq0.ne' (d + u + 1) j]
  rw [hfun] at hmult
  exact hmult.hasProd

private lemma card_coker_matrix_eq (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R]
    [Finite R] [AddCommGroup A] [Module R A] [Finite A] (n m : ℕ) :
    let _ : Module.Finite R A := .of_finite
    (Nat.card {M : Matrix (Fin n) (Fin m) R //
        matrixCokerClass M = FinModIsoClass.of R A} : ℝ) *
      (Nat.card (A ≃ₗ[R] A) : ℝ) =
      (Nat.card {p : (Fin n → R) →ₗ[R] A // Function.Surjective p} : ℝ) *
        if (m : ℤ) < (n : ℤ) - minPresDiff R A then 0
        else ((Nat.card R : ℝ) ^ n / (Nat.card A : ℝ)) ^ m *
          ∏ j ∈ Finset.range (Int.toNat ((n : ℤ) - minPresDiff R A)),
            (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ ((j : ℤ) - (m : ℤ))) := by
  classical
  let _ : Module.Finite R A := .of_finite
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite A
  have hfin_hom : Finite ((Fin n → R) →ₗ[R] A) := by
    let eqvA : ((Fin n → R) →ₗ[R] A) ≃ (Fin n → A) :=
      { toFun := fun f i ↦ f (Pi.single i 1)
        invFun := Fintype.linearCombination R
        left_inv := fun f ↦ (Pi.basisFun R (Fin n)).ext fun i ↦ by simp
        right_inv := fun a ↦ funext fun i ↦ by simp }
    exact Finite.of_equiv _ eqvA.symm
  have hfin_aut : Finite (A ≃ₗ[R] A) :=
    Finite.of_injective (fun e : A ≃ₗ[R] A ↦ (e : A → A)) DFunLike.coe_injective
  let Pairs := Σ M : {M : Matrix (Fin n) (Fin m) R //
      matrixCokerClass M = FinModIsoClass.of R A},
    {p : (Fin n → R) →ₗ[R] A // Function.Surjective p ∧ LinearMap.ker p = matrixColSpan M.1}
  let Pairs' := Σ p : {p : (Fin n → R) →ₗ[R] A // Function.Surjective p},
    {M : Matrix (Fin n) (Fin m) R // matrixColSpan M = LinearMap.ker p.1}
  have heqv : Pairs ≃ Pairs' :=
    { toFun := fun ⟨⟨M, _⟩, ⟨p, hp, hker⟩⟩ ↦ ⟨⟨p, hp⟩, ⟨M, hker.symm⟩⟩
      invFun := fun ⟨⟨p, hp⟩, ⟨M, hcol⟩⟩ ↦ ⟨⟨M, by
        rw [matrixCokerClass_eq_of_iff]
        exact ⟨(Submodule.quotEquivOfEq _ _ hcol).trans (LinearMap.quotKerEquivOfSurjective p hp)⟩⟩,
        ⟨p, hp, hcol.symm⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hfib_M (M : {M : Matrix (Fin n) (Fin m) R //
      matrixCokerClass M = FinModIsoClass.of R A}) :
      Nat.card {p : (Fin n → R) →ₗ[R] A //
          Function.Surjective p ∧ LinearMap.ker p = matrixColSpan M.1} =
        Nat.card (A ≃ₗ[R] A) := by
    obtain ⟨e₀⟩ := (matrixCokerClass_eq_of_iff M.1).mp M.2
    refine Nat.card_congr
      { toFun := fun ⟨p, hp, hker⟩ ↦
          e₀.symm.trans ((Submodule.quotEquivOfEq _ _ hker.symm).trans
            (LinearMap.quotKerEquivOfSurjective p hp))
        invFun := fun φ ↦
          ⟨φ.toLinearMap ∘ₗ e₀.toLinearMap ∘ₗ (matrixColSpan M.1).mkQ,
            φ.surjective.comp (e₀.surjective.comp (Submodule.mkQ_surjective _)), by
            ext x
            simp⟩
        left_inv := fun ⟨p, hp, hker⟩ ↦ Subtype.ext (LinearMap.ext fun x ↦ by
          change (e₀.symm.trans ((Submodule.quotEquivOfEq (matrixColSpan M.1)
            (LinearMap.ker p) hker.symm).trans (LinearMap.quotKerEquivOfSurjective p hp)))
            (e₀ ((matrixColSpan M.1).mkQ x)) = p x
          simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
          rfl)
        right_inv := fun φ ↦ LinearEquiv.ext fun a ↦ by
          obtain ⟨q, rfl⟩ := e₀.surjective a
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
          simp }
  have hfib_p (p : {p : (Fin n → R) →ₗ[R] A // Function.Surjective p}) :
      Nat.card {M : Matrix (Fin n) (Fin m) R // matrixColSpan M = LinearMap.ker p.1} =
        Nat.card {g : (Fin m → R) →ₗ[R] LinearMap.ker p.1 // Function.Surjective g} := by
    refine Nat.card_congr
      { toFun := fun ⟨M, hcol⟩ ↦
          ⟨M.mulVecLin.codRestrict (LinearMap.ker p.1) (fun x ↦ by
            rw [← hcol]; exact LinearMap.mem_range_self _ _), fun ⟨y, hy⟩ ↦ by
            rw [← hcol] at hy
            obtain ⟨x, hx⟩ := hy
            exact ⟨x, Subtype.ext hx⟩⟩
        invFun := fun ⟨g, hg⟩ ↦
          ⟨LinearMap.toMatrix' ((LinearMap.ker p.1).subtype ∘ₗ g), by
            ext v
            simp only [mem_matrixColSpan_iff]
            have hmulVec (x : Fin m → R) :
                LinearMap.toMatrix' ((LinearMap.ker p.1).subtype ∘ₗ g) *ᵥ x = g x := by
              rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
              rfl
            simp_rw [hmulVec]
            constructor
            · rintro ⟨x, rfl⟩; exact (g x).2
            · intro hv; obtain ⟨x, hx⟩ := hg ⟨v, hv⟩; exact ⟨x, congrArg Subtype.val hx⟩⟩
        left_inv := fun ⟨M, hcol⟩ ↦ Subtype.ext (by
          apply Matrix.toLin'.injective
          ext x i
          simp)
        right_inv := fun ⟨g, hg⟩ ↦ Subtype.ext (LinearMap.ext fun x ↦ Subtype.ext (by
          change (LinearMap.toMatrix' ((LinearMap.ker p.1).subtype ∘ₗ g) *ᵥ x) = g x
          rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
          rfl)) }
  have : Finite {M : Matrix (Fin n) (Fin m) R //
      matrixCokerClass M = FinModIsoClass.of R A} := Subtype.finite
  let _ := Fintype.ofFinite {M : Matrix (Fin n) (Fin m) R //
      matrixCokerClass M = FinModIsoClass.of R A}
  have : ∀ M : {M : Matrix (Fin n) (Fin m) R //
      matrixCokerClass M = FinModIsoClass.of R A},
      Finite {p : (Fin n → R) →ₗ[R] A //
        Function.Surjective p ∧ LinearMap.ker p = matrixColSpan M.1} :=
    fun _ ↦ Subtype.finite
  have : Finite {p : (Fin n → R) →ₗ[R] A // Function.Surjective p} := Subtype.finite
  let _ := Fintype.ofFinite {p : (Fin n → R) →ₗ[R] A // Function.Surjective p}
  have : ∀ p : {p : (Fin n → R) →ₗ[R] A // Function.Surjective p},
      Finite {M : Matrix (Fin n) (Fin m) R // matrixColSpan M = LinearMap.ker p.1} :=
    fun _ ↦ Subtype.finite
  have hcard_lhs : Nat.card Pairs =
      Nat.card {M : Matrix (Fin n) (Fin m) R //
          matrixCokerClass M = FinModIsoClass.of R A} *
        Nat.card (A ≃ₗ[R] A) := by
    rw [Nat.card_sigma]
    simp_rw [hfib_M, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  have hcard_rhs : Nat.card Pairs' =
      ∑ p : {p : (Fin n → R) →ₗ[R] A // Function.Surjective p},
        Nat.card {g : (Fin m → R) →ₗ[R] LinearMap.ker p.1 // Function.Surjective g} := by
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl fun p _ ↦ hfib_p p
  have hcard_eq : Nat.card Pairs = Nat.card Pairs' := Nat.card_congr heqv
  rw [hcard_lhs, hcard_rhs] at hcard_eq
  have hcard_eq_real :
      (Nat.card {M : Matrix (Fin n) (Fin m) R //
          matrixCokerClass M = FinModIsoClass.of R A} : ℝ) *
        (Nat.card (A ≃ₗ[R] A) : ℝ) =
        ∑ p : {p : (Fin n → R) →ₗ[R] A // Function.Surjective p},
          (Nat.card {g : (Fin m → R) →ₗ[R] LinearMap.ker p.1 // Function.Surjective g} : ℝ) := by
    exact_mod_cast hcard_eq
  have hterm (p : {p : (Fin n → R) →ₗ[R] A // Function.Surjective p}) :
      (Nat.card {g : (Fin m → R) →ₗ[R] LinearMap.ker p.1 // Function.Surjective g} : ℝ) =
        if (m : ℤ) < (n : ℤ) - minPresDiff R A then 0
        else ((Nat.card R : ℝ) ^ n / (Nat.card A : ℝ)) ^ m *
          ∏ j ∈ Finset.range (Int.toNat ((n : ℤ) - minPresDiff R A)),
            (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ ((j : ℤ) - (m : ℤ))) := by
    have hK_fin : Finite (LinearMap.ker p.1) := Subtype.finite
    have hK_modfin : Module.Finite R (LinearMap.ker p.1) := .of_finite
    have hmin_modfin : Module.Finite R (LinearMap.ker (minPresentation R A)) := .of_finite
    have hdiff := nat_sub_minGenCount_ker_eq_minPresDiff p.1 p.2
    have hminK : minGenCount R (LinearMap.ker p.1) =
        Int.toNat ((n : ℤ) - minPresDiff R A) := by
      omega
    have hcardK : (Nat.card (LinearMap.ker p.1) : ℝ) = (Nat.card R : ℝ) ^ n / (Nat.card A : ℝ) := by
      have hcard_split : Nat.card (Fin n → R) = Nat.card A * Nat.card (LinearMap.ker p.1) := by
        have hfib_p' (a : A) : Nat.card {x : Fin n → R // p.1 x = a} =
            Nat.card (LinearMap.ker p.1) := by
          obtain ⟨x₀, rfl⟩ := p.2 a
          refine Nat.card_congr
            { toFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, by simp [LinearMap.mem_ker, hx]⟩
              invFun := fun ⟨k, hk⟩ ↦ ⟨x₀ + k, by simp [LinearMap.mem_ker.mp hk]⟩
              left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp)
              right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (by simp) }
        have hsig : (Fin n → R) ≃ Σ a : A, {x : Fin n → R // p.1 x = a} :=
          { toFun := fun x ↦ ⟨p.1 x, ⟨x, rfl⟩⟩
            invFun := fun y ↦ y.2.1
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, ⟨_, hx⟩⟩ ↦ by subst hx; rfl }
        rw [Nat.card_congr hsig, Nat.card_sigma]
        simp_rw [hfib_p', Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
      have hcard_dom : Nat.card (Fin n → R) = Nat.card R ^ n := by
        rw [Nat.card_fun, Nat.card_fin]
      rw [hcard_dom] at hcard_split
      have hA_ne : (Nat.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hsplit_real : (Nat.card R : ℝ) ^ n =
          (Nat.card A : ℝ) * (Nat.card (LinearMap.ker p.1) : ℝ) := by
        exact_mod_cast hcard_split
      field_simp [hA_ne]
      linarith [hsplit_real]
    have hnak := natCard_surjective_fin_linearMap R (LinearMap.ker p.1) m
    have hKm_pos : (0 : ℝ) < (Nat.card (LinearMap.ker p.1) : ℝ) ^ m := by
      have : 0 < Nat.card (LinearMap.ker p.1) := Nat.card_pos
      positivity
    have hcard_eq' :
        (Nat.card {g : (Fin m → R) →ₗ[R] LinearMap.ker p.1 // Function.Surjective g} : ℝ) =
          ((Nat.card {g : (Fin m → R) →ₗ[R] LinearMap.ker p.1 // Function.Surjective g} : ℝ) /
            (Nat.card (LinearMap.ker p.1) : ℝ) ^ m) * (Nat.card (LinearMap.ker p.1) : ℝ) ^ m := by
      field_simp [hKm_pos.ne']
    rw [hcard_eq', hnak, hminK]
    by_cases hm_lt : (m : ℤ) < (n : ℤ) - minPresDiff R A
    · have hm_lt' : m < Int.toNat ((n : ℤ) - minPresDiff R A) := by omega
      simp [hm_lt, hm_lt']
    · have hm_ge' : ¬ m < Int.toNat ((n : ℤ) - minPresDiff R A) := by omega
      simp only [hm_lt, hm_ge', ↓reduceIte]
      rw [hcardK, mul_comm]
  have hsum :
      (∑ p : {p : (Fin n → R) →ₗ[R] A // Function.Surjective p},
          (Nat.card {g : (Fin m → R) →ₗ[R] LinearMap.ker p.1 // Function.Surjective g} : ℝ)) =
        (Nat.card {p : (Fin n → R) →ₗ[R] A // Function.Surjective p} : ℝ) *
          if (m : ℤ) < (n : ℤ) - minPresDiff R A then 0
          else ((Nat.card R : ℝ) ^ n / (Nat.card A : ℝ)) ^ m *
            ∏ j ∈ Finset.range (Int.toNat ((n : ℤ) - minPresDiff R A)),
              (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ ((j : ℤ) - (m : ℤ))) := by
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  exact hcard_eq_real.trans hsum

/-- Exact finite-`n` probability that an $n \times m$ Haar random matrix over a finite local ring
`R` has cokernel isomorphic to a given finite $R$-module `A`. -/
theorem toProbDist_map_haarMatrixPMF_coker (R : Type u) (A : Type v)
    [CommRing R] [IsLocalRing R] [Finite R] [AddCommGroup A] [Module R A] [Finite A]
    (n m : ℕ) :
    let _ : Module.Finite R A := .of_finite
    ((haarMatrixPMF R n m).map matrixCokerClass).toProbDist
        (FinModIsoClass.of R A) =
      if n < minGenCount R A then 0
      else if (m : ℤ) < (n : ℤ) - minPresDiff R A then 0
      else ((Nat.card A : ℝ) ^ ((n : ℤ) - (m : ℤ)) / (Nat.card (A ≃ₗ[R] A) : ℝ)) *
        (∏ j ∈ Finset.range (minGenCount R A),
          (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ ((j : ℤ) - (n : ℤ)))) *
        (∏ j ∈ Finset.range (Int.toNat ((n : ℤ) - minPresDiff R A)),
          (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ ((j : ℤ) - (m : ℤ)))) := by
  classical
  let _ : Module.Finite R A := .of_finite
  change ((haarMatrixPMF R n m).map (matrixCokerClass (R := R) (n := n) (m := m))).toProbDist
      (FinModIsoClass.of R A) = _
  rw [toProbDist_map_haarMatrixPMF n m
    (matrixCokerClass (R := R) (n := n) (m := m)) (FinModIsoClass.of R A)]
  have hcm := card_coker_matrix_eq R A n m
  have hAut_pos : (0 : ℝ) < (Nat.card (A ≃ₗ[R] A) : ℝ) := by
    have hfin_aut : Finite (A ≃ₗ[R] A) :=
      Finite.of_injective (fun e : A ≃ₗ[R] A ↦ (e : A → A)) DFunLike.coe_injective
    have : Nonempty (A ≃ₗ[R] A) := ⟨LinearEquiv.refl R A⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hR_pos : (0 : ℝ) < (Nat.card R : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hA_pos : (0 : ℝ) < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hnak := natCard_surjective_fin_linearMap R A n
  by_cases hn : n < minGenCount R A
  · simp only [hn, ↓reduceIte] at hnak ⊢
    have hsurj0 : (Nat.card {p : (Fin n → R) →ₗ[R] A // Function.Surjective p} : ℝ) = 0 := by
      have : (Nat.card {p : (Fin n → R) →ₗ[R] A // Function.Surjective p} : ℝ) /
          (Nat.card A : ℝ) ^ n = 0 := hnak
      exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
    dsimp only at hcm
    rw [hsurj0, zero_mul] at hcm
    have hmat0 : (Nat.card {M : Matrix (Fin n) (Fin m) R //
        matrixCokerClass M = FinModIsoClass.of R A} : ℝ) = 0 :=
      (mul_eq_zero.mp hcm).resolve_right hAut_pos.ne'
    rw [hmat0, zero_div]
  · simp only [hn, ↓reduceIte] at hnak ⊢
    by_cases hm : (m : ℤ) < (n : ℤ) - minPresDiff R A
    · dsimp only at hcm
      simp only [hm, ↓reduceIte, mul_zero] at hcm ⊢
      have hmat0 : (Nat.card {M : Matrix (Fin n) (Fin m) R //
          matrixCokerClass M = FinModIsoClass.of R A} : ℝ) = 0 :=
        (mul_eq_zero.mp hcm).resolve_right hAut_pos.ne'
      rw [hmat0, zero_div]
    · dsimp only at hcm
      simp only [hm, ↓reduceIte] at hcm ⊢
      have hsurj_eq :
          (Nat.card {p : (Fin n → R) →ₗ[R] A // Function.Surjective p} : ℝ) =
            (Nat.card A : ℝ) ^ n *
              ∏ j ∈ Finset.range (minGenCount R A),
                (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ ((j : ℤ) - (n : ℤ))) := by
        have hAn_ne : (Nat.card A : ℝ) ^ n ≠ 0 := by positivity
        field_simp [hAn_ne] at hnak
        exact hnak
      have hcm' :
          (Nat.card {M : Matrix (Fin n) (Fin m) R //
              matrixCokerClass M = FinModIsoClass.of R A} : ℝ) =
            ((Nat.card {p : (Fin n → R) →ₗ[R] A // Function.Surjective p} : ℝ) *
              (((Nat.card R : ℝ) ^ n / (Nat.card A : ℝ)) ^ m *
                ∏ j ∈ Finset.range (Int.toNat ((n : ℤ) - minPresDiff R A)),
                  (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ ((j : ℤ) - (m : ℤ))))) /
              (Nat.card (A ≃ₗ[R] A) : ℝ) := by
        field_simp [hAut_pos.ne']
        linarith [hcm]
      rw [hcm', hsurj_eq]
      have hpow_eq :
          ((Nat.card A : ℝ) ^ n * ((Nat.card R : ℝ) ^ n / (Nat.card A : ℝ)) ^ m) /
              (Nat.card R : ℝ) ^ (n * m) =
            (Nat.card A : ℝ) ^ ((n : ℤ) - (m : ℤ)) := by
        rw [div_pow, ← pow_mul, zpow_sub₀ hA_pos.ne', zpow_natCast, zpow_natCast]
        have hRnm_ne : (Nat.card R : ℝ) ^ (n * m) ≠ 0 := by positivity
        have hAm_ne : (Nat.card A : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hRnm_ne, hAm_ne]
      rw [← hpow_eq]
      ring

private lemma tendsto_partial_sawinWood_prod (q : ℝ) (hq : 1 < q) (r : ℕ) (u : ℤ) :
    Filter.Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range r, (1 - q ^ ((j : ℤ) - ((n : ℤ) + u))))
      Filter.atTop (nhds 1) := by
  have hq0 : 0 < q := by linarith
  have hterm (j : ℕ) : Filter.Tendsto (fun n : ℕ ↦ 1 - q ^ ((j : ℤ) - ((n : ℤ) + u)))
      Filter.atTop (nhds 1) := by
    have hexp :
        Filter.Tendsto (fun n : ℕ ↦ q ^ ((j : ℤ) - ((n : ℤ) + u))) Filter.atTop (nhds 0) := by
      have hrew : (fun n : ℕ ↦ q ^ ((j : ℤ) - ((n : ℤ) + u))) =
          fun n : ℕ ↦ q ^ ((j : ℤ) - u) * (q⁻¹) ^ n := by
        ext n
        rw [sub_add_eq_sub_sub, sub_right_comm, sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_neg,
          zpow_natCast, inv_pow]
      rw [hrew]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le)
        (inv_lt_one_of_one_lt₀ hq)).const_mul (q ^ ((j : ℤ) - u))
    simpa using tendsto_const_nhds.sub hexp
  simpa using tendsto_finsetProd (Finset.range r) fun j _ ↦ hterm j

private lemma tendsto_tail_sawinWood_prod (q : ℝ) (hq : 1 < q) (d u : ℤ) :
    Filter.Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range (Int.toNat ((n : ℤ) - d)),
          (1 - q ^ ((j : ℤ) - ((n : ℤ) + u))))
      Filter.atTop
      (nhds (∏' k : ℕ, (1 - q ^ (-(d + u + 1 + (k : ℤ)))))) := by
  have hq0 : 0 < q := by linarith
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  let f : ℕ → ℝ := fun k ↦ 1 - q ^ (-(d + u + 1 + (k : ℤ)))
  have hsum : Summable (fun k : ℕ ↦ -(q ^ (-(d + u + 1))) * (q⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le) hinv_lt).mul_left _
  have hmult : Multipliable f := by
    have hfun : (fun k : ℕ ↦ 1 + (-(q ^ (-(d + u + 1))) * (q⁻¹) ^ k)) = f := by
      ext k
      simp only [f]
      rw [neg_mul, ← sub_eq_add_neg, zpow_neg_add_nat_eq _ hq0.ne' (d + u + 1) k]
    rw [← hfun]
    exact Real.multipliable_one_add_of_summable hsum
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, f k)
      Filter.atTop (nhds (∏' k : ℕ, f k)) :=
    hmult.hasProd.tendsto_prod_nat
  have hcomp : Filter.Tendsto (fun n : ℕ ↦ Int.toNat ((n : ℤ) - d)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨Int.toNat (B + d), fun n hn ↦ ?_⟩
    omega
  refine (htend.comp hcomp).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Int.toNat d)] with n hn
  have hn_d : d ≤ (n : ℤ) := by omega
  set N : ℕ := Int.toNat ((n : ℤ) - d)
  have hN : (N : ℤ) = (n : ℤ) - d := Int.toNat_of_nonneg (sub_nonneg.mpr hn_d)
  change ∏ k ∈ Finset.range N, f k = ∏ j ∈ Finset.range N, (1 - q ^ ((j : ℤ) - ((n : ℤ) + u)))
  rw [← Finset.prod_range_reflect f N]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < N := Finset.mem_range.mp hj
  have hidx : ((N - 1 - j : ℕ) : ℤ) = (N : ℤ) - 1 - (j : ℤ) := by omega
  simp only [f]
  congr 2
  rw [hidx, hN]
  ring

/-- **Sawin--Wood formula**: for any finite local ring `R`, any finite
$R$-module `A`, and any integer offset $u \in \mathbb{Z}$, the probability that the cokernel of an
$n \times (n + u)$ Haar random matrix over `R` is isomorphic to `A` converges as $n \to \infty$ to
`sawinWoodWeight R A u`. -/
theorem tendsto_haarMatrix_coker_prob (R : Type u) (A : Type v)
    [CommRing R] [IsLocalRing R] [Finite R] [AddCommGroup A] [Module R A] [Finite A]
    (u : ℤ) :
    let _ : Module.Finite R A := .of_finite
    Filter.Tendsto (fun n : ℕ ↦
        ((haarMatrixPMF R n (Int.toNat ((n : ℤ) + u))).map matrixCokerClass).toProbDist
          (FinModIsoClass.of R A))
      Filter.atTop (nhds (sawinWoodWeight R A u)) := by
  let _ : Module.Finite R A := .of_finite
  have hq : (1 : ℝ) < (Nat.card (IsLocalRing.ResidueField R) : ℝ) := by
    exact_mod_cast one_lt_natCard_residueField R
  let c : ℝ := (Nat.card A : ℝ) ^ (-u) / (Nat.card (A ≃ₗ[R] A) : ℝ)
  have ht1 := tendsto_partial_sawinWood_prod (Nat.card (IsLocalRing.ResidueField R) : ℝ) hq
    (minGenCount R A) 0
  have ht2 := tendsto_tail_sawinWood_prod (Nat.card (IsLocalRing.ResidueField R) : ℝ) hq
    (minPresDiff R A) u
  by_cases hdu : minPresDiff R A + u < 0
  · have hsw0 : sawinWoodWeight R A u = 0 := by
      rw [sawinWoodWeight_def]
      dsimp only
      have hj0 : ∃ j : ℕ, 1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^
          (-(minPresDiff R A + u + 1 + (j : ℤ))) = 0 := by
        refine ⟨Int.toNat (-(minPresDiff R A + u + 1)), ?_⟩
        have hnonneg : 0 ≤ -(minPresDiff R A + u + 1) := by omega
        have hexp :
            -(minPresDiff R A + u + 1 +
              ((Int.toNat (-(minPresDiff R A + u + 1)) : ℕ) : ℤ)) = 0 := by
          rw [Int.toNat_of_nonneg hnonneg]; ring
        rw [hexp, zpow_zero, sub_self]
      obtain ⟨j₀, hj₀⟩ := hj0
      have hprod0 : (∏' j : ℕ, (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^
          (-(minPresDiff R A + u + 1 + (j : ℤ))))) = 0 := by
        have h0 : HasProd (fun j : ℕ ↦ 1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^
            (-(minPresDiff R A + u + 1 + (j : ℤ)))) 0 := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop ({j₀} : Finset ℕ)] with s hs
          exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self j₀)) hj₀).symm
        exact h0.tprod_eq
      rw [hprod0, mul_zero]
    rw [hsw0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Int.toNat (-u))] with n hn
    have hnu_ge : 0 ≤ (n : ℤ) + u := by
      have : ((-u).toNat : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
      omega
    have hlt : (Int.toNat ((n : ℤ) + u) : ℤ) < (n : ℤ) - minPresDiff R A := by
      rw [Int.toNat_of_nonneg hnu_ge]; omega
    rw [toProbDist_map_haarMatrixPMF_coker]
    simp only [hlt, ↓reduceIte, ite_self]
  have hprod : Filter.Tendsto (fun n : ℕ ↦
      c * (∏ j ∈ Finset.range (minGenCount R A),
        (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ ((j : ℤ) - ((n : ℤ) + (0 : ℤ))))) *
      (∏ j ∈ Finset.range (Int.toNat ((n : ℤ) - minPresDiff R A)),
        (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ ((j : ℤ) - ((n : ℤ) + u)))))
      Filter.atTop (nhds (sawinWoodWeight R A u)) := by
    rw [sawinWoodWeight_def]
    simpa [c] using (tendsto_const_nhds.mul ht1).mul ht2
  refine hprod.congr' ?_
  have hbound : ∃ N : ℕ, ∀ n ≥ N,
      ¬ n < minGenCount R A ∧
      0 ≤ (n : ℤ) + u ∧
      ¬ ((Int.toNat ((n : ℤ) + u) : ℤ) < (n : ℤ) - minPresDiff R A) := by
    refine ⟨max (minGenCount R A) (Int.toNat (-u)), fun n hn ↦ ?_⟩
    have hn1 : minGenCount R A ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : Int.toNat (-u) ≤ n := le_trans (le_max_right _ _) hn
    have hnu_ge : 0 ≤ (n : ℤ) + u := by
      have : ((-u).toNat : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn2
      omega
    have hnu_toNat : (Int.toNat ((n : ℤ) + u) : ℤ) = (n : ℤ) + u := Int.toNat_of_nonneg hnu_ge
    refine ⟨not_lt.mpr hn1, hnu_ge, ?_⟩
    rw [hnu_toNat]
    omega
  obtain ⟨N, hN⟩ := hbound
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rcases hN n hn with ⟨h1, h2, h3⟩
  rw [toProbDist_map_haarMatrixPMF_coker]
  simp only [h1, ↓reduceIte, h3]
  have hnu : (Int.toNat ((n : ℤ) + u) : ℤ) = (n : ℤ) + u := Int.toNat_of_nonneg h2
  rw [hnu]
  have hexp : (n : ℤ) - ((n : ℤ) + u) = -u := by ring
  rw [hexp, add_zero]

end SawinWood

end Papers.arxiv_2601_10821
