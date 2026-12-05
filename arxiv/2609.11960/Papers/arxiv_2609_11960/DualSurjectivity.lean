module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Thamban Nair, "A Finite Data Based
   Regularization in a Normed Linear Space Setting", arXiv:2609.11960,
   https://arxiv.org/abs/2609.11960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Dual Surjectivity, Biorthogonal Systems, and Spanning Extraction

Formalizes the finite-data dual surjectivity and biorthogonal interpolation results from
Sections 3 and 4 of M. Thamban Nair, *A Finite Data Based Regularization in a Normed Linear Space
Setting* (`FDR.tex`, `arXiv:2609.11960`):

1. Algebraic evaluation surjectivity on arbitrary (possibly infinite-dimensional) vector spaces over
   any field `𝕜` and finite index type `ι`, together with existence of biorthogonal vectors and
   the `RCLike` (`ℝ` and `ℂ`) specialization.
2. Continuous evaluation map `Papers.arxiv_2609_11960.phiEvalMap` for finite tuples of continuous
   linear functionals `φ : Fin n → StrongDual ℝ X` on an arbitrary real normed linear space `X`,
   its surjectivity equivalence with linear independence in `StrongDual ℝ X`, and existence of a
   biorthogonal tuple in `X`.
3. Linear independence of biorthogonal primal tuples and unique solution representation inside
   `Submodule.span ℝ (Set.range f)` for `phiEvalMap φ f₀ = ξ`.
4. Extraction of a linearly independent spanning subfamily `ψ : Fin k → StrongDual ℝ X` (`k ≤ n`)
   together with a biorthogonal tuple `h : Fin k → X`.

## Main declarations

* `Papers.arxiv_2609_11960.surjective_evalMap_iff_linearIndependent`: `LinearMap.pi ψ` is
  surjective if and only if `ψ : ι → Module.Dual 𝕜 V` is `𝕜`-linearly independent (for any
  `[Field 𝕜]` and `[Finite ι]`, without `[FiniteDimensional 𝕜 V]`).
* `Papers.arxiv_2609_11960.exists_biorthogonal_of_surjective`,
  `Papers.arxiv_2609_11960.exists_biorthogonal_of_linearIndependent`: existence of `v : ι → V` with
  `ψ i (v j) = if i = j then 1 else 0`.
* `Papers.arxiv_2609_11960.surjective_evalMap_iff_and_exists_biorthogonal_of_rcLike`:
  specialization of the surjectivity equivalence and biorthogonal existence to `Fin m` over
  `[RCLike 𝕜]`.
* `Papers.arxiv_2609_11960.phiEvalMap`, `Papers.arxiv_2609_11960.phiEvalMap_def`,
  `Papers.arxiv_2609_11960.phiEvalMap_apply`, `Papers.arxiv_2609_11960.toLinearMap_phiEvalMap`:
  the continuous evaluation operator `X →L[ℝ] (Fin n → ℝ)`.
* `Papers.arxiv_2609_11960.linearIndependent_strongDual_iff_toLinearMap`: `LinearIndependent ℝ φ`
  in `StrongDual ℝ X` holds if and only if `fun i ↦ (φ i).toLinearMap` is `ℝ`-linearly
  independent.
* `Papers.arxiv_2609_11960.surjective_phiEvalMap_iff_linearIndependent`,
  `Papers.arxiv_2609_11960.exists_biorthogonal_of_linearIndependent_strongDual`: surjectivity of
  `phiEvalMap φ` and existence of biorthogonal `f : Fin n → X`.
* `Papers.arxiv_2609_11960.linearIndependent_of_biorthogonal`,
  `Papers.arxiv_2609_11960.linearIndependent_dual_of_biorthogonal`: linear independence of either
  side of a biorthogonal pairing `(ψ, h)`.
* `Papers.arxiv_2609_11960.eq_sum_smul_of_mem_span_eval_eq`,
  `Papers.arxiv_2609_11960.existsUnique_span_eval_eq`: existence, uniqueness, and formula
  `∑ i, ξ i • f i` for the solution in `Submodule.span ℝ (Set.range f)` to `phiEvalMap φ f₀ = ξ`.
* `Papers.arxiv_2609_11960.exists_linearIndependent_span_eq`: extraction of `k ≤ n`, linearly
  independent `ψ : Fin k → StrongDual ℝ X` spanning `Submodule.span ℝ (Set.range φ)`, and a
  biorthogonal tuple `h : Fin k → X`.

## Source correspondence

* `FDR.tex`, Section 3, Theorem `\label{Th-onto-0}`
  (`lines 265–276`): `Papers.arxiv_2609_11960.surjective_evalMap_iff_linearIndependent`,
  `Papers.arxiv_2609_11960.exists_biorthogonal_of_surjective`,
  `Papers.arxiv_2609_11960.exists_biorthogonal_of_linearIndependent`, and
  `Papers.arxiv_2609_11960.surjective_evalMap_iff_and_exists_biorthogonal_of_rcLike`.
* `FDR.tex`, Section 3, Equation `\label{op}` (`lines 256–258`)
  and Theorem `\label{Th-onto}` (`lines 285–288`): `Papers.arxiv_2609_11960.phiEvalMap`,
  `Papers.arxiv_2609_11960.linearIndependent_strongDual_iff_toLinearMap`,
  `Papers.arxiv_2609_11960.surjective_phiEvalMap_iff_linearIndependent`, and
  `Papers.arxiv_2609_11960.exists_biorthogonal_of_linearIndependent_strongDual`.
* `FDR.tex`, Section 4, Theorem `\label{LS-1}` (`lines 412–422`):
  `Papers.arxiv_2609_11960.linearIndependent_of_biorthogonal`,
  `Papers.arxiv_2609_11960.eq_sum_smul_of_mem_span_eval_eq`, and
  `Papers.arxiv_2609_11960.existsUnique_span_eval_eq`.
* `FDR.tex`, Section 4, spanning basis extraction
  (`lines 424–429`): `Papers.arxiv_2609_11960.exists_linearIndependent_span_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_11960

section Field

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- For a finite family of linear functionals `ψ : ι → Module.Dual 𝕜 V` on a vector space `V`
over a field `𝕜` (without assuming finite-dimensionality of `V`), the evaluation map
`LinearMap.pi ψ : V →ₗ[𝕜] (ι → 𝕜)` is surjective if and only if `ψ` is `𝕜`-linearly
independent. -/
theorem surjective_evalMap_iff_linearIndependent [Finite ι] {ψ : ι → Module.Dual 𝕜 V} :
    Function.Surjective (LinearMap.pi ψ) ↔ LinearIndependent 𝕜 ψ := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro hsurj
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    obtain ⟨v, hv⟩ := hsurj (Pi.single i (1 : 𝕜))
    have heval := LinearMap.congr_fun hc v
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at heval
    have hcoord : ∀ j : ι, ψ j v = if j = i then 1 else 0 := fun j ↦ by
      simpa [LinearMap.pi_apply, Pi.single_apply] using congrFun hv j
    simpa [hcoord] using heval
  · intro hψ
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨g, z, hgz, hker⟩ := Submodule.exists_dual_apply_eq_one_of_ne_top hne
    have hcomb : (∑ i : ι, g (Pi.basisFun 𝕜 ι i) • ψ i) = 0 := by
      ext v
      have hgv : g (LinearMap.pi ψ v) = 0 :=
        LinearMap.mem_ker.mp (hker (LinearMap.mem_range_self (LinearMap.pi ψ) v))
      have hrepr : LinearMap.pi ψ v = ∑ i : ι, ψ i v • Pi.basisFun 𝕜 ι i := by
        simpa [Pi.basisFun_repr, LinearMap.pi_apply] using
          ((Pi.basisFun 𝕜 ι).sum_repr (LinearMap.pi ψ v)).symm
      rw [hrepr, map_sum] at hgv
      simpa [map_smul, smul_eq_mul, mul_comm] using hgv
    have hg0 : ∀ i : ι, g (Pi.basisFun 𝕜 ι i) = 0 := Fintype.linearIndependent_iff.mp hψ _ hcomb
    have hz0 : g z = 0 := by
      rw [← (Pi.basisFun 𝕜 ι).sum_repr z, map_sum]
      simp only [map_smul, smul_eq_mul, hg0, mul_zero, Finset.sum_const_zero]
    exact one_ne_zero (hgz.symm.trans hz0)

/-- If `LinearMap.pi ψ : V →ₗ[𝕜] (ι → 𝕜)` is surjective, then `ψ` admits a biorthogonal family
`v : ι → V` with `ψ i (v j) = if i = j then 1 else 0`. -/
theorem exists_biorthogonal_of_surjective [DecidableEq ι] {ψ : ι → Module.Dual 𝕜 V}
    (hsurj : Function.Surjective (LinearMap.pi ψ)) :
    ∃ v : ι → V, ∀ i j, ψ i (v j) = if i = j then 1 else 0 := by
  choose v hv using fun j : ι ↦ hsurj (Pi.single j (1 : 𝕜))
  refine ⟨v, fun i j ↦ ?_⟩
  have hij := congrFun (hv j) i
  simpa [LinearMap.pi_apply, Pi.single_apply] using hij

/-- If a finite family `ψ : ι → Module.Dual 𝕜 V` is `𝕜`-linearly independent (with no
finite-dimensionality assumption on `V`), then `ψ` admits a biorthogonal family `v : ι → V`
satisfying `ψ i (v j) = if i = j then 1 else 0`. -/
theorem exists_biorthogonal_of_linearIndependent [Finite ι] [DecidableEq ι]
    {ψ : ι → Module.Dual 𝕜 V} (hψ : LinearIndependent 𝕜 ψ) :
    ∃ v : ι → V, ∀ i j, ψ i (v j) = if i = j then 1 else 0 :=
  exists_biorthogonal_of_surjective (surjective_evalMap_iff_linearIndependent.mpr hψ)

end Field

section RCLike

/-- Specialization of evaluation surjectivity and biorthogonal existence to `Fin m`-indexed
linear functionals over an `RCLike` scalar field (covering `ℝ` and `ℂ`). -/
theorem surjective_evalMap_iff_and_exists_biorthogonal_of_rcLike
    {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] {m : ℕ}
    (ψ : Fin m → Module.Dual 𝕜 V) :
    (Function.Surjective (LinearMap.pi ψ) ↔ LinearIndependent 𝕜 ψ) ∧
      (LinearIndependent 𝕜 ψ →
        ∃ v : Fin m → V, ∀ i j, ψ i (v j) = if i = j then 1 else 0) :=
  ⟨surjective_evalMap_iff_linearIndependent, exists_biorthogonal_of_linearIndependent⟩

end RCLike

section NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The continuous evaluation operator `X →L[ℝ] (Fin n → ℝ)` associated with a finite tuple of
continuous linear functionals `φ : Fin n → StrongDual ℝ X`, mapping `f ↦ (fun i ↦ φ i f)`. -/
def phiEvalMap {n : ℕ} (φ : Fin n → StrongDual ℝ X) : X →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi φ

/-- Definitional unfolding of `Papers.arxiv_2609_11960.phiEvalMap` as `ContinuousLinearMap.pi φ`. -/
theorem phiEvalMap_def {n : ℕ} (φ : Fin n → StrongDual ℝ X) :
    phiEvalMap φ = ContinuousLinearMap.pi φ :=
  rfl

/-- Evaluating `Papers.arxiv_2609_11960.phiEvalMap φ` at `f : X` and coordinate `i : Fin n` yields
`φ i f`. -/
@[simp, grind =]
theorem phiEvalMap_apply {n : ℕ} (φ : Fin n → StrongDual ℝ X) (f : X) (i : Fin n) :
    phiEvalMap φ f i = φ i f :=
  rfl

/-- The underlying `ℝ`-linear map of `Papers.arxiv_2609_11960.phiEvalMap φ` is
`LinearMap.pi fun i ↦ (φ i).toLinearMap`. -/
theorem toLinearMap_phiEvalMap {n : ℕ} (φ : Fin n → StrongDual ℝ X) :
    (phiEvalMap φ).toLinearMap = LinearMap.pi fun i ↦ (φ i).toLinearMap :=
  rfl

/-- A family `φ : ι → StrongDual ℝ X` is `ℝ`-linearly independent in `StrongDual ℝ X` if and
only if the underlying linear functionals `fun i ↦ (φ i).toLinearMap` are `ℝ`-linearly independent
in `Module.Dual ℝ X`. -/
theorem linearIndependent_strongDual_iff_toLinearMap {ι : Type*} {φ : ι → StrongDual ℝ X} :
    LinearIndependent ℝ φ ↔ LinearIndependent ℝ (fun i ↦ (φ i).toLinearMap) := by
  let L : StrongDual ℝ X →ₗ[ℝ] Module.Dual ℝ X := ContinuousLinearMap.coeLM ℝ
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr ContinuousLinearMap.coe_injective
  have hcomp : L ∘ φ = fun i ↦ (φ i).toLinearMap := rfl
  rw [← hcomp, L.linearIndependent_iff hker]

/-- For a finite tuple `φ : Fin n → StrongDual ℝ X` on a real normed linear space `X`,
`phiEvalMap φ : X →L[ℝ] (Fin n → ℝ)` is surjective if and only if `φ` is `ℝ`-linearly independent
in `StrongDual ℝ X`. -/
theorem surjective_phiEvalMap_iff_linearIndependent {n : ℕ} {φ : Fin n → StrongDual ℝ X} :
    Function.Surjective (phiEvalMap φ) ↔ LinearIndependent ℝ φ := by
  have hsurj : Function.Surjective (phiEvalMap φ) ↔
      Function.Surjective (LinearMap.pi fun i ↦ (φ i).toLinearMap) := Iff.rfl
  rw [hsurj, surjective_evalMap_iff_linearIndependent,
    ← linearIndependent_strongDual_iff_toLinearMap]

/-- If `φ : Fin n → StrongDual ℝ X` is `ℝ`-linearly independent in `StrongDual ℝ X`, then there
exists a biorthogonal tuple `f : Fin n → X` satisfying `φ i (f j) = if i = j then 1 else 0`. -/
theorem exists_biorthogonal_of_linearIndependent_strongDual {n : ℕ} {φ : Fin n → StrongDual ℝ X}
    (hφ : LinearIndependent ℝ φ) :
    ∃ f : Fin n → X, ∀ i j, φ i (f j) = if i = j then 1 else 0 :=
  exists_biorthogonal_of_linearIndependent
    (linearIndependent_strongDual_iff_toLinearMap.mp hφ)

private lemma apply_sum_smul_biorthogonal {ι : Type*} [DecidableEq ι]
    {ψ : ι → StrongDual ℝ X} {h : ι → X}
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (s : Finset ι) (c : ι → ℝ) {i : ι} (hi : i ∈ s) :
    ψ i (∑ j ∈ s, c j • h j) = c i := by
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [hbiorth i i]
  · intro j _ hji
    simp [hbiorth i j, hji.symm]
  · exact fun hni ↦ absurd hi hni

/-- Any tuple `h : ι → X` admitting a biorthogonal family `ψ : ι → StrongDual ℝ X` with
`ψ i (h j) = if i = j then 1 else 0` is `ℝ`-linearly independent (without assuming `ψ` is
linearly independent). -/
theorem linearIndependent_of_biorthogonal {ι : Type*} [DecidableEq ι]
    {ψ : ι → StrongDual ℝ X} {h : ι → X}
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0) :
    LinearIndependent ℝ h := by
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  have happly := congrArg (ψ i) hc
  rw [apply_sum_smul_biorthogonal hbiorth s c hi, map_zero] at happly
  exact happly

/-- Any family `ψ : ι → StrongDual ℝ X` admitting a biorthogonal tuple `h : ι → X` with
`ψ i (h j) = if i = j then 1 else 0` is `ℝ`-linearly independent in `StrongDual ℝ X`. -/
theorem linearIndependent_dual_of_biorthogonal {ι : Type*} [DecidableEq ι]
    {ψ : ι → StrongDual ℝ X} {h : ι → X}
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0) :
    LinearIndependent ℝ ψ := by
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  have happly := DFunLike.congr_fun hc (h i)
  simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply] at happly
  rw [Finset.sum_eq_single i] at happly
  · simpa [hbiorth i i] using happly
  · intro j _ hji
    simp [hbiorth j i, hji]
  · exact fun hni ↦ absurd hi hni

/-- If `(φ, f)` is a biorthogonal pair (`∀ i j, φ i (f j) = if i = j then 1 else 0`, which
automatically implies `LinearIndependent ℝ φ` via
`Papers.arxiv_2609_11960.linearIndependent_dual_of_biorthogonal`), then any element
`f₀ ∈ Submodule.span ℝ (Set.range f)` satisfying `phiEvalMap φ f₀ = ξ` equals
`∑ i : Fin n, ξ i • f i`. -/
theorem eq_sum_smul_of_mem_span_eval_eq {n : ℕ} {φ : Fin n → StrongDual ℝ X} {f : Fin n → X}
    (hbiorth : ∀ i j, φ i (f j) = if i = j then 1 else 0) {ξ : Fin n → ℝ} {f₀ : X}
    (hf₀_span : f₀ ∈ Submodule.span ℝ (Set.range f)) (hf₀_eval : phiEvalMap φ f₀ = ξ) :
    f₀ = ∑ i : Fin n, ξ i • f i := by
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf₀_span
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := congrFun hf₀_eval j
  rw [phiEvalMap_apply,
    apply_sum_smul_biorthogonal hbiorth Finset.univ α (Finset.mem_univ j)] at hj
  rw [hj]

/-- Given a biorthogonal pair `(φ, f)` (`∀ i j, φ i (f j) = if i = j then 1 else 0`, which
automatically entails `LinearIndependent ℝ φ`), for every `ξ : Fin n → ℝ` there exists a unique
`f₀ ∈ Submodule.span ℝ (Set.range f)` such that `phiEvalMap φ f₀ = ξ`. -/
theorem existsUnique_span_eval_eq {n : ℕ} {φ : Fin n → StrongDual ℝ X} {f : Fin n → X}
    (hbiorth : ∀ i j, φ i (f j) = if i = j then 1 else 0) (ξ : Fin n → ℝ) :
    ∃! f₀ : X, f₀ ∈ Submodule.span ℝ (Set.range f) ∧ phiEvalMap φ f₀ = ξ := by
  refine ⟨∑ i : Fin n, ξ i • f i, ⟨?_, ?_⟩, ?_⟩
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (ξ i) (Submodule.subset_span ⟨i, rfl⟩)
  · ext j
    rw [phiEvalMap_apply, apply_sum_smul_biorthogonal hbiorth Finset.univ ξ (Finset.mem_univ j)]
  · rintro g ⟨hg_span, hg_eval⟩
    exact eq_sum_smul_of_mem_span_eval_eq hbiorth hg_span hg_eval

/-- For any finite tuple `φ : Fin n → StrongDual ℝ X` on a real normed linear space `X`, there
exist `k ≤ n`, an `ℝ`-linearly independent tuple `ψ : Fin k → StrongDual ℝ X` with the same
`ℝ`-span as `φ`, and a biorthogonal tuple `h : Fin k → X` satisfying
`ψ i (h j) = if i = j then 1 else 0`. -/
theorem exists_linearIndependent_span_eq {n : ℕ} (φ : Fin n → StrongDual ℝ X) :
    ∃ (k : ℕ) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X),
      k ≤ n ∧ LinearIndependent ℝ ψ ∧
      Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ) ∧
      ∀ i j, ψ i (h j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℝ φ
  have hfin : Finite κ := Finite.of_injective a ha_inj
  have hft : Fintype κ := Fintype.ofFinite κ
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let ψ : Fin (Fintype.card κ) → StrongDual ℝ X := φ ∘ a ∘ e
  have hψ_li : LinearIndependent ℝ ψ := ha_li.comp e e.injective
  obtain ⟨h, hh⟩ := exists_biorthogonal_of_linearIndependent_strongDual hψ_li
  refine ⟨Fintype.card κ, ψ, h, ?_, hψ_li, ?_, hh⟩
  · simpa [Fintype.card_fin] using Fintype.card_le_of_injective a ha_inj
  · rw [show Set.range ψ = Set.range (φ ∘ a) from e.surjective.range_comp (φ ∘ a), ha_span]

end NormedSpace

end Papers.arxiv_2609_11960
