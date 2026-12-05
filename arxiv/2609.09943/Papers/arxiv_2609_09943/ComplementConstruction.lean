module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_09943.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# General Complement Construction for Hermitian Self-Orthogonal GRS Codes

This module formalizes Section 3.1 (*A general construction*) of Naihong Hu and Hong Ji,
*"Quantum MDS codes from complements of unions of finite-field subsets"* (`arXiv:2609.09943v1`),
verified under standard Lean axioms.

Over a quadratic finite field `K` of cardinality `Fintype.card K = q ^ 2`, we establish:
* the indicator `epsilonX X` (`0` if `0 ∈ X`, `1` if `0 ∉ X`) and the complement Lagrange
  coefficient formulas on `X \ B` for `X ∈ {Finset.univ, Finset.univ.erase 0}`
  (`lagrangeCoeff_compl_univ`, `lagrangeCoeff_compl_univ_erase_zero`, `lagrangeCoeff_compl`);
* the divisibility criterion `vanishingPoly_dvd_of_eval_eq_zero` and the monic union-vanishing
  factorization `∏_{i ∈ I} c_i F_{B_i} = (∏_{i ∈ I} c_i) J F_{⋃_{i ∈ I} B_i}`
  (`exists_monic_vanishingPoly_biUnion_factor`);
* the general complement construction of Hermitian self-orthogonal `[|A|, k, |A| - k + 1]_{q^2}`
  MDS GRS codes on `A = X \ ⋃_{i ∈ I} B_i` (`exists_hermitianSelfOrthogonal_grsCode_general`);
* the `𝔽_q*`-coset product specialization (`cosetConstantCD`, `cosetPolyQ`,
  `cosetConstantCD_mem_unitNormSet`, `exists_hermitianSelfOrthogonal_grsCode_coset_product`).

## Main declarations

* `Papers.arxiv_2609_09943.epsilonX`, `Papers.arxiv_2609_09943.lagrangeCoeff_compl_univ`,
  `Papers.arxiv_2609_09943.lagrangeCoeff_compl_univ_erase_zero`,
  `Papers.arxiv_2609_09943.lagrangeCoeff_compl`: indicator `ε_X` and complement Lagrange
  coefficient identities on `X \ B`.
* `Papers.arxiv_2609_09943.vanishingPoly_dvd_of_eval_eq_zero`,
  `Papers.arxiv_2609_09943.exists_monic_vanishingPoly_biUnion_factor`: vanishing-polynomial
  divisibility and monic quotient factorization for unions of finite subsets.
* `Papers.arxiv_2609_09943.exists_hermitianSelfOrthogonal_grsCode_general`: general complement
  construction of Hermitian self-orthogonal MDS GRS codes on `X \ ⋃_{i ∈ I} B_i`.
* `Papers.arxiv_2609_09943.cosetConstantCD`, `Papers.arxiv_2609_09943.cosetPolyQ`,
  `Papers.arxiv_2609_09943.cosetConstantCD_mem_unitNormSet`,
  `Papers.arxiv_2609_09943.exists_hermitianSelfOrthogonal_grsCode_coset_product`:
  `𝔽_q*`-coset product specialization of the general complement construction.

## Source correspondence

* `hu-ji-2026.tex`, Section 3.1 (`\label{sec:general}`,
  lines 189–310):
  Lemma 3.1 ↔
  `lagrangeCoeff_compl_univ`, `lagrangeCoeff_compl_univ_erase_zero`, `lagrangeCoeff_compl`;
  Lemma 3.2 ↔ `exists_monic_vanishingPoly_biUnion_factor`;
  Theorem 3.3 ↔
  `exists_hermitianSelfOrthogonal_grsCode_general`;
  Lemma 3.4 ↔
  `cosetConstantCD_mem_unitNormSet`, `exists_hermitianSelfOrthogonal_grsCode_coset_product`.

## Formalization notes

None.
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2609_09943

section

variable {K : Type*} [Field K] {q : ℕ}

/-! ### Complement Lagrange coefficients on `X \ B` -/

/-- The indicator `ε_X` of whether `0 ∉ X`: `epsilonX X = 0` if `0 ∈ X` (e.g. `X = Finset.univ`)
and `epsilonX X = 1` if `0 ∉ X` (e.g. `X = Finset.univ.erase 0`). -/
def epsilonX [DecidableEq K] (X : Finset K) : ℕ :=
  if (0 : K) ∈ X then 0 else 1

/-- Defining equation for `epsilonX`. -/
theorem epsilonX_def [DecidableEq K] (X : Finset K) :
    epsilonX X = if (0 : K) ∈ X then 0 else 1 := (rfl)

/-- On the full ambient field `Finset.univ`, `epsilonX Finset.univ = 0`. -/
@[simp]
theorem epsilonX_univ [Fintype K] [DecidableEq K] : epsilonX (Finset.univ : Finset K) = 0 := by
  simp [epsilonX]

/-- On the punctured ambient set `Finset.univ.erase 0`, `epsilonX (Finset.univ.erase 0) = 1`. -/
@[simp]
theorem epsilonX_univ_erase_zero [Fintype K] [DecidableEq K] :
    epsilonX ((Finset.univ : Finset K).erase 0) = 1 := by
  simp [epsilonX]

/-- On a finite field `K` of cardinality `q ^ 2`, `X.card + epsilonX X = q ^ 2` whenever
`X = Finset.univ` or `X = Finset.univ.erase 0`. -/
theorem card_add_epsilonX_eq_sq [Fintype K] [DecidableEq K] (hK : Fintype.card K = q ^ 2)
    {X : Finset K} (hX : X = Finset.univ ∨ X = Finset.univ.erase 0) :
    X.card + epsilonX X = q ^ 2 := by
  rcases hX with rfl | rfl
  · simp [hK]
  · have hpos : 0 < Fintype.card K := Fintype.card_pos
    rw [epsilonX_univ_erase_zero, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    omega

private lemma prod_univ_erase_sub_eq_neg_one [Fintype K] [DecidableEq K] (a : K) :
    ∏ β ∈ (Finset.univ : Finset K).erase a, (a - β) = -1 := by
  let emb : Kˣ ↪ K :=
    ⟨fun u ↦ a - (u : K), fun u₁ u₂ h ↦ Units.ext (sub_right_inj.mp h)⟩
  have hmap : (Finset.univ : Finset Kˣ).map emb = (Finset.univ : Finset K).erase a := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨u, rfl⟩ h
      exact Units.ne_zero u (sub_eq_self.mp h)
    · intro hne
      exact ⟨Units.mk0 (a - x) (sub_ne_zero.mpr (Ne.symm hne)), sub_sub_cancel a x⟩
  rw [← hmap, Finset.prod_map]
  have hsimp : (∏ u : Kˣ, (a - emb u)) = ∏ u : Kˣ, (u : K) :=
    Finset.prod_congr rfl fun u _ ↦ sub_sub_cancel a (u : K)
  have hval := congrArg (Units.val : Kˣ → K) (FiniteField.prod_univ_units_id_eq_neg_one (K := K))
  push_cast at hval
  rw [hsimp, hval]

/-- Complement Lagrange coefficient formula in `X = Finset.univ`: for any subset `B : Finset K` and
any locator `α : Finset.univ \ B`, `lagrangeCoeff (Finset.univ \ B) α = -(vanishingPoly B).eval α`.
-/
theorem lagrangeCoeff_compl_univ [Fintype K] [DecidableEq K] (B : Finset K)
    (α : (Finset.univ \ B : Finset K)) :
    lagrangeCoeff (Finset.univ \ B) α = -(vanishingPoly B).eval (α : K) := by
  have hαB : (α : K) ∉ B := (Finset.mem_sdiff.mp α.2).2
  have hdisj : Disjoint ((Finset.univ \ B).erase (α : K)) B := by
    rw [Finset.disjoint_left]
    exact fun _ hx ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2).2
  have hunion : (Finset.univ \ B).erase (α : K) ∪ B = (Finset.univ : Finset K).erase (α : K) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
      and_true]
    constructor
    · rintro (⟨hne, _⟩ | hxB)
      · exact hne
      · rintro rfl; exact hαB hxB
    · intro hne
      by_cases hxB : x ∈ B
      · exact Or.inr hxB
      · exact Or.inl ⟨hne, hxB⟩
  have hprod :
      (∏ β ∈ (Finset.univ \ B).erase (α : K), ((α : K) - β)) *
          (∏ β ∈ B, ((α : K) - β)) = -1 := by
    rw [← Finset.prod_union hdisj, hunion, prod_univ_erase_sub_eq_neg_one]
  rw [lagrangeCoeff_eq_prod_inv, Finset.prod_inv_distrib, eval_vanishingPoly]
  have hne : (∏ β ∈ (Finset.univ \ B).erase (α : K), ((α : K) - β)) ≠ 0 :=
    left_ne_zero_of_mul (by rw [hprod]; exact neg_ne_zero.mpr one_ne_zero)
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne, mul_neg, hprod, neg_neg]

/-- Complement Lagrange coefficient formula in `X = Finset.univ.erase 0`: for any subset
`B ⊆ Finset.univ.erase 0` and any locator `α : Finset.univ.erase 0 \ B`,
`lagrangeCoeff (Finset.univ.erase 0 \ B) α = -(α : K) * (vanishingPoly B).eval α`. -/
theorem lagrangeCoeff_compl_univ_erase_zero [Fintype K] [DecidableEq K] {B : Finset K}
    (hB : B ⊆ (Finset.univ : Finset K).erase 0)
    (α : ((Finset.univ : Finset K).erase 0 \ B : Finset K)) :
    lagrangeCoeff ((Finset.univ : Finset K).erase 0 \ B) α =
      -(α : K) * (vanishingPoly B).eval (α : K) := by
  have h0B : (0 : K) ∉ B := fun h ↦ (Finset.mem_erase.mp (hB h)).1 rfl
  have hsdiff : (Finset.univ : Finset K).erase 0 \ B = Finset.univ \ insert (0 : K) B := by
    ext x; simp [and_comm]
  let α' : (Finset.univ \ insert (0 : K) B : Finset K) := ⟨α.1, hsdiff ▸ α.2⟩
  have hlag : lagrangeCoeff ((Finset.univ : Finset K).erase 0 \ B) α =
      lagrangeCoeff (Finset.univ \ insert (0 : K) B) α' := by
    simp only [lagrangeCoeff_eq_prod_inv, α', hsdiff]
  rw [hlag, lagrangeCoeff_compl_univ (insert (0 : K) B) α', vanishingPoly_def,
    Finset.prod_insert h0B, ← vanishingPoly_def, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_zero, neg_mul]

/-- Unified complement Lagrange coefficient formula on `X \ B` for
`X ∈ {Finset.univ, Finset.univ.erase 0}` and `B ⊆ X`:
`lagrangeCoeff (X \ B) α = -(α : K) ^ epsilonX X * (vanishingPoly B).eval α`. -/
theorem lagrangeCoeff_compl [Fintype K] [DecidableEq K] {X B : Finset K}
    (hX : X = Finset.univ ∨ X = Finset.univ.erase 0) (hB : B ⊆ X)
    (α : (X \ B : Finset K)) :
    lagrangeCoeff (X \ B) α = -(α : K) ^ epsilonX X * (vanishingPoly B).eval (α : K) := by
  rcases hX with rfl | rfl
  · simp [lagrangeCoeff_compl_univ]
  · simp [lagrangeCoeff_compl_univ_erase_zero hB]

/-! ### Union-vanishing factorization and general complement construction -/

/-- Any polynomial `P : K[X]` vanishing at every point of `S : Finset K` is divisible by
`vanishingPoly S`. -/
theorem vanishingPoly_dvd_of_eval_eq_zero (S : Finset K) {P : K[X]}
    (hP : ∀ β ∈ S, P.eval β = 0) : vanishingPoly S ∣ P := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    rw [vanishingPoly_def, Finset.prod_empty]
    exact one_dvd P
  | @insert a S ha ih =>
    obtain ⟨Q, rfl⟩ := ih fun β hβ ↦ hP β (Finset.mem_insert_of_mem hβ)
    have ha0 : (vanishingPoly S * Q).eval a = 0 := hP a (Finset.mem_insert_self a S)
    rw [Polynomial.eval_mul] at ha0
    have hvan_ne : (vanishingPoly S).eval a ≠ 0 := by rwa [ne_eq, eval_vanishingPoly_eq_zero_iff]
    obtain ⟨R, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp ha0).resolve_left hvan_ne)
    refine ⟨R, ?_⟩
    rw [vanishingPoly_def (insert a S), Finset.prod_insert ha, ← vanishingPoly_def S]
    ring

/-- Monic union-vanishing factorization: given a finite family of subsets `(B i)_{i ∈ I}` of `K`
and nonzero scalars `c i ≠ 0` (`i ∈ I`), there exists a monic polynomial `J : K[X]` such that
`∏ i ∈ I, C (c i) * vanishingPoly (B i) = C (∏ i ∈ I, c i) * J * vanishingPoly (I.biUnion B)`
and `J.natDegree + (I.biUnion B).card = (∏ i ∈ I, C (c i) * vanishingPoly (B i)).natDegree`. -/
theorem exists_monic_vanishingPoly_biUnion_factor [DecidableEq K] {ι : Type*} (I : Finset ι)
    (B : ι → Finset K) (c : ι → K) (hc : ∀ i ∈ I, c i ≠ 0) :
    ∃ J : K[X],
      J.Monic ∧
      (∏ i ∈ I, C (c i) * vanishingPoly (B i)) =
        C (∏ i ∈ I, c i) * J * vanishingPoly (I.biUnion B) ∧
      J.natDegree + (I.biUnion B).card =
        (∏ i ∈ I, C (c i) * vanishingPoly (B i)).natDegree := by
  let M : K[X] := ∏ i ∈ I, vanishingPoly (B i)
  have hM_monic : M.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ monic_vanishingPoly (B i)
  have hP_split : (∏ i ∈ I, C (c i) * vanishingPoly (B i)) = C (∏ i ∈ I, c i) * M := by
    rw [Finset.prod_mul_distrib, map_prod]
  have hM_van : ∀ β ∈ I.biUnion B, M.eval β = 0 := by
    intro β hβ
    obtain ⟨i₀, hi₀, hβi₀⟩ := Finset.mem_biUnion.mp hβ
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨i₀, hi₀, (eval_vanishingPoly_eq_zero_iff (B i₀) β).mpr hβi₀⟩
  obtain ⟨J, hMJ⟩ := vanishingPoly_dvd_of_eval_eq_zero (I.biUnion B) hM_van
  have hMJ' : M = J * vanishingPoly (I.biUnion B) := by rw [hMJ, mul_comm]
  have hJ_monic : J.Monic := by
    rw [Polynomial.Monic.def]
    have hlead := congrArg Polynomial.leadingCoeff hMJ'
    rw [hM_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
      (monic_vanishingPoly (I.biUnion B)).leadingCoeff, mul_one] at hlead
    exact hlead.symm
  have hc0 : (∏ i ∈ I, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hc
  have hP_eq :
      (∏ i ∈ I, C (c i) * vanishingPoly (B i)) =
        C (∏ i ∈ I, c i) * J * vanishingPoly (I.biUnion B) := by
    rw [hP_split, hMJ', mul_assoc]
  refine ⟨J, hJ_monic, hP_eq, ?_⟩
  rw [hP_eq, Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) hJ_monic.ne_zero)
    (monic_vanishingPoly (I.biUnion B)).ne_zero,
    Polynomial.natDegree_C_mul hc0, natDegree_vanishingPoly]

/-- General complement construction of Hermitian self-orthogonal MDS GRS codes: for
`X ∈ {Finset.univ, Finset.univ.erase 0}`, a finite family `(B i)_{i ∈ I}` of subsets of `X`,
nonzero scalars `c i ≠ 0`, `m ≥ epsilonX X`, and `γ ∈ unitNormSet K q` such that
`G(X) = X^m ∏_{i ∈ I} c_i F_{B_i}(X)` is nonvanishing on `A = X \ I.biUnion B` and satisfies
`G(α)^q = γ G(α)` for every `α ∈ A`, every dimension `k ≥ 1` satisfying
`(q + 1) * k + m + deg P ≤ q ^ 2 + q - 1` (which automatically implies `|A| ≥ k + 1 ≥ 2`, hence
`I.biUnion B ≠ X`) admits column multipliers `v : A → Kˣ` making `grsCode Subtype.val v k` a
Hermitian self-orthogonal `[A.card, k, A.card - k + 1]_{q^2}` MDS code. -/
theorem exists_hermitianSelfOrthogonal_grsCode_general [Fintype K] [DecidableEq K]
    (hK : Fintype.card K = q ^ 2)
    {X : Finset K} (hX : X = Finset.univ ∨ X = Finset.univ.erase 0)
    {ι : Type*} (I : Finset ι) (B : ι → Finset K)
    (hBX : ∀ i ∈ I, B i ⊆ X)
    (c : ι → K) (hc : ∀ i ∈ I, c i ≠ 0)
    {m : ℕ} (hm : epsilonX X ≤ m)
    {γ : K} (hγ : γ ∈ unitNormSet K q)
    (hG_ne : ∀ α ∈ X \ I.biUnion B,
      (Polynomial.X ^ m * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval α ≠ 0)
    (hG_frob : ∀ α ∈ X \ I.biUnion B,
      ((Polynomial.X ^ m * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval α) ^ q =
        γ * (Polynomial.X ^ m * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval α)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_deg : (q + 1) * k + m +
      (∏ i ∈ I, C (c i) * vanishingPoly (B i)).natDegree ≤ q ^ 2 + q - 1) :
    ∃ v : (X \ I.biUnion B : Finset K) → Kˣ,
      Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK)
        (TauCeti.grsCode (Subtype.val : (X \ I.biUnion B : Finset K) → K) v k) ∧
      TauCeti.IsMDS (TauCeti.grsCode (Subtype.val : (X \ I.biUnion B : Finset K) → K) v k) ∧
      Module.finrank K
        (TauCeti.grsCode (Subtype.val : (X \ I.biUnion B : Finset K) → K) v k) = k ∧
      (TauCeti.grsCode (Subtype.val : (X \ I.biUnion B : Finset K) → K) v k :
        Set ((X \ I.biUnion B : Finset K) → K)).hammingMinDist =
        (X \ I.biUnion B).card - k + 1 := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  have hU_sub : I.biUnion B ⊆ X := Finset.biUnion_subset.mpr hBX
  obtain ⟨J, hJ_monic, hP_eq, hJ_deg⟩ :=
    exists_monic_vanishingPoly_biUnion_factor I B c hc
  obtain ⟨η, hη0, hη_pow⟩ :=
    exists_pow_sub_one_eq_of_mem_unitNormSet hK (inv_mem_unitNormSet hγ)
  have hγ0 : γ ≠ 0 := ne_zero_of_mem_unitNormSet hγ
  have hη_q : η ^ q = γ⁻¹ * η := by
    rw [← Nat.sub_add_cancel hq1.le, pow_succ, hη_pow]
  let c₀ : K := ∏ i ∈ I, c i
  have hc0 : c₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr hc
  let h : K[X] := C (c₀ * η) * Polynomial.X ^ (m - epsilonX X) * J
  have hh_deg : h.natDegree = m - epsilonX X + J.natDegree := by
    have hX_monic : (Polynomial.X ^ (m - epsilonX X) : K[X]).Monic := Polynomial.monic_X_pow _
    rw [Polynomial.natDegree_mul
          (mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hc0 hη0)) hX_monic.ne_zero)
          hJ_monic.ne_zero,
        Polynomial.natDegree_C_mul (mul_ne_zero hc0 hη0),
        Polynomial.natDegree_X_pow]
  have hcard_X : X.card + epsilonX X = q ^ 2 := card_add_epsilonX_eq_sq hK hX
  have hcard_A : (X \ I.biUnion B).card + (I.biUnion B).card = X.card :=
    Finset.card_sdiff_add_card_eq_card hU_sub
  have hdeg_A : h.natDegree + q * (k - 1) + k + 1 ≤ (X \ I.biUnion B).card := by
    have hq_km1 : q * (k - 1) + q = q * k := by rw [← mul_add_one, Nat.sub_add_cancel hk1]
    have hqk : (q + 1) * k = q * k + k := add_one_mul q k
    omega
  refine exists_hermitianSelfOrthogonal_grsCode_of_poly hK (X \ I.biUnion B) hk1 hdeg_A ?_
  intro α
  have hlag := lagrangeCoeff_compl hX hU_sub α
  have hwh :
      lagrangeCoeff (X \ I.biUnion B) α * h.eval (α : K) =
        -η * (Polynomial.X ^ m * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval (α : K) := by
    rw [hlag]
    simp only [h, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow_m : (α : K) ^ epsilonX X * (α : K) ^ (m - epsilonX X) = (α : K) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    have hP_eval :
        (∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval (α : K) =
          c₀ * J.eval (α : K) * (vanishingPoly (I.biUnion B)).eval (α : K) := by
      rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hP_eval]
    calc (-(α : K) ^ epsilonX X * (vanishingPoly (I.biUnion B)).eval (α : K)) *
            (c₀ * η * (α : K) ^ (m - epsilonX X) * J.eval (α : K))
        = -η * (((α : K) ^ epsilonX X * (α : K) ^ (m - epsilonX X)) *
            (c₀ * J.eval (α : K) * (vanishingPoly (I.biUnion B)).eval (α : K))) := by ring
      _ = -η * ((α : K) ^ m *
            (c₀ * J.eval (α : K) * (vanishingPoly (I.biUnion B)).eval (α : K))) := by
            rw [hpow_m]
  rw [hwh, mem_fqUnitSet]
  refine ⟨mul_ne_zero (neg_ne_zero.mpr hη0) (hG_ne α.1 α.2), ?_⟩
  have hneg_pow : ∀ y : K, (-y) ^ q = -(y ^ q) := fun y ↦ by
    simpa [FiniteField.qFrobeniusEquiv_apply] using
      (FiniteField.qFrobeniusEquiv K q (Nat.card_eq_fintype_card.trans hK)).map_neg y
  rw [neg_mul, hneg_pow, mul_pow, hη_q, hG_frob α.1 α.2]
  have hcancel : γ⁻¹ * η * (γ *
      (Polynomial.X ^ m * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval (α : K)) =
      η * (Polynomial.X ^ m * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval (α : K) := by
    calc γ⁻¹ * η * (γ *
          (Polynomial.X ^ m * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval (α : K))
        = (γ⁻¹ * γ) * (η *
          (Polynomial.X ^ m * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval (α : K)) := by ring
      _ = η * (Polynomial.X ^ m * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval (α : K) := by
          rw [inv_mul_cancel₀ hγ0, one_mul]
  rw [hcancel]

/-! ### `𝔽_q*`-coset product specialization -/

/-- The coset product constant `C_D = (-1)^{|D|} (∏_{δ ∈ D} δ)⁻¹` associated to a finite subset
`D : Finset K` of `unitNormSet K q`. -/
def cosetConstantCD (D : Finset K) : K :=
  (-1 : K) ^ D.card * (∏ δ ∈ D, δ)⁻¹

/-- Defining equation for `cosetConstantCD`. -/
theorem cosetConstantCD_def (D : Finset K) :
    cosetConstantCD D = (-1 : K) ^ D.card * (∏ δ ∈ D, δ)⁻¹ := (rfl)

/-- The monic vanishing polynomial `Q(X) = ∏_{δ ∈ D} (X^{q - 1} - δ)` of the union of
`𝔽_q*`-cosets indexed by `D : Finset K`. -/
def cosetPolyQ (q : ℕ) (D : Finset K) : K[X] :=
  ∏ δ ∈ D, (X ^ (q - 1) - C δ)

/-- Defining product equation for `cosetPolyQ`. -/
theorem cosetPolyQ_def (q : ℕ) (D : Finset K) :
    cosetPolyQ q D = ∏ δ ∈ D, (X ^ (q - 1) - C δ) := (rfl)

/-- On a finite field `K` of cardinality `q ^ 2`, `cosetPolyQ q D` is monic. -/
theorem monic_cosetPolyQ [Fintype K] (hK : Fintype.card K = q ^ 2) (D : Finset K) :
    (cosetPolyQ q D).Monic := by
  have hpos : 0 < q - 1 := Nat.sub_pos_of_lt (one_lt_q_of_card_eq_sq hK)
  exact Polynomial.monic_prod_of_monic _ _ fun δ _ ↦ Polynomial.monic_X_pow_sub_C δ hpos.ne'

/-- On a finite field `K` of cardinality `q ^ 2`, `(cosetPolyQ q D).natDegree = D.card * (q - 1)`.
-/
@[simp]
theorem natDegree_cosetPolyQ [Fintype K] (hK : Fintype.card K = q ^ 2) (D : Finset K) :
    (cosetPolyQ q D).natDegree = D.card * (q - 1) := by
  have hpos : 0 < q - 1 := Nat.sub_pos_of_lt (one_lt_q_of_card_eq_sq hK)
  rw [cosetPolyQ, Polynomial.natDegree_prod_of_monic _ _
    fun δ _ ↦ Polynomial.monic_X_pow_sub_C δ hpos.ne']
  simp

/-- For odd `q`, if `D ⊆ unitNormSet K q`, then `cosetConstantCD D ∈ unitNormSet K q`. -/
theorem cosetConstantCD_mem_unitNormSet [Fintype K] [DecidableEq K] (hq : Odd q)
    {D : Finset K} (hD : D ⊆ unitNormSet K q) :
    cosetConstantCD D ∈ unitNormSet K q := by
  rw [mem_unitNormSet, cosetConstantCD, mul_pow, inv_pow, ← Finset.prod_pow,
    ← pow_mul, mul_comm D.card, pow_mul]
  have hneg : (-1 : K) ^ (q + 1) = 1 := mem_unitNormSet.mp (neg_one_mem_unitNormSet hq)
  have hprod : (∏ δ ∈ D, δ ^ (q + 1)) = 1 :=
    Finset.prod_eq_one fun δ hδ ↦ mem_unitNormSet.mp (hD hδ)
  rw [hneg, one_pow, hprod, inv_one, mul_one]

/-- `𝔽_q*`-coset product specialization of the general complement construction: if `0 ∉ A`
(`A = X \ I.biUnion B`), `D ⊆ unitNormSet K q` with `1 ≤ D.card`, and the product polynomial
`P = ∏_{i ∈ I} c_i F_{B_i}` factors as `P = H * cosetPolyQ q D` where `H.eval α ∈ fqUnitSet K q`
for every `α ∈ A`, then every dimension `1 ≤ k` satisfying
`(q + 1) * k + D.card * q + H.natDegree ≤ q ^ 2 + q - 1` admits column multipliers `v : A → Kˣ`
making `grsCode Subtype.val v k` a Hermitian self-orthogonal `[A.card, k, A.card - k + 1]_{q^2}`
MDS code. -/
theorem exists_hermitianSelfOrthogonal_grsCode_coset_product [Fintype K] [DecidableEq K]
    (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {X : Finset K} (hX : X = Finset.univ ∨ X = Finset.univ.erase 0)
    {ι : Type*} (I : Finset ι) (B : ι → Finset K)
    (hBX : ∀ i ∈ I, B i ⊆ X) (hBne : I.biUnion B ≠ X)
    (c : ι → K) (hc : ∀ i ∈ I, c i ≠ 0)
    (h0A : (0 : K) ∉ X \ I.biUnion B)
    {D : Finset K} (hD : D ⊆ unitNormSet K q) (hb : 1 ≤ D.card)
    {H : K[X]}
    (hP : (∏ i ∈ I, C (c i) * vanishingPoly (B i)) = H * cosetPolyQ q D)
    (hH : ∀ α ∈ X \ I.biUnion B, H.eval α ∈ fqUnitSet K q)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_deg : (q + 1) * k + D.card * q + H.natDegree ≤ q ^ 2 + q - 1) :
    ∃ v : (X \ I.biUnion B : Finset K) → Kˣ,
      Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK)
        (TauCeti.grsCode (Subtype.val : (X \ I.biUnion B : Finset K) → K) v k) ∧
      TauCeti.IsMDS (TauCeti.grsCode (Subtype.val : (X \ I.biUnion B : Finset K) → K) v k) ∧
      Module.finrank K
        (TauCeti.grsCode (Subtype.val : (X \ I.biUnion B : Finset K) → K) v k) = k ∧
      (TauCeti.grsCode (Subtype.val : (X \ I.biUnion B : Finset K) → K) v k :
        Set ((X \ I.biUnion B : Finset K) → K)).hammingMinDist =
        (X \ I.biUnion B).card - k + 1 := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  have hm : epsilonX X ≤ D.card := by rw [epsilonX_def]; split_ifs <;> omega
  have hCD : cosetConstantCD D ∈ unitNormSet K q := cosetConstantCD_mem_unitNormSet hq hD
  have hP_eval_ne : ∀ α ∈ X \ I.biUnion B,
      (∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval α ≠ 0 := by
    intro α hα
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    refine mul_ne_zero (hc i hi) ?_
    rw [ne_eq, eval_vanishingPoly_eq_zero_iff]
    exact fun hαBi ↦ (Finset.mem_sdiff.mp hα).2 (Finset.mem_biUnion.mpr ⟨i, hi, hαBi⟩)
  have hG_ne : ∀ α ∈ X \ I.biUnion B,
      (Polynomial.X ^ D.card * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval α ≠ 0 := by
    intro α hα
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero (pow_ne_zero D.card fun h0 ↦ h0A (h0 ▸ hα)) (hP_eval_ne α hα)
  have hG_frob : ∀ α ∈ X \ I.biUnion B,
      ((Polynomial.X ^ D.card * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval α) ^ q =
        cosetConstantCD D *
          (Polynomial.X ^ D.card * ∏ i ∈ I, C (c i) * vanishingPoly (B i)).eval α := by
    intro α hα
    have hα0 : α ≠ 0 := fun h0 ↦ h0A (h0 ▸ hα)
    have hHα : (H.eval α) ^ q = H.eval α := (mem_fqUnitSet.mp (hH α hα)).2
    have hα_pow_inv : (α ^ (q - 1)) ^ q = (α ^ (q - 1))⁻¹ := by
      apply mul_left_cancel₀ (pow_ne_zero (q - 1) hα0)
      rw [mul_inv_cancel₀ (pow_ne_zero (q - 1) hα0), ← pow_mul, ← pow_add,
        show q - 1 + (q - 1) * q = (q - 1) * (q + 1) by ring]
      exact pow_q_sub_one_mul_q_add_one_eq_one hK hα0
    have hQ_frob :
        ((cosetPolyQ q D).eval α) ^ q =
          cosetConstantCD D * ((α ^ (q - 1)) ^ D.card)⁻¹ * (cosetPolyQ q D).eval α := by
      have hmap :
          ((cosetPolyQ q D).eval α) ^ q =
            ∏ δ ∈ D, (((-1 : K) * δ⁻¹) *
              ((α ^ (q - 1))⁻¹ * (Polynomial.X ^ (q - 1) - C δ).eval α)) := by
        rw [← FiniteField.qFrobeniusEquiv_apply (Nat.card_eq_fintype_card.trans hK),
          cosetPolyQ_def, Polynomial.eval_prod, map_prod]
        refine Finset.prod_congr rfl fun δ hδ ↦ ?_
        have hδU : δ ∈ unitNormSet K q := hD hδ
        have hδ0 : δ ≠ 0 := ne_zero_of_mem_unitNormSet hδU
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          map_sub, FiniteField.qFrobeniusEquiv_apply, hα_pow_inv, pow_q_of_mem_unitNormSet hδU]
        field_simp [pow_ne_zero (q - 1) hα0, hδ0]; ring
      have h2 : (∏ δ ∈ D, δ⁻¹) = (∏ δ ∈ D, δ)⁻¹ := by rw [Finset.prod_inv_distrib]
      rw [hmap, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const (-1 : K), h2, Finset.prod_const, inv_pow,
        ← Polynomial.eval_prod, ← cosetPolyQ_def, ← cosetConstantCD_def, ← mul_assoc]
    rw [hP, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      mul_pow, mul_pow, hHα, hQ_frob]
    have hα_cancel : (α ^ D.card) ^ q * ((α ^ (q - 1)) ^ D.card)⁻¹ = α ^ D.card := by
      apply mul_right_cancel₀ (pow_ne_zero D.card (pow_ne_zero (q - 1) hα0))
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero D.card (pow_ne_zero (q - 1) hα0)), mul_one,
        ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      calc D.card * q = D.card * (1 + (q - 1)) := by rw [Nat.add_sub_of_le hq1.le]
        _ = D.card + (q - 1) * D.card := by ring
    calc (α ^ D.card) ^ q * (H.eval α *
          (cosetConstantCD D * ((α ^ (q - 1)) ^ D.card)⁻¹ * (cosetPolyQ q D).eval α))
        = cosetConstantCD D * (((α ^ D.card) ^ q * ((α ^ (q - 1)) ^ D.card)⁻¹) *
            (H.eval α * (cosetPolyQ q D).eval α)) := by ring
      _ = cosetConstantCD D * (α ^ D.card * (H.eval α * (cosetPolyQ q D).eval α)) := by
          rw [hα_cancel]
  have hH0 : H ≠ 0 := by
    have hU_sub : I.biUnion B ⊆ X := Finset.biUnion_subset.mpr hBX
    have hne : (X \ I.biUnion B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      exact fun hX_sub ↦ hBne (Finset.Subset.antisymm hU_sub hX_sub)
    obtain ⟨α₀, hα₀⟩ := hne
    intro h0
    have := (mem_fqUnitSet.mp (hH α₀ hα₀)).1
    simp [h0] at this
  have hP_deg :
      (∏ i ∈ I, C (c i) * vanishingPoly (B i)).natDegree =
        H.natDegree + D.card * (q - 1) := by
    rw [hP, Polynomial.natDegree_mul hH0 (monic_cosetPolyQ hK D).ne_zero,
      natDegree_cosetPolyQ hK D]
  have hk_deg_P :
      (q + 1) * k + D.card +
        (∏ i ∈ I, C (c i) * vanishingPoly (B i)).natDegree ≤ q ^ 2 + q - 1 := by
    rw [hP_deg]
    have hmul : D.card + D.card * (q - 1) = D.card * q := by
      calc D.card + D.card * (q - 1) = D.card * (1 + (q - 1)) := by ring
        _ = D.card * q := by rw [Nat.add_sub_of_le hq1.le]
    omega
  exact exists_hermitianSelfOrthogonal_grsCode_general hK hX I B hBX c hc hm hCD
    hG_ne hG_frob hk1 hk_deg_P

end

end Papers.arxiv_2609_09943
