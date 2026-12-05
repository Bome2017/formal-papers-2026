module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy Ionin, Artem Semidetnov, "An
   explicit non-elementary matrix over a bivariate Laurent polynomial ring", arXiv:2609.04275,
   https://arxiv.org/abs/2609.04275. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_04275/README.md.
-/

public import Papers.arxiv_2609_04275.Intersections

/-!
# The Coset Exclusion Lemma (`lem:coset`)

This module formalizes Lemma `lem:coset` of Vasiliy Ionin and Artem Semidetnov, *An explicit
non-elementary matrix over a bivariate Laurent polynomial ring* (`arXiv:2609.04275`, distributed
under CC0 1.0):

$$e_{21}(q) \notin \mathrm{SL}_2(R) \cdot \mathrm{SL}_2(\mathcal{O})^d, \qquad
  q = \frac{X - 1}{Y - 1} \in F(X, Y).$$

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2609_04275`.

* `exists_matrix_congruences_of_bivariateFactorA_mem_mul`:
  if `bivariateFactorA F K ∈ SL_2(R) * SL_2(O)^d`, then there exists a `2 × 2` matrix `C` over
  `(A[T;T⁻¹])[T;T⁻¹]` with `det C = bivariateC π` satisfying
  `(Y - 1) c₁₀ ≡ (X - 1) c₀₀` and `(Y - 1) c₁₁ ≡ (X - 1) c₀₁ (mod bivariateC π)`.
* `no_matrix_det_bivariateC_congruences`:
  nonexistence of any such matrix `C` over `(A[T;T⁻¹])[T;T⁻¹]`, via reduction modulo `π` in the
  domain `((A ⧸ Ideal.span {π})[T;T⁻¹])[T;T⁻¹]` and evaluation at `X = Y = 1`.
* `bivariateFactorA_notMem_range_mul_dvrConjSubgroup`:
  Lemma `lem:coset`, concluding `bivariateFactorA F K ∉ SL_2(R) * SL_2(O)^d`.

## Source correspondence

* `SL2vsE2.tex` (`arXiv:2609.04275`):
  - Lemma `\label{lem:coset}` (Claim): `exists_matrix_congruences_of_bivariateFactorA_mem_mul`.
  - Lemma `\label{lem:coset}` (Contradiction via `(A/πA)[X±1,Y±1]` and `m = (π, X-1, Y-1)`):
    `no_matrix_det_bivariateC_congruences`.
  - Lemma `\label{lem:coset}` (Conclusion): `bivariateFactorA_notMem_range_mul_dvrConjSubgroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04275

open Matrix LaurentPolynomial PaperLib.LaurentPolynomial Matrix.SpecialLinearGroup
open scoped LaurentPolynomial Pointwise WithZero

section CosetLemma

/-- First part of Lemma `lem:coset`: if `e₂₁(q) ∈ SL_2(R) * SL_2(O)^d`, then writing
`e₂₁(q) = h * g` produces a matrix `C = (cᵢⱼ) ∈ M_2(A[X±1,Y±1])` (formed as `h * diag(1, π)`)
with `det C = π` and `(Y - 1) c₁₀ ≡ (X - 1) c₀₀`, `(Y - 1) c₁₁ ≡ (X - 1) c₀₁` modulo
`bivariateC π`. -/
theorem exists_matrix_congruences_of_bivariateFactorA_mem_mul
    {A F K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K]
    {π : A} (hπ : Irreducible π)
    (hmem : bivariateFactorA F K ∈
      ((SpecialLinearGroup.map (n := Fin 2)
        (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)).range : Set (SpecialLinearGroup (Fin 2) K)) *
      (dvrConjSubgroup
        (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
          dvrValuation_supp_eq_bot K).valuationSubring K
        (irreducible_bivariateValUniformizer F hπ K).ne_zero :
        Set (SpecialLinearGroup (Fin 2) K))) :
    ∃ c₀₀ c₀₁ c₁₀ c₁₁ : (A[T;T⁻¹])[T;T⁻¹],
      c₀₀ * c₁₁ - c₀₁ * c₁₀ = bivariateC π ∧
      bivariateC π ∣ (varY A - 1) * c₁₀ - (varX A - 1) * c₀₀ ∧
      bivariateC π ∣ (varY A - 1) * c₁₁ - (varX A - 1) * c₀₁ := by
  let ι : (F[T;T⁻¹])[T;T⁻¹] →+* K := algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K
  let φ : (A[T;T⁻¹])[T;T⁻¹] →+* (F[T;T⁻¹])[T;T⁻¹] := bivariateMap (algebraMap A F)
  let O :=
    (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
      dvrValuation_supp_eq_bot K).valuationSubring
  let _ : IsDiscreteValuationRing O := bivariateValuationSubring_isDiscreteValuationRing
  rcases hmem with ⟨_, ⟨h, rfl⟩, g, hg, heq⟩
  let M : SpecialLinearGroup (Fin 2) K := (bivariateFactorA F K)⁻¹ * SpecialLinearGroup.map ι h
  change SpecialLinearGroup.map ι h * g = bivariateFactorA F K at heq
  have hM_eq_inv : M = g⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    change ((bivariateFactorA F K)⁻¹ * SpecialLinearGroup.map ι h) * g = 1
    rw [mul_assoc, heq, inv_mul_cancel]
  have hM_mem : M ∈ dvrConjSubgroup O K (irreducible_bivariateValUniformizer F hπ K).ne_zero :=
    hM_eq_inv ▸ Subgroup.inv_mem _ hg
  obtain ⟨o₀₀, o₀₁, o₁₀, o₁₁, ho₀₀, ho₀₁, ho₁₀, ho₁₁⟩ :=
    (mem_dvrConjSubgroup_iff_exists (irreducible_bivariateValUniformizer F hπ K).ne_zero).mp hM_mem
  let q : K := bivariateQElement F K
  have hM_entries :
      M 0 0 = ι (h 0 0) ∧ M 0 1 = ι (h 0 1) ∧
      M 1 0 = ι (h 1 0) - q * ι (h 0 0) ∧ M 1 1 = ι (h 1 1) - q * ι (h 0 1) := by
    have hAinv : ((bivariateFactorA F K)⁻¹ : SpecialLinearGroup (Fin 2) K) =
        transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (-q) := by
      rw [bivariateFactorA_def, transvection_inv]
    have h00 : M 0 0 = ι (h 0 0) := by
      change ((bivariateFactorA F K)⁻¹ * SpecialLinearGroup.map ι h) 0 0 = ι (h 0 0)
      rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hAinv]
      simp [transvection_coe, ι]
    have h01 : M 0 1 = ι (h 0 1) := by
      change ((bivariateFactorA F K)⁻¹ * SpecialLinearGroup.map ι h) 0 1 = ι (h 0 1)
      rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hAinv]
      simp [transvection_coe, ι]
    have h10 : M 1 0 = ι (h 1 0) - q * ι (h 0 0) := by
      change ((bivariateFactorA F K)⁻¹ * SpecialLinearGroup.map ι h) 1 0 =
        ι (h 1 0) - q * ι (h 0 0)
      rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hAinv]
      simp [transvection_coe, ι]
      ring
    have h11 : M 1 1 = ι (h 1 1) - q * ι (h 0 1) := by
      change ((bivariateFactorA F K)⁻¹ * SpecialLinearGroup.map ι h) 1 1 =
        ι (h 1 1) - q * ι (h 0 1)
      rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hAinv]
      simp [transvection_coe, ι]
      ring
    exact ⟨h00, h01, h10, h11⟩
  let πR : (F[T;T⁻¹])[T;T⁻¹] := bivariateC (algebraMap A F π)
  let πK : K := ι πR
  have hπK_coe : algebraMap O K (bivariateValUniformizer F hπ K) = πK :=
    coe_bivariateValUniformizer F hπ K
  have hπO : πK ∈ O := by
    rw [← hπK_coe]
    exact (bivariateValUniformizer F hπ K).2
  have hqO : q ∈ O := by
    rw [Valuation.mem_valuationSubring_iff]
    simp [q]
  have hπK_ne : πK ≠ 0 := by
    rw [← hπK_coe]
    exact (_root_.map_ne_zero_iff (algebraMap O K) Subtype.val_injective).mpr
      (irreducible_bivariateValUniformizer F hπ K).ne_zero
  rw [hπK_coe] at ho₀₁ ho₁₀
  have h00_eq : ι (h 0 0) = (o₀₀ : K) := hM_entries.1 ▸ ho₀₀
  have h01_eq : ι (h 0 1) = πK⁻¹ * (o₀₁ : K) := hM_entries.2.1 ▸ ho₀₁
  have h10_eq : ι (h 1 0) - q * ι (h 0 0) = πK * (o₁₀ : K) := hM_entries.2.2.1 ▸ ho₁₀
  have h11_eq : ι (h 1 1) - q * ι (h 0 1) = (o₁₁ : K) := hM_entries.2.2.2 ▸ ho₁₁
  have hc00_mem : ι (h 0 0) ∈ (O : Set K) ∩ ι.range :=
    ⟨by rw [h00_eq]; exact o₀₀.2, ⟨h 0 0, rfl⟩⟩
  have h01_mul : ι (h 0 1 * πR) = (o₀₁ : K) := by
    rw [_root_.map_mul, h01_eq]
    change (πK⁻¹ * (o₀₁ : K)) * πK = (o₀₁ : K)
    rw [mul_comm πK⁻¹ _, mul_assoc, inv_mul_cancel₀ hπK_ne, mul_one]
  have hc01_mem : ι (h 0 1 * πR) ∈ (O : Set K) ∩ ι.range :=
    ⟨by rw [h01_mul]; exact o₀₁.2, ⟨h 0 1 * πR, rfl⟩⟩
  have hc10_O : ι (h 1 0) ∈ O := by
    have hsplit : ι (h 1 0) = πK * (o₁₀ : K) + q * (o₀₀ : K) := by
      linear_combination h10_eq + q * h00_eq
    rw [hsplit]
    exact add_mem (mul_mem hπO o₁₀.2) (mul_mem hqO o₀₀.2)
  have hc10_mem : ι (h 1 0) ∈ (O : Set K) ∩ ι.range := ⟨hc10_O, ⟨h 1 0, rfl⟩⟩
  have hc11_O : ι (h 1 1 * πR) ∈ O := by
    have hsplit : ι (h 1 1 * πR) = πK * (o₁₁ : K) + q * (o₀₁ : K) := by
      calc ι (h 1 1 * πR) = πK * ι (h 1 1) := by rw [_root_.map_mul, mul_comm]
        _ = πK * ((ι (h 1 1) - q * ι (h 0 1)) + q * ι (h 0 1)) := by ring
        _ = πK * (o₁₁ : K) + q * (ι (h 0 1) * πK) := by rw [h11_eq]; ring
        _ = πK * (o₁₁ : K) + q * (o₀₁ : K) := by rw [← _root_.map_mul, h01_mul]
    rw [hsplit]
    exact add_mem (mul_mem hπO o₁₁.2) (mul_mem hqO o₀₁.2)
  have hc11_mem : ι (h 1 1 * πR) ∈ (O : Set K) ∩ ι.range := ⟨hc11_O, ⟨h 1 1 * πR, rfl⟩⟩
  rw [bivariateValuation_inter_range] at hc00_mem hc01_mem hc10_mem hc11_mem
  obtain ⟨c₀₀, hc₀₀⟩ := hc00_mem
  obtain ⟨c₀₁, hc₀₁⟩ := hc01_mem
  obtain ⟨c₁₀, hc₁₀⟩ := hc10_mem
  obtain ⟨c₁₁, hc₁₁⟩ := hc11_mem
  have hinj_K := IsFractionRing.injective ((F[T;T⁻¹])[T;T⁻¹]) K
  have hinj_R := bivariateMap_injective (IsFractionRing.injective A F)
  have hc₀₀' : φ c₀₀ = h 0 0 := hinj_K hc₀₀
  have hc₀₁' : φ c₀₁ = h 0 1 * πR := hinj_K hc₀₁
  have hc₁₀' : φ c₁₀ = h 1 0 := hinj_K hc₁₀
  have hc₁₁' : φ c₁₁ = h 1 1 * πR := hinj_K hc₁₁
  have hdet_C : c₀₀ * c₁₁ - c₀₁ * c₁₀ = bivariateC π := by
    apply hinj_R
    have hdet_h : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
      rw [← Matrix.det_fin_two (h : Matrix (Fin 2) (Fin 2) ((F[T;T⁻¹])[T;T⁻¹])), h.det_coe]
    change φ (c₀₀ * c₁₁ - c₀₁ * c₁₀) = φ (bivariateC π)
    rw [_root_.map_sub, _root_.map_mul, _root_.map_mul, hc₀₀', hc₀₁', hc₁₀', hc₁₁',
      bivariateMap_bivariateC]
    calc h 0 0 * (h 1 1 * πR) - (h 0 1 * πR) * h 1 0 =
          (h 0 0 * h 1 1 - h 0 1 * h 1 0) * πR := by ring
      _ = 1 * πR := by rw [hdet_h]
      _ = πR := one_mul πR
  have hφY : φ (varY A - 1) = varY F - 1 := by
    simp [φ, _root_.map_sub, bivariateMap_varY]
  have hφX : φ (varX A - 1) = varX F - 1 := by
    simp [φ, _root_.map_sub, bivariateMap_varX]
  let yK : K := ι (varY F - 1)
  let xK : K := ι (varX F - 1)
  have hyO : yK ∈ O := by
    rw [Valuation.mem_valuationSubring_iff]
    exact le_of_eq (bivariateFracGaussValuation_varY_sub_one _ _ _)
  have hqy : q * yK = xK := bivariateQElement_mul_sub_one F K
  have hcong1_mem :
      ι (φ ((varY A - 1) * c₁₀ - (varX A - 1) * c₀₀)) ∈
        ((fun z : K ↦ πK * z) '' (O : Set K)) ∩
          Set.range (fun f : (A[T;T⁻¹])[T;T⁻¹] ↦ ι (φ f)) := by
    refine ⟨⟨yK * (o₁₀ : K), mul_mem hyO o₁₀.2, ?_⟩,
      ⟨(varY A - 1) * c₁₀ - (varX A - 1) * c₀₀, rfl⟩⟩
    dsimp only
    rw [_root_.map_sub φ, _root_.map_sub ι, _root_.map_mul φ, _root_.map_mul φ,
      _root_.map_mul ι, _root_.map_mul ι, hφY, hφX, hc₁₀', hc₀₀']
    calc πK * (yK * (o₁₀ : K)) = yK * (πK * (o₁₀ : K)) := by ring
      _ = yK * (ι (h 1 0) - q * ι (h 0 0)) := by rw [h10_eq]
      _ = yK * ι (h 1 0) - (q * yK) * ι (h 0 0) := by ring
      _ = yK * ι (h 1 0) - xK * ι (h 0 0) := by rw [hqy]
  have hcong2_mem :
      ι (φ ((varY A - 1) * c₁₁ - (varX A - 1) * c₀₁)) ∈
        ((fun z : K ↦ πK * z) '' (O : Set K)) ∩
          Set.range (fun f : (A[T;T⁻¹])[T;T⁻¹] ↦ ι (φ f)) := by
    refine ⟨⟨yK * (o₁₁ : K), mul_mem hyO o₁₁.2, ?_⟩,
      ⟨(varY A - 1) * c₁₁ - (varX A - 1) * c₀₁, rfl⟩⟩
    dsimp only
    rw [_root_.map_sub φ, _root_.map_sub ι, _root_.map_mul φ, _root_.map_mul φ,
      _root_.map_mul ι, _root_.map_mul ι, hφY, hφX, hc₁₁', hc₀₁', _root_.map_mul ι,
      _root_.map_mul ι]
    calc πK * (yK * (o₁₁ : K)) = yK * πK * (ι (h 1 1) - q * ι (h 0 1)) := by rw [h11_eq]; ring
      _ = yK * (ι (h 1 1) * πK) - (q * yK) * (ι (h 0 1) * πK) := by ring
      _ = yK * (ι (h 1 1) * πK) - xK * (ι (h 0 1) * πK) := by rw [hqy]
  rw [pi_mul_bivariateValuation_inter_range hπ] at hcong1_mem hcong2_mem
  obtain ⟨k₁, hk₁⟩ := hcong1_mem
  obtain ⟨k₂, hk₂⟩ := hcong2_mem
  have hk₁' : bivariateC π * k₁ = (varY A - 1) * c₁₀ - (varX A - 1) * c₀₀ :=
    hinj_R (hinj_K hk₁)
  have hk₂' : bivariateC π * k₂ = (varY A - 1) * c₁₁ - (varX A - 1) * c₀₁ :=
    hinj_R (hinj_K hk₂)
  exact ⟨c₀₀, c₀₁, c₁₀, c₁₁, hdet_C, ⟨k₁, hk₁'.symm⟩, ⟨k₂, hk₂'.symm⟩⟩

/-- Second part of Lemma `lem:coset`: no matrix `C = (cᵢⱼ) ∈ M_2(A[X±1,Y±1])` can satisfy
`det C = bivariateC π` together with `(Y - 1) c₁₀ ≡ (X - 1) c₀₀` and
`(Y - 1) c₁₁ ≡ (X - 1) c₀₁ (mod bivariateC π)`. -/
theorem no_matrix_det_bivariateC_congruences
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {π : A} (hπ : Irreducible π) {c₀₀ c₀₁ c₁₀ c₁₁ : (A[T;T⁻¹])[T;T⁻¹]}
    (hdet : c₀₀ * c₁₁ - c₀₁ * c₁₀ = bivariateC π)
    (hdvd₁ : bivariateC π ∣ (varY A - 1) * c₁₀ - (varX A - 1) * c₀₀)
    (hdvd₂ : bivariateC π ∣ (varY A - 1) * c₁₁ - (varX A - 1) * c₀₁) :
    False := by
  let I : Ideal A := Ideal.span ({π} : Set A)
  let _ : IsDomain (A ⧸ I) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime)
  let qmap : (A[T;T⁻¹])[T;T⁻¹] →+* ((A ⧸ I)[T;T⁻¹])[T;T⁻¹] :=
    bivariateMap (Ideal.Quotient.mk I)
  let m : Ideal (A[T;T⁻¹])[T;T⁻¹] := Ideal.span {bivariateC π, varX A - 1, varY A - 1}
  have hsurj : Function.Surjective qmap := bivariateMap_surjective Ideal.Quotient.mk_surjective
  have lift_mem : ∀ {c d₀ : (A[T;T⁻¹])[T;T⁻¹]},
      d₀ ∈ m → qmap d₀ ∣ qmap c → c ∈ m := by
    intro c d₀ hd₀ ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := hsurj z
    have hker : c - d₀ * w ∈ RingHom.ker qmap := by
      rw [RingHom.mem_ker, _root_.map_sub, _root_.map_mul, hz, mul_comm (qmap d₀)]
      exact sub_self _
    rw [ker_bivariateMap_quotientMk_span_singleton] at hker
    have hspan_le : Ideal.span ({bivariateC π} : Set (A[T;T⁻¹])[T;T⁻¹]) ≤ m :=
      Ideal.span_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp)
    have hsum : (c - d₀ * w) + d₀ * w ∈ m :=
      m.add_mem (hspan_le hker) (m.mul_mem_right w hd₀)
    simpa only [sub_add_cancel] using hsum
  have reduce_cong : ∀ {a b : (A[T;T⁻¹])[T;T⁻¹]},
      bivariateC π ∣ (varY A - 1) * b - (varX A - 1) * a → a ∈ m ∧ b ∈ m := by
    intro a b ⟨k, hk⟩
    have hq_zero : qmap (bivariateC π) = 0 := by
      change bivariateMap (Ideal.Quotient.mk I) (bivariateC π) = 0
      rw [bivariateMap_bivariateC, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
        _root_.map_zero]
    have hq_cong : qmap ((varY A - 1) * b - (varX A - 1) * a) = 0 := by
      rw [hk, _root_.map_mul, hq_zero, zero_mul]
    have hq_eq : (varY (A ⧸ I) - 1 : ((A ⧸ I)[T;T⁻¹])[T;T⁻¹]) * qmap b =
        (varX (A ⧸ I) - 1) * qmap a := by
      have hsub :
          (varY (A ⧸ I) - 1 : ((A ⧸ I)[T;T⁻¹])[T;T⁻¹]) * qmap b -
            (varX (A ⧸ I) - 1) * qmap a = 0 := by
        simpa [qmap, _root_.map_sub, _root_.map_mul, bivariateMap_varX,
          bivariateMap_varY] using hq_cong
      exact sub_eq_zero.mp hsub
    have hYdvd : (varY (A ⧸ I) - 1 : ((A ⧸ I)[T;T⁻¹])[T;T⁻¹]) ∣ qmap a := by
      have hdiv :
          (varY (A ⧸ I) - 1 : ((A ⧸ I)[T;T⁻¹])[T;T⁻¹]) ∣ (varX (A ⧸ I) - 1) * qmap a :=
        ⟨qmap b, hq_eq.symm⟩
      rcases (prime_varY_sub_one (R := A ⧸ I)).dvd_or_dvd hdiv with hXY | ha
      · exact False.elim (not_varY_sub_one_dvd_varX_sub_one hXY)
      · exact ha
    have hXdvd : (varX (A ⧸ I) - 1 : ((A ⧸ I)[T;T⁻¹])[T;T⁻¹]) ∣ qmap b := by
      have hdiv :
          (varX (A ⧸ I) - 1 : ((A ⧸ I)[T;T⁻¹])[T;T⁻¹]) ∣ (varY (A ⧸ I) - 1) * qmap b :=
        ⟨qmap a, hq_eq⟩
      rcases (prime_varX_sub_one (R := A ⧸ I)).dvd_or_dvd hdiv with hYX | hb
      · exact False.elim (not_varX_sub_one_dvd_varY_sub_one hYX)
      · exact hb
    have hYm : (varY A - 1 : (A[T;T⁻¹])[T;T⁻¹]) ∈ m :=
      Ideal.subset_span (by simp)
    have hXm : (varX A - 1 : (A[T;T⁻¹])[T;T⁻¹]) ∈ m :=
      Ideal.subset_span (by simp)
    have hqY : qmap (varY A - 1) = varY (A ⧸ I) - 1 := by
      simp [qmap, _root_.map_sub, bivariateMap_varY]
    have hqX : qmap (varX A - 1) = varX (A ⧸ I) - 1 := by
      simp [qmap, _root_.map_sub, bivariateMap_varX]
    exact ⟨lift_mem hYm (hqY ▸ hYdvd), lift_mem hXm (hqX ▸ hXdvd)⟩
  obtain ⟨hc₀₀, hc₁₀⟩ := reduce_cong hdvd₁
  obtain ⟨hc₀₁, hc₁₁⟩ := reduce_cong hdvd₂
  exact det_ne_bivariateC_of_mem_maximal_span hπ hc₀₀ hc₀₁ hc₁₀ hc₁₁ hdet

/-- Lemma `lem:coset`: the first factorization factor `e₂₁((X - 1) / (Y - 1))` does not belong to
the coset product `SL_2(R) * SL_2(O)^d` inside `SL_2(K)`. -/
theorem bivariateFactorA_notMem_range_mul_dvrConjSubgroup
    {A F : Type*} (K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K]
    {π : A} (hπ : Irreducible π) :
    bivariateFactorA F K ∉
      ((SpecialLinearGroup.map (n := Fin 2)
        (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)).range : Set (SpecialLinearGroup (Fin 2) K)) *
      (dvrConjSubgroup
        (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
          dvrValuation_supp_eq_bot K).valuationSubring K
        (irreducible_bivariateValUniformizer F hπ K).ne_zero :
        Set (SpecialLinearGroup (Fin 2) K)) := by
  intro hmem
  obtain ⟨c₀₀, c₀₁, c₁₀, c₁₁, hdet, hdvd₁, hdvd₂⟩ :=
    exists_matrix_congruences_of_bivariateFactorA_mem_mul hπ hmem
  exact no_matrix_det_bivariateC_congruences hπ hdet hdvd₁ hdvd₂

end CosetLemma

end Papers.arxiv_2609_04275
