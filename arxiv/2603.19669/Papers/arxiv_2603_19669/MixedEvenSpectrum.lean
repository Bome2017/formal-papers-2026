module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19669.MixedEvenSubspaces

import PaperLib.Combinatorics.WeightedSpectrum.Equitable

/-!
# Full Spectrum of $\Gamma(\mathbb{Z}_{2p_2})$

Formalizes the complete characteristic polynomial and real adjacency spectrum of
`poeAddGraph (ZMod 2 × ZMod p₂)` and `poeAddGraph (ZMod (2 * p₂))` (`p₂` odd prime) in Section 7
of `arXiv:2603.19669v1` (*Structural and Spectral Properties of Prime Order Element Graph of Finite
Abelian Groups*), gluing `Papers.arxiv_2603_19669.MixedEvenQuotient` and
`Papers.arxiv_2603_19669.MixedEvenSubspaces`:

1. **Quotient and invariant-subspace gluing**: `ZMod 2 × ZMod p₂ → ℝ` splits as the
   `4`-dimensional equitable-quotient subspace plus `restSubmodule p₂`, yielding the exact product
   of the two quotient quadratics with
   `(X - 1)^((p₂ - 1)/2) * (X + 1)^(p₂ - 2) * (X + 3)^((p₂ - 3)/2)`.
2. **Full characteristic polynomial & `spectrumMultiset`**:
   `charpoly_adjMatrix_poeAddGraph_zmod_two_prod_prime`,
   `charpoly_adjMatrix_poeAddGraph_zmod_two_mul_prime`,
   `spectrumMultiset_poeAddGraph_zmod_two_prod_prime`,
   `spectrumMultiset_poeAddGraph_zmod_two_mul_prime`.
3. **Multiplicity, irrationality characterization, and `ZMod 6` check**:
   `eigenvalueMultiplicity_poeAddGraph_zmod_two_mul_prime`,
   `mem_spectrumMultiset_and_irrational_iff_zmod_two_prod_prime`,
   `mem_spectrumMultiset_and_irrational_iff_zmod_two_mul_prime`, and `zmod_six_spectrum_checks`.

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 7, lines 1614–1694 (irrational eigenvalues of
  $\Gamma(\mathbb{Z}_{2p_2})$, completed here to the full characteristic polynomial and
  multiplicities across all `2 * p₂` eigenvalues).
-/

public section

namespace Papers.arxiv_2603_19669

open Polynomial SimpleGraph
open scoped Matrix Papers.arxiv_2603_19669

/-! ### 1. Quotient Subspace Complement and Block Characteristic Polynomial -/

section QuotientComplement

private lemma zmod_two_cases' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private def quotLiftMap (p₂ : ℕ) : (Fin 4 → ℝ) →ₗ[ℝ] (ZMod 2 × ZMod p₂ → ℝ) where
  toFun v u := v (mixedEvenQuotientMap p₂ u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def quotSubmodule (p₂ : ℕ) : Submodule ℝ (ZMod 2 × ZMod p₂ → ℝ) :=
  LinearMap.range (quotLiftMap p₂)

private lemma charpoly_restrict_eq_mul_of_isCompl {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (f : Module.End ℝ M) {R S T : Submodule ℝ M}
    (hSR : S ≤ R) (hTR : T ≤ R) (hdisj : Disjoint S T) (hsup : R ≤ S ⊔ T)
    (hR : ∀ x ∈ R, f x ∈ R) (hS : ∀ x ∈ S, f x ∈ S) (hT : ∀ x ∈ T, f x ∈ T) :
    (f.restrict hR).charpoly = (f.restrict hS).charpoly * (f.restrict hT).charpoly := by
  let S' : Submodule ℝ R := S.comap R.subtype
  let T' : Submodule ℝ R := T.comap R.subtype
  have hCompl : IsCompl S' T' := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxS hxT ↦ Subtype.ext ?_, ?_⟩
    · exact (Submodule.disjoint_def.mp hdisj) x.1 hxS hxT
    · rw [codisjoint_iff, eq_top_iff]; rintro ⟨x, hxR⟩ _
      obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp (hsup hxR)
      exact Submodule.mem_sup.mpr ⟨⟨s, hSR hs⟩, hs, ⟨t, hTR ht⟩, ht, Subtype.ext hst⟩
  let mkEquiv : ∀ {U : Submodule ℝ M} (_hUR : U ≤ R), (U.comap R.subtype) ≃ₗ[ℝ] U :=
    fun hUR ↦
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hUR y.2⟩, y.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hS' : ∀ x ∈ S', f.restrict hR x ∈ S' := fun x hx ↦ hS x.1 hx
  have hT' : ∀ x ∈ T', f.restrict hR x ∈ T' := fun x hx ↦ hT x.1 hx
  have hconjS : (mkEquiv hSR).conj ((f.restrict hR).restrict hS') = f.restrict hS := by
    ext ⟨_, _⟩; rfl
  have hconjT : (mkEquiv hTR).conj ((f.restrict hR).restrict hT') = f.restrict hT := by
    ext ⟨_, _⟩; rfl
  rw [LinearMap.charpoly_eq_mul_of_isCompl_invariant (f.restrict hR) hCompl hS' hT',
    ← hconjS, ← hconjT, LinearMap.charpoly_eq_of_conj, LinearMap.charpoly_eq_of_conj]

private lemma isCompl_quot_rest {p₂ : ℕ} (hp2 : 2 < p₂) [NeZero p₂] :
    IsCompl (quotSubmodule p₂) (restSubmodule p₂) := by
  have h3 : (3 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp2
  have hp1_ne : (p₂ : ℝ) - 1 ≠ 0 := by linarith
  have hsum_er : ∀ (g : ZMod p₂ → ℝ) (c : ℝ), (∀ b ≠ 0, g b = c) →
      ∑ b ∈ Finset.univ.erase (0 : ZMod p₂), g b = ((p₂ : ℝ) - 1) * c := fun g c hg ↦ by
    rw [Finset.sum_congr rfl fun b hb ↦ hg b (Finset.mem_erase.mp hb).1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ p₂), Nat.cast_one]
  refine ⟨Submodule.disjoint_def.mpr fun x ⟨v, hv⟩ hr ↦ ?_, ?_⟩
  · rw [mem_restSubmodule_iff] at hr
    obtain ⟨hr0, hr1, hrsum0, hrsum1⟩ := hr
    have hv0 : v 0 = 0 := by simpa [quotLiftMap, hr0] using congrFun hv (0, 0)
    have hv1 : v 1 = 0 := by
      simpa [quotLiftMap, hr1, show (1 : ZMod 2) ≠ 0 by decide] using congrFun hv (1, 0)
    have hval : ∀ (a : ZMod 2), ∑ b : ZMod p₂, x (a, b) = 0 → x (a, 0) = 0 →
        ∀ (j : Fin 4), (∀ b ≠ 0, quotLiftMap p₂ v (a, b) = v j) → v j = 0 :=
      fun a hsum ha0 j hj ↦ by
        have h1 : ∑ b ∈ Finset.univ.erase (0 : ZMod p₂), x (a, b) = 0 := by
          have := Finset.add_sum_erase _ (fun b : ZMod p₂ ↦ x (a, b)) (Finset.mem_univ 0); linarith
        have h2 := hsum_er (fun b ↦ x (a, b)) (v j) fun b hb ↦ by rw [← hv]; exact hj b hb
        exact (mul_eq_zero.mp (h2.symm.trans h1)).resolve_left hp1_ne
    have hv2 := hval 0 hrsum0 hr0 2 (fun b hb ↦ by simp [quotLiftMap, hb])
    have hv3 := hval 1 hrsum1 hr1 3
      (fun b hb ↦ by simp [quotLiftMap, hb, show (1 : ZMod 2) ≠ 0 by decide])
    rw [← hv]; ext ⟨a, b⟩
    rcases zmod_two_cases' a with rfl | rfl <;> by_cases hb : b = 0
    · simp [quotLiftMap, hb, hv0]
    · simp [quotLiftMap, hb, hv2]
    · simp [quotLiftMap, hb, hv1, show (1 : ZMod 2) ≠ 0 by decide]
    · simp [quotLiftMap, hb, hv3, show (1 : ZMod 2) ≠ 0 by decide]
  · rw [codisjoint_iff, eq_top_iff]; intro f _
    let v : Fin 4 → ℝ := fun
      | 0 => f (0, 0) | 1 => f (1, 0)
      | 2 => (∑ b ∈ Finset.univ.erase (0 : ZMod p₂), f (0, b)) / ((p₂ : ℝ) - 1)
      | 3 => (∑ b ∈ Finset.univ.erase (0 : ZMod p₂), f (1, b)) / ((p₂ : ℝ) - 1)
    let q := quotLiftMap p₂ v
    have hq_sum : ∀ a : ZMod 2, ∑ b ∈ Finset.univ.erase (0 : ZMod p₂), q (a, b) =
        ∑ b ∈ Finset.univ.erase (0 : ZMod p₂), f (a, b) := fun a ↦ by
      rcases zmod_two_cases' a with rfl | rfl
      · rw [hsum_er (fun b ↦ q (0, b)) (v 2) (fun b hb ↦ by simp [q, quotLiftMap, hb])]
        exact mul_div_cancel₀ _ hp1_ne
      · rw [hsum_er (fun b ↦ q (1, b)) (v 3) (fun b hb ↦ by
          simp [q, quotLiftMap, hb, show (1 : ZMod 2) ≠ 0 by decide])]
        exact mul_div_cancel₀ _ hp1_ne
    have hq0 : q (0, 0) = f (0, 0) := by simp [q, quotLiftMap, v]
    have hq1 : q (1, 0) = f (1, 0) := by
      simp [q, quotLiftMap, show (1 : ZMod 2) ≠ 0 by decide, v]
    have hsp : ∀ g : ZMod p₂ → ℝ, ∑ b : ZMod p₂, g b =
        g 0 + ∑ b ∈ Finset.univ.erase (0 : ZMod p₂), g b := fun g ↦
      (Finset.add_sum_erase _ g (Finset.mem_univ 0)).symm
    refine Submodule.mem_sup.mpr ⟨q, ⟨v, rfl⟩, f - q,
      (mem_restSubmodule_iff (f - q)).mpr ⟨by simp [hq0], by simp [hq1], ?_, ?_⟩,
      by simp⟩
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      rw [hsp (fun b ↦ f (0, b)), hsp (fun b ↦ q (0, b)), hq0, hq_sum 0]; ring
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      rw [hsp (fun b ↦ f (1, b)), hsp (fun b ↦ q (1, b)), hq1, hq_sum 1]; ring

private lemma quotSubmodule_charpoly {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂]
    [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj] :
    ∃ hQ : ∀ f ∈ quotSubmodule p₂,
        ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).mulVecLin f ∈ quotSubmodule p₂,
      (((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).mulVecLin.restrict hQ).charpoly =
        (Polynomial.X ^ 2 - Polynomial.C ((p₂ : ℝ) - 1) * Polynomial.X - 1) *
          (Polynomial.X ^ 2 - Polynomial.C ((p₂ : ℝ) - 5) * Polynomial.X -
            Polynomial.C (2 * (p₂ : ℝ) - 5)) := by
  let A := (poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ
  let M := mixedEvenQuotientMatrix ℝ p₂
  have hEq := isEquitablePartition_poeAddGraph_zmod_two_prod_prime ℝ hp₂ hp2
  have hQ : ∀ f ∈ quotSubmodule p₂, A.mulVecLin f ∈ quotSubmodule p₂ := by
    rintro _ ⟨v, rfl⟩
    exact ⟨M *ᵥ v, funext fun u ↦ (congrFun (hEq.mulVec_comp v) u).symm⟩
  refine ⟨hQ, ?_⟩
  have hinj : Function.Injective (quotLiftMap p₂) := fun v₁ v₂ hv ↦ funext fun j ↦ by
    obtain ⟨u, rfl⟩ := mixedEvenQuotientMap_surjective hp2 j; exact congrFun hv u
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] quotSubmodule p₂ := LinearEquiv.ofInjective (quotLiftMap p₂) hinj
  have hconj : e.conj M.mulVecLin = A.mulVecLin.restrict hQ := by
    apply LinearMap.ext; rintro ⟨_, v, rfl⟩; apply Subtype.ext
    have hs : e.symm ⟨quotLiftMap p₂ v, ⟨v, rfl⟩⟩ = v := e.symm_apply_apply v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply, Matrix.mulVecLin_apply, hs]
    exact funext fun u ↦ (congrFun (hEq.mulVec_comp v) u).symm
  rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]
  exact charpoly_mixedEvenQuotientMatrix ℝ p₂

end QuotientComplement

/-! ### 2. Full Characteristic Polynomial, `spectrumMultiset`, and `ZMod 6` Check -/

section FullSpectrumTheorems

/-- **Full characteristic polynomial of `poeAddGraph (ZMod 2 × ZMod p₂)`** (`p₂` odd prime):
product of the two irrational quadratics with `(X - 1)^((p₂ - 1)/2) * (X + 1)^(p₂ - 2) *
(X + 3)^((p₂ - 3)/2)`. -/
theorem charpoly_adjMatrix_poeAddGraph_zmod_two_prod_prime {p₂ : ℕ} (hp₂ : p₂.Prime)
    (hp2 : 2 < p₂) [NeZero p₂] [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj] :
    ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C ((p₂ : ℝ) - 1) * Polynomial.X - 1) *
        (Polynomial.X ^ 2 - Polynomial.C ((p₂ : ℝ) - 5) * Polynomial.X -
          Polynomial.C (2 * (p₂ : ℝ) - 5)) *
        (Polynomial.X - 1) ^ ((p₂ - 1) / 2) *
        (Polynomial.X + 1) ^ (p₂ - 2) *
        (Polynomial.X + 3) ^ ((p₂ - 3) / 2) := by
  let T := ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).mulVecLin
  obtain ⟨hQ_inv, hQ_cp⟩ := quotSubmodule_charpoly hp₂ hp2
  have hR_inv : ∀ f ∈ restSubmodule p₂, T f ∈ restSubmodule p₂ := fun _ hf ↦
    restSubmodule_inv hp₂ hp2 hf
  obtain ⟨hneg1_le, hneg1_act, hneg1_dim⟩ := negOneSubmodule_props hp₂ hp2
  obtain ⟨h1_act, h1_dim, h3_act, h3_dim⟩ := one_and_negThree_props hp₂ hp2
  have hneg1_inv : ∀ f ∈ negOneSubmodule p₂, T f ∈ negOneSubmodule p₂ := fun f hf ↦ by
    rw [hneg1_act f hf]; exact (negOneSubmodule p₂).smul_mem (-1) hf
  have h1_inv : ∀ f ∈ oneSubmodule p₂, T f ∈ oneSubmodule p₂ := fun f hf ↦ by
    rw [h1_act f hf]; exact (oneSubmodule p₂).smul_mem 1 hf
  have h3_inv : ∀ f ∈ negThreeSubmodule p₂, T f ∈ negThreeSubmodule p₂ := fun f hf ↦ by
    rw [h3_act f hf]; exact (negThreeSubmodule p₂).smul_mem (-3) hf
  obtain ⟨hanti_le, hdisj_na, hsup_na⟩ := isCompl_negOne_anti p₂
  obtain ⟨h1_le, h3_le, hdisj_13, hsup_13⟩ := isCompl_one_negThree p₂
  have hanti_inv : ∀ f ∈ antiSubmodule p₂, T f ∈ antiSubmodule p₂ := fun f hf ↦ by
    obtain ⟨f1, hf1, f3, hf3, rfl⟩ := Submodule.mem_sup.mp (hsup_13 hf)
    rw [map_add]; exact (antiSubmodule p₂).add_mem (h1_le (h1_inv f1 hf1)) (h3_le (h3_inv f3 hf3))
  have hcp_full := LinearMap.charpoly_eq_mul_of_isCompl_invariant T (isCompl_quot_rest hp2)
    hQ_inv hR_inv
  have hcp_rest := charpoly_restrict_eq_mul_of_isCompl T hneg1_le hanti_le hdisj_na hsup_na
    hR_inv hneg1_inv hanti_inv
  have hcp_anti := charpoly_restrict_eq_mul_of_isCompl T h1_le h3_le hdisj_13 hsup_13
    hanti_inv h1_inv h3_inv
  have hcp_neg1 : (T.restrict hneg1_inv).charpoly = (Polynomial.X + 1) ^ (p₂ - 2) := by
    have hr : T.restrict hneg1_inv = (-1 : ℝ) • (1 : Module.End ℝ (negOneSubmodule p₂)) :=
      LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext (hneg1_act f hf)
    rw [hr, LinearMap.charpoly_smul_one, hneg1_dim, map_neg, map_one, sub_neg_eq_add]
  have hcp_1 : (T.restrict h1_inv).charpoly = (Polynomial.X - 1) ^ ((p₂ - 1) / 2) := by
    have hr : T.restrict h1_inv = (1 : ℝ) • (1 : Module.End ℝ (oneSubmodule p₂)) :=
      LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext (h1_act f hf)
    rw [hr, LinearMap.charpoly_smul_one, h1_dim, map_one]
  have hcp_3 : (T.restrict h3_inv).charpoly = (Polynomial.X + 3) ^ ((p₂ - 3) / 2) := by
    have hr : T.restrict h3_inv = (-3 : ℝ) • (1 : Module.End ℝ (negThreeSubmodule p₂)) :=
      LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext (h3_act f hf)
    rw [hr, LinearMap.charpoly_smul_one, h3_dim, map_neg, Polynomial.C_ofNat, sub_neg_eq_add]
  rw [← Matrix.charpoly_mulVecLin]; change T.charpoly = _
  rw [hcp_full, hcp_rest, hcp_anti, hQ_cp, hcp_neg1, hcp_1, hcp_3]; ring

/-- **Full characteristic polynomial of `poeAddGraph (ZMod (2 * p₂))`** (`p₂` odd prime). -/
theorem charpoly_adjMatrix_poeAddGraph_zmod_two_mul_prime {p₂ : ℕ} (hp₂ : p₂.Prime)
    (hp2 : 2 < p₂) [NeZero p₂] [DecidableRel (poeAddGraph (ZMod (2 * p₂))).Adj] :
    ((poeAddGraph (ZMod (2 * p₂))).adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C ((p₂ : ℝ) - 1) * Polynomial.X - 1) *
        (Polynomial.X ^ 2 - Polynomial.C ((p₂ : ℝ) - 5) * Polynomial.X -
          Polynomial.C (2 * (p₂ : ℝ) - 5)) *
        (Polynomial.X - 1) ^ ((p₂ - 1) / 2) *
        (Polynomial.X + 1) ^ (p₂ - 2) *
        (Polynomial.X + 3) ^ ((p₂ - 3) / 2) := by
  classical
  have hcop : Nat.Coprime 2 p₂ := by simpa using coprime_two_pow_prime_pow hp₂ hp2 1 1
  rw [(poeAddGraphZModProdIso hcop).charpoly_adjMatrix_eq ℝ]
  exact charpoly_adjMatrix_poeAddGraph_zmod_two_prod_prime hp₂ hp2

private lemma roots_X_sub_C_pow_m (c : ℝ) (k : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ k).roots = Multiset.replicate k c := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma roots_X_add_C_pow_m (c : ℝ) (k : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ k).roots = Multiset.replicate k (-c) := by
  rw [show Polynomial.X + Polynomial.C c = Polynomial.X - Polynomial.C (-c) by rw [map_neg]; ring,
    roots_X_sub_C_pow_m]

/-- Full real adjacency `spectrumMultiset` of `poeAddGraph (ZMod 2 × ZMod p₂)` (`p₂` odd prime). -/
theorem spectrumMultiset_poeAddGraph_zmod_two_prod_prime {p₂ : ℕ} (hp₂ : p₂.Prime)
    (hp2 : 2 < p₂) [NeZero p₂] [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj] :
    (poeAddGraph (ZMod 2 × ZMod p₂)).spectrumMultiset =
      Multiset.replicate ((p₂ - 1) / 2) 1 +
      Multiset.replicate (p₂ - 2) (-1) +
      Multiset.replicate ((p₂ - 3) / 2) (-3) +
      {mixedEvenQuadRoot1Pos p₂, mixedEvenQuadRoot1Neg p₂,
        mixedEvenQuadRoot2Pos p₂, mixedEvenQuadRoot2Neg p₂} := by
  have hchar := charpoly_adjMatrix_poeAddGraph_zmod_two_prod_prime hp₂ hp2
  rw [mixedEvenQuadPoly1_eq_mul, mixedEvenQuadPoly2_eq_mul] at hchar
  have h1C : (1 : ℝ[X]) = Polynomial.C 1 := by simp
  have h3C : (3 : ℝ[X]) = Polynomial.C 3 := (Polynomial.C_ofNat (R := ℝ) 3).symm
  have hre : ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 1) ^ ((p₂ - 1) / 2) *
        (Polynomial.X + Polynomial.C 1) ^ (p₂ - 2) *
        (Polynomial.X + Polynomial.C 3) ^ ((p₂ - 3) / 2) *
        ((Polynomial.X - Polynomial.C (mixedEvenQuadRoot1Pos p₂)) *
          (Polynomial.X - Polynomial.C (mixedEvenQuadRoot1Neg p₂))) *
        ((Polynomial.X - Polynomial.C (mixedEvenQuadRoot2Pos p₂)) *
          (Polynomial.X - Polynomial.C (mixedEvenQuadRoot2Neg p₂))) := by
    rw [hchar, ← h1C, ← h3C]; ring
  have hq1 := mul_ne_zero (Polynomial.X_sub_C_ne_zero (mixedEvenQuadRoot1Pos p₂))
    (Polynomial.X_sub_C_ne_zero (mixedEvenQuadRoot1Neg p₂))
  have hq2 := mul_ne_zero (Polynomial.X_sub_C_ne_zero (mixedEvenQuadRoot2Pos p₂))
    (Polynomial.X_sub_C_ne_zero (mixedEvenQuadRoot2Neg p₂))
  have hp1 := mul_ne_zero ((Polynomial.monic_X_sub_C (1 : ℝ)).pow ((p₂ - 1) / 2)).ne_zero
    ((Polynomial.monic_X_add_C (1 : ℝ)).pow (p₂ - 2)).ne_zero
  have hp2' := mul_ne_zero hp1 ((Polynomial.monic_X_add_C (3 : ℝ)).pow ((p₂ - 3) / 2)).ne_zero
  have hp3 := mul_ne_zero hp2' hq1
  rw [spectrumMultiset_def, hre, Polynomial.roots_mul (mul_ne_zero hp3 hq2),
    Polynomial.roots_mul hp3, Polynomial.roots_mul hp2', Polynomial.roots_mul hp1,
    Polynomial.roots_mul hq1, Polynomial.roots_mul hq2,
    roots_X_sub_C_pow_m, roots_X_add_C_pow_m, roots_X_add_C_pow_m,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, add_assoc]

/-- Full real adjacency `spectrumMultiset` of `poeAddGraph (ZMod (2 * p₂))` (`p₂` odd prime). -/
theorem spectrumMultiset_poeAddGraph_zmod_two_mul_prime {p₂ : ℕ} (hp₂ : p₂.Prime)
    (hp2 : 2 < p₂) [NeZero p₂] [DecidableRel (poeAddGraph (ZMod (2 * p₂))).Adj] :
    (poeAddGraph (ZMod (2 * p₂))).spectrumMultiset =
      Multiset.replicate ((p₂ - 1) / 2) 1 +
      Multiset.replicate (p₂ - 2) (-1) +
      Multiset.replicate ((p₂ - 3) / 2) (-3) +
      {mixedEvenQuadRoot1Pos p₂, mixedEvenQuadRoot1Neg p₂,
        mixedEvenQuadRoot2Pos p₂, mixedEvenQuadRoot2Neg p₂} := by
  classical
  have hcop : Nat.Coprime 2 p₂ := by simpa using coprime_two_pow_prime_pow hp₂ hp2 1 1
  rw [(poeAddGraphZModProdIso hcop).spectrumMultiset_eq]
  exact spectrumMultiset_poeAddGraph_zmod_two_prod_prime hp₂ hp2

/-- Exact eigenvalue multiplicity formula for `poeAddGraph (ZMod (2 * p₂))` (`p₂` odd prime). -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_two_mul_prime {p₂ : ℕ} (hp₂ : p₂.Prime)
    (hp2 : 2 < p₂) [NeZero p₂] [DecidableRel (poeAddGraph (ZMod (2 * p₂))).Adj] (θ : ℝ) :
    (poeAddGraph (ZMod (2 * p₂))).eigenvalueMultiplicity θ =
      (if θ = 1 then (p₂ - 1) / 2 else 0) +
      (if θ = -1 then p₂ - 2 else 0) +
      (if θ = -3 then (p₂ - 3) / 2 else 0) +
      (if θ = mixedEvenQuadRoot1Pos p₂ then 1 else 0) +
      (if θ = mixedEvenQuadRoot1Neg p₂ then 1 else 0) +
      (if θ = mixedEvenQuadRoot2Pos p₂ then 1 else 0) +
      (if θ = mixedEvenQuadRoot2Neg p₂ then 1 else 0) := by
  rw [eigenvalueMultiplicity_def, spectrumMultiset_poeAddGraph_zmod_two_mul_prime hp₂ hp2]
  simp only [Multiset.count_add, Multiset.count_replicate,
    show ({mixedEvenQuadRoot1Pos p₂, mixedEvenQuadRoot1Neg p₂,
      mixedEvenQuadRoot2Pos p₂, mixedEvenQuadRoot2Neg p₂} : Multiset ℝ) =
      {mixedEvenQuadRoot1Pos p₂} + {mixedEvenQuadRoot1Neg p₂} +
        {mixedEvenQuadRoot2Pos p₂} + {mixedEvenQuadRoot2Neg p₂} from rfl,
    Multiset.count_singleton]
  simp_rw [eq_comm (a := θ)]; ring

private lemma mem_spectrum_and_irrational_iff_of_spec {p₂ : ℕ} (hp2 : 2 < p₂)
    {s : Multiset ℝ}
    (hs : s = Multiset.replicate ((p₂ - 1) / 2) 1 + Multiset.replicate (p₂ - 2) (-1) +
      Multiset.replicate ((p₂ - 3) / 2) (-3) +
      {mixedEvenQuadRoot1Pos p₂, mixedEvenQuadRoot1Neg p₂,
        mixedEvenQuadRoot2Pos p₂, mixedEvenQuadRoot2Neg p₂}) (θ : ℝ) :
    (θ ∈ s ∧ Irrational θ) ↔
      θ = mixedEvenQuadRoot1Pos p₂ ∨ θ = mixedEvenQuadRoot1Neg p₂ ∨
        θ = mixedEvenQuadRoot2Pos p₂ ∨ θ = mixedEvenQuadRoot2Neg p₂ := by
  rw [hs]
  refine ⟨fun ⟨hmem, hirr⟩ ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl | rfl | rfl <;> simp [irrational_mixedEvenQuadRoot1Pos hp2,
      irrational_mixedEvenQuadRoot1Neg hp2, irrational_mixedEvenQuadRoot2Pos hp2,
      irrational_mixedEvenQuadRoot2Neg hp2]⟩
  rw [show ({mixedEvenQuadRoot1Pos p₂, mixedEvenQuadRoot1Neg p₂,
    mixedEvenQuadRoot2Pos p₂, mixedEvenQuadRoot2Neg p₂} : Multiset ℝ) =
    {mixedEvenQuadRoot1Pos p₂} + {mixedEvenQuadRoot1Neg p₂} +
      {mixedEvenQuadRoot2Pos p₂} + {mixedEvenQuadRoot2Neg p₂} from rfl] at hmem
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hmem
  rcases hmem with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | (((rfl | rfl) | rfl) | rfl)
  · exact absurd ⟨1, by norm_num⟩ hirr
  · exact absurd ⟨-1, by norm_num⟩ hirr
  · exact absurd ⟨-3, by norm_num⟩ hirr
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Irrational eigenvalues of `poeAddGraph (ZMod 2 × ZMod p₂)` are precisely the four roots of
`(x ^ 2 - (p₂ - 1) * x - 1) * (x ^ 2 - (p₂ - 5) * x - (2 * p₂ - 5)) = 0`
(`POE_GROUP_WISE.tex`, lines 1614–1694). -/
theorem mem_spectrumMultiset_and_irrational_iff_zmod_two_prod_prime {p₂ : ℕ} (hp₂ : p₂.Prime)
    (hp2 : 2 < p₂) [NeZero p₂] [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj] (θ : ℝ) :
    (θ ∈ (poeAddGraph (ZMod 2 × ZMod p₂)).spectrumMultiset ∧ Irrational θ) ↔
      θ = mixedEvenQuadRoot1Pos p₂ ∨ θ = mixedEvenQuadRoot1Neg p₂ ∨
        θ = mixedEvenQuadRoot2Pos p₂ ∨ θ = mixedEvenQuadRoot2Neg p₂ :=
  mem_spectrum_and_irrational_iff_of_spec hp2
    (spectrumMultiset_poeAddGraph_zmod_two_prod_prime hp₂ hp2) θ

/-- Irrational eigenvalues of `poeAddGraph (ZMod (2 * p₂))` (`POE_GROUP_WISE.tex`, lines
1614–1694). -/
theorem mem_spectrumMultiset_and_irrational_iff_zmod_two_mul_prime {p₂ : ℕ} (hp₂ : p₂.Prime)
    (hp2 : 2 < p₂) [NeZero p₂] [DecidableRel (poeAddGraph (ZMod (2 * p₂))).Adj] (θ : ℝ) :
    (θ ∈ (poeAddGraph (ZMod (2 * p₂))).spectrumMultiset ∧ Irrational θ) ↔
      θ = mixedEvenQuadRoot1Pos p₂ ∨ θ = mixedEvenQuadRoot1Neg p₂ ∨
        θ = mixedEvenQuadRoot2Pos p₂ ∨ θ = mixedEvenQuadRoot2Neg p₂ :=
  mem_spectrum_and_irrational_iff_of_spec hp2
    (spectrumMultiset_poeAddGraph_zmod_two_mul_prime hp₂ hp2) θ

/-- Concrete `p₂ = 3` (`ZMod 6`) check: `(p₂ - 3) / 2 = 0` so `-3` does not appear, while
`1`, `-1`, `1 ± √2`, and `-1 ± √2` each occur with multiplicity `1`. -/
theorem zmod_six_spectrum_checks :
    ((poeAddGraph (ZMod 6)).adjMatrix ℝ).charpoly =
        (Polynomial.X ^ 2 - 2 * Polynomial.X - 1) *
          (Polynomial.X ^ 2 + 2 * Polynomial.X - 1) *
          (Polynomial.X - 1) * (Polynomial.X + 1) ∧
      (poeAddGraph (ZMod 6)).spectrumMultiset =
        {(1 : ℝ), -1, 1 + Real.sqrt 2, 1 - Real.sqrt 2,
          -1 + Real.sqrt 2, -1 - Real.sqrt 2} ∧
      (poeAddGraph (ZMod 6)).eigenvalueMultiplicity 1 = 1 ∧
      (poeAddGraph (ZMod 6)).eigenvalueMultiplicity (-1) = 1 ∧
      (poeAddGraph (ZMod 6)).eigenvalueMultiplicity (1 + Real.sqrt 2) = 1 ∧
      (poeAddGraph (ZMod 6)).eigenvalueMultiplicity (-3) = 0 ∧
      (poeAddGraph (ZMod 2 × ZMod 3)).spectrumMultiset =
        (poeAddGraph (ZMod 6)).spectrumMultiset := by
  have hp3 : Nat.Prime 3 := by decide
  have hp2 : 2 < 3 := by decide
  let e6 : poeAddGraph (ZMod (2 * 3)) ≃g poeAddGraph (ZMod 6) :=
    poeAddGraphIsoOfAddEquiv (ZMod.ringEquivCongr (by decide : 2 * 3 = 6)).toAddEquiv
  have hchar := (e6.symm.charpoly_adjMatrix_eq ℝ).trans
    (charpoly_adjMatrix_poeAddGraph_zmod_two_mul_prime hp3 hp2)
  have hspec := (e6.symm.spectrumMultiset_eq).trans
    (spectrumMultiset_poeAddGraph_zmod_two_mul_prime hp3 hp2)
  have hspec_prod := spectrumMultiset_poeAddGraph_zmod_two_prod_prime hp3 hp2
  have h42 : Real.sqrt ((((3 : ℕ) : ℝ) - 1) ^ 2 + 4) = 2 * Real.sqrt 2 := by
    rw [show (((3 : ℕ) : ℝ) - 1) ^ 2 + 4 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hr1 : mixedEvenQuadRoot1Pos 3 = 1 + Real.sqrt 2 := by
    rw [mixedEvenQuadRoot1Pos_def, h42]; ring
  have hr2 : mixedEvenQuadRoot1Neg 3 = 1 - Real.sqrt 2 := by
    rw [mixedEvenQuadRoot1Neg_def, h42]; ring
  have hr3 : mixedEvenQuadRoot2Pos 3 = -1 + Real.sqrt 2 := by
    rw [mixedEvenQuadRoot2Pos_def, h42]; ring
  have hr4 : mixedEvenQuadRoot2Neg 3 = -1 - Real.sqrt 2 := by
    rw [mixedEvenQuadRoot2Neg_def, h42]; ring
  have hchar' : ((poeAddGraph (ZMod 6)).adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - 2 * Polynomial.X - 1) * (Polynomial.X ^ 2 + 2 * Polynomial.X - 1) *
        (Polynomial.X - 1) * (Polynomial.X + 1) := by
    rw [hchar, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, show ((3 : ℕ) : ℝ) - 5 = -2 by norm_num,
      show 2 * ((3 : ℕ) : ℝ) - 5 = 1 by norm_num, show (3 - 1) / 2 = 1 by decide,
      show 3 - 2 = 1 by decide, show (3 - 3) / 2 = 0 by decide, map_neg, Polynomial.C_ofNat,
      Polynomial.C_1]
    ring
  have hspec' : (poeAddGraph (ZMod 6)).spectrumMultiset =
      {(1 : ℝ), -1, 1 + Real.sqrt 2, 1 - Real.sqrt 2, -1 + Real.sqrt 2, -1 - Real.sqrt 2} := by
    rw [hspec, show (3 - 1) / 2 = 1 by decide, show 3 - 2 = 1 by decide,
      show (3 - 3) / 2 = 0 by decide, hr1, hr2, hr3, hr4]
    simp only [Multiset.replicate_one, Multiset.replicate_zero, add_zero, Multiset.singleton_add]
    rfl
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm_eq : ∀ θ : ℝ, (poeAddGraph (ZMod 6)).eigenvalueMultiplicity θ =
      (if θ = 1 then 1 else 0) + (if θ = -1 then 1 else 0) +
      (if θ = 1 + Real.sqrt 2 then 1 else 0) + (if θ = 1 - Real.sqrt 2 then 1 else 0) +
      (if θ = -1 + Real.sqrt 2 then 1 else 0) + (if θ = -1 - Real.sqrt 2 then 1 else 0) :=
    fun θ ↦ by
      rw [eigenvalueMultiplicity_def, hspec', show ({(1 : ℝ), -1, 1 + Real.sqrt 2,
          1 - Real.sqrt 2, -1 + Real.sqrt 2, -1 - Real.sqrt 2} : Multiset ℝ) =
          {1} + {-1} + {1 + Real.sqrt 2} + {1 - Real.sqrt 2} + {-1 + Real.sqrt 2} +
            {-1 - Real.sqrt 2} from rfl]
      simp only [Multiset.count_add, Multiset.count_singleton]
  have hm1 : (poeAddGraph (ZMod 6)).eigenvalueMultiplicity 1 = 1 := by
    rw [hm_eq]
    simp only [↓reduceIte, eq_false (by norm_num : (1 : ℝ) ≠ -1),
      eq_false (by linarith : (1 : ℝ) ≠ 1 + Real.sqrt 2),
      eq_false (by linarith : (1 : ℝ) ≠ 1 - Real.sqrt 2),
      eq_false (by linarith : (1 : ℝ) ≠ -1 + Real.sqrt 2),
      eq_false (by linarith : (1 : ℝ) ≠ -1 - Real.sqrt 2)]
  have hm_neg1 : (poeAddGraph (ZMod 6)).eigenvalueMultiplicity (-1) = 1 := by
    rw [hm_eq]
    simp only [↓reduceIte, eq_false (by norm_num : (-1 : ℝ) ≠ 1),
      eq_false (by linarith : (-1 : ℝ) ≠ 1 + Real.sqrt 2),
      eq_false (by linarith : (-1 : ℝ) ≠ 1 - Real.sqrt 2),
      eq_false (by linarith : (-1 : ℝ) ≠ -1 + Real.sqrt 2),
      eq_false (by linarith : (-1 : ℝ) ≠ -1 - Real.sqrt 2)]
  have hm_r1 : (poeAddGraph (ZMod 6)).eigenvalueMultiplicity (1 + Real.sqrt 2) = 1 := by
    rw [hm_eq]
    simp only [↓reduceIte, eq_false (by linarith : 1 + Real.sqrt 2 ≠ 1),
      eq_false (by linarith : 1 + Real.sqrt 2 ≠ -1),
      eq_false (by linarith : 1 + Real.sqrt 2 ≠ 1 - Real.sqrt 2),
      eq_false (by linarith : 1 + Real.sqrt 2 ≠ -1 + Real.sqrt 2),
      eq_false (by linarith : 1 + Real.sqrt 2 ≠ -1 - Real.sqrt 2)]
  have hm_neg3 : (poeAddGraph (ZMod 6)).eigenvalueMultiplicity (-3) = 0 := by
    rw [hm_eq]
    simp only [↓reduceIte, eq_false (by norm_num : (-3 : ℝ) ≠ 1),
      eq_false (by norm_num : (-3 : ℝ) ≠ -1),
      eq_false (by linarith : (-3 : ℝ) ≠ 1 + Real.sqrt 2),
      eq_false (by linarith : (-3 : ℝ) ≠ 1 - Real.sqrt 2),
      eq_false (by linarith : (-3 : ℝ) ≠ -1 + Real.sqrt 2),
      eq_false (by linarith : (-3 : ℝ) ≠ -1 - Real.sqrt 2)]
  have hspec_prod' : (poeAddGraph (ZMod 2 × ZMod 3)).spectrumMultiset =
      (poeAddGraph (ZMod 6)).spectrumMultiset := by
    rw [hspec_prod, ← hspec]
  exact ⟨hchar', hspec', hm1, hm_neg1, hm_r1, hm_neg3, hspec_prod'⟩

end FullSpectrumTheorems

end Papers.arxiv_2603_19669
