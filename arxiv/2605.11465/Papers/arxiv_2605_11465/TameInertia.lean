module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Sihem Mesnager, Chunming
   Tang, Xuemin Zheng, "Beyond Polynomials: Optimal Locally Recoverable Codes from Good Rational
   Functions", arXiv:2605.11465 (v2), https://arxiv.org/abs/2605.11465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11465.EvalP1
public import Papers.arxiv_2605_11465.FunctionFieldTheory
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Abhyankar
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import TauCeti.FieldTheory.FunctionField.Place.Extension.RamificationGroup
public import TauCeti.FieldTheory.FunctionField.Place.Extension.TameInertia

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Tame Inertia, Abhyankar Ramification LCM, and Quintic Galois Groups

This module formalizes the tame ramification and inertia machinery for `arXiv:2605.11465v2` under
standard Lean axioms:

- **Abhyankar lcm formula** (`maina.tex:966-978`, `1134-1136`): in a tame Galois closure
  `M / K(h)` of `K(X) / K(h)`, the ramification index `e(P)` in `M` equals the least common
  multiple of `e(P' ∣ P)` over all places `P'` of `K(X)` lying over `P`, yielding the bound
  `1 - 1 / e(P) ≤ (∑_{P' ∣ P} (e(P' ∣ P) - 1) f(P' ∣ P)) / 2`.
- **Tame inertia cyclicity and Frobenius conjugation** (`maina.tex:1545-1556`): for a tamely
  ramified place `Q` of `M / F` over a finite constant field `K`, a Frobenius lift `τ ∈ D(Q ∣ P)`
  conjugates every element `γ ∈ I(Q ∣ P)` to `γ ^ |K|`, and `I(Q ∣ P)` is cyclic of order
  `e(Q ∣ P)`.
- **Quintic Galois group `S₅`** (`maina.tex:1544-1548`): for a degree-`5` polynomial `f ∈ K[X]`
  over a finite field `K` with `5 < char K` and `|K| ≡ 2, 3 (mod 5)` whose Galois closure `M` of
  `K(X) / K(f)` has exact constant field `K`, `|Gal(M / K(f))| = 120`.

## Main results

- `Papers.arxiv_2605_11465.ramificationIdxIn_galoisClosure_eq_lcm`
- `Papers.arxiv_2605_11465.one_sub_inv_ramificationIdxIn_le_half_sum`
- `Papers.arxiv_2605_11465.frobenius_conj_inertia_eq_pow_card`
- `Papers.arxiv_2605_11465.exists_inertia_generator_and_frobenius_conj`
- `Papers.arxiv_2605_11465.card_aut_galoisClosure_eq_120_of_quintic_poly`
-/

public section

namespace Papers.arxiv_2605_11465

open scoped Polynomial IntermediateField

section AbhyankarLcm

private lemma ramificationIdx_restrict_bot {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
    (Q : TauCeti.Place k F') :
    TauCeti.Place.ramificationIdx F (Q.restrict k ↥(⊥ : IntermediateField F F')) = 1 := by
  let e : ↥(⊥ : IntermediateField F F') ≃ₐ[F] F := IntermediateField.botEquiv F F'
  have hmap := TauCeti.Place.ramificationIdx_map (e.restrictScalars k) (RingEquiv.refl F)
    (fun x ↦ e.commutes x) (Q.restrict k ↥(⊥ : IntermediateField F F'))
  rw [← hmap, TauCeti.Place.ramificationIdx_self]

private lemma ramificationIdx_restrict_top {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
    (Q : TauCeti.Place k F') :
    TauCeti.Place.ramificationIdx F (Q.restrict k ↥(⊤ : IntermediateField F F')) =
      TauCeti.Place.ramificationIdx F Q := by
  let e : ↥(⊤ : IntermediateField F F') ≃ₐ[F] F' := IntermediateField.topEquiv
  have hmap := TauCeti.Place.ramificationIdx_map (e.restrictScalars k) (RingEquiv.refl F)
    (fun x ↦ e.commutes x) (Q.restrict k ↥(⊤ : IntermediateField F F'))
  have hQeq : TauCeti.Place.map (e.restrictScalars k)
      (Q.restrict k ↥(⊤ : IntermediateField F F')) = Q := by
    apply TauCeti.Place.integers_injective; ext x
    rw [TauCeti.Place.mem_integers_map_iff, TauCeti.Place.mem_integers_restrict_iff]; rfl
  rw [← hmap, hQeq]

private lemma ramificationIdx_restrict_eq_of_eq {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
    (Q : TauCeti.Place k F') {E₁ E₂ : IntermediateField F F'} (hEq : E₁ = E₂) :
    TauCeti.Place.ramificationIdx F (Q.restrict k ↥E₁) =
      TauCeti.Place.ramificationIdx F (Q.restrict k ↥E₂) := by
  subst hEq; rfl

private lemma ramificationIdx_restrict_ne_zero_cast {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    [FiniteDimensional F M] [IsGalois F M]
    (hchar : ¬ ringChar K ∣ Nat.card (M ≃ₐ[F] M))
    (Q : TauCeti.Place K M) (E : IntermediateField F M) :
    (TauCeti.Place.ramificationIdx F (Q.restrict K ↥E) : K) ≠ 0 := by
  have hcharK : CharP K (ringChar K) := ringChar.charP K
  rw [Ne, CharP.cast_eq_zero_iff K (ringChar K)]
  intro hdvd
  have hmul := TauCeti.Place.ramificationIdx_restrict_mul (k₁ := K) (k₂ := K)
    (F₀ := F) (F₁ := ↥E) (F₂ := M) Q
  have hdvdQ : TauCeti.Place.ramificationIdx F (Q.restrict K ↥E) ∣
      TauCeti.Place.ramificationIdx F Q := ⟨_, by rw [hmul, mul_comm]⟩
  have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
    (k := K) (F := F) Q
  rw [← IsGalois.card_aut_eq_finrank F M] at hfund
  have hdvdG : TauCeti.Place.ramificationIdx F Q ∣ Nat.card (M ≃ₐ[F] M) :=
    ⟨{Q' : TauCeti.Place K M | Q'.restrict K F = Q.restrict K F}.ncard *
      TauCeti.Place.relativeDegree K F Q, by rw [← hfund]; ring⟩
  exact hchar ((hdvd.trans hdvdQ).trans hdvdG)

private lemma ramificationIdx_restrict_finset_sup {K F M ι : Type*} [Field K] [Finite K]
    [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    [FiniteDimensional F M] [IsGalois F M]
    (hF : TauCeti.IsFunctionField K F)
    (hchar : ¬ ringChar K ∣ Nat.card (M ≃ₐ[F] M))
    (Q : TauCeti.Place K M) (f : ι → IntermediateField F M) (s : Finset ι) :
    TauCeti.Place.ramificationIdx F (Q.restrict K ↥(s.sup f)) =
      s.lcm (fun i ↦ TauCeti.Place.ramificationIdx F (Q.restrict K ↥(f i))) := by
  classical
  have : Algebra.IsSeparable (Q.restrict K F).ResidueField Q.ResidueField :=
    isSeparable_residueField_of_finite hF Q
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sup_empty, Finset.lcm_empty, ramificationIdx_restrict_bot]
  | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.lcm_insert, ← ih]
      exact TauCeti.Place.ramificationIdx_restrict_sup_of_isGalois Q (f a) (s.sup f)
        (ramificationIdx_restrict_ne_zero_cast hchar Q (f a))

/-- **Abhyankar lcm formula for the Galois closure** (`maina.tex:966-978`, `1134-1136`): when
`char K ∤ |Gal(M / K(h))|`, the ramification index of a place `P` of `K(h)` in the Galois closure
`M` of `K(X) / K(h)` equals the least common multiple of the ramification indices `e(P' ∣ P)` over
all places `P'` of `K(X)` lying above `P`. -/
theorem ramificationIdxIn_galoisClosure_eq_lcm {K M : Type*} [Field K] [Finite K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hchar : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M))
    (P : TauCeti.Place K K⟮h⟯) :
    let fib : Finset (TauCeti.Place K (RatFunc K)) :=
      (TauCeti.Place.finite_setOf_restrict_eq
        (k' := K) (F' := RatFunc K) K K⟮h⟯ P).toFinset
    P.ramificationIdxIn M = fib.lcm (fun P' ↦ TauCeti.Place.ramificationIdx K⟮h⟯ P') := by
  classical
  intro fib
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hM P
  dsimp only at hQ
  rw [TauCeti.Place.ramificationIdxIn_eq_ramificationIdx hQ]
  let E : (M ≃ₐ[K⟮h⟯] M) → IntermediateField K⟮h⟯ M :=
    fun σ ↦ IntermediateField.map σ.toAlgHom ι.fieldRange
  have hsup_top : Finset.univ.sup E = (⊤ : IntermediateField K⟮h⟯ M) := by
    rw [← hnorm, IntermediateField.normalClosure_def'']
    exact le_antisymm (Finset.sup_le fun σ _ ↦ le_iSup E σ)
      (iSup_le fun σ ↦ Finset.le_sup (f := E) (Finset.mem_univ σ))
  have hlcm_univ :
      TauCeti.Place.ramificationIdx K⟮h⟯ Q =
        Finset.univ.lcm (fun σ : M ≃ₐ[K⟮h⟯] M ↦
          TauCeti.Place.ramificationIdx K⟮h⟯ (Q.restrict K ↥(E σ))) := by
    have h1 := ramificationIdx_restrict_finset_sup hF hchar Q E Finset.univ
    have htop_eq := (ramificationIdx_restrict_eq_of_eq Q hsup_top).trans
      (ramificationIdx_restrict_top Q)
    rw [htop_eq] at h1
    exact h1
  let e₀ : RatFunc K ≃ₐ[K⟮h⟯] ↥ι.fieldRange := AlgEquiv.ofInjectiveField ι
  let eσ (σ : M ≃ₐ[K⟮h⟯] M) : RatFunc K ≃ₐ[K⟮h⟯] ↥(E σ) :=
    e₀.trans (IntermediateField.equivMap ι.fieldRange σ.toAlgHom)
  let Pσ (σ : M ≃ₐ[K⟮h⟯] M) : TauCeti.Place K (RatFunc K) :=
    (Q.restrict K ↥(E σ)).map ((eσ σ).symm.restrictScalars K)
  have hPσ_int (σ : M ≃ₐ[K⟮h⟯] M) (x : RatFunc K) :
      x ∈ (Pσ σ).integers ↔ σ (ι x) ∈ Q.integers := by
    change x ∈ ((Q.restrict K ↥(E σ)).map ((eσ σ).symm.restrictScalars K)).integers ↔ _
    rw [TauCeti.Place.mem_integers_map_iff, TauCeti.Place.mem_integers_restrict_iff]
    rfl
  have hPσ_mem (σ : M ≃ₐ[K⟮h⟯] M) : Pσ σ ∈ fib := by
    rw [Set.Finite.mem_toFinset]
    change (Pσ σ).restrict K K⟮h⟯ = P
    rw [TauCeti.Place.restrict_map ((eσ σ).symm.restrictScalars K) AlgEquiv.refl
      (fun y ↦ (eσ σ).symm.commutes y), TauCeti.Place.restrict_restrict, TauCeti.Place.map_refl, hQ]
  have hPσ_ram (σ : M ≃ₐ[K⟮h⟯] M) :
      TauCeti.Place.ramificationIdx K⟮h⟯ (Pσ σ) =
        TauCeti.Place.ramificationIdx K⟮h⟯ (Q.restrict K ↥(E σ)) :=
    TauCeti.Place.ramificationIdx_map ((eσ σ).symm.restrictScalars K) (RingEquiv.refl K⟮h⟯)
      (fun x ↦ (eσ σ).symm.commutes x) (Q.restrict K ↥(E σ))
  have hfib_eq : Finset.univ.image Pσ = fib := by
    ext P'
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩
      exact hPσ_mem σ
    · intro hP'
      have hP'res : P'.restrict K K⟮h⟯ = P := (Set.Finite.mem_toFinset _).mp hP'
      let R : TauCeti.Place K ↥ι.fieldRange := P'.map (e₀.restrictScalars K)
      have hE₀ : TauCeti.IsFunctionField K ↥ι.fieldRange := hF.finite_extension
      obtain ⟨Q', hQ'⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hE₀ hM R
      dsimp only at hQ'
      have hQ'res : Q'.restrict K K⟮h⟯ = Q.restrict K K⟮h⟯ := by
        rw [hQ, ← hP'res, ← TauCeti.Place.restrict_restrict (k₀ := K) (k₁ := K) (k₂ := K)
          (F₀ := K⟮h⟯) (F₁ := ↥ι.fieldRange) (F₂ := M) Q', hQ']
        rw [TauCeti.Place.restrict_map (e₀.restrictScalars K) AlgEquiv.refl
          (fun y ↦ e₀.commutes y), TauCeti.Place.map_refl]
      obtain ⟨σ, hσ⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq hQ'res
      refine ⟨σ, ?_⟩
      apply TauCeti.Place.integers_injective
      ext x
      rw [hPσ_int, ← hσ, TauCeti.Place.mem_integers_smul_iff, AlgEquiv.symm_apply_apply]
      have h1 : e₀ x ∈ (Q'.restrict K ↥ι.fieldRange).integers ↔ e₀ x ∈ R.integers := by rw [hQ']
      rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_map_iff] at h1
      change ι x ∈ Q'.integers ↔ e₀.symm (e₀ x) ∈ P'.integers at h1
      rwa [AlgEquiv.symm_apply_apply] at h1
  rw [hlcm_univ, ← hfib_eq, Finset.lcm_image]
  refine Finset.lcm_congr rfl fun σ _ ↦ ?_
  exact (hPσ_ram σ).symm

/-- **Rational different-bound corollary of Abhyankar's lcm formula** (`maina.tex:966-978`,
`1134-1136`): for any place `P` of `K(h)` in a tame Galois closure `M` of `K(X) / K(h)`,
`1 - 1 / e(P) ≤ (∑_{P' ∣ P} (e(P' ∣ P) - 1) f(P' ∣ P)) / 2`. -/
theorem one_sub_inv_ramificationIdxIn_le_half_sum {K M : Type*} [Field K] [Finite K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hchar : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M))
    (P : TauCeti.Place K K⟮h⟯) :
    let fib : Finset (TauCeti.Place K (RatFunc K)) :=
      (TauCeti.Place.finite_setOf_restrict_eq
        (k' := K) (F' := RatFunc K) K K⟮h⟯ P).toFinset
    (1 - 1 / (P.ramificationIdxIn M : ℚ)) ≤
      (∑ P' ∈ fib,
        (((TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
          TauCeti.Place.relativeDegree K K⟮h⟯ P' : ℕ) : ℚ)) / 2 := by
  intro fib
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have he_pos : 0 < P.ramificationIdxIn M := TauCeti.Place.ramificationIdxIn_pos hM
  have hlcm := ramificationIdxIn_galoisClosure_eq_lcm h hh ι hnorm hchar P
  set t : ℕ := ∑ P' ∈ fib,
    (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) * TauCeti.Place.relativeDegree K K⟮h⟯ P'
  rw [show (∑ P' ∈ fib, (((TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
    TauCeti.Place.relativeDegree K K⟮h⟯ P' : ℕ) : ℚ)) = (t : ℚ) from (Nat.cast_sum _ _).symm]
  rcases Nat.lt_trichotomy t 1 with ht0 | ht1 | ht2
  · have ht0' : t = 0 := by omega
    have hlcm_dvd : P.ramificationIdxIn M ∣ 1 := by
      rw [hlcm]; refine Finset.lcm_dvd fun P' hP' ↦ ?_
      have h0 : (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
          TauCeti.Place.relativeDegree K K⟮h⟯ P' = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hP').trans_eq ht0')
      have hf1 := TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P'
      have he1 := TauCeti.Place.ramificationIdx_pos K⟮h⟯ P'
      rw [show TauCeti.Place.ramificationIdx K⟮h⟯ P' = 1 by
        rcases mul_eq_zero.mp h0 with h1 | h2 <;> omega]
    rw [Nat.eq_one_of_dvd_one hlcm_dvd, ht0']; norm_num
  · have hlcm_dvd : P.ramificationIdxIn M ∣ 2 := by
      rw [hlcm]; refine Finset.lcm_dvd fun P' hP' ↦ ?_
      have h1 : (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
          TauCeti.Place.relativeDegree K K⟮h⟯ P' ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hP').trans_eq ht1
      have hf1 := TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P'
      have he1 := TauCeti.Place.ramificationIdx_pos K⟮h⟯ P'
      have hsub1 : TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1 ≤ 1 := by nlinarith
      rcases (show TauCeti.Place.ramificationIdx K⟮h⟯ P' = 1 ∨
          TauCeti.Place.ramificationIdx K⟮h⟯ P' = 2 by omega) with h' | h'
      · rw [h']; exact one_dvd 2
      · rw [h']
    have he_le2 : (P.ramificationIdxIn M : ℚ) ≤ 2 := by
      exact_mod_cast Nat.le_of_dvd (by decide) hlcm_dvd
    have hinv := one_div_le_one_div_of_le (Nat.cast_pos.mpr he_pos) he_le2
    rw [ht1, Nat.cast_one]; linarith
  · have ht_q : (2 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht2
    have hinv_pos : (0 : ℚ) < 1 / (P.ramificationIdxIn M : ℚ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr he_pos)
    linarith

end AbhyankarLcm

section TameInertiaFrobenius

private lemma charP_residueField_of_ringChar {K M : Type*} [Field K] [Field M] [Algebra K M]
    (Q : TauCeti.Place K M) :
    CharP Q.ResidueField (ringChar K) := by
  have : CharP K (ringChar K) := ringChar.charP K
  exact charP_of_injective_algebraMap (algebraMap K Q.ResidueField).injective (ringChar K)

private lemma prime_ringChar_of_finite {K : Type*} [Field K] [Finite K] :
    Nat.Prime (ringChar K) := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hp_char, _, hp_prime, _⟩ := FiniteField.card' (K := K)
  rwa [ringChar.eq_iff.mpr hp_char]

private lemma tameCharacter_injective_of_not_dvd {K F M : Type*} [Field K] [Finite K]
    [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    [FiniteDimensional F M] [IsGalois F M]
    (hF : TauCeti.IsFunctionField K F)
    (Q : TauCeti.Place K M)
    (htame : ¬ ringChar K ∣ TauCeti.Place.ramificationIdx F Q)
    {π : M} (hπ : Q.ord π = 1) :
    Function.Injective (TauCeti.Place.tameCharacter F Q hπ) := by
  have : Algebra.IsSeparable (Q.restrict K F).ResidueField Q.ResidueField :=
    isSeparable_residueField_of_finite hF Q
  have : Fact (Nat.Prime (ringChar K)) := ⟨prime_ringChar_of_finite (K := K)⟩
  have : CharP Q.ResidueField (ringChar K) := charP_residueField_of_ringChar Q
  have hG1 : TauCeti.Place.ramificationGroup F Q 1 = ⊥ :=
    (TauCeti.Place.ramificationGroup_one_eq_bot_iff_not_dvd_ramificationIdx F Q
      (ringChar K)).mpr htame
  rw [← MonoidHom.ker_eq_bot_iff, TauCeti.Place.ker_tameCharacter F Q hπ, hG1]
  simp

/-- **Frobenius conjugation on tame inertia** (`maina.tex:1545-1556`): for a tamely ramified place
`Q` of a finite Galois extension `M / F` over a finite constant field `K`, any Frobenius lift
`τ ∈ D(Q ∣ P)` conjugates every `γ ∈ I(Q ∣ P)` to `γ ^ |K|`. -/
theorem frobenius_conj_inertia_eq_pow_card {K F M : Type*} [Field K] [Fintype K]
    [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    [FiniteDimensional F M] [IsGalois F M]
    (hF : TauCeti.IsFunctionField K F)
    (Q : TauCeti.Place K M)
    (htame : ¬ ringChar K ∣ TauCeti.Place.ramificationIdx F Q)
    (τ : Q.integers.decompositionSubgroup F)
    (hτ : ∀ z : Q.ResidueField, TauCeti.Place.residueAut F Q τ z = z ^ Fintype.card K)
    (γ : Q.integers.inertiaSubgroup F) :
    τ.1 * (γ.1 : M ≃ₐ[F] M) * τ.1⁻¹ = (γ.1 : M ≃ₐ[F] M) ^ Fintype.card K := by
  obtain ⟨π, hπ⟩ := Q.ord_surjective 1
  have hπ_ne : π ≠ 0 := fun h0 ↦ by rw [h0, TauCeti.Place.ord_zero] at hπ; omega
  have hI0_eq := TauCeti.Place.ramificationGroup_zero F Q
  have hI0_norm := TauCeti.Place.normal_ramificationGroup F Q 0
  let γ₀ : TauCeti.Place.ramificationGroup F Q 0 := ⟨γ.1, hI0_eq.symm ▸ γ.2⟩
  let γ' : TauCeti.Place.ramificationGroup F Q 0 := ⟨τ * γ₀.1 * τ⁻¹, hI0_norm.conj_mem _ γ₀.2 τ⟩
  have hinj := tameCharacter_injective_of_not_dvd hF Q htame hπ
  let π' : M := τ⁻¹.1 π
  have hπ' : Q.ord π' = 1 := by rw [TauCeti.Place.ord_decompositionSubgroup_apply F Q τ⁻¹ π, hπ]
  have hπ'_ne : π' ≠ 0 := (map_ne_zero τ⁻¹.1).mpr hπ_ne
  have hy'_mem : γ₀.1.1 π' * π'⁻¹ ∈ Q.integers := by
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg,
      Q.ord_mul ((map_ne_zero γ₀.1.1).mpr hπ'_ne) (inv_ne_zero hπ'_ne), Q.ord_inv,
      TauCeti.Place.ord_decompositionSubgroup_apply F Q γ₀.1 π', hπ']; omega
  let y' : Q.integers := ⟨γ₀.1.1 π' * π'⁻¹, hy'_mem⟩
  have hτy'_coe : ((τ • y' : Q.integers) : M) = γ'.1.1 π * π⁻¹ := by
    change τ.1 (γ₀.1.1 (τ⁻¹.1 π) * (τ⁻¹.1 π)⁻¹) = (τ.1 * γ₀.1.1 * τ.1⁻¹) π * π⁻¹
    rw [map_mul, map_inv₀, show τ.1 (τ⁻¹.1 π) = π from by change (τ * τ⁻¹).1 π = π; simp]; rfl
  have hχ_eq : TauCeti.Place.tameCharacter F Q hπ γ' =
      TauCeti.Place.tameCharacter F Q hπ (γ₀ ^ Fintype.card K) := by
    apply Units.ext
    rw [TauCeti.Place.coe_tameCharacter_of_eq F Q hπ γ' hτy'_coe,
      ← TauCeti.Place.residueAut_residue F Q τ y', hτ,
      ← TauCeti.Place.coe_tameCharacter_of_eq F Q hπ' γ₀ rfl,
      ← TauCeti.Place.tameCharacter_eq_of_ord_eq_one F Q hπ hπ',
      map_pow, Units.val_pow_eq_pow_val]
  simpa [γ', γ₀] using congrArg (fun x ↦ x.1.1) (hinj hχ_eq)

/-- **Tame inertia generator and Frobenius conjugation** (`maina.tex:1545-1556`): at a tamely
ramified place `Q` of a Galois extension `M / F` lying over a degree-`1` place of `F / K`, there
exist `σ, τ ∈ Gal(M / F)` with `orderOf σ = e(Q ∣ P)` and `τ σ τ⁻¹ = σ ^ |K|`. -/
theorem exists_inertia_generator_and_frobenius_conj {K F M : Type*} [Field K] [Fintype K]
    [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    [FiniteDimensional F M] [IsGalois F M]
    (hF : TauCeti.IsFunctionField K F)
    (Q : TauCeti.Place K M) (hQ : (Q.restrict K F).degree = 1)
    (htame : ¬ ringChar K ∣ TauCeti.Place.ramificationIdx F Q) :
    ∃ σ τ : M ≃ₐ[F] M,
      orderOf σ = TauCeti.Place.ramificationIdx F Q ∧
        τ * σ * τ⁻¹ = σ ^ Fintype.card K := by
  obtain ⟨τ, hτ, -⟩ := exists_frobenius_of_degree_eq_one hF Q hQ
  obtain ⟨π, hπ⟩ := Q.ord_surjective 1
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have : FiniteDimensional K Q.ResidueField := TauCeti.Place.finiteDimensional_residueField Q hM
  have : Finite Q.ResidueField := Module.finite_of_finite (R := K)
  have hcyc : IsCyclic (Q.integers.inertiaSubgroup F) := by
    rw [← TauCeti.Place.ramificationGroup_zero F Q]
    exact isCyclic_of_injective (TauCeti.Place.tameCharacter F Q hπ)
      (tameCharacter_injective_of_not_dvd hF Q htame hπ)
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Q.integers.inertiaSubgroup F)
  refine ⟨(γ.1 : M ≃ₐ[F] M), τ.1, ?_, frobenius_conj_inertia_eq_pow_card hF Q htame τ hτ γ⟩
  rw [Subgroup.orderOf_coe γ.1, Subgroup.orderOf_coe γ,
    orderOf_eq_card_of_forall_mem_zpowers hγ, card_inertiaSubgroup_of_finite hF Q]

end TameInertiaFrobenius

section QuinticS5

/-! ### Finite group theory in `Equiv.Perm (Fin 5)` -/

private lemma perm_pow_apply_pow {α : Type*} (x : Equiv.Perm α) (k m : ℕ) (u : α)
    (h : (x ^ k) u = u) : (x ^ k) ((x ^ m) u) = (x ^ m) u := by
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, h]

private lemma perm_fin5_order_four_of_four_dvd {x : Equiv.Perm (Fin 5)}
    (hdvd : 4 ∣ orderOf x) :
    orderOf x = 4 ∧ Equiv.Perm.sign x = -1 := by
  have hex_not6 : ∃ u : Fin 5, (x ^ 2) u ≠ u ∧ (x ^ 3) u ≠ u := by
    by_contra hall; push Not at hall
    have hx6 : x ^ 6 = 1 := Equiv.ext fun u ↦ by
      by_cases h2u : (x ^ 2) u = u
      · rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul,
          Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h2u]; rfl
      · rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul,
          Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (hall u h2u)]; rfl
    have h46 : 4 ∣ 6 := hdvd.trans (orderOf_dvd_of_pow_eq_one hx6); omega
  obtain ⟨u, hu2, hu3⟩ := hex_not6
  set a₀ := u; set a₁ := x u; set a₂ := (x ^ 2) u; set a₃ := (x ^ 3) u
  have hx0 : x a₀ = a₁ := rfl
  have hx1 : x a₁ = a₂ := by rw [show a₂ = (x ^ 2) u from rfl, pow_two, Equiv.Perm.mul_apply]
  have hx2 : x a₂ = a₃ := by
    rw [show a₃ = (x ^ 3) u from rfl, show (3 : ℕ) = 2 + 1 by decide, pow_succ',
      Equiv.Perm.mul_apply]
  have hne01 : a₀ ≠ a₁ := fun h ↦ hu2 (by rw [← hx1, ← h, hx0, ← h])
  have hne02 : a₀ ≠ a₂ := Ne.symm hu2
  have hne03 : a₀ ≠ a₃ := Ne.symm hu3
  have hne12 : a₁ ≠ a₂ := fun h ↦ hne01 (x.injective (hx0.trans (h.trans hx1.symm)))
  have hne13 : a₁ ≠ a₃ := fun h ↦ hne02 (x.injective (hx0.trans (h.trans hx2.symm)))
  have hne23 : a₂ ≠ a₃ := fun h ↦ hne12 (x.injective (hx1.trans (h.trans hx2.symm)))
  have hu4 : (x ^ 4) u = u := by
    by_contra hu4; set a₄ := (x ^ 4) u
    have hx3 : x a₃ = a₄ := by
      rw [show a₄ = (x ^ 4) u from rfl, show (4 : ℕ) = 3 + 1 by decide, pow_succ',
        Equiv.Perm.mul_apply]
    have hne04 : a₀ ≠ a₄ := Ne.symm hu4
    have hne14 : a₁ ≠ a₄ := fun h ↦ hne03 (x.injective (hx0.trans (h.trans hx3.symm)))
    have hne24 : a₂ ≠ a₄ := fun h ↦ hne13 (x.injective (hx1.trans (h.trans hx3.symm)))
    have hne34 : a₃ ≠ a₄ := fun h ↦ hne23 (x.injective (hx2.trans (h.trans hx3.symm)))
    let s5 : Finset (Fin 5) := {a₀, a₁, a₂, a₃, a₄}
    have hs5_univ : s5 = Finset.univ := Finset.eq_univ_of_card s5 (by
      simp [s5, hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34])
    have hx5u : (x ^ 5) u = u := by
      have hmem : (x ^ 5) u ∈ s5 := by rw [hs5_univ]; exact Finset.mem_univ _
      have hx4 : x a₄ = (x ^ 5) u := by
        rw [show a₄ = (x ^ 4) u from rfl, ← Equiv.Perm.mul_apply, ← pow_succ']
      simp only [s5, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h
      · exact h
      · exact absurd (x.injective (hx4.trans (h.trans hx0.symm))) hne04.symm
      · exact absurd (x.injective (hx4.trans (h.trans hx1.symm))) hne14.symm
      · exact absurd (x.injective (hx4.trans (h.trans hx2.symm))) hne24.symm
      · exact absurd (x.injective (hx4.trans (h.trans hx3.symm))) hne34.symm
    have hx5 : x ^ 5 = 1 := Equiv.ext fun v ↦ by
      have hv : v ∈ s5 := by rw [hs5_univ]; exact Finset.mem_univ _
      simp only [s5, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact hx5u
      · exact perm_pow_apply_pow x 5 1 u hx5u
      · exact perm_pow_apply_pow x 5 2 u hx5u
      · exact perm_pow_apply_pow x 5 3 u hx5u
      · exact perm_pow_apply_pow x 5 4 u hx5u
    have h45 : 4 ∣ 5 := hdvd.trans (orderOf_dvd_of_pow_eq_one hx5); omega
  have hx3 : x a₃ = a₀ := by
    rw [show a₃ = (x ^ 3) u from rfl, ← Equiv.Perm.mul_apply, ← pow_succ', hu4]
  let s4 : Finset (Fin 5) := {a₀, a₁, a₂, a₃}
  have hcard4 : s4.card = 4 := by simp [s4, hne01, hne02, hne03, hne12, hne13, hne23]
  have hs4_closed : ∀ v ∈ s4, x v ∈ s4 := fun v hv ↦ by
    simp only [s4, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hx0)
    · exact Or.inr (Or.inr (Or.inl hx1))
    · exact Or.inr (Or.inr (Or.inr hx2))
    · exact Or.inl hx3
  have hfix_out : ∀ v : Fin 5, v ∉ s4 → x v = v := fun v hv ↦ by
    have hcompl_card : (Finset.univ \ s4).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard4]
    have hxv_not : x v ∉ s4 := fun hxv ↦ by
      have hs4_image : s4.image x = s4 := Finset.eq_of_subset_of_card_le
        (fun w hw ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw; exact hs4_closed y hy)
        (by rw [Finset.card_image_of_injective s4 x.injective])
      rw [← hs4_image, Finset.mem_image] at hxv
      obtain ⟨y, hy, hyx⟩ := hxv; exact hv (x.injective hyx ▸ hy)
    exact Finset.card_le_one.mp hcompl_card.le (x v)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxv_not⟩) v
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  have hx_eq : x = Equiv.swap a₀ a₁ * Equiv.swap a₁ a₂ * Equiv.swap a₂ a₃ := Equiv.ext fun v ↦ by
    by_cases hv : v ∈ s4
    · simp only [s4, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h <;> rw [h]
      · rw [hx0, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hne02 hne03,
          Equiv.swap_apply_of_ne_of_ne hne01 hne02, Equiv.swap_apply_left]
      · rw [hx1, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hne12 hne13, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hne02.symm hne12.symm]
      · rw [hx2, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hne13.symm hne23.symm,
          Equiv.swap_apply_of_ne_of_ne hne03.symm hne13.symm]
      · rw [hx3, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have h0 : v ≠ a₀ := fun h ↦ hv (by simp [s4, h])
      have h1 : v ≠ a₁ := fun h ↦ hv (by simp [s4, h])
      have h2 : v ≠ a₂ := fun h ↦ hv (by simp [s4, h])
      have h3 : v ≠ a₃ := fun h ↦ hv (by simp [s4, h])
      rw [hfix_out v hv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hx4 : x ^ 4 = 1 := Equiv.ext fun v ↦ by
    by_cases hv : v ∈ s4
    · simp only [s4, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hu4
      · exact perm_pow_apply_pow x 4 1 u hu4
      · exact perm_pow_apply_pow x 4 2 u hu4
      · exact perm_pow_apply_pow x 4 3 u hu4
    · exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (hfix_out v hv) 4
  refine ⟨Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hx4) hdvd, ?_⟩
  rw [hx_eq, map_mul, map_mul, Equiv.Perm.sign_swap hne01, Equiv.Perm.sign_swap hne12,
    Equiv.Perm.sign_swap hne23]
  decide

private lemma alternatingGroup_le_of_index_le_three (H : Subgroup (Equiv.Perm (Fin 5)))
    (hidx_pos : 0 < H.index) (hidx_le : H.index ≤ 3) :
    alternatingGroup (Fin 5) ≤ H := by
  classical
  let φ : Equiv.Perm (Fin 5) →* Equiv.Perm (Equiv.Perm (Fin 5) ⧸ H) :=
    MulAction.toPermHom (Equiv.Perm (Fin 5)) (Equiv.Perm (Fin 5) ⧸ H)
  have hker_le : φ.ker ≤ H := by
    intro g hg
    have hact : g • (QuotientGroup.mk 1 : Equiv.Perm (Fin 5) ⧸ H) = QuotientGroup.mk 1 :=
      DFunLike.congr_fun hg (QuotientGroup.mk 1)
    change QuotientGroup.mk (g * 1) = (QuotientGroup.mk 1 : Equiv.Perm (Fin 5) ⧸ H) at hact
    rw [mul_one, QuotientGroup.eq, mul_one] at hact
    exact H.inv_mem_iff.mp hact
  have hcard_perm : Nat.card (Equiv.Perm (Equiv.Perm (Fin 5) ⧸ H)) ≤ 6 := by
    have : Fintype (Equiv.Perm (Fin 5) ⧸ H) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    have hc : Fintype.card (Equiv.Perm (Fin 5) ⧸ H) = H.index := (Nat.card_eq_fintype_card).symm
    rw [hc]; interval_cases H.index <;> decide
  have hker_idx_le : φ.ker.index ≤ 6 := by
    have hqe := QuotientGroup.quotientKerEquivRange φ
    have hcard_q : φ.ker.index = Nat.card φ.range := Nat.card_congr hqe.toEquiv
    rw [hcard_q]
    exact (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card φ.range)).trans hcard_perm
  have hker_card_ge : 20 ≤ Nat.card φ.ker := by
    have hmul := Subgroup.card_mul_index φ.ker
    have h120 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    rw [h120] at hmul; nlinarith
  have hnt : Nontrivial φ.ker := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact (Equiv.Perm.alternatingGroup_le_of_normal (by simp) hnt).trans hker_le

private lemma conj_pow_iter {G : Type*} [Group G] {σ τ : G} {a : ℕ} (ha : τ * σ * τ⁻¹ = σ ^ a)
    (k : ℕ) : τ ^ k * σ * (τ ^ k)⁻¹ = σ ^ (a ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        τ ^ (k + 1) * σ * (τ ^ (k + 1))⁻¹
            = τ * (τ ^ k * σ * (τ ^ k)⁻¹) * τ⁻¹ := by rw [pow_succ', mul_inv_rev]; group
        _ = τ * σ ^ a ^ k * τ⁻¹ := by rw [ih]
        _ = (τ * σ * τ⁻¹) ^ a ^ k := by rw [conj_pow]
        _ = (σ ^ a) ^ a ^ k := by rw [ha]
        _ = σ ^ (a ^ (k + 1)) := by rw [← pow_mul, pow_succ']

private lemma perm_fin5_subgroup_card_20_or_120 (H : Subgroup (Equiv.Perm (Fin 5)))
    {σ τ : Equiv.Perm (Fin 5)} (hσ : σ ∈ H) (hτ : τ ∈ H)
    (hordσ : orderOf σ = 5) (hconj : τ * σ * τ⁻¹ = σ ^ 2 ∨ τ * σ * τ⁻¹ = σ ^ 3) :
    (Nat.card H = 20 ∨ Nat.card H = 120) ∧ orderOf τ = 4 ∧ Equiv.Perm.sign τ = -1 := by
  have h120 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have h4dvd : 4 ∣ orderOf τ := by
    have step : ∀ (a : ℕ), a = 2 ∨ a = 3 → τ * σ * τ⁻¹ = σ ^ a → 4 ∣ orderOf τ := by
      intro a ha hta
      have hcomm := conj_pow_iter hta (orderOf τ)
      rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hcomm
      have ha_pos : 1 ≤ a ^ orderOf τ := Nat.one_le_pow _ _ (by omega)
      have hpow1 : σ ^ (a ^ orderOf τ - 1) = 1 := by
        have hmul : σ ^ (a ^ orderOf τ - 1) * σ = σ := by
          rw [← pow_succ, Nat.sub_add_cancel ha_pos, ← hcomm]
        exact mul_right_cancel (hmul.trans (one_mul σ).symm)
      have hdvd5 : 5 ∣ a ^ orderOf τ - 1 := by
        have h := orderOf_dvd_of_pow_eq_one hpow1; rwa [hordσ] at h
      have hmod : a ^ orderOf τ % 5 = 1 := by omega
      have ha4 : a ^ 4 % 5 = 1 := by rcases ha with rfl | rfl <;> decide
      have hdiv := Nat.div_add_mod (orderOf τ) 4
      rw [← hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, ha4, one_pow,
        Nat.one_mod, one_mul, Nat.mod_mod] at hmod
      have hr : orderOf τ % 4 < 4 := Nat.mod_lt _ (by decide)
      have hrem0 : orderOf τ % 4 = 0 := by
        rcases ha with rfl | rfl <;> interval_cases (orderOf τ % 4) <;> simp at hmod ⊢
      exact Nat.dvd_of_mod_eq_zero hrem0
    rcases hconj with h2 | h3
    · exact step 2 (Or.inl rfl) h2
    · exact step 3 (Or.inr rfl) h3
  obtain ⟨hordτ, hsignτ⟩ := perm_fin5_order_four_of_four_dvd h4dvd
  have h5dvdH : 5 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (⟨σ, hσ⟩ : H); rwa [← Subgroup.orderOf_coe, hordσ] at h
  have h4dvdH : 4 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (⟨τ, hτ⟩ : H); rwa [← Subgroup.orderOf_coe, hordτ] at h
  have h20dvdH : 20 ∣ Nat.card H :=
    (show Nat.Coprime 4 5 by decide).mul_dvd_of_dvd_of_dvd h4dvdH h5dvdH
  have hHdvd120 : Nat.card H ∣ 120 := h120 ▸ Subgroup.card_subgroup_dvd_card H
  have hcard_alt : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 5))
    rw [h120, alternatingGroup.index_eq_two] at hmul; omega
  have hne60 : Nat.card H ≠ 60 := fun h60 ↦ by
    have hidx : H.index = 2 := by
      have hmul := Subgroup.card_mul_index H; rw [h60, h120] at hmul; omega
    have hle := alternatingGroup_le_of_index_le_three H (by omega) (by omega)
    have hτA : τ ∈ alternatingGroup (Fin 5) :=
      (Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_alt, h60])) ▸ hτ
    rw [Equiv.Perm.mem_alternatingGroup, hsignτ] at hτA; exact absurd hτA (by decide)
  have hne40 : Nat.card H ≠ 40 := fun h40 ↦ by
    have hidx : H.index = 3 := by
      have hmul := Subgroup.card_mul_index H; rw [h40, h120] at hmul; omega
    have hle := alternatingGroup_le_of_index_le_three H (by omega) (by omega)
    have hdvd40 : 60 ∣ 40 := by rw [← hcard_alt, ← h40]; exact Subgroup.card_dvd_of_le hle
    omega
  refine ⟨?_, hordτ, hsignτ⟩
  obtain ⟨k, hk⟩ := h20dvdH
  have hk_dvd : k ∣ 6 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 20)).mp (by
    simpa [hk] using hHdvd120)
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk; exact absurd hk Nat.card_pos.ne'
  have hk_le : k ≤ 6 := Nat.le_of_dvd (by decide) hk_dvd
  interval_cases k
  · exact Or.inl (by omega)
  · exact absurd (by omega : Nat.card H = 40) hne40
  · exact absurd (by omega : Nat.card H = 60) hne60
  · exact absurd hk_dvd (by decide)
  · exact absurd hk_dvd (by decide)
  · exact Or.inr (by omega)

private lemma perm_fin5_odd_order_four_of_card_20 (H : Subgroup (Equiv.Perm (Fin 5)))
    {σ τ : Equiv.Perm (Fin 5)} (hσ : σ ∈ H) (hτ : τ ∈ H)
    (hordσ : orderOf σ = 5) (hordτ : orderOf τ = 4) (hsignτ : Equiv.Perm.sign τ = -1)
    (hconj : τ * σ * τ⁻¹ = σ ^ 2 ∨ τ * σ * τ⁻¹ = σ ^ 3) (h20 : Nat.card H = 20)
    {g : Equiv.Perm (Fin 5)} (hg : g ∈ H) (hsigng : Equiv.Perm.sign g = -1) :
    orderOf g = 4 := by
  have hσ5 : σ ^ 5 = 1 := by simpa [hordσ] using pow_orderOf_eq_one σ
  have hτ4 : τ ^ 4 = 1 := by simpa [hordτ] using pow_orderOf_eq_one τ
  let S : Finset (Equiv.Perm (Fin 5)) :=
    (Finset.univ : Finset (Fin 5 × Fin 4)).image fun p ↦ σ ^ p.1.1 * τ ^ p.2.1
  have hS_inj : Function.Injective (fun p : Fin 5 × Fin 4 ↦ σ ^ p.1.1 * τ ^ p.2.1) := by
    intro p q hpq; dsimp only at hpq
    have hdisj : Subgroup.zpowers σ ⊓ Subgroup.zpowers τ = ⊥ := by
      rw [eq_bot_iff]; intro y hy; rw [Subgroup.mem_inf] at hy
      have h1 : orderOf y ∣ 5 := by
        have h := orderOf_dvd_natCard (⟨y, hy.1⟩ : Subgroup.zpowers σ)
        rwa [← Subgroup.orderOf_coe, Nat.card_zpowers, hordσ] at h
      have h2 : orderOf y ∣ 4 := by
        have h := orderOf_dvd_natCard (⟨y, hy.2⟩ : Subgroup.zpowers τ)
        rwa [← Subgroup.orderOf_coe, Nat.card_zpowers, hordτ] at h
      exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (Nat.dvd_gcd h2 h1)))
    have hmem_inf : (σ ^ q.1.1)⁻¹ * σ ^ p.1.1 ∈ Subgroup.zpowers σ ⊓ Subgroup.zpowers τ := by
      refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) _), ?_⟩
      have heq : (σ ^ q.1.1)⁻¹ * σ ^ p.1.1 = τ ^ q.2.1 * (τ ^ p.2.1)⁻¹ := by
        calc
          (σ ^ q.1.1)⁻¹ * σ ^ p.1.1
              = (σ ^ q.1.1)⁻¹ * (σ ^ p.1.1 * τ ^ p.2.1) * (τ ^ p.2.1)⁻¹ := by group
          _ = (σ ^ q.1.1)⁻¹ * (σ ^ q.1.1 * τ ^ q.2.1) * (τ ^ p.2.1)⁻¹ := by rw [hpq]
          _ = τ ^ q.2.1 * (τ ^ p.2.1)⁻¹ := by group
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers τ) _)
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers τ) _))
    rw [hdisj, Subgroup.mem_bot] at hmem_inf
    have hσeq : σ ^ p.1.1 = σ ^ q.1.1 := (eq_of_inv_mul_eq_one hmem_inf).symm
    have hτeq : τ ^ p.2.1 = τ ^ q.2.1 := by
      simpa [hσeq] using congrArg ((σ ^ q.1.1)⁻¹ * ·) hpq
    exact Prod.ext
      (Fin.ext (by
        have h := pow_inj_mod.mp hσeq
        rwa [hordσ, Nat.mod_eq_of_lt p.1.2, Nat.mod_eq_of_lt q.1.2] at h))
      (Fin.ext (by
        have h := pow_inj_mod.mp hτeq
        rwa [hordτ, Nat.mod_eq_of_lt p.2.2, Nat.mod_eq_of_lt q.2.2] at h))
  have hS_card : S.card = 20 := by
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have : Fintype H := Fintype.ofFinite H
  have hH_fin : (Finset.univ.image (H.subtype : H → Equiv.Perm (Fin 5))) = S := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨⟨_, H.mul_mem (H.pow_mem hσ _) (H.pow_mem hτ _)⟩,
        Finset.mem_univ _, rfl⟩
    · rw [Finset.card_image_of_injective _ H.subtype_injective, Finset.card_univ,
        ← Nat.card_eq_fintype_card, h20, hS_card]
  have hg_mem : g ∈ S := by
    rw [← hH_fin]; exact Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hg_mem
  have hsignσ : Equiv.Perm.sign σ = 1 := by
    have h5 : (Equiv.Perm.sign σ) ^ 5 = 1 := by rw [← map_pow, hσ5, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · exact h1
    · rw [hm1] at h5; exact absurd h5 (by decide)
  rw [map_mul, map_pow, map_pow, hsignσ, hsignτ, one_pow, one_mul] at hsigng
  have hj_odd : j.1 = 1 ∨ j.1 = 3 := by
    have hj4 : j.1 < 4 := j.2
    interval_cases j.1
    · simp at hsigng
    · exact Or.inl rfl
    · simp at hsigng
    · exact Or.inr rfl
  have hconj_pow : ∀ (a : ℕ), τ * σ * τ⁻¹ = σ ^ a → ∀ (m k : ℕ),
      τ ^ k * σ ^ m = σ ^ (m * a ^ k) * τ ^ k := by
    intro a ha m k
    have hm : τ ^ k * σ ^ m * (τ ^ k)⁻¹ = σ ^ (m * a ^ k) := by
      calc
        τ ^ k * σ ^ m * (τ ^ k)⁻¹ = (τ ^ k * σ * (τ ^ k)⁻¹) ^ m := by rw [conj_pow]
        _ = (σ ^ a ^ k) ^ m := by rw [conj_pow_iter ha k]
        _ = σ ^ (m * a ^ k) := by rw [← pow_mul, mul_comm]
    calc
      τ ^ k * σ ^ m = (τ ^ k * σ ^ m * (τ ^ k)⁻¹) * τ ^ k := by group
      _ = σ ^ (m * a ^ k) * τ ^ k := by rw [hm]
  have hord4 : ∀ (a : ℕ), a = 2 ∨ a = 3 → τ * σ * τ⁻¹ = σ ^ a →
      orderOf (σ ^ i.1 * τ ^ j.1) = 4 := by
    intro a ha hta
    have hsq : (σ ^ i.1 * τ ^ j.1) ^ 2 = σ ^ (i.1 + i.1 * a ^ j.1) * τ ^ 2 := by
      have hτ2j : τ ^ (2 * j.1) = τ ^ 2 := by
        rcases hj_odd with hj1 | hj3
        · rw [hj1]
        · rw [hj3, show 2 * 3 = 4 + 2 by decide, pow_add, hτ4, one_mul]
      calc
        (σ ^ i.1 * τ ^ j.1) ^ 2 = σ ^ i.1 * (τ ^ j.1 * σ ^ i.1) * τ ^ j.1 := by
          rw [pow_two]; group
        _ = σ ^ i.1 * (σ ^ (i.1 * a ^ j.1) * τ ^ j.1) * τ ^ j.1 := by rw [hconj_pow a hta i.1 j.1]
        _ = σ ^ (i.1 + i.1 * a ^ j.1) * τ ^ (2 * j.1) := by
          rw [← mul_assoc, ← pow_add, mul_assoc, ← pow_add, ← two_mul]
        _ = σ ^ (i.1 + i.1 * a ^ j.1) * τ ^ 2 := by rw [hτ2j]
    have hsq_ne : (σ ^ i.1 * τ ^ j.1) ^ 2 ≠ 1 := fun h1 ↦ by
      rw [h1] at hsq
      have hτ2 : τ ^ 2 = (σ ^ (i.1 + i.1 * a ^ j.1))⁻¹ := eq_inv_of_mul_eq_one_right hsq.symm
      have hτ2_pow5 : (τ ^ 2) ^ 5 = 1 := by
        rw [hτ2, inv_pow, ← pow_mul, mul_comm, pow_mul, hσ5, one_pow, inv_one]
      have hτ2_eq : τ ^ 2 = 1 := by
        have h10 : (τ ^ 2) ^ 5 = τ ^ 2 := by
          rw [← pow_mul, show 2 * 5 = 4 * 2 + 2 by decide, pow_add, pow_mul, hτ4, one_pow, one_mul]
        rw [← h10, hτ2_pow5]
      have hdvd2 : 4 ∣ 2 := by have h := orderOf_dvd_of_pow_eq_one hτ2_eq; rwa [hordτ] at h
      omega
    have hpow4 : (σ ^ i.1 * τ ^ j.1) ^ 4 = 1 := by
      calc
        (σ ^ i.1 * τ ^ j.1) ^ 4 = ((σ ^ i.1 * τ ^ j.1) ^ 2) ^ 2 := by rw [← pow_mul]
        _ = (σ ^ (i.1 + i.1 * a ^ j.1) * τ ^ 2) ^ 2 := by rw [hsq]
        _ = σ ^ (i.1 + i.1 * a ^ j.1) * (τ ^ 2 * σ ^ (i.1 + i.1 * a ^ j.1)) * τ ^ 2 := by
          rw [pow_two]; group
        _ = σ ^ ((i.1 + i.1 * a ^ j.1) * (1 + a ^ 2)) * τ ^ 4 := by
          rw [hconj_pow a hta _ 2, ← mul_assoc, ← pow_add, mul_assoc, ← pow_add,
            show (2 : ℕ) + 2 = 4 from rfl,
            show i.1 + i.1 * a ^ j.1 + (i.1 + i.1 * a ^ j.1) * a ^ 2 =
              (i.1 + i.1 * a ^ j.1) * (1 + a ^ 2) by ring]
        _ = 1 := by
          have h5a : 5 ∣ 1 + a ^ 2 := by rcases ha with rfl | rfl <;> decide
          obtain ⟨c, hc⟩ := dvd_mul_of_dvd_right h5a (i.1 + i.1 * a ^ j.1)
          rw [hc, pow_mul, hσ5, one_pow, hτ4, mul_one]
    have hdvd4 : orderOf (σ ^ i.1 * τ ^ j.1) ∣ 4 := orderOf_dvd_of_pow_eq_one hpow4
    set d := orderOf (σ ^ i.1 * τ ^ j.1) with hd_def
    have hpos : 0 < d := orderOf_pos _
    have hle4 : d ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hcases with hd | hd | hd | hd
    · exact absurd (by rw [orderOf_eq_one_iff.mp (hd_def.symm.trans hd), one_pow]) hsq_ne
    · exact absurd (by rw [← hd, hd_def, pow_orderOf_eq_one]) hsq_ne
    · rw [hd] at hdvd4; exact absurd hdvd4 (by decide)
    · exact hd
  rcases hconj with h2 | h3
  · exact hord4 2 (Or.inl rfl) h2
  · exact hord4 3 (Or.inr rfl) h3

private def permCongrHom {α β : Type*} (e : α ≃ β) : Equiv.Perm α →* Equiv.Perm β where
  toFun := e.permCongr
  map_one' := Equiv.ext fun y ↦ by simp [Equiv.permCongr_apply]
  map_mul' := e.permCongr_mul

private noncomputable def equivFieldRange {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (ω : E →ₐ[F] L) : E ≃ₐ[F] ↥ω.fieldRange :=
  AlgEquiv.ofInjectiveField ω

/-! ### Quintic Galois group `S₅` proof -/

private lemma card_fixingSubgroup_inertiaField {K F M : Type*} [Field K] [Finite K] [Field F]
    [Field M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    [FiniteDimensional F M] [IsGalois F M]
    (hF : TauCeti.IsFunctionField K F) (Q : TauCeti.Place K M) :
    Nat.card (TauCeti.Place.inertiaField F Q).fixingSubgroup =
      (Q.restrict K F).ramificationIdxIn M := by
  let f : Q.integers.inertiaSubgroup F →
      Subgroup.map (Q.integers.decompositionSubgroup F).subtype (Q.integers.inertiaSubgroup F) :=
    fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) hab)),
      fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  rw [TauCeti.Place.fixingSubgroup_inertiaField, ← Nat.card_congr (Equiv.ofBijective f hf_bij),
    card_inertiaSubgroup_of_finite hF Q,
    TauCeti.Place.ramificationIdxIn_eq_ramificationIdx (P := Q.restrict K F) rfl]

private lemma quintic_exists_simple_ramified_place {K M : Type*} [Field K] [Finite K] [Field M]
    (hchar5 : 5 < ringChar K)
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) (hratDeg5 : ratDeg h = 5)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hcharG : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M))
    (hinf_ram : TauCeti.Place.ramificationIdx K⟮h⟯ (TauCeti.Place.infty K) = 5)
    (hfibInf_eq : (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ (placeAdjoin h hh none)).toFinset =
      {TauCeti.Place.infty K})
    {P : TauCeti.Place K K⟮h⟯} (h4dvdP : 4 ∣ P.ramificationIdxIn M) :
    ∃ (P₁ : TauCeti.Place K K⟮h⟯) (P₁' : TauCeti.Place K (RatFunc K)),
      P₁'.restrict K K⟮h⟯ = P₁ ∧
        TauCeti.Place.ramificationIdx K⟮h⟯ P₁' = 2 ∧
        TauCeti.Place.relativeDegree K K⟮h⟯ P₁' = 1 ∧
        ∀ P' : TauCeti.Place K (RatFunc K),
          P'.restrict K K⟮h⟯ = P₁ → P' ≠ P₁' → TauCeti.Place.ramificationIdx K⟮h⟯ P' = 1 := by
  classical
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hRF : TauCeti.IsFunctionField K (RatFunc K) := hF.finite_extension
  have hexF : IsIntegrallyClosedIn K K⟮h⟯ :=
    TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one (placeAdjoin h hh none)
      (placeAdjoin_degree h hh none)
  let pInf : TauCeti.Place K K⟮h⟯ := placeAdjoin h hh none
  let tdc (R : TauCeti.Place K K⟮h⟯) : ℕ :=
    ∑ P' ∈ (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ R).toFinset,
      (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) * TauCeti.Place.relativeDegree K K⟮h⟯ P'
  have htdc_inf : tdc pInf = 4 := by
    dsimp only [tdc, pInf]
    rw [hfibInf_eq, Finset.sum_singleton, hinf_ram]
    have hfund := sum_ramificationIdx_mul_relativeDegree_eq_ratDeg h hh (placeAdjoin h hh none)
      (fun P' ↦ (TauCeti.Place.finite_setOf_restrict_eq
        (k' := K) (F' := RatFunc K) K K⟮h⟯ (placeAdjoin h hh none)).mem_toFinset)
    rw [hfibInf_eq, Finset.sum_singleton, hinf_ram, hratDeg5] at hfund; omega
  have hdeg_tame_rf :
      TauCeti.Divisor.degree (TauCeti.Divisor.tameDifferent K (RatFunc K) hF) = 8 := by
    have htame_rf : ∀ P' : TauCeti.Place K (RatFunc K), TauCeti.Place.IsTame K K⟮h⟯ P' := by
      intro P'; have : CharP K (ringChar K) := ringChar.charP K
      rw [TauCeti.Place.isTame_iff_not_dvd_ramificationIdx K K⟮h⟯ P' hF (ringChar K)]
      intro hdvd
      have hfund := sum_ramificationIdx_mul_relativeDegree_eq_ratDeg h hh (P'.restrict K K⟮h⟯)
        (fun Q' ↦ (TauCeti.Place.finite_setOf_restrict_eq
          (k' := K) (F' := RatFunc K) K K⟮h⟯ (P'.restrict K K⟮h⟯)).mem_toFinset)
      have hmem : P' ∈ (TauCeti.Place.finite_setOf_restrict_eq
          (k' := K) (F' := RatFunc K) K K⟮h⟯ (P'.restrict K K⟮h⟯)).toFinset :=
        (TauCeti.Place.finite_setOf_restrict_eq
          (k' := K) (F' := RatFunc K) K K⟮h⟯ (P'.restrict K K⟮h⟯)).mem_toFinset.mpr rfl
      have h1 := Finset.single_le_sum (f := fun Q' ↦
        TauCeti.Place.ramificationIdx K⟮h⟯ Q' * TauCeti.Place.relativeDegree K K⟮h⟯ Q')
        (fun _ _ ↦ Nat.zero_le _) hmem
      have hf1 := TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P'
      have hle_p := Nat.le_of_dvd (TauCeti.Place.ramificationIdx_pos K⟮h⟯ P') hdvd
      rw [hratDeg5] at hfund; nlinarith
    have hexRF : IsIntegrallyClosedIn K (RatFunc K) := inferInstance
    have hhur := (hurwitz_tame_eq_iff_of_same_constants hF hRF hexF hexRF).mpr htame_rf
    rw [finrank_adjoin_eq_ratDeg, hratDeg5, genus_adjoin_eq_zero h hh,
      TauCeti.genus_ratFunc] at hhur; omega
  have hsum_tdc (s : Finset (TauCeti.Place K K⟮h⟯))
      (hs : ∀ P' ∈ (TauCeti.Divisor.tameDifferent K (RatFunc K) hF).support,
        P'.restrict K K⟮h⟯ ∈ s) :
      ∑ R ∈ s, (tdc R : ℤ) * R.degree = 8 := by
    let fib : TauCeti.Place K K⟮h⟯ → Finset (TauCeti.Place K (RatFunc K)) := fun R ↦
      (TauCeti.Place.finite_setOf_restrict_eq (k' := K) (F' := RatFunc K) K K⟮h⟯ R).toFinset
    have hmem (R : TauCeti.Place K K⟮h⟯) (P' : TauCeti.Place K (RatFunc K)) :
        P' ∈ fib R ↔ P'.restrict K K⟮h⟯ = R :=
      (TauCeti.Place.finite_setOf_restrict_eq (k' := K) (F' := RatFunc K) K K⟮h⟯ R).mem_toFinset
    have hdisj : (s : Set (TauCeti.Place K K⟮h⟯)).PairwiseDisjoint fib := by
      intro R₁ _ R₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro P' h1 h2; exact hne (((hmem R₁ P').mp h1).symm.trans ((hmem R₂ P').mp h2))
    have hterm (R : TauCeti.Place K K⟮h⟯) :
        (tdc R : ℤ) * R.degree =
          ∑ P' ∈ fib R, ((TauCeti.Place.ramificationIdx K⟮h⟯ P' : ℤ) - 1) * P'.degree := by
      dsimp only [tdc]; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun P' hP' ↦ ?_
      have hpos := TauCeti.Place.ramificationIdx_pos K⟮h⟯ P'
      have hdeg : (P'.degree : ℤ) = (TauCeti.Place.relativeDegree K K⟮h⟯ P' : ℤ) * R.degree := by
        have hm := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K K⟮h⟯ P'
        rw [(hmem R P').mp hP', mul_comm] at hm; exact_mod_cast hm
      rw [Int.ofNat_sub hpos, Nat.cast_one, hdeg]; ring
    rw [← hdeg_tame_rf, TauCeti.Divisor.degree_eq_sum_support]
    have hco (P' : TauCeti.Place K (RatFunc K)) :
        (TauCeti.Divisor.tameDifferent K (RatFunc K) hF) P' =
          (TauCeti.Place.ramificationIdx K⟮h⟯ P' : ℤ) - 1 :=
      TauCeti.Divisor.coeff_tameDifferent K (RatFunc K) hF P'
    rw [Finset.sum_congr rfl fun P' _ ↦ congrArg (· * (P'.degree : ℤ)) (hco P'),
      Finset.sum_congr rfl fun R _ ↦ hterm R, ← Finset.sum_biUnion hdisj]
    symm
    refine Finset.sum_subset (fun P' hP' ↦ ?_) (fun P' _ hP' ↦ ?_)
    · exact Finset.mem_biUnion.mpr ⟨P'.restrict K K⟮h⟯, hs P' hP', (hmem _ _).mpr rfl⟩
    · have h0 : (TauCeti.Divisor.tameDifferent K (RatFunc K) hF) P' = 0 :=
        Finsupp.notMem_support_iff.mp hP'
      rw [hco P'] at h0; rw [h0, zero_mul]
  let fibP : Finset (TauCeti.Place K (RatFunc K)) :=
    (TauCeti.Place.finite_setOf_restrict_eq (k' := K) (F' := RatFunc K) K K⟮h⟯ P).toFinset
  have hfibP_mem : ∀ P' : TauCeti.Place K (RatFunc K), P' ∈ fibP ↔ P'.restrict K K⟮h⟯ = P :=
    fun P' ↦ (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ P).mem_toFinset
  have hfundP := sum_ramificationIdx_mul_relativeDegree_eq_ratDeg h hh P hfibP_mem
  rw [hratDeg5] at hfundP
  have hex4 : ∃ P₀ ∈ fibP, TauCeti.Place.ramificationIdx K⟮h⟯ P₀ = 4 := by
    by_contra hno4; push Not at hno4
    have hdvd30 : P.ramificationIdxIn M ∣ 30 := by
      rw [ramificationIdxIn_galoisClosure_eq_lcm h hh ι hnorm hcharG P]
      refine Finset.lcm_dvd fun P' hP' ↦ ?_
      have h1 := TauCeti.Place.ramificationIdx_pos K⟮h⟯ P'
      have hf1 := TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P'
      have hle5 : TauCeti.Place.ramificationIdx K⟮h⟯ P' ≤ 5 := by
        have := Finset.single_le_sum (f := fun Q' ↦
          TauCeti.Place.ramificationIdx K⟮h⟯ Q' * TauCeti.Place.relativeDegree K K⟮h⟯ Q')
          (fun _ _ ↦ Nat.zero_le _) hP'
        nlinarith
      have hne4 := hno4 P' hP'
      interval_cases he : TauCeti.Place.ramificationIdx K⟮h⟯ P'
      · decide
      · decide
      · decide
      · exact absurd rfl hne4
      · decide
    have h430 : 4 ∣ 30 := h4dvdP.trans hdvd30; omega
  obtain ⟨P₀, hP₀_mem, hP₀_ram⟩ := hex4
  have htdcP : tdc P = 3 := by
    dsimp only [tdc]; change ∑ P' ∈ fibP, _ = 3
    have hsum_er := Finset.add_sum_erase fibP (fun P' ↦
      TauCeti.Place.ramificationIdx K⟮h⟯ P' * TauCeti.Place.relativeDegree K K⟮h⟯ P') hP₀_mem
    rw [hfundP, hP₀_ram] at hsum_er
    have hf0_ge := TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P₀
    have hf0_le : 4 * TauCeti.Place.relativeDegree K K⟮h⟯ P₀ ≤ 5 := by omega
    have hf0_eq : TauCeti.Place.relativeDegree K K⟮h⟯ P₀ = 1 := by omega
    have hrest_sum : ∑ P' ∈ fibP.erase P₀,
        TauCeti.Place.ramificationIdx K⟮h⟯ P' * TauCeti.Place.relativeDegree K K⟮h⟯ P' = 1 := by
      omega
    have hrest_tdc : ∑ P' ∈ fibP.erase P₀, (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
        TauCeti.Place.relativeDegree K K⟮h⟯ P' = 0 := Finset.sum_eq_zero fun P' hP' ↦ by
      have hle1 : TauCeti.Place.ramificationIdx K⟮h⟯ P' *
          TauCeti.Place.relativeDegree K K⟮h⟯ P' ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hP').trans_eq hrest_sum
      have he1 := TauCeti.Place.ramificationIdx_pos K⟮h⟯ P'
      have hf1 := TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P'
      have he_eq1 : TauCeti.Place.ramificationIdx K⟮h⟯ P' = 1 := by nlinarith
      simp [he_eq1]
    rw [← Finset.add_sum_erase _ _ hP₀_mem, hrest_tdc, add_zero, hP₀_ram, hf0_eq]
  have hP_ne_inf : P ≠ pInf := fun hEq ↦ by rw [hEq, htdc_inf] at htdcP; omega
  let sAll : Finset (TauCeti.Place K K⟮h⟯) :=
    {pInf, P} ∪ (TauCeti.Divisor.tameDifferent K (RatFunc K) hF).support.image
      (fun P' ↦ P'.restrict K K⟮h⟯)
  have hsAll : ∑ R ∈ sAll, (tdc R : ℤ) * R.degree = 8 :=
    hsum_tdc sAll fun P' hP' ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP')
  let sRest : Finset (TauCeti.Place K K⟮h⟯) := sAll \ {pInf, P}
  have hsplit : ∑ R ∈ {pInf, P}, (tdc R : ℤ) * R.degree +
      ∑ R ∈ sRest, (tdc R : ℤ) * R.degree = 8 := by
    have hs := Finset.sum_sdiff (s₁ := ({pInf, P} : Finset _)) (s₂ := sAll)
      (f := fun R ↦ (tdc R : ℤ) * R.degree) Finset.subset_union_left
    linarith
  rw [Finset.sum_pair hP_ne_inf.symm, htdc_inf, placeAdjoin_degree, htdcP] at hsplit
  have hPdeg_pos := TauCeti.Place.one_le_degree_of_isFunctionField P hF
  have hrest_nn : 0 ≤ ∑ R ∈ sRest, (tdc R : ℤ) * R.degree :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hPdeg1 : P.degree = 1 := by push_cast at hsplit; omega
  have hrest_eq1 : ∑ R ∈ sRest, (tdc R : ℤ) * R.degree = 1 := by
    rw [hPdeg1] at hsplit; push_cast at hsplit; omega
  have hexP1 : ∃ P₁ ∈ sRest, tdc P₁ = 1 := by
    by_contra hno1; push Not at hno1
    by_cases hall0 : ∀ R ∈ sRest, tdc R = 0
    · have h0 : ∑ R ∈ sRest, (tdc R : ℤ) * R.degree = 0 :=
        Finset.sum_eq_zero fun R hR ↦ by simp [hall0 R hR]
      omega
    · push Not at hall0; obtain ⟨R₀, hR₀, hR₀_ne0⟩ := hall0
      have hge2 : 2 ≤ tdc R₀ := by have := hno1 R₀ hR₀; omega
      have hdegR₀ := TauCeti.Place.one_le_degree_of_isFunctionField R₀ hF
      have hle_sum : (tdc R₀ : ℤ) * R₀.degree ≤ ∑ R ∈ sRest, (tdc R : ℤ) * R.degree :=
        Finset.single_le_sum (f := fun R ↦ (tdc R : ℤ) * R.degree) (fun _ _ ↦ by positivity) hR₀
      nlinarith
  obtain ⟨P₁, -, htdcP1⟩ := hexP1
  let fib1 : Finset (TauCeti.Place K (RatFunc K)) :=
    (TauCeti.Place.finite_setOf_restrict_eq (k' := K) (F' := RatFunc K) K K⟮h⟯ P₁).toFinset
  have hfib1_mem : ∀ P' : TauCeti.Place K (RatFunc K), P' ∈ fib1 ↔ P'.restrict K K⟮h⟯ = P₁ :=
    fun P' ↦ (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ P₁).mem_toFinset
  have hex_pos : ∃ P₁' ∈ fib1,
      (TauCeti.Place.ramificationIdx K⟮h⟯ P₁' - 1) *
        TauCeti.Place.relativeDegree K K⟮h⟯ P₁' ≠ 0 := by
    by_contra hall0; push Not at hall0
    have : tdc P₁ = 0 := Finset.sum_eq_zero hall0; omega
  obtain ⟨P₁', hP₁'m, hP₁'ne⟩ := hex_pos
  have hsplit1 := Finset.add_sum_erase fib1 (fun P' ↦
    (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) * TauCeti.Place.relativeDegree K K⟮h⟯ P') hP₁'m
  change _ = tdc P₁ at hsplit1; rw [htdcP1] at hsplit1
  have hterm_eq1 : (TauCeti.Place.ramificationIdx K⟮h⟯ P₁' - 1) *
      TauCeti.Place.relativeDegree K K⟮h⟯ P₁' = 1 := by omega
  have he2 : TauCeti.Place.ramificationIdx K⟮h⟯ P₁' = 2 := by
    have := Nat.eq_one_of_mul_eq_one_right hterm_eq1
    have := TauCeti.Place.ramificationIdx_pos K⟮h⟯ P₁'; omega
  have hf1 : TauCeti.Place.relativeDegree K K⟮h⟯ P₁' = 1 := Nat.eq_one_of_mul_eq_one_left hterm_eq1
  have hrest0 : ∑ P' ∈ fib1.erase P₁', (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
      TauCeti.Place.relativeDegree K K⟮h⟯ P' = 0 := by omega
  refine ⟨P₁, P₁', (hfib1_mem P₁').mp hP₁'m, he2, hf1, fun P' hP'res hne ↦ ?_⟩
  have h0 : (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
      TauCeti.Place.relativeDegree K K⟮h⟯ P' = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hne, (hfib1_mem P').mpr hP'res⟩)).trans_eq hrest0)
  have hfP' := TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P'
  have heP' := TauCeti.Place.ramificationIdx_pos K⟮h⟯ P'
  rcases mul_eq_zero.mp h0 with h1 | h2 <;> omega

private lemma decompositionSubgroup_fixing_index {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    [FiniteDimensional F M] [IsGalois F M]
    (Q : TauCeti.Place K M) (L : IntermediateField F M) :
    (L.fixingSubgroup.subgroupOf (Q.integers.decompositionSubgroup F)).index =
      TauCeti.Place.ramificationIdx F (Q.restrict K ↥L) *
        TauCeti.Place.relativeDegree K F (Q.restrict K ↥L) := by
  let D := Q.integers.decompositionSubgroup F
  let D_L : Subgroup D := L.fixingSubgroup.subgroupOf D
  let toD : Q.integers.decompositionSubgroup ↥L → D_L := fun ⟨g', hg'⟩ ↦
    ⟨⟨g'.restrictScalars F, by
      have hst : g' • Q = Q := by
        rwa [← TauCeti.Place.stabilizer_eq_decompositionSubgroup,
          MulAction.mem_stabilizer_iff] at hg'
      change g'.restrictScalars F ∈ Q.integers.decompositionSubgroup F
      rw [← TauCeti.Place.stabilizer_eq_decompositionSubgroup,
        MulAction.mem_stabilizer_iff, TauCeti.Place.restrictScalars_smul L g' Q]
      exact hst⟩, fun y ↦ g'.commutes y⟩
  have hDL_eq : Nat.card D_L = Nat.card (Q.integers.decompositionSubgroup ↥L) :=
    (Nat.card_congr (Equiv.ofBijective toD ⟨fun a b hab ↦ Subtype.ext (AlgEquiv.ext fun x ↦
      congrArg (fun z : D_L ↦ z.1.1 x) hab), fun ⟨⟨g', hgD⟩, hgL⟩ ↦ by
        let gL : M ≃ₐ[↥L] M := AlgEquiv.ofRingEquiv (f := g'.toRingEquiv) fun y ↦ hgL y
        have hgL_D : gL ∈ Q.integers.decompositionSubgroup ↥L := by
          rw [← TauCeti.Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
          have h1 : gL.restrictScalars F = g' := by ext x; rfl
          rw [← TauCeti.Place.restrictScalars_smul L gL Q, h1]
          have hgD' : g' ∈ Q.integers.decompositionSubgroup F := hgD
          rwa [← TauCeti.Place.stabilizer_eq_decompositionSubgroup,
            MulAction.mem_stabilizer_iff] at hgD'
        exact ⟨⟨gL, hgL_D⟩, Subtype.ext (Subtype.ext (by ext x; rfl))⟩⟩)).symm
  have hmul := Subgroup.card_mul_index D_L
  rw [hDL_eq, TauCeti.Place.card_decompositionSubgroup ↥L Q,
    TauCeti.Place.card_decompositionSubgroup F Q,
    TauCeti.Place.ramificationIdx_restrict_mul (k₁ := K) (k₂ := K) (F₀ := F) (F₁ := ↥L) (F₂ := M) Q,
    TauCeti.Place.relativeDegree_restrict_mul (k₀ := K) (k₁ := K) (k₂ := K)
      (F₀ := F) (F₁ := ↥L) (F₂ := M) Q] at hmul
  have hpos := Nat.mul_pos (TauCeti.Place.ramificationIdx_pos ↥L Q)
    (TauCeti.Place.one_le_relativeDegree K ↥L Q)
  have hmul' : (TauCeti.Place.ramificationIdx ↥L Q * TauCeti.Place.relativeDegree K ↥L Q) *
      D_L.index = (TauCeti.Place.ramificationIdx ↥L Q * TauCeti.Place.relativeDegree K ↥L Q) *
      (TauCeti.Place.ramificationIdx F (Q.restrict K ↥L) *
        TauCeti.Place.relativeDegree K F (Q.restrict K ↥L)) := by
    rw [hmul]; ring
  exact Nat.eq_of_mul_eq_mul_left hpos hmul'

private lemma card_filter_place_eq_le_two {K M : Type*} [Field K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (Q₁ : TauCeti.Place K M) (P₁' : TauCeti.Place K (RatFunc K))
    (hP₁'_res : P₁'.restrict K K⟮h⟯ = Q₁.restrict K K⟮h⟯)
    (hP₁'_e : TauCeti.Place.ramificationIdx K⟮h⟯ P₁' = 2)
    (hP₁'_f : TauCeti.Place.relativeDegree K K⟮h⟯ P₁' = 1)
    (S₁ : Finset (RatFunc K →ₐ[K⟮h⟯] M))
    (hS₁ : ∀ ω ∈ S₁, (Q₁.restrict K ↥ω.fieldRange).map
      ((equivFieldRange ω).symm.restrictScalars K) = P₁') :
    S₁.card ≤ 2 := by
  classical
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  let π (ω : RatFunc K →ₐ[K⟮h⟯] M) : TauCeti.Place K (RatFunc K) :=
    (Q₁.restrict K ↥ω.fieldRange).map ((equivFieldRange ω).symm.restrictScalars K)
  by_cases hne : S₁.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hne
    have hπω₀ : π ω₀ = P₁' := hS₁ ω₀ hω₀
    have hπ_int (ω : RatFunc K →ₐ[K⟮h⟯] M) (x : RatFunc K) :
        x ∈ (π ω).integers ↔ ω x ∈ Q₁.integers := by
      dsimp only [π]
      rw [TauCeti.Place.mem_integers_map_iff, TauCeti.Place.mem_integers_restrict_iff]; rfl
    let L : IntermediateField K⟮h⟯ M := ω₀.fieldRange
    let D : Subgroup (M ≃ₐ[K⟮h⟯] M) := Q₁.integers.decompositionSubgroup K⟮h⟯
    have hS₁_sub_orb : ∀ ω ∈ S₁, ∃ d : D, d.1 • ω₀ = ω := by
      intro ω hω; have hπω : π ω = P₁' := hS₁ ω hω
      let fL : ↥L →ₐ[K⟮h⟯] M := ω.comp (equivFieldRange ω₀).symm.toAlgHom
      let σM : M ≃ₐ[K⟮h⟯] M := AlgEquiv.ofBijective (fL.liftNormal M)
        ⟨(fL.liftNormal M).injective,
          (LinearMap.injective_iff_surjective (f := (fL.liftNormal M).toLinearMap)).mp
            (fL.liftNormal M).injective⟩
      have hσM_ω₀ : σM • ω₀ = ω := by
        ext x; change fL.liftNormal M (ω₀ x) = ω x
        have hlift := AlgHom.liftNormal_commutes fL M ⟨ω₀ x, ⟨x, rfl⟩⟩
        change fL.liftNormal M (ω₀ x) = fL ⟨ω₀ x, ⟨x, rfl⟩⟩ at hlift; rw [hlift]
        change ω ((equivFieldRange ω₀).symm (equivFieldRange ω₀ x)) = ω x
        rw [AlgEquiv.symm_apply_apply]
      have hresL : (σM⁻¹ • Q₁).restrict K ↥L = Q₁.restrict K ↥L := by
        apply TauCeti.Place.integers_injective; ext ⟨_, x, rfl⟩
        rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_restrict_iff,
          TauCeti.Place.mem_integers_smul_iff]
        have hσx : σM (ω₀ x) = ω x := AlgHom.ext_iff.mp hσM_ω₀ x
        change σM (ω₀ x) ∈ Q₁.integers ↔ ω₀ x ∈ Q₁.integers
        rw [hσx, ← hπ_int ω x, hπω, ← hπω₀, hπ_int ω₀ x]
      obtain ⟨k, hk⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq (F := ↥L) hresL
      let kG : M ≃ₐ[K⟮h⟯] M := k.restrictScalars K⟮h⟯
      have hkG_Q : (kG * σM⁻¹) • Q₁ = Q₁ := by
        rw [mul_smul, TauCeti.Place.restrictScalars_smul L k (σM⁻¹ • Q₁), hk]
      have hd_mem : σM * kG⁻¹ ∈ D := by
        dsimp only [D]
        rw [← TauCeti.Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
        have hinv := congrArg ((kG * σM⁻¹)⁻¹ • ·) hkG_Q
        rw [inv_smul_smul, mul_inv_rev, inv_inv] at hinv; exact hinv.symm
      refine ⟨⟨σM * kG⁻¹, hd_mem⟩, ?_⟩
      ext x; change σM (kG⁻¹ (ω₀ x)) = ω x
      have hkfix : kG⁻¹ (ω₀ x) = ω₀ x := k.symm.commutes ⟨ω₀ x, ⟨x, rfl⟩⟩
      rw [hkfix]; exact AlgHom.ext_iff.mp hσM_ω₀ x
    let D_L : Subgroup D := L.fixingSubgroup.subgroupOf D
    have hS₁_le_idx : S₁.card ≤ D_L.index := by
      let fOrb : D ⧸ D_L → (RatFunc K →ₐ[K⟮h⟯] M) :=
        Quotient.lift (fun d : D ↦ d.1 • ω₀) fun d₁ d₂ hrel ↦ by
          have hmem : d₁⁻¹ * d₂ ∈ D_L := QuotientGroup.leftRel_apply.mp hrel
          ext x; have hfix : (d₁.1⁻¹ * d₂.1) (ω₀ x) = ω₀ x := hmem ⟨ω₀ x, ⟨x, rfl⟩⟩
          simpa [AlgEquiv.mul_apply] using (congrArg d₁.1 hfix).symm
      have hsub_img : S₁ ⊆ Finset.univ.image fOrb := fun ω hω ↦ by
        obtain ⟨d, hd⟩ := hS₁_sub_orb ω hω
        exact Finset.mem_image.mpr ⟨(d : D ⧸ D_L), Finset.mem_univ _, hd⟩
      calc
        S₁.card ≤ (Finset.univ.image fOrb).card := Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (D ⧸ D_L)).card := Finset.card_image_le
        _ = D_L.index := (Nat.card_eq_fintype_card).symm
    have heL : TauCeti.Place.ramificationIdx K⟮h⟯ (Q₁.restrict K ↥L) = 2 := by
      have hram := TauCeti.Place.ramificationIdx_map
        ((equivFieldRange ω₀).symm.restrictScalars K) (RingEquiv.refl K⟮h⟯)
        (fun x ↦ (equivFieldRange ω₀).symm.commutes x) (Q₁.restrict K ↥L)
      change TauCeti.Place.ramificationIdx K⟮h⟯ (π ω₀) = _ at hram
      rw [← hram, hπω₀, hP₁'_e]
    have hfL : TauCeti.Place.relativeDegree K K⟮h⟯ (Q₁.restrict K ↥L) = 1 := by
      have hdeg_map : (π ω₀).degree = (Q₁.restrict K ↥L).degree := TauCeti.Place.degree_map _ _
      have h1 := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K K⟮h⟯ (π ω₀)
      have h2 := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K K⟮h⟯
        (Q₁.restrict K ↥L)
      have hres_eq : (Q₁.restrict K ↥L).restrict K K⟮h⟯ = Q₁.restrict K K⟮h⟯ :=
        TauCeti.Place.restrict_restrict Q₁
      rw [hπω₀, hP₁'_res, hP₁'_f, mul_one] at h1
      rw [hres_eq, ← hdeg_map, hπω₀, h1] at h2
      have hP1pos := TauCeti.Place.one_le_degree_of_isFunctionField (Q₁.restrict K K⟮h⟯) hF
      exact Nat.eq_of_mul_eq_mul_left hP1pos (h2.symm.trans (mul_one _).symm)
    have hidx_eq2 : D_L.index = 2 := by
      rw [decompositionSubgroup_fixing_index Q₁ L, heL, hfL, mul_one]
    exact hS₁_le_idx.trans_eq hidx_eq2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; decide

private lemma quintic_inertia_le_even_of_card_20 {K M : Type*} [Field K] [Finite K] [Field M]
    (hchar5 : 5 < ringChar K)
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) (hratDeg5 : ratDeg h = 5)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hcharG : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M))
    (hinf_ram : TauCeti.Place.ramificationIdx K⟮h⟯ (TauCeti.Place.infty K) = 5)
    (hfibInf_eq : (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ (placeAdjoin h hh none)).toFinset =
      {TauCeti.Place.infty K})
    (eΩ : (RatFunc K →ₐ[K⟮h⟯] M) ≃ Fin 5)
    (hφ_inj : Function.Injective (MulAction.toPermHom (M ≃ₐ[K⟮h⟯] M) (RatFunc K →ₐ[K⟮h⟯] M)))
    (hodd_G : ∀ g : M ≃ₐ[K⟮h⟯] M,
      Equiv.Perm.sign ((Equiv.permCongr eΩ)
        (MulAction.toPermHom (M ≃ₐ[K⟮h⟯] M) (RatFunc K →ₐ[K⟮h⟯] M) g)) ≠ 1 →
      orderOf g = 4)
    (Q : TauCeti.Place K M) :
    (TauCeti.Place.inertiaField K⟮h⟯ Q).fixingSubgroup ≤
      (Equiv.Perm.sign.comp ((permCongrHom eΩ).comp
        (MulAction.toPermHom (M ≃ₐ[K⟮h⟯] M) (RatFunc K →ₐ[K⟮h⟯] M)))).ker := by
  classical
  let φ := MulAction.toPermHom (M ≃ₐ[K⟮h⟯] M) (RatFunc K →ₐ[K⟮h⟯] M)
  let sgnG : (M ≃ₐ[K⟮h⟯] M) →* ℤˣ := Equiv.Perm.sign.comp ((permCongrHom eΩ).comp φ)
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  by_contra hnotle
  rw [IsConcreteLE.not_le_iff_exists] at hnotle
  obtain ⟨g, hgI, hgN⟩ := hnotle
  have hg4 : orderOf g = 4 := hodd_G g hgN
  have h4dvdP : 4 ∣ (Q.restrict K K⟮h⟯).ramificationIdxIn M := by
    have h1 := orderOf_dvd_natCard (⟨g, hgI⟩ : (TauCeti.Place.inertiaField K⟮h⟯ Q).fixingSubgroup)
    rwa [← Subgroup.orderOf_coe, hg4, card_fixingSubgroup_inertiaField hF Q] at h1
  obtain ⟨P₁, P₁', hP₁'_res, hP₁'_e, hP₁'_f, hP₁'_other⟩ :=
    quintic_exists_simple_ramified_place hchar5 h hh hratDeg5 ι hnorm hcharG hinf_ram hfibInf_eq
      h4dvdP
  have hP1_ramM : P₁.ramificationIdxIn M = 2 := by
    rw [ramificationIdxIn_galoisClosure_eq_lcm h hh ι hnorm hcharG P₁]
    refine Nat.dvd_antisymm (Finset.lcm_dvd fun P' hP' ↦ ?_) ?_
    · have hres := (TauCeti.Place.finite_setOf_restrict_eq
        (k' := K) (F' := RatFunc K) K K⟮h⟯ P₁).mem_toFinset.mp hP'
      by_cases hEq : P' = P₁'
      · rw [hEq, hP₁'_e]
      · rw [hP₁'_other P' hres hEq]; exact one_dvd 2
    · rw [← hP₁'_e]
      exact Finset.dvd_lcm ((TauCeti.Place.finite_setOf_restrict_eq
        (k' := K) (F' := RatFunc K) K K⟮h⟯ P₁).mem_toFinset.mpr hP₁'_res)
  obtain ⟨Q₁, hQ₁⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hM P₁
  dsimp only at hQ₁
  have hI1_card : Nat.card (TauCeti.Place.inertiaField K⟮h⟯ Q₁).fixingSubgroup = 2 := by
    rw [card_fixingSubgroup_inertiaField hF Q₁, hQ₁, hP1_ramM]
  have : Nontrivial (TauCeti.Place.inertiaField K⟮h⟯ Q₁).fixingSubgroup :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hI1_card]; decide)
  obtain ⟨g₁, hg₁_ne1⟩ := exists_ne (1 : (TauCeti.Place.inertiaField K⟮h⟯ Q₁).fixingSubgroup)
  have hg₁_ord2 : orderOf g₁.1 = 2 := by
    have h1 : orderOf g₁.1 ∣ 2 := by
      have hd := orderOf_dvd_natCard g₁; rwa [← Subgroup.orderOf_coe, hI1_card] at hd
    have hne : g₁.1 ≠ 1 := fun hEq ↦ hg₁_ne1 (Subtype.ext hEq)
    have hgt1 : 1 < orderOf g₁.1 := by
      have := orderOf_pos g₁.1; have := mt orderOf_eq_one_iff.mp hne; omega
    have hle2 := Nat.le_of_dvd (by decide) h1; omega
  let π (ω : RatFunc K →ₐ[K⟮h⟯] M) : TauCeti.Place K (RatFunc K) :=
    (Q₁.restrict K ↥ω.fieldRange).map ((equivFieldRange ω).symm.restrictScalars K)
  have hfix_of_ne (ω : RatFunc K →ₐ[K⟮h⟯] M) (hne : π ω ≠ P₁') : g₁.1 • ω = ω := by
    have hπ_res : (π ω).restrict K K⟮h⟯ = P₁ := by
      dsimp only [π]
      rw [TauCeti.Place.restrict_map ((equivFieldRange ω).symm.restrictScalars K)
        AlgEquiv.refl (fun y ↦ (equivFieldRange ω).symm.commutes y),
        TauCeti.Place.restrict_restrict, TauCeti.Place.map_refl, hQ₁]
    have he1 : TauCeti.Place.ramificationIdx K⟮h⟯ (Q₁.restrict K ↥ω.fieldRange) = 1 := by
      rw [← TauCeti.Place.ramificationIdx_map
        ((equivFieldRange ω).symm.restrictScalars K) (RingEquiv.refl K⟮h⟯)
        (fun x ↦ (equivFieldRange ω).symm.commutes x) (Q₁.restrict K ↥ω.fieldRange)]
      exact hP₁'_other (π ω) hπ_res hne
    have hsep_res : Algebra.IsSeparable
        ((Q₁.restrict K ↥ω.fieldRange).restrict K K⟮h⟯).ResidueField
        (Q₁.restrict K ↥ω.fieldRange).ResidueField := by
      have : FiniteDimensional K ((Q₁.restrict K ↥ω.fieldRange).restrict K K⟮h⟯).ResidueField :=
        TauCeti.Place.finiteDimensional_residueField _ hF
      have : Finite ((Q₁.restrict K ↥ω.fieldRange).restrict K K⟮h⟯).ResidueField :=
        Module.finite_of_finite (R := K)
      have : Algebra.IsAlgebraic
          ((Q₁.restrict K ↥ω.fieldRange).restrict K K⟮h⟯).ResidueField
          (Q₁.restrict K ↥ω.fieldRange).ResidueField := inferInstance
      exact inferInstance
    have hle_I : ω.fieldRange ≤ TauCeti.Place.inertiaField K⟮h⟯ Q₁ :=
      (TauCeti.Place.le_inertiaField_iff K⟮h⟯ Q₁ ω.fieldRange).mpr ⟨he1, hsep_res⟩
    ext x; change g₁.1 (ω x) = ω x; exact g₁.2 ⟨ω x, hle_I ⟨x, rfl⟩⟩
  let S₁ : Finset (RatFunc K →ₐ[K⟮h⟯] M) := Finset.univ.filter fun ω ↦ π ω = P₁'
  have hsupp_sub : (φ g₁.1).support ⊆ S₁ := fun ω hω ↦ by
    rw [Equiv.Perm.mem_support] at hω; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by_contra fun hne ↦ hω (hfix_of_ne ω hne)⟩
  have hsupp_ge2 : 2 ≤ (φ g₁.1).support.card :=
    Equiv.Perm.two_le_card_support_of_ne_one fun h1 ↦
      hg₁_ne1 (Subtype.ext (hφ_inj (h1.trans (map_one φ).symm)))
  have hS₁_le2 : S₁.card ≤ 2 :=
    card_filter_place_eq_le_two h hh Q₁ P₁' (hP₁'_res.trans hQ₁.symm) hP₁'_e hP₁'_f S₁
      fun ω hω ↦ (Finset.mem_filter.mp hω).2
  have hsupp_eq2 : (φ g₁.1).support.card = 2 :=
    le_antisymm ((Finset.card_le_card hsupp_sub).trans hS₁_le2) hsupp_ge2
  have hsign_g1 : sgnG g₁.1 = -1 := by
    change Equiv.Perm.sign (Equiv.permCongr eΩ (φ g₁.1)) = -1
    rw [Equiv.Perm.sign_permCongr, (Equiv.Perm.card_support_eq_two.mp hsupp_eq2).sign_eq]
  have hg1_ord4 := hodd_G g₁.1 (by rw [show Equiv.Perm.sign _ = -1 from hsign_g1]; decide)
  omega

private lemma false_of_forall_inertia_le_index_two {K M : Type*} [Field K] [Finite K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (hex : IsIntegrallyClosedIn K M)
    (N : Subgroup (M ≃ₐ[K⟮h⟯] M)) (hN_idx : N.index = 2)
    (hinertia : ∀ Q : TauCeti.Place K M, (TauCeti.Place.inertiaField K⟮h⟯ Q).fixingSubgroup ≤ N) :
    False := by
  have hp_prime : Nat.Prime (ringChar K) := prime_ringChar_of_finite (K := K)
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have hexF : IsIntegrallyClosedIn K K⟮h⟯ :=
    TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one (placeAdjoin h hh none)
      (placeAdjoin_degree h hh none)
  let E : IntermediateField K⟮h⟯ M := IntermediateField.fixedField N
  have hE_fin : Module.finrank K⟮h⟯ ↥E = 2 := by
    have htower := Module.finrank_mul_finrank K⟮h⟯ ↥E M
    rw [IntermediateField.finrank_fixedField_eq_card N, ← IsGalois.card_aut_eq_finrank K⟮h⟯ M]
      at htower
    have hmul := Subgroup.card_mul_index N
    rw [hN_idx] at hmul
    have hNpos : 0 < Nat.card N := Nat.card_pos
    nlinarith
  have hE : TauCeti.IsFunctionField K ↥E := hF.finite_extension
  have hexE : IsIntegrallyClosedIn K ↥E := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨(algebraMap K ↥E).injective, fun {x} hx ↦ ?_⟩
    obtain ⟨c, hc⟩ := (isIntegrallyClosedIn_iff.mp hex).2 (hx.map (IsScalarTower.toAlgHom K ↥E M))
    exact ⟨c, Subtype.ext hc⟩
  have hE_unram : ∀ R : TauCeti.Place K ↥E, TauCeti.Place.ramificationIdx K⟮h⟯ R = 1 := by
    intro R
    obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hE hM R
    dsimp only at hQ
    have hle_I : E ≤ TauCeti.Place.inertiaField K⟮h⟯ Q := by
      rw [← IsGalois.fixedField_fixingSubgroup (TauCeti.Place.inertiaField K⟮h⟯ Q),
        IntermediateField.le_fixedField_iff_le_fixingSubgroup,
        IntermediateField.fixingSubgroup_fixedField N]
      exact hinertia Q
    rw [← hQ]
    exact ((TauCeti.Place.le_inertiaField_iff K⟮h⟯ Q E).mp hle_I).1
  have hE_tame : ∀ R : TauCeti.Place K ↥E, TauCeti.Place.IsTame K K⟮h⟯ R := fun R ↦ by
    have : CharP K (ringChar K) := ringChar.charP K
    rw [TauCeti.Place.isTame_iff_not_dvd_ramificationIdx K K⟮h⟯ R hF (ringChar K), hE_unram R]
    exact hp_prime.not_dvd_one
  have hE_diff0 : TauCeti.Divisor.degree (TauCeti.Divisor.tameDifferent K ↥E hF) = 0 := by
    rw [TauCeti.Divisor.degree_eq_sum_support]
    refine Finset.sum_eq_zero fun R _ ↦ ?_
    have hco : (TauCeti.Divisor.tameDifferent K ↥E hF) R =
        (TauCeti.Place.ramificationIdx K⟮h⟯ R : ℤ) - 1 :=
      TauCeti.Divisor.coeff_tameDifferent K ↥E hF R
    rw [hco, hE_unram R]; simp
  have hhurE := (hurwitz_tame_eq_iff_of_same_constants hF hE hexF hexE).mpr hE_tame
  rw [hE_fin, genus_adjoin_eq_zero h hh, hE_diff0] at hhurE
  omega

private lemma card_aut_galoisClosure_eq_120_aux {K M : Type*} [Field K] [Fintype K] [Field M]
    (hchar5 : 5 < ringChar K)
    (hq5 : Fintype.card K % 5 = 2 ∨ Fintype.card K % 5 = 3)
    (f : K[X]) (hfdeg : f.natDegree = 5)
    (h : RatFunc K) (heq : h = algebraMap K[X] (RatFunc K) f)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hex : IsIntegrallyClosedIn K M) :
    Nat.card (M ≃ₐ[K⟮h⟯] M) = 120 := by
  classical
  have hp_prime : Nat.Prime (ringChar K) := prime_ringChar_of_finite (K := K)
  have hf_ne0 : f ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (by rw [hfdeg]; decide : 0 < f.natDegree)
  have hdiv : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) 1 := by
    rw [heq, map_one, div_one]
  have hratDeg5 : ratDeg h = 5 := by
    rw [hdiv, ratDeg_eq_max_natDegree_of_isCoprime isCoprime_one_right one_ne_zero,
      hfdeg, Polynomial.natDegree_one]; decide
  have hh : ¬ ∃ c : K, h = RatFunc.C c := by rw [← ratDeg_pos_iff_ne_C, hratDeg5]; decide
  have hsep_rf : Algebra.IsSeparable K⟮h⟯ (RatFunc K) := by
    have hfderiv_ne : f.derivative ≠ 0 := fun h0 ↦ by
      have hc4 := congrArg (fun p : K[X] ↦ p.coeff 4) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc4
      have hlc_ne : f.coeff 5 ≠ 0 := by
        rw [← hfdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne0
      have h5ne : ((5 : ℕ) : K) ≠ 0 := by
        have : CharP K (ringChar K) := ringChar.charP K
        rw [Ne, CharP.cast_eq_zero_iff K (ringChar K)]
        intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega
      exact mul_ne_zero hlc_ne (show ((4 : K) + 1) ≠ 0 by norm_cast) hc4
    rw [hdiv]
    exact isSeparable_adjoin_of_wronskian_ne_zero one_ne_zero
      (by simpa [Polynomial.derivative_one] using hfderiv_ne)
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have : Nonempty (RatFunc K →ₐ[K⟮h⟯] M) := ⟨ι⟩
  let φ := MulAction.toPermHom (M ≃ₐ[K⟮h⟯] M) (RatFunc K →ₐ[K⟮h⟯] M)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro σ hσ
    have hfix : ∀ ω : RatFunc K →ₐ[K⟮h⟯] M, σ • ω = ω := fun ω ↦ DFunLike.congr_fun hσ ω
    have htop : (⊤ : IntermediateField K⟮h⟯ M) ≤
        IntermediateField.fixedField (Subgroup.zpowers σ) := by
      rw [← hnorm, IntermediateField.normalClosure_def'']
      refine iSup_le fun τ ↦ ?_
      rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le,
        IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      simpa [AlgEquiv.smul_algHom_apply] using AlgHom.ext_iff.mp (hfix (τ.toAlgHom.comp ι)) x
    rwa [IntermediateField.le_fixedField_iff_le_fixingSubgroup,
      IntermediateField.fixingSubgroup_top, Subgroup.zpowers_le] at htop
  have hcardΩ : Fintype.card (RatFunc K →ₐ[K⟮h⟯] M) = 5 := by
    rw [AlgHom.card_of_normal, finrank_adjoin_eq_ratDeg, hratDeg5]
  let eΩ : (RatFunc K →ₐ[K⟮h⟯] M) ≃ Fin 5 := Fintype.equivFinOfCardEq hcardΩ
  let ψ : (M ≃ₐ[K⟮h⟯] M) →* Equiv.Perm (Fin 5) := (permCongrHom eΩ).comp φ
  have hψ_inj : Function.Injective ψ := (Equiv.permCongr eΩ).injective.comp hφ_inj
  have hcardG_eq_range : Nat.card (M ≃ₐ[K⟮h⟯] M) = Nat.card ψ.range :=
    Nat.card_congr (Equiv.ofBijective ψ.rangeRestrict
      ⟨MonoidHom.rangeRestrict_injective_iff.mpr hψ_inj, MonoidHom.rangeRestrict_surjective ψ⟩)
  have hcharG : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M) := fun hdvd ↦ by
    have h120 : Nat.card (Equiv.Perm (Fin 5)) = 2 ^ 3 * 3 * 5 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    have hd120 : ringChar K ∣ 2 ^ 3 * 3 * 5 := by
      rw [hcardG_eq_range] at hdvd; rw [← h120]
      exact hdvd.trans (Subgroup.card_subgroup_dvd_card ψ.range)
    rcases hp_prime.dvd_mul.mp hd120 with h23 | h5
    · rcases hp_prime.dvd_mul.mp h23 with h2 | h3
      · have := Nat.le_of_dvd (by decide) (hp_prime.dvd_of_dvd_pow h2); omega
      · have := Nat.le_of_dvd (by decide) h3; omega
    · have := Nat.le_of_dvd (by decide) h5; omega
  let pInf : TauCeti.Place K K⟮h⟯ := placeAdjoin h hh none
  have hinf_ord : (TauCeti.Place.infty K).ord h = -5 := by
    rw [TauCeti.Place.ord_infty, heq, RatFunc.intDegree_polynomial, hfdeg]; rfl
  have hinf_res : (TauCeti.Place.infty K).restrict K K⟮h⟯ = pInf := by
    have hval : ratEval h none = none := by
      rw [ratEval_eq_none_iff, placeP1_none,
        TauCeti.Place.valuation_infty_apply (by rw [heq]; exact RatFunc.algebraMap_ne_zero hf_ne0),
        heq, RatFunc.intDegree_polynomial, hfdeg]
      exact WithZero.exp_lt_exp.mpr (by decide : (0 : ℤ) < 5)
    simpa [placeP1_none, pInf] using (restrict_placeP1_eq_placeAdjoin_iff h hh none none).mpr hval
  have hinf_ram : TauCeti.Place.ramificationIdx K⟮h⟯ (TauCeti.Place.infty K) = 5 := by
    let eAd := RatFunc.algEquivOfTranscendental h (RatFunc.transcendental_of_ne_C h hh)
    have h1 : pInf.ord (eAd RatFunc.X) = -1 := by
      rw [show pInf = placeAdjoin h hh none from rfl, placeAdjoin_def, TauCeti.Place.ord_map_apply,
        placeP1_none, TauCeti.Place.ord_infty, RatFunc.intDegree_X]
    have ho := TauCeti.Place.ord_algebraMap_restrict K K⟮h⟯ (TauCeti.Place.infty K) (eAd RatFunc.X)
    rw [show algebraMap K⟮h⟯ (RatFunc K) (eAd RatFunc.X) = h from
      RatFunc.algEquivOfTranscendental_X h _, hinf_ord, hinf_res, h1] at ho; omega
  have hfibInf_eq : (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ pInf).toFinset = {TauCeti.Place.infty K} := by
    let fibInf := (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ pInf).toFinset
    have hfibInf_mem : ∀ P' : TauCeti.Place K (RatFunc K),
        P' ∈ fibInf ↔ P'.restrict K K⟮h⟯ = pInf := fun P' ↦
      (TauCeti.Place.finite_setOf_restrict_eq (k' := K) (F' := RatFunc K) K K⟮h⟯ pInf).mem_toFinset
    have hfund := sum_ramificationIdx_mul_relativeDegree_eq_ratDeg h hh pInf hfibInf_mem
    rw [hratDeg5] at hfund
    have hmem : TauCeti.Place.infty K ∈ fibInf := (hfibInf_mem _).mpr hinf_res
    have hf1 := TauCeti.Place.one_le_relativeDegree K K⟮h⟯ (TauCeti.Place.infty K)
    ext P'; simp only [Finset.mem_singleton]
    refine ⟨fun hP' ↦ by_contra fun hne ↦ ?_, fun hEq ↦ hEq ▸ hmem⟩
    have hpair : {TauCeti.Place.infty K, P'} ⊆ fibInf := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun Q ↦
      TauCeti.Place.ramificationIdx K⟮h⟯ Q * TauCeti.Place.relativeDegree K K⟮h⟯ Q) hpair
    rw [Finset.sum_pair (Ne.symm hne), hinf_ram, hfund] at hle
    have hpos := Nat.mul_pos (TauCeti.Place.ramificationIdx_pos K⟮h⟯ P')
      (TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P')
    nlinarith
  have hpInf_ramM : pInf.ramificationIdxIn M = 5 := by
    rw [ramificationIdxIn_galoisClosure_eq_lcm h hh ι hnorm hcharG pInf, hfibInf_eq,
      Finset.lcm_singleton, hinf_ram]; rfl
  obtain ⟨QInf, hQInf⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hM pInf
  dsimp only at hQInf
  have hQInf_ram : TauCeti.Place.ramificationIdx K⟮h⟯ QInf = 5 := by
    rw [← TauCeti.Place.ramificationIdxIn_eq_ramificationIdx hQInf, hpInf_ramM]
  obtain ⟨σ, τ, hordσ, hconj⟩ := exists_inertia_generator_and_frobenius_conj hF QInf
    (by rw [hQInf]; exact placeAdjoin_degree h hh none) (by
      rw [hQInf_ram]; intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega)
  rw [hQInf_ram] at hordσ
  have hconj23 : τ * σ * τ⁻¹ = σ ^ 2 ∨ τ * σ * τ⁻¹ = σ ^ 3 := by
    have hσ5 : σ ^ 5 = 1 := by simpa [hordσ] using pow_orderOf_eq_one σ
    have hpow_mod : σ ^ Fintype.card K = σ ^ (Fintype.card K % 5) := by
      conv_lhs => rw [← Nat.div_add_mod (Fintype.card K) 5]
      rw [pow_add, pow_mul, hσ5, one_pow, one_mul]
    rw [hconj, hpow_mod]
    rcases hq5 with h2 | h3
    · exact Or.inl (by rw [h2])
    · exact Or.inr (by rw [h3])
  have hord_ψσ : orderOf (ψ σ) = 5 := by rw [orderOf_injective ψ hψ_inj σ, hordσ]
  have hconj_ψ : ψ τ * ψ σ * (ψ τ)⁻¹ = ψ σ ^ 2 ∨ ψ τ * ψ σ * (ψ τ)⁻¹ = ψ σ ^ 3 := by
    rcases hconj23 with h2 | h3
    · exact Or.inl (by rw [← map_inv, ← map_mul, ← map_mul, h2, map_pow])
    · exact Or.inr (by rw [← map_inv, ← map_mul, ← map_mul, h3, map_pow])
  obtain ⟨hcard_range, hord_ψτ, hsign_ψτ⟩ :=
    perm_fin5_subgroup_card_20_or_120 ψ.range ⟨σ, rfl⟩ ⟨τ, rfl⟩ hord_ψσ hconj_ψ
  rcases hcard_range with h20 | h120
  · exfalso
    let sgnG : (M ≃ₐ[K⟮h⟯] M) →* ℤˣ := Equiv.Perm.sign.comp ψ
    have hsgnG_surj : Function.Surjective sgnG := fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one sgnG⟩
      · exact ⟨τ, hsign_ψτ⟩
    have hN_idx : sgnG.ker.index = 2 := by
      have hqe := QuotientGroup.quotientKerEquivOfSurjective sgnG hsgnG_surj
      change Nat.card ((M ≃ₐ[K⟮h⟯] M) ⧸ sgnG.ker) = 2
      rw [Nat.card_congr hqe.toEquiv, Nat.card_eq_fintype_card]; decide
    have hodd_G : ∀ g : M ≃ₐ[K⟮h⟯] M, Equiv.Perm.sign (ψ g) ≠ 1 → orderOf g = 4 := fun g hg ↦ by
      have hm1 : Equiv.Perm.sign (ψ g) = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (ψ g)) with h1 | hm1
        · exact absurd h1 hg
        · exact hm1
      rw [← orderOf_injective ψ hψ_inj g]
      exact perm_fin5_odd_order_four_of_card_20 ψ.range ⟨σ, rfl⟩ ⟨τ, rfl⟩ hord_ψσ hord_ψτ
        hsign_ψτ hconj_ψ h20 ⟨g, rfl⟩ hm1
    exact false_of_forall_inertia_le_index_two h hh hex sgnG.ker hN_idx
      (quintic_inertia_le_even_of_card_20 hchar5 h hh hratDeg5 ι hnorm hcharG hinf_ram hfibInf_eq
        eΩ hφ_inj hodd_G)
  · exact hcardG_eq_range.trans h120

/-- **Galois group `S₅` for quintic polynomials** (`maina.tex:1544-1548`): for a degree-`5`
polynomial `f ∈ K[X]` over a finite field `K` with `5 < char K` and `|K| ≡ 2, 3 (mod 5)`, if the
Galois closure `M` of `K(X) / K(f)` has exact constant field `K`, then `|Gal(M / K(f))| = 120`. -/
theorem card_aut_galoisClosure_eq_120_of_quintic_poly {K M : Type*} [Field K] [Fintype K]
    [Field M]
    (hchar5 : 5 < ringChar K)
    (hq5 : Fintype.card K % 5 = 2 ∨ Fintype.card K % 5 = 3)
    (f : K[X]) (hfdeg : f.natDegree = 5)
    [Algebra K M] [Algebra K⟮algebraMap K[X] (RatFunc K) f⟯ M]
    [IsScalarTower K K⟮algebraMap K[X] (RatFunc K) f⟯ M]
    [FiniteDimensional K⟮algebraMap K[X] (RatFunc K) f⟯ M]
    [IsGalois K⟮algebraMap K[X] (RatFunc K) f⟯ M]
    (ι : RatFunc K →ₐ[K⟮algebraMap K[X] (RatFunc K) f⟯] M)
    (hnorm : IntermediateField.normalClosure
      K⟮algebraMap K[X] (RatFunc K) f⟯ ι.fieldRange M = ⊤)
    (hex : IsIntegrallyClosedIn K M) :
    Nat.card (M ≃ₐ[K⟮algebraMap K[X] (RatFunc K) f⟯] M) = 120 :=
  card_aut_galoisClosure_eq_120_aux hchar5 hq5 f hfdeg (algebraMap K[X] (RatFunc K) f) rfl
    ι hnorm hex

end QuinticS5

end Papers.arxiv_2605_11465
