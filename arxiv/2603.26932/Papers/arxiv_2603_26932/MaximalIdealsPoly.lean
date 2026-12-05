module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2603_26932.ProfiniteCompletion
public import Papers.arxiv_2603_26932.RectangularRankZeta

import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Maximal Ideals of `ℤ[X]` and Algebraic Structure of Local Piece Rings `R_{p, β}`

This module formalizes the classification of maximal ideals of `ℤ[X]` with finite quotient and the
algebraic structure of the `(p, β)`-adic completion `R_{p, β}` in Section 2.2.1 of Nikita Lvov and
Alexander Van Werde, *On the satisfaction frequency of spectral characterization conditions*
(`arXiv:2603.26932v1`), under standard Lean axioms.

## Main declarations

* `liftMonicPoly`, `maxIdealZX`, `maxIdealZX_eq_of_map_eq`, `quotMaxIdealZXEquiv`,
  `isMaximal_maxIdealZX`, `finite_poly_quot_pow`: canonical monic lifts to `ℤ[X]`, maximal ideals
  `(p, β) ◁ ℤ[X]`, lift invariance, finite residue field isomorphism, and finiteness of
  `ℤ[X] ⧸ (p, β)^k`.
* `PrimeIrredIdx`, `maxIdealZXAt`, `maxIdealZXAt_injective`, `exists_primeIrredIdx_of_isMaximal`:
  bijection between pairs `(p, β)` (`p` prime, `β ∈ (ZMod p)[X]` monic irreducible) and maximal
  ideals of `ℤ[X]` with finite quotient.
* `LocalPieceRing`, `localPieceRingCongr`, `padicToLocalPieceRing`, `polyPadicToLocalPieceRing`,
  `isLocalRing_localPieceRing`, `maximalIdeal_localPieceRing`, `residueFieldEquivPolyZModQuot`,
  `natCard_residueField_localPieceRing`, `card_residueField_localPieceRing`: the `(p, β)`-adic
  completion `R_{p, β}` as a Noetherian local `ℤ[X]`-, `ℤ_[p]`-, and `ℤ_[p][X]`-algebra with
  residue field of cardinality `p ^ deg(β)`.

## Source correspondence

* Section 2.2.1 (`sec: SpecialCaseProfiniteZ_Z[x]`, maximal ideals of `ℤ[X]` and `R_{p, β}`):
  `liftMonicPoly`, `maxIdealZX`, `PrimeIrredIdx`, `maxIdealZXAt_injective`,
  `exists_primeIrredIdx_of_isMaximal`, `LocalPieceRing`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Polynomial

/-! ### Canonical monic lifts, division modulo monic polynomials, and maximal ideals of `ℤ[X]` -/

/-- Canonical monic lift in `ℤ[X]` of `β ∈ (ZMod p)[X]`, lifting lower coefficients via `ZMod.val`
and placing `1` at `β.natDegree`. -/
@[expose] noncomputable def liftMonicPoly {p : ℕ} (β : Polynomial (ZMod p)) : Polynomial ℤ :=
  Polynomial.X ^ β.natDegree +
    ∑ i ∈ Finset.range β.natDegree, Polynomial.C ((β.coeff i).val : ℤ) * Polynomial.X ^ i

theorem liftMonicPoly_def {p : ℕ} (β : Polynomial (ZMod p)) :
    liftMonicPoly β = Polynomial.X ^ β.natDegree +
      ∑ i ∈ Finset.range β.natDegree, Polynomial.C ((β.coeff i).val : ℤ) * Polynomial.X ^ i := rfl

/-- Explicit coefficient formula for `liftMonicPoly β`. -/
theorem coeff_liftMonicPoly {p : ℕ} (β : Polynomial (ZMod p)) (k : ℕ) :
    (liftMonicPoly β).coeff k =
      if k < β.natDegree then ((β.coeff k).val : ℤ) else if k = β.natDegree then 1 else 0 := by
  rw [liftMonicPoly_def, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < β.natDegree
  · simp only [hk, ↓reduceIte, show k ≠ β.natDegree by omega, zero_add]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [Ne.symm hik])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]
    simp
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_zero fun x hx ↦ by
      simp [show k ≠ x by have := Finset.mem_range.mp hx; omega], add_zero]

/-- For every `β ∈ (ZMod p)[X]`, `liftMonicPoly β` has the same `natDegree` as `β`. -/
@[simp] theorem natDegree_liftMonicPoly {p : ℕ} (β : Polynomial (ZMod p)) :
    (liftMonicPoly β).natDegree = β.natDegree := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero (by rw [coeff_liftMonicPoly]; simp))
  rw [coeff_liftMonicPoly]; simp [show ¬ N < β.natDegree by omega, show N ≠ β.natDegree by omega]

/-- For every `β ∈ (ZMod p)[X]`, `liftMonicPoly β` is monic in `ℤ[X]`. -/
@[simp] theorem monic_liftMonicPoly {p : ℕ} (β : Polynomial (ZMod p)) :
    (liftMonicPoly β).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_liftMonicPoly, coeff_liftMonicPoly]; simp

/-- Reducing `liftMonicPoly β` modulo `p` recovers any monic `β ∈ (ZMod p)[X]`. -/
@[simp] theorem map_liftMonicPoly {p : ℕ} [NeZero p] (β : Polynomial (ZMod p)) (hβ : β.Monic) :
    (liftMonicPoly β).map (Int.castRingHom (ZMod p)) = β := by
  ext k; rw [Polynomial.coeff_map, coeff_liftMonicPoly]
  split_ifs with hk hkeq
  · simp
  · subst hkeq; rw [← Polynomial.leadingCoeff, hβ.leadingCoeff]; simp
  · rw [map_zero]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- For `β : MonicIrredPoly (ZMod p)`, `liftMonicPoly β.1` reduces to an irreducible mod `p`. -/
@[simp] theorem irreducible_map_liftMonicPoly {p : ℕ} [Fact p.Prime]
    (β : MonicIrredPoly (ZMod p)) :
    Irreducible ((liftMonicPoly β.1).map (Int.castRingHom (ZMod p))) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [map_liftMonicPoly β.1 β.2.1]; exact β.2.2

/-- Polynomial `∑_{j < d} c_j X^j` of degree strictly below `d` attached to `c : Fin d → A`. -/
@[expose] noncomputable def finDegPoly {A : Type*} [CommRing A] {d : ℕ}
    (c : Fin d → A) : Polynomial A :=
  ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

theorem finDegPoly_def {A : Type*} [CommRing A] {d : ℕ} (c : Fin d → A) :
    finDegPoly c = ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) := rfl

/-- Explicit `k`-th coefficient of `finDegPoly c`. -/
theorem coeff_finDegPoly {A : Type*} [CommRing A] {d : ℕ} (c : Fin d → A) (k : ℕ) :
    (finDegPoly c).coeff k = if hk : k < d then c ⟨k, hk⟩ else 0 := by
  rw [finDegPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < d
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h : k = j.1 ↦ absurd (Fin.ext h.symm) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · simp only [hk, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- Degree bound `(finDegPoly c).degree < d` for `c : Fin d → A`. -/
theorem degree_finDegPoly_lt {A : Type*} [CommRing A] {d : ℕ} (c : Fin d → A) :
    (finDegPoly c).degree < (d : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
  simp [coeff_finDegPoly, show ¬ m < d by omega]

/-- Remainder of `finDegPoly c` modulo a monic polynomial `γ` of `natDegree` `d` is itself. -/
theorem finDegPoly_modByMonic {A : Type*} [CommRing A] {γ : Polynomial A}
    (hγ : γ.Monic) (c : Fin γ.natDegree → A) :
    finDegPoly c %ₘ γ = finDegPoly c := by
  by_cases hsub : Subsingleton A
  · exact Subsingleton.elim _ _
  · rw [not_subsingleton_iff_nontrivial] at hsub
    rcases Nat.eq_zero_or_pos γ.natDegree with hd0 | _
    · have hc0 : finDegPoly c = 0 := by ext k; rw [coeff_finDegPoly]; simp [hd0]
      rw [hc0, Polynomial.zero_modByMonic]
    · refine (Polynomial.modByMonic_eq_self_iff hγ).mpr ?_
      rw [Polynomial.degree_eq_natDegree hγ.ne_zero]; exact degree_finDegPoly_lt c

/-- Linear equivalence `(A[X] ⧸ Ideal.span {γ}) ≃ₗ[A] (Fin γ.natDegree → A)` for monic `γ`. -/
noncomputable def polyQuotMonicLinearEquiv {A : Type*} [CommRing A] {γ : Polynomial A}
    (hγ : γ.Monic) :
    (Polynomial A ⧸ Ideal.span {γ}) ≃ₗ[A] (Fin γ.natDegree → A) := by
  let Iγ : Ideal (Polynomial A) := Ideal.span {γ}
  let toCoeffAdd : Polynomial A →+ (Fin γ.natDegree → A) :=
    { toFun := fun f j ↦ (f %ₘ γ).coeff j.1
      map_zero' := by ext j; simp
      map_add' := fun f g ↦ by ext j; simp [Polynomial.add_modByMonic] }
  have hker : ∀ f ∈ Iγ, toCoeffAdd f = 0 := fun f hf ↦ by
    have h0 : f %ₘ γ = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hγ).mpr (Ideal.mem_span_singleton.mp hf)
    ext j; simp [toCoeffAdd, h0]
  let fwd : (Polynomial A ⧸ Iγ) →ₗ[A] (Fin γ.natDegree → A) :=
    { QuotientAddGroup.lift Iγ.toAddSubgroup toCoeffAdd hker with
      map_smul' := fun a q ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q; ext j
        change (((a • f) %ₘ γ).coeff j.1) = a * ((f %ₘ γ).coeff j.1)
        simp [Polynomial.smul_modByMonic] }
  let inv : (Fin γ.natDegree → A) →ₗ[A] (Polynomial A ⧸ Iγ) :=
    { toFun := fun c ↦ Ideal.Quotient.mk Iγ (finDegPoly c)
      map_add' := fun c₁ c₂ ↦ by
        rw [← map_add]; congr 1; ext k; simp [coeff_finDegPoly]; split_ifs <;> simp
      map_smul' := fun a c ↦ by
        simp only [RingHom.id_apply]
        rw [← Ideal.Quotient.mkₐ_eq_mk A Iγ, ← map_smul]
        congr 1; ext k; simp [coeff_finDegPoly] }
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun c ↦ ?_) (LinearMap.ext fun q ↦ ?_)
  · ext j; change ((finDegPoly c) %ₘ γ).coeff j.1 = c j
    rw [finDegPoly_modByMonic hγ]; simp [coeff_finDegPoly, j.isLt]
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk Iγ (finDegPoly fun j ↦ (f %ₘ γ).coeff j.1) = Ideal.Quotient.mk Iγ f
    by_cases hsub : Subsingleton A
    · have : Subsingleton (Polynomial A) := inferInstance
      exact congr_arg _ (Subsingleton.elim _ _)
    · rw [not_subsingleton_iff_nontrivial] at hsub
      have hrem : finDegPoly (fun j : Fin γ.natDegree ↦ (f %ₘ γ).coeff j.1) = f %ₘ γ := by
        ext k; rw [coeff_finDegPoly]; split_ifs with hk
        · rfl
        · symm; by_cases hr0 : f %ₘ γ = 0
          · simp [hr0]
          · have hdeg := Polynomial.degree_modByMonic_lt f hγ
            rw [Polynomial.degree_eq_natDegree hγ.ne_zero, Polynomial.degree_eq_natDegree hr0]
              at hdeg
            have hlt : (f %ₘ γ).natDegree < γ.natDegree := WithBot.coe_lt_coe.mp hdeg
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hrem, Ideal.Quotient.eq]; refine Ideal.mem_span_singleton.mpr ⟨-(f /ₘ γ), ?_⟩
      have hdiv := Polynomial.modByMonic_add_div f γ
      calc f %ₘ γ - f = f %ₘ γ - (f %ₘ γ + γ * (f /ₘ γ)) := by nth_rw 2 [← hdiv]
        _ = γ * -(f /ₘ γ) := by ring

/-- Ideal `(p, β)` of `ℤ[X]` generated by `(p : ℤ[X])` and `β ∈ ℤ[X]`. -/
@[expose] noncomputable def maxIdealZX (p : ℕ) (β : Polynomial ℤ) : Ideal (Polynomial ℤ) :=
  Ideal.span {(p : Polynomial ℤ), β}

theorem maxIdealZX_def (p : ℕ) (β : Polynomial ℤ) :
    maxIdealZX p β = Ideal.span {(p : Polynomial ℤ), β} := rfl

theorem natCast_mem_maxIdealZX (p : ℕ) (β : Polynomial ℤ) : (p : Polynomial ℤ) ∈ maxIdealZX p β :=
  Ideal.subset_span (by simp)

theorem poly_mem_maxIdealZX (p : ℕ) (β : Polynomial ℤ) : β ∈ maxIdealZX p β :=
  Ideal.subset_span (by simp)

/-- Every ideal `maxIdealZX p β` is finitely generated in `ℤ[X]`. -/
theorem fg_maxIdealZX (p : ℕ) (β : Polynomial ℤ) : (maxIdealZX p β).FG :=
  Submodule.fg_span (Set.toFinite _)

/-- A polynomial in `ℤ[X]` vanishing modulo `m` lies in `Ideal.span {(m : ℤ[X])}`. -/
theorem mem_span_natCast_poly_of_map_zmod_eq_zero {m : ℕ} {f : Polynomial ℤ}
    (hf : f.map (Int.castRingHom (ZMod m)) = 0) :
    f ∈ Ideal.span {(m : Polynomial ℤ)} := by
  rw [Ideal.mem_span_singleton]
  have hdvd : ∀ k : ℕ, (m : ℤ) ∣ f.coeff k := fun k ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff k) m).mp
      (by simpa [Polynomial.coeff_map] using congr_arg (fun g ↦ g.coeff k) hf)
  choose q hq using hdvd
  refine ⟨∑ k ∈ f.support, Polynomial.monomial k (q k), ?_⟩
  rw [(map_natCast Polynomial.C m).symm, Finset.mul_sum]
  conv_lhs => rw [f.as_sum_support]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hq k, Polynomial.C_mul_monomial]

/-- Lift invariance of `maxIdealZX p β`: equal mod-`p` reductions give equal ideals in `ℤ[X]`. -/
theorem maxIdealZX_eq_of_map_eq {p : ℕ} {β₁ β₂ : Polynomial ℤ}
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p))) :
    maxIdealZX p β₁ = maxIdealZX p β₂ := by
  have hle : ∀ {g₁ g₂ : Polynomial ℤ},
      g₁.map (Int.castRingHom (ZMod p)) = g₂.map (Int.castRingHom (ZMod p)) →
      maxIdealZX p g₁ ≤ maxIdealZX p g₂ := fun {g₁ g₂} hg ↦ by
    rw [maxIdealZX_def, Ideal.span_le]; intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact natCast_mem_maxIdealZX p g₂
    · rw [Set.mem_singleton_iff.mp hx]
      have hsub : g₁ - g₂ ∈ maxIdealZX p g₂ :=
        Ideal.span_mono (by simp : ({(p : Polynomial ℤ)} : Set _) ⊆ {(p : Polynomial ℤ), g₂})
          (mem_span_natCast_poly_of_map_zmod_eq_zero (by rw [Polynomial.map_sub, hg, sub_self]))
      simpa using add_mem hsub (poly_mem_maxIdealZX p g₂)
  exact le_antisymm (hle h) (hle h.symm)

/-- Ring isomorphism `(ℤ[X] ⧸ Ideal.span {(m : ℤ[X]), γ}) ≃+* ((ZMod m)[X] ⧸ Ideal.span {γ mod m})`.
-/
private noncomputable def quotSpanNatPolyHom (m : ℕ) (γ : Polynomial ℤ) :
    Polynomial ℤ →+*
      (Polynomial (ZMod m) ⧸ Ideal.span {γ.map (Int.castRingHom (ZMod m))}) :=
  (Ideal.Quotient.mk (Ideal.span {γ.map (Int.castRingHom (ZMod m))})).comp
    (Polynomial.mapRingHom (Int.castRingHom (ZMod m)))

private theorem surjective_quotSpanNatPolyHom (m : ℕ) (γ : Polynomial ℤ) :
    Function.Surjective (quotSpanNatPolyHom m γ) :=
  Ideal.Quotient.mk_surjective.comp
    (Polynomial.map_surjective (Int.castRingHom (ZMod m)) ZMod.intCast_surjective)

private theorem ker_quotSpanNatPolyHom (m : ℕ) (γ : Polynomial ℤ) :
    RingHom.ker (quotSpanNatPolyHom m γ) = Ideal.span {(m : Polynomial ℤ), γ} := by
  let πm : Polynomial ℤ →+* Polynomial (ZMod m) := Polynomial.mapRingHom (Int.castRingHom (ZMod m))
  have hπm_surj : Function.Surjective πm :=
    Polynomial.map_surjective (Int.castRingHom (ZMod m)) ZMod.intCast_surjective
  let J : Ideal (Polynomial (ZMod m)) := Ideal.span {γ.map (Int.castRingHom (ZMod m))}
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr fun x hx ↦ ?_)
  · rw [RingHom.mem_ker, quotSpanNatPolyHom, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hf
    obtain ⟨qbar, hqbar⟩ := hf; obtain ⟨q, rfl⟩ := hπm_surj qbar
    have hdiff : f - γ * q ∈ Ideal.span {(m : Polynomial ℤ), γ} :=
      Ideal.span_mono (by simp : ({(m : Polynomial ℤ)} : Set _) ⊆ {(m : Polynomial ℤ), γ})
        (mem_span_natCast_poly_of_map_zmod_eq_zero (by
          rw [Polynomial.coe_mapRingHom] at hqbar
          rw [Polynomial.map_sub, Polynomial.map_mul, hqbar, ← Polynomial.coe_mapRingHom,
            sub_self]))
    have hγmem : γ ∈ Ideal.span {(m : Polynomial ℤ), γ} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton γ))
    simpa using add_mem hdiff (Ideal.mul_mem_right q _ hγmem)
  · rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rw [SetLike.mem_coe, RingHom.mem_ker, quotSpanNatPolyHom, RingHom.comp_apply]
      change Ideal.Quotient.mk J ((m : Polynomial ℤ).map (Int.castRingHom (ZMod m))) = 0
      rw [Polynomial.map_natCast, ← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero,
        map_zero]
    · rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, RingHom.mem_ker, quotSpanNatPolyHom,
        RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _

/-- Ring isomorphism `(ℤ[X] ⧸ Ideal.span {(m : ℤ[X]), γ}) ≃+* ((ZMod m)[X] ⧸ Ideal.span {γ mod m})`.
-/
noncomputable def quotSpanNatPolyEquiv (m : ℕ) (γ : Polynomial ℤ) :
    (Polynomial ℤ ⧸ Ideal.span {(m : Polynomial ℤ), γ}) ≃+*
      (Polynomial (ZMod m) ⧸ Ideal.span {γ.map (Int.castRingHom (ZMod m))}) :=
  (Ideal.quotEquivOfEq (ker_quotSpanNatPolyHom m γ).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_quotSpanNatPolyHom m γ))

@[simp] theorem quotSpanNatPolyEquiv_mk (m : ℕ) (γ f : Polynomial ℤ) :
    quotSpanNatPolyEquiv m γ (Ideal.Quotient.mk (Ideal.span {(m : Polynomial ℤ), γ}) f) =
      Ideal.Quotient.mk _ (f.map (Int.castRingHom (ZMod m))) := by
  dsimp [quotSpanNatPolyEquiv]
  change (RingHom.quotientKerEquivOfSurjective (surjective_quotSpanNatPolyHom m γ))
    ((Ideal.quotEquivOfEq (ker_quotSpanNatPolyHom m γ).symm)
      (Ideal.Quotient.mk (Ideal.span {(m : Polynomial ℤ), γ}) f)) = _
  rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]; rfl

/-- Canonical ring isomorphism `(ℤ[X] ⧸ maxIdealZX p β) ≃+* ((ZMod p)[X] ⧸ (β mod p))`. -/
noncomputable def quotMaxIdealZXEquiv (p : ℕ) (β : Polynomial ℤ) :
    (Polynomial ℤ ⧸ maxIdealZX p β) ≃+*
      (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))}) :=
  quotSpanNatPolyEquiv p β

@[simp] theorem quotMaxIdealZXEquiv_mk (p : ℕ) (β f : Polynomial ℤ) :
    quotMaxIdealZXEquiv p β (Ideal.Quotient.mk (maxIdealZX p β) f) =
      Ideal.Quotient.mk _ (f.map (Int.castRingHom (ZMod p))) :=
  quotSpanNatPolyEquiv_mk p β f

/-- When `p` is prime and `β mod p` is irreducible in `(ZMod p)[X]`, `maxIdealZX p β` is maximal. -/
theorem isMaximal_maxIdealZX (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    (maxIdealZX p β).IsMaximal := by
  let _ : (Ideal.span {β.map (Int.castRingHom (ZMod p))}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
  let _ : Field (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))}) :=
    Ideal.Quotient.field _
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    (MulEquiv.isField (Field.toIsField _) (quotMaxIdealZXEquiv p β).toMulEquiv)

/-- Pigeonhole inclusion `(Ideal.span {a, b}) ^ (m + n) ≤ Ideal.span {a ^ m, b ^ n}`. -/
theorem span_pair_pow_add_le {R : Type*} [CommRing R] (a b : R) (m n : ℕ) :
    (Ideal.span ({a, b} : Set R)) ^ (m + n) ≤ Ideal.span ({a ^ m, b ^ n} : Set R) := by
  have hpair : Ideal.span ({a, b} : Set R) = Ideal.span {a} + Ideal.span {b} := by
    rw [Ideal.span_insert, Submodule.add_eq_sup]
  have hpair' : Ideal.span ({a ^ m, b ^ n} : Set R) = Ideal.span {a ^ m} + Ideal.span {b ^ n} := by
    rw [Ideal.span_insert, Submodule.add_eq_sup]
  rw [hpair, hpair', Commute.add_pow (Commute.all _ _)]
  refine Finset.sum_induction _ (· ≤ Ideal.span {a ^ m} + Ideal.span {b ^ n})
    (fun _ _ h₁ h₂ ↦ by rw [Submodule.add_eq_sup]; exact sup_le h₁ h₂) (by simp) fun i _ ↦ ?_
  refine Ideal.mul_le_left.trans ?_
  rw [Submodule.add_eq_sup]
  rcases le_or_gt m i with hmi | him
  · exact le_sup_of_le_left (Ideal.mul_le_left.trans
      ((Ideal.pow_le_pow_right hmi).trans (Ideal.span_singleton_pow a m).le))
  · exact le_sup_of_le_right (Ideal.mul_le_right.trans
      ((Ideal.pow_le_pow_right (by omega : n ≤ m + n - i)).trans
        (Ideal.span_singleton_pow b n).le))

/-- Finiteness of `ℤ[X] ⧸ Ideal.span {((p ^ N : ℕ) : ℤ[X]), β ^ M}` for prime `p` and monic `β`. -/
theorem finite_quot_span_pow_nat_poly (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hβ : β.Monic) (N M : ℕ) :
    Finite (Polynomial ℤ ⧸ Ideal.span {((p ^ N : ℕ) : Polynomial ℤ), β ^ M}) := by
  let _ : NeZero (p ^ N) := ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv _
    ((quotSpanNatPolyEquiv (p ^ N) (β ^ M)).toEquiv.trans
      (polyQuotMonicLinearEquiv ((hβ.pow M).map _)).toEquiv).symm

/-- For prime `p` and monic `β ∈ ℤ[X]`, every quotient `ℤ[X] ⧸ (maxIdealZX p β) ^ k` is finite. -/
theorem finite_poly_quot_pow (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hβ : β.Monic) (k : ℕ) :
    Finite (Polynomial ℤ ⧸ (maxIdealZX p β) ^ k) := by
  have hle : Ideal.span {((p ^ k : ℕ) : Polynomial ℤ), β ^ k} ≤ (maxIdealZX p β) ^ k := by
    rw [Ideal.span_le]; intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rw [Nat.cast_pow]; exact Ideal.pow_mem_pow (natCast_mem_maxIdealZX p β) k
    · rw [Set.mem_singleton_iff.mp hx]; exact Ideal.pow_mem_pow (poly_mem_maxIdealZX p β) k
  have : Finite (Polynomial ℤ ⧸ Ideal.span {((p ^ k : ℕ) : Polynomial ℤ), β ^ k}) :=
    finite_quot_span_pow_nat_poly p hβ k k
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)

/-- Index type `Σ p : Nat.Primes, MonicIrredPoly (ZMod p.1)` for maximal ideals of `ℤ[X]`. -/
abbrev PrimeIrredIdx : Type := Σ p : Nat.Primes, MonicIrredPoly (ZMod p.1)

instance instCountablePrimeIrredIdx : Countable PrimeIrredIdx := by
  have : ∀ p : Nat.Primes, Countable (MonicIrredPoly (ZMod p.1)) := fun p ↦ by
    let _ : Fact p.1.Prime := ⟨p.2⟩
    let e : (Σ d : ℕ, (Fin d → ZMod p.1)) → Polynomial (ZMod p.1) :=
      fun ⟨d, c⟩ ↦ ((equivMonicNatDegree (ZMod p.1) d).symm c).1
    have hsurj : ∀ β : MonicIrredPoly (ZMod p.1), ∃ s, e s = β.1 := fun β ↦
      ⟨⟨β.1.natDegree, equivMonicNatDegree (ZMod p.1) β.1.natDegree ⟨β.1, β.2.1, rfl⟩⟩,
        congr_arg Subtype.val
          ((equivMonicNatDegree (ZMod p.1) β.1.natDegree).symm_apply_apply ⟨β.1, β.2.1, rfl⟩)⟩
    choose g hg using hsurj
    exact Function.Injective.countable (f := g) fun β₁ β₂ h ↦
      Subtype.ext (by rw [← hg β₁, ← hg β₂, h])
  infer_instance

/-- The maximal ideal `(p, liftMonicPoly β)` of `ℤ[X]` attached to `idx : PrimeIrredIdx`. -/
@[expose] noncomputable def maxIdealZXAt (idx : PrimeIrredIdx) : Ideal (Polynomial ℤ) :=
  maxIdealZX idx.1.1 (liftMonicPoly idx.2.1)

theorem maxIdealZXAt_def (idx : PrimeIrredIdx) :
    maxIdealZXAt idx = maxIdealZX idx.1.1 (liftMonicPoly idx.2.1) := rfl

/-- Every `maxIdealZXAt idx` is a maximal ideal of `ℤ[X]`. -/
theorem isMaximal_maxIdealZXAt (idx : PrimeIrredIdx) : (maxIdealZXAt idx).IsMaximal :=
  let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
  isMaximal_maxIdealZX idx.1.1 (irreducible_map_liftMonicPoly idx.2)

/-- Every power `(maxIdealZXAt idx) ^ k` has finite quotient in `ℤ[X]`. -/
theorem finite_quot_maxIdealZXAt_pow (idx : PrimeIrredIdx) (k : ℕ) :
    Finite (Polynomial ℤ ⧸ (maxIdealZXAt idx) ^ k) :=
  let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
  finite_poly_quot_pow idx.1.1 (monic_liftMonicPoly idx.2.1) k

/-- Injectivity of `maxIdealZXAt` on `PrimeIrredIdx`. -/
theorem maxIdealZXAt_injective : Function.Injective maxIdealZXAt := by
  rintro ⟨p₁, β₁⟩ ⟨p₂, β₂⟩ h
  have hcomap : ∀ idx : PrimeIrredIdx,
      (maxIdealZXAt idx).comap (Polynomial.C : ℤ →+* Polynomial ℤ) =
        Ideal.span {(idx.1.1 : ℤ)} := fun idx ↦ by
    have hp_max : (Ideal.span {(idx.1.1 : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.mpr (by simpa using idx.1.2)).irreducible
    have hle : Ideal.span {(idx.1.1 : ℤ)} ≤
        (maxIdealZXAt idx).comap (Polynomial.C : ℤ →+* Polynomial ℤ) := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Polynomial.C_eq_natCast]
      exact natCast_mem_maxIdealZX idx.1.1 _
    have hne_top : (maxIdealZXAt idx).comap (Polynomial.C : ℤ →+* Polynomial ℤ) ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one, Ideal.mem_comap, map_one]
      exact fun h1 ↦ (isMaximal_maxIdealZXAt idx).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    exact (hp_max.eq_of_le hne_top hle).symm
  have hp_ideal : Ideal.span {(p₁.1 : ℤ)} = Ideal.span {(p₂.1 : ℤ)} := by
    rw [← hcomap ⟨p₁, β₁⟩, ← hcomap ⟨p₂, β₂⟩, h]
  have hp_eq : p₁ = p₂ := by
    have hm₁ : (p₂.1 : ℤ) ∈ Ideal.span {(p₁.1 : ℤ)} := hp_ideal ▸ Ideal.mem_span_singleton_self _
    have hm₂ : (p₁.1 : ℤ) ∈ Ideal.span {(p₂.1 : ℤ)} :=
      hp_ideal.symm ▸ Ideal.mem_span_singleton_self _
    exact Subtype.ext (Nat.dvd_antisymm
      (Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp hm₁))
      (Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp hm₂)))
  subst hp_eq
  let _ : Fact p₁.1.Prime := ⟨p₁.2⟩
  have : NeZero p₁.1 := ⟨p₁.2.ne_zero⟩
  have hdvd : ∀ {γ₁ γ₂ : MonicIrredPoly (ZMod p₁.1)},
      maxIdealZX p₁.1 (liftMonicPoly γ₁.1) ≤ maxIdealZX p₁.1 (liftMonicPoly γ₂.1) →
      γ₂.1 ∣ γ₁.1 := fun {γ₁ γ₂} hle ↦ by
    have hmem : liftMonicPoly γ₁.1 ∈ maxIdealZX p₁.1 (liftMonicPoly γ₂.1) :=
      hle (poly_mem_maxIdealZX p₁.1 _)
    have hq0 : quotMaxIdealZXEquiv p₁.1 (liftMonicPoly γ₂.1)
        (Ideal.Quotient.mk _ (liftMonicPoly γ₁.1)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [quotMaxIdealZXEquiv_mk, map_liftMonicPoly γ₁.1 γ₁.2.1, map_liftMonicPoly γ₂.1 γ₂.2.1,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq0
    exact hq0
  have hβ_eq : β₁.1 = β₂.1 :=
    Polynomial.eq_of_monic_of_associated β₁.2.1 β₂.2.1
      (associated_of_dvd_dvd (hdvd h.symm.le) (hdvd h.le))
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hβ_eq))

/-- Surjectivity of `maxIdealZXAt` onto all maximal ideals `M` of `ℤ[X]` with finite quotient. -/
theorem exists_primeIrredIdx_of_isMaximal (M : Ideal (Polynomial ℤ)) (hM : M.IsMaximal)
    (hfin : Finite (Polynomial ℤ ⧸ M)) :
    ∃ idx : PrimeIrredIdx, maxIdealZXAt idx = M := by
  let _ : Ideal.IsPrime M := hM.isPrime
  let P : Ideal ℤ := M.comap (Polynomial.C : ℤ →+* Polynomial ℤ)
  have hP_prime : P.IsPrime := Ideal.IsPrime.comap Polynomial.C
  obtain ⟨a, haP⟩ := Submodule.IsPrincipal.principal P
  have haP' : P = Ideal.span {a} := haP
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hinj : Function.Injective ((Ideal.Quotient.mk M).comp Polynomial.C) := by
      rw [RingHom.injective_iff_ker_eq_bot]; ext z
      simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        ← Ideal.mem_comap, show M.comap Polynomial.C = P from rfl, haP',
        Ideal.mem_span_singleton, zero_dvd_iff, Ideal.mem_bot]
    have : Finite ℤ := Finite.of_injective _ hinj
    exact not_finite ℤ
  have hp_int : Prime a := by
    rw [haP'] at hP_prime; exact (Ideal.span_singleton_prime ha0).mp hP_prime
  let p : Nat.Primes := ⟨a.natAbs, Int.prime_iff_natAbs_prime.mp hp_int⟩
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have : NeZero p.1 := ⟨p.2.ne_zero⟩
  have hp_span : P = Ideal.span {(p.1 : ℤ)} := by rw [haP']; exact (Int.span_natAbs a).symm
  have hp_mem : (p.1 : Polynomial ℤ) ∈ M := by
    have : (p.1 : ℤ) ∈ P := hp_span ▸ Ideal.mem_span_singleton_self _
    rwa [Ideal.mem_comap, Polynomial.C_eq_natCast] at this
  let πp : Polynomial ℤ →+* Polynomial (ZMod p.1) :=
    Polynomial.mapRingHom (Int.castRingHom (ZMod p.1))
  have hπp_surj : Function.Surjective πp :=
    Polynomial.map_surjective (Int.castRingHom (ZMod p.1)) ZMod.intCast_surjective
  have hker_le : RingHom.ker πp ≤ M := fun f hf ↦
    (Ideal.span_singleton_le_iff_mem M).mpr hp_mem (mem_span_natCast_poly_of_map_zmod_eq_zero hf)
  let J : Ideal (Polynomial (ZMod p.1)) := M.map πp
  have hJ_max : J.IsMaximal := hM.map_of_surjective_of_ker_le hπp_surj hker_le
  have hJ_comap : J.comap πp = M := by
    rw [Ideal.comap_map_of_surjective' πp hπp_surj, sup_eq_left.mpr hker_le]
  obtain ⟨g, hgJ⟩ := Submodule.IsPrincipal.principal J
  have hgJ' : J = Ideal.span {g} := hgJ
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hinj : Function.Injective (Ideal.Quotient.mk J) := by
      rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker, hgJ', Ideal.span_singleton_eq_bot]
    have hJ_fin : Finite (Polynomial (ZMod p.1) ⧸ J) := by
      refine Finite.of_surjective (Ideal.Quotient.lift M ((Ideal.Quotient.mk J).comp πp)
        fun f hf ↦ ?_) fun q ↦ ?_
      · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_map_of_mem πp hf
      · obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨f, rfl⟩ := hπp_surj h; exact ⟨Ideal.Quotient.mk M f, rfl⟩
    have : Infinite (Polynomial (ZMod p.1)) := Polynomial.infinite
    have : Finite (Polynomial (ZMod p.1)) := Finite.of_injective _ hinj
    exact not_finite (Polynomial (ZMod p.1))
  let β₀ : Polynomial (ZMod p.1) := g * Polynomial.C g.leadingCoeff⁻¹
  have hβ₀_mon : β₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0)]
  have hunit : IsUnit (Polynomial.C g.leadingCoeff⁻¹ : Polynomial (ZMod p.1)) :=
    IsUnit.map Polynomial.C (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)))
  have hJ_span : J = Ideal.span {β₀} := by
    rw [hgJ']; exact (Ideal.span_singleton_mul_right_unit hunit g).symm
  have hβ₀_irr : Irreducible β₀ := by
    have hJ_prime : J.IsPrime := hJ_max.isPrime
    rw [hJ_span] at hJ_prime
    exact ((Ideal.span_singleton_prime hβ₀_mon.ne_zero).mp hJ_prime).irreducible
  refine ⟨⟨p, ⟨β₀, hβ₀_mon, hβ₀_irr⟩⟩, ?_⟩
  rw [maxIdealZXAt_def, ← hJ_comap, hJ_span]; ext f
  change f ∈ maxIdealZX p.1 (liftMonicPoly β₀) ↔ πp f ∈ Ideal.span {β₀}
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  have heq : (quotMaxIdealZXEquiv p.1 (liftMonicPoly β₀)
      (Ideal.Quotient.mk (maxIdealZX p.1 (liftMonicPoly β₀)) f) = 0) ↔
      (Ideal.Quotient.mk (Ideal.span {β₀}) (πp f) = 0) := by
    rw [quotMaxIdealZXEquiv_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      map_liftMonicPoly β₀ hβ₀_mon]; rfl
  exact (map_eq_zero_iff (quotMaxIdealZXEquiv p.1 (liftMonicPoly β₀))
    (quotMaxIdealZXEquiv p.1 (liftMonicPoly β₀)).injective).symm.trans heq

/-! ### Local piece ring `LocalPieceRing p β` (`R_{p, β}`) and algebraic API -/

/-- The `(p, β)`-adic completion `R_{p, β} = \widehat{ℤ[X]}_{(p, β)}` of `ℤ[X]`. -/
@[expose] def LocalPieceRing (p : ℕ) (β : Polynomial ℤ) : Type :=
  AdicCompletion (maxIdealZX p β) (Polynomial ℤ)

theorem LocalPieceRing_def (p : ℕ) (β : Polynomial ℤ) :
    LocalPieceRing p β = AdicCompletion (maxIdealZX p β) (Polynomial ℤ) := rfl

namespace LocalPieceRing

noncomputable instance instCommRing (p : ℕ) (β : Polynomial ℤ) : CommRing (LocalPieceRing p β) :=
  inferInstanceAs (CommRing (AdicCompletion (maxIdealZX p β) (Polynomial ℤ)))

noncomputable instance instAlgebraPolyInt (p : ℕ) (β : Polynomial ℤ) :
    Algebra (Polynomial ℤ) (LocalPieceRing p β) :=
  inferInstanceAs (Algebra (Polynomial ℤ) (AdicCompletion (maxIdealZX p β) (Polynomial ℤ)))

instance instIsNoetherianRing (p : ℕ) (β : Polynomial ℤ) :
    IsNoetherianRing (LocalPieceRing p β) :=
  inferInstanceAs (IsNoetherianRing (AdicCompletion (maxIdealZX p β) (Polynomial ℤ)))

/-- Canonical `ℤ[X]`-algebra identification with `AdicCompletion (maxIdealZX p β) (Polynomial ℤ)`.
-/
@[expose] noncomputable def equivAdicCompletion (p : ℕ) (β : Polynomial ℤ) :
    LocalPieceRing p β ≃ₐ[Polynomial ℤ] AdicCompletion (maxIdealZX p β) (Polynomial ℤ) :=
  AlgEquiv.refl

/-- Level-`n` quotient evaluation `LocalPieceRing p β →ₐ[ℤ[X]] ℤ[X] ⧸ (maxIdealZX p β) ^ n`. -/
@[expose] noncomputable def evalₐ (p : ℕ) (β : Polynomial ℤ) (n : ℕ) :
    LocalPieceRing p β →ₐ[Polynomial ℤ] Polynomial ℤ ⧸ (maxIdealZX p β) ^ n :=
  AdicCompletion.evalₐ (maxIdealZX p β) n

theorem evalₐ_algebraMap (p : ℕ) (β : Polynomial ℤ) (n : ℕ) (f : Polynomial ℤ) :
    evalₐ p β n (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f) =
      Ideal.Quotient.mk ((maxIdealZX p β) ^ n) f :=
  AdicCompletion.evalₐ_of (maxIdealZX p β) n f

@[ext] theorem ext {p : ℕ} {β : Polynomial ℤ} {x y : LocalPieceRing p β}
    (h : ∀ n : ℕ, evalₐ p β n x = evalₐ p β n y) : x = y :=
  AdicCompletion.ext_evalₐ h

theorem factor_evalₐ (p : ℕ) (β : Polynomial ℤ) {m n : ℕ} (hle : m ≤ n) (x : LocalPieceRing p β) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (evalₐ p β n x) = evalₐ p β m x :=
  factor_evalₐ_of_le (maxIdealZX p β) hle x

end LocalPieceRing

private noncomputable def adicPolyIdealCongr {I₁ I₂ : Ideal (Polynomial ℤ)} (h : I₁ = I₂) :
    AdicCompletion I₁ (Polynomial ℤ) ≃ₐ[Polynomial ℤ] AdicCompletion I₂ (Polynomial ℤ) :=
  h ▸ AlgEquiv.refl

private theorem evalₐ_adicPolyIdealCongr {I₁ I₂ : Ideal (Polynomial ℤ)} (h : I₁ = I₂)
    (n : ℕ) (x : AdicCompletion I₁ (Polynomial ℤ)) :
    AdicCompletion.evalₐ I₂ n (adicPolyIdealCongr h x) =
      Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (congr_arg (· ^ n) h)
        (AdicCompletion.evalₐ I₁ n x) := by
  subst h; obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I₁ n x)
  change AdicCompletion.evalₐ I₁ n x =
    Ideal.quotientEquivAlgOfEq (Polynomial ℤ) rfl (AdicCompletion.evalₐ I₁ n x)
  rw [← hf]; rfl

/-- Canonical `ℤ[X]`-algebra congruence `LocalPieceRing p β₁ ≃ₐ[ℤ[X]] LocalPieceRing p β₂`
whenever `β₁` and `β₂` have the same reduction modulo `p`. -/
noncomputable def localPieceRingCongr {p : ℕ} {β₁ β₂ : Polynomial ℤ}
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p))) :
    LocalPieceRing p β₁ ≃ₐ[Polynomial ℤ] LocalPieceRing p β₂ :=
  adicPolyIdealCongr (maxIdealZX_eq_of_map_eq h)

@[simp] theorem evalₐ_localPieceRingCongr {p : ℕ} {β₁ β₂ : Polynomial ℤ}
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p)))
    (n : ℕ) (x : LocalPieceRing p β₁) :
    LocalPieceRing.evalₐ p β₂ n (localPieceRingCongr h x) =
      Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (congr_arg (· ^ n) (maxIdealZX_eq_of_map_eq h))
        (LocalPieceRing.evalₐ p β₁ n x) :=
  evalₐ_adicPolyIdealCongr (maxIdealZX_eq_of_map_eq h) n x

private noncomputable def zmodPowToQuotIdealPow (p : ℕ) (I : Ideal (Polynomial ℤ))
    (hp : (p : Polynomial ℤ) ∈ I) (n : ℕ) :
    ZMod (p ^ n) →+* Polynomial ℤ ⧸ I ^ n :=
  (Ideal.Quotient.lift (Ideal.span {((p ^ n : ℕ) : ℤ)})
    (Int.castRingHom (Polynomial ℤ ⧸ I ^ n)) fun z hz ↦ by
      rw [Ideal.mem_span_singleton] at hz; obtain ⟨q, rfl⟩ := hz; rw [map_mul, map_natCast]
      have hp0 : ((p ^ n : ℕ) : Polynomial ℤ ⧸ I ^ n) = 0 := by
        change Ideal.Quotient.mk (I ^ n) ((p ^ n : ℕ) : Polynomial ℤ) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]; exact Ideal.pow_mem_pow hp n
      rw [hp0, zero_mul]).comp (Int.quotientSpanNatEquivZMod (p ^ n)).symm.toRingHom

private theorem zmodPowToQuotIdealPow_intCast (p : ℕ) (I : Ideal (Polynomial ℤ))
    (hp : (p : Polynomial ℤ) ∈ I) (n : ℕ) (z : ℤ) :
    zmodPowToQuotIdealPow p I hp n (z : ZMod (p ^ n)) = (z : Polynomial ℤ ⧸ I ^ n) := by
  unfold zmodPowToQuotIdealPow
  have hsymm : (Int.quotientSpanNatEquivZMod (p ^ n)).symm (z : ZMod (p ^ n)) =
      Ideal.Quotient.mk _ z :=
    (Int.quotientSpanNatEquivZMod (p ^ n)).injective (by rw [RingEquiv.apply_symm_apply]; rfl)
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hsymm,
    Ideal.Quotient.lift_mk, eq_intCast]

private theorem zmodPowToQuotIdealPow_compat (p : ℕ) [Fact p.Prime] (I : Ideal (Polynomial ℤ))
    (hp : (p : Polynomial ℤ) ∈ I) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow I hle).comp
      ((zmodPowToQuotIdealPow p I hp n).comp (PadicInt.toZModPow n)) =
      (zmodPowToQuotIdealPow p I hp m).comp (PadicInt.toZModPow m) := by
  ext z; obtain ⟨a, ha⟩ := ZMod.intCast_surjective (PadicInt.toZModPow n z)
  have hcast := PadicInt.cast_toZModPow m n hle z
  rw [← ha, ZMod.cast_intCast (pow_dvd_pow p hle)] at hcast
  simp only [RingHom.comp_apply, ← ha, ← hcast, zmodPowToQuotIdealPow_intCast]
  exact map_intCast (Ideal.Quotient.factorPow I hle) a

private noncomputable def padicToAdicPoly (p : ℕ) [Fact p.Prime] (I : Ideal (Polynomial ℤ))
    (hp : (p : Polynomial ℤ) ∈ I) :
    ℤ_[p] →+* AdicCompletion I (Polynomial ℤ) :=
  AdicCompletion.liftRingHom I
    (fun n ↦ (zmodPowToQuotIdealPow p I hp n).comp (PadicInt.toZModPow n))
    (zmodPowToQuotIdealPow_compat p I hp)

private theorem adicPolyIdealCongr_padicToAdicPoly {p : ℕ} [Fact p.Prime]
    {I₁ I₂ : Ideal (Polynomial ℤ)} (h : I₁ = I₂)
    (hp₁ : (p : Polynomial ℤ) ∈ I₁) (hp₂ : (p : Polynomial ℤ) ∈ I₂) (z : ℤ_[p]) :
    adicPolyIdealCongr h (padicToAdicPoly p I₁ hp₁ z) = padicToAdicPoly p I₂ hp₂ z := by
  subst h; rfl

/-- Canonical ring homomorphism `ℤ_[p] →+* LocalPieceRing p β` induced by `p^n ∈ (p, β)^n`. -/
noncomputable def padicToLocalPieceRing (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) :
    ℤ_[p] →+* LocalPieceRing p β :=
  padicToAdicPoly p (maxIdealZX p β) (natCast_mem_maxIdealZX p β)

namespace LocalPieceRing

noncomputable instance instAlgebraPadicInt (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) :
    Algebra ℤ_[p] (LocalPieceRing p β) := (padicToLocalPieceRing p β).toAlgebra

instance instIsScalarTowerIntPadic (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) :
    IsScalarTower ℤ ℤ_[p] (LocalPieceRing p β) :=
  IsScalarTower.of_algebraMap_eq fun z ↦ by simp

/-- Level-`n` evaluation of `algebraMap ℤ_[p] (LocalPieceRing p β) z` via an integer lift `a`. -/
theorem evalₐ_algebraMap_padicInt_of_eq (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (n : ℕ) (z : ℤ_[p]) {a : ℤ} (ha : (a : ZMod (p ^ n)) = PadicInt.toZModPow n z) :
    evalₐ p β n (algebraMap ℤ_[p] (LocalPieceRing p β) z) =
      (a : Polynomial ℤ ⧸ (maxIdealZX p β) ^ n) := by
  change AdicCompletion.evalₐ (maxIdealZX p β) n
    (padicToAdicPoly p (maxIdealZX p β) (natCast_mem_maxIdealZX p β) z) = _
  rw [padicToAdicPoly, AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply, ← ha,
    zmodPowToQuotIdealPow_intCast]

end LocalPieceRing

/-- Canonical `ℤ_[p]`-algebra homomorphism `ℤ_[p][X] →ₐ[ℤ_[p]] LocalPieceRing p β` sending `X` to
`algebraMap ℤ[X] (LocalPieceRing p β) X`. -/
@[expose] noncomputable def polyPadicToLocalPieceRing (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) :
    Polynomial ℤ_[p] →ₐ[ℤ_[p]] LocalPieceRing p β :=
  Polynomial.aeval (algebraMap (Polynomial ℤ) (LocalPieceRing p β) Polynomial.X)

namespace LocalPieceRing

noncomputable instance instAlgebraPolyPadicInt (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) :
    Algebra (Polynomial ℤ_[p]) (LocalPieceRing p β) :=
  (polyPadicToLocalPieceRing p β).toRingHom.toAlgebra

instance instIsScalarTowerPadicPolyPadic (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) :
    IsScalarTower ℤ_[p] (Polynomial ℤ_[p]) (LocalPieceRing p β) :=
  IsScalarTower.of_algebraMap_eq fun z ↦
    (Polynomial.aeval_C (algebraMap (Polynomial ℤ) (LocalPieceRing p β) Polynomial.X) z).symm

@[simp] theorem algebraMap_polyPadic_X (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) :
    algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) Polynomial.X =
      algebraMap (Polynomial ℤ) (LocalPieceRing p β) Polynomial.X :=
  Polynomial.aeval_X _

@[simp] theorem algebraMap_polyPadic_C (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) (z : ℤ_[p]) :
    algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) (Polynomial.C z) =
      algebraMap ℤ_[p] (LocalPieceRing p β) z :=
  Polynomial.aeval_C _ z

/-- Compatibility between `algebraMap ℤ[X] (LocalPieceRing p β)` and
`algebraMap ℤ_[p][X] (LocalPieceRing p β)` along `Polynomial.map (algebraMap ℤ ℤ_[p])`. -/
theorem algebraMap_polyPadic_map_int (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (f : Polynomial ℤ) :
    algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) (f.map (algebraMap ℤ ℤ_[p])) =
      algebraMap (Polynomial ℤ) (LocalPieceRing p β) f := by
  induction f using Polynomial.induction_on' with
  | add g h hg hh => rw [Polynomial.map_add, map_add, map_add, hg, hh]
  | monomial k a =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        algebraMap_polyPadic_C, algebraMap_polyPadic_X]
      congr 1
      rw [← IsScalarTower.algebraMap_apply ℤ ℤ_[p] (LocalPieceRing p β)]
      simp

@[simp] theorem algebraMap_polyPadic_map_intCast (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (f : Polynomial ℤ) :
    algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) (f.map (Int.castRingHom ℤ_[p])) =
      algebraMap (Polynomial ℤ) (LocalPieceRing p β) f :=
  algebraMap_polyPadic_map_int p β f

end LocalPieceRing

@[simp] theorem localPieceRingCongr_algebraMap_padicInt {p : ℕ} [Fact p.Prime]
    {β₁ β₂ : Polynomial ℤ}
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p))) (z : ℤ_[p]) :
    localPieceRingCongr h (algebraMap ℤ_[p] (LocalPieceRing p β₁) z) =
      algebraMap ℤ_[p] (LocalPieceRing p β₂) z :=
  adicPolyIdealCongr_padicToAdicPoly (maxIdealZX_eq_of_map_eq h)
    (natCast_mem_maxIdealZX p β₁) (natCast_mem_maxIdealZX p β₂) z

@[simp] theorem localPieceRingCongr_algebraMap_polyPadic {p : ℕ} [Fact p.Prime]
    {β₁ β₂ : Polynomial ℤ}
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p)))
    (Q : Polynomial ℤ_[p]) :
    localPieceRingCongr h (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β₁) Q) =
      algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β₂) Q := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | monomial k z =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, map_mul,
        map_pow, LocalPieceRing.algebraMap_polyPadic_C, LocalPieceRing.algebraMap_polyPadic_C,
        LocalPieceRing.algebraMap_polyPadic_X, LocalPieceRing.algebraMap_polyPadic_X,
        localPieceRingCongr_algebraMap_padicInt, AlgEquiv.commutes]

/-- When `p` is prime and `β mod p` is irreducible in `(ZMod p)[X]`, `LocalPieceRing p β` is local.
-/
theorem isLocalRing_localPieceRing (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    IsLocalRing (LocalPieceRing p β) := by
  let _ : (maxIdealZX p β).IsMaximal := isMaximal_maxIdealZX p hirr
  let m : Ideal (AdicCompletion (maxIdealZX p β) (Polynomial ℤ)) :=
    (maxIdealZX p β).map
      (algebraMap (Polynomial ℤ) (AdicCompletion (maxIdealZX p β) (Polynomial ℤ)))
  have hm : m.IsMaximal :=
    AdicCompletion.isMaximal_map_of_le (maxIdealZX p β) (maxIdealZX p β) le_rfl (fg_maxIdealZX p β)
  have hc : IsAdicComplete m (AdicCompletion (maxIdealZX p β) (Polynomial ℤ)) :=
    AdicCompletion.isAdicComplete_self (maxIdealZX p β) (fg_maxIdealZX p β)
  exact @isLocalRing_of_isAdicComplete_maximal _ _ m hm hc

namespace LocalPieceRing

instance instIsLocalRingLift (p : ℕ) [Fact p.Prime] (β : MonicIrredPoly (ZMod p)) :
    IsLocalRing (LocalPieceRing p (liftMonicPoly β.1)) :=
  isLocalRing_localPieceRing p (irreducible_map_liftMonicPoly β)

end LocalPieceRing

/-- The maximal ideal of `LocalPieceRing p β` equals the extension of `maxIdealZX p β`. -/
theorem maximalIdeal_localPieceRing_eq_map (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] :
    IsLocalRing.maximalIdeal (LocalPieceRing p β) =
      (maxIdealZX p β).map (algebraMap (Polynomial ℤ) (LocalPieceRing p β)) := by
  let _ : (maxIdealZX p β).IsMaximal := isMaximal_maxIdealZX p hirr
  have hmax : ((maxIdealZX p β).map
      (algebraMap (Polynomial ℤ) (LocalPieceRing p β))).IsMaximal :=
    AdicCompletion.isMaximal_map_of_le (maxIdealZX p β) (maxIdealZX p β) le_rfl (fg_maxIdealZX p β)
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

/-- Explicit generators `(p, β)` of the maximal ideal of `LocalPieceRing p β`. -/
theorem maximalIdeal_localPieceRing (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] :
    IsLocalRing.maximalIdeal (LocalPieceRing p β) =
      Ideal.span {(p : LocalPieceRing p β), algebraMap (Polynomial ℤ) (LocalPieceRing p β) β} := by
  rw [maximalIdeal_localPieceRing_eq_map p hirr, maxIdealZX_def, Ideal.map_span]
  simp [Set.image_insert_eq]

/-- Kernel of `LocalPieceRing.evalₐ p β n` equals `(IsLocalRing.maximalIdeal _) ^ n`. -/
theorem ker_evalₐ_localPieceRing (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] (n : ℕ) :
    RingHom.ker (LocalPieceRing.evalₐ p β n).toRingHom =
      (IsLocalRing.maximalIdeal (LocalPieceRing p β)) ^ n := by
  rw [maximalIdeal_localPieceRing_eq_map p hirr]
  exact ker_evalₐ_eq_map_pow (maxIdealZX p β) (fg_maxIdealZX p β) n

/-- Level-`1` quotient evaluation `LocalPieceRing p β →ₐ[ℤ[X]] ℤ[X] ⧸ maxIdealZX p β`. -/
@[expose] noncomputable def evalOneₐ_localPieceRing (p : ℕ) (β : Polynomial ℤ) :
    LocalPieceRing p β →ₐ[Polynomial ℤ] Polynomial ℤ ⧸ maxIdealZX p β :=
  (AdicCompletion.evalOneₐ (maxIdealZX p β)).comp (LocalPieceRing.equivAdicCompletion p β).toAlgHom

private theorem surjective_evalOneₐ_localPieceRing (p : ℕ) (β : Polynomial ℤ) :
    Function.Surjective (evalOneₐ_localPieceRing p β) :=
  (AdicCompletion.evalOneₐ_surjective (maxIdealZX p β)).comp
    (LocalPieceRing.equivAdicCompletion p β).surjective

private theorem ker_evalOneₐ_localPieceRing (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] :
    RingHom.ker (evalOneₐ_localPieceRing p β) =
      IsLocalRing.maximalIdeal (LocalPieceRing p β) := by
  rw [maximalIdeal_localPieceRing_eq_map p hirr]
  exact AdicCompletion.ker_evalOneₐ_eq_map (maxIdealZX p β) (fg_maxIdealZX p β)

/-- Canonical `ℤ[X]`-algebra isomorphism from `ResidueField (LocalPieceRing p β)` to
`ℤ[X] ⧸ maxIdealZX p β`. -/
noncomputable def residueFieldAlgEquivQuotMaxIdealZX (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] :
    IsLocalRing.ResidueField (LocalPieceRing p β) ≃ₐ[Polynomial ℤ]
      (Polynomial ℤ ⧸ maxIdealZX p β) :=
  (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (ker_evalOneₐ_localPieceRing p hirr).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_evalOneₐ_localPieceRing p β))

@[simp] theorem residueFieldAlgEquivQuotMaxIdealZX_algebraMap (p : ℕ) [Fact p.Prime]
    {β : Polynomial ℤ} (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] (f : Polynomial ℤ) :
    residueFieldAlgEquivQuotMaxIdealZX p hirr
      (IsLocalRing.residue (LocalPieceRing p β)
        (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f)) =
      Ideal.Quotient.mk (maxIdealZX p β) f := by
  dsimp [residueFieldAlgEquivQuotMaxIdealZX]
  change (Ideal.quotientKerAlgEquivOfSurjective (surjective_evalOneₐ_localPieceRing p β))
      ((Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (ker_evalOneₐ_localPieceRing p hirr).symm)
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (LocalPieceRing p β))
          (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f))) = _
  rw [Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]
  exact AdicCompletion.evalOneₐ_of (maxIdealZX p β) f

/-- Canonical ring isomorphism between `IsLocalRing.ResidueField (LocalPieceRing p β)` and
`(ZMod p)[X] ⧸ Ideal.span {β mod p}`. -/
noncomputable def residueFieldEquivPolyZModQuot (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] :
    IsLocalRing.ResidueField (LocalPieceRing p β) ≃+*
      (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))}) :=
  (residueFieldAlgEquivQuotMaxIdealZX p hirr).toRingEquiv.trans (quotMaxIdealZXEquiv p β)

@[simp] theorem residueFieldEquivPolyZModQuot_algebraMap (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] (f : Polynomial ℤ) :
    residueFieldEquivPolyZModQuot p hirr
      (IsLocalRing.residue (LocalPieceRing p β)
        (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f)) =
      Ideal.Quotient.mk _ (f.map (Int.castRingHom (ZMod p))) := by
  dsimp [residueFieldEquivPolyZModQuot]
  rw [residueFieldAlgEquivQuotMaxIdealZX_algebraMap, quotMaxIdealZXEquiv_mk]

/-- Finiteness of the residue field of `LocalPieceRing p β`. -/
theorem finite_residueField_localPieceRing (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] :
    Finite (IsLocalRing.ResidueField (LocalPieceRing p β)) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv _
    ((residueFieldEquivPolyZModQuot p hirr).toEquiv.trans
      (polyQuotMonicLinearEquiv (hβ.map _)).toEquiv).symm

/-- Exact cardinality `p ^ β.natDegree` of `IsLocalRing.ResidueField (LocalPieceRing p β)`. -/
theorem natCard_residueField_localPieceRing (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] :
    Nat.card (IsLocalRing.ResidueField (LocalPieceRing p β)) = p ^ β.natDegree := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdeg : (β.map (Int.castRingHom (ZMod p))).natDegree = β.natDegree :=
    Polynomial.Monic.natDegree_map hβ (Int.castRingHom (ZMod p))
  calc Nat.card (IsLocalRing.ResidueField (LocalPieceRing p β))
      = Nat.card (Fin (β.map (Int.castRingHom (ZMod p))).natDegree → ZMod p) :=
        Nat.card_congr ((residueFieldEquivPolyZModQuot p hirr).toEquiv.trans
          (polyQuotMonicLinearEquiv (hβ.map _)).toEquiv)
    _ = p ^ β.natDegree := by rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, hdeg]

/-- `Fintype.card` version of `natCard_residueField_localPieceRing`. -/
theorem card_residueField_localPieceRing (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)]
    [Fintype (IsLocalRing.ResidueField (LocalPieceRing p β))] :
    Fintype.card (IsLocalRing.ResidueField (LocalPieceRing p β)) = p ^ β.natDegree := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_residueField_localPieceRing p hβ hirr

/-- Scoped `ℤ[X]`-algebra structure on `(ZMod p)[X]` via coefficient reduction modulo `p`,
endowing quotients `(ZMod p)[X] ⧸ Ideal.span {g}` with their canonical `ℤ[X]`-module structure. -/
noncomputable scoped instance instAlgebraPolyIntPolyZMod (p : ℕ) :
    Algebra (Polynomial ℤ) (Polynomial (ZMod p)) :=
  (Polynomial.mapRingHom (Int.castRingHom (ZMod p))).toAlgebra

/-- Canonical `ℤ[X]`-algebra isomorphism between `IsLocalRing.ResidueField (LocalPieceRing p β)`
and `(ZMod p)[X] ⧸ Ideal.span {β mod p}`. -/
noncomputable def residueFieldAlgEquivPolyZModQuot (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    [IsLocalRing (LocalPieceRing p β)] :
    IsLocalRing.ResidueField (LocalPieceRing p β) ≃ₐ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))}) :=
  { residueFieldEquivPolyZModQuot p hirr with
    commutes' := fun f ↦ by
      change residueFieldEquivPolyZModQuot p hirr
          (IsLocalRing.residue (LocalPieceRing p β)
            (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f)) =
        Ideal.Quotient.mk _ (f.map (Int.castRingHom (ZMod p)))
      exact residueFieldEquivPolyZModQuot_algebraMap p hirr f }

end Papers.arxiv_2603_26932

end
