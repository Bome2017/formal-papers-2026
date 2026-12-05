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

public import Papers.arxiv_2603_26932.BoundedDimWalkProbs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bounded-Dimension Local Ideal-Haar Discriminant Probabilities

This module formalizes the `1 × 1` local ideal-Haar cokernel isomorphism probability evaluations
for the discriminant events in Section 4.4 of Nikita Lvov and Alexander Van Werde, *On the
satisfaction frequency of spectral characterization conditions* (`arXiv:2603.26932v1`), under
standard Lean axioms.

## Main declarations

* `symMatrix_one_mod_p_iso_fq_prob`: `1 × 1` ideal-Haar probability `1 - 1 / q` that
  `matrixCoker K ⧸ (p • ⊤) ≃ₗ[ℤ[X]] 𝔽_q` (`lem: CokMp_Fq`).
* `symMatrix_one_d2_iso_prob`: `1 × 1` ideal-Haar probability `(1 / q) * (1 - 1 / q)^2` of the
  joint `D_p^2` event `matrixCoker K ⧸ (p • ⊤) ≃ₗ[ℤ[X]] 𝔽_p[X] / (β^2)` and
  `matrixCoker K ⧸ (β • ⊤) ≃ₗ[ℤ[X]] 𝔽_q` (`lem: D2`).

## Source correspondence

* Section 4.4 (`lem: CokMp_Fq`, `lem: D2`): `symMatrix_one_mod_p_iso_fq_prob`,
  `symMatrix_one_d2_iso_prob`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix Polynomial MeasureTheory
open scoped ENNReal Topology Pointwise

section BoundedDimDiscriminantProbs

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
  (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))

local notation "𝒪" => LocalPieceRingBorel p β hβ hirr
local notation "𝔪" => IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr)
local notation "𝔽" => IsLocalRing.ResidueField (LocalPieceRingBorel p β hβ hirr)
local notation "βbar" => Polynomial.map (Int.castRingHom (ZMod p)) β

private noncomputable def matrixCokerOneModElemEquiv (k r₀ : 𝒪) :
    (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ k) ⧸
        (r₀ • (⊤ : Submodule 𝒪 (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ k)))))
      ≃ₗ[𝒪] (𝒪 ⧸ Ideal.span {r₀, k}) := by
  let X : Matrix (Fin 1) (Fin 1) 𝒪 := Matrix.of fun (_ _ : Fin 1) ↦ k
  let J : Ideal 𝒪 := Ideal.span {r₀, k}
  let φ : (Fin 1 → 𝒪) →ₗ[𝒪] (𝒪 ⧸ J) := (Submodule.mkQ J).comp (LinearMap.proj (0 : Fin 1))
  have hker_X : LinearMap.range X.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk J ((X *ᵥ u) 0) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simp only [X, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
    exact Ideal.mul_mem_right (u 0) J (Ideal.subset_span (by simp))
  let ψ : matrixCoker X →ₗ[𝒪] (𝒪 ⧸ J) := Submodule.liftQ _ φ hker_X
  have hker_r : (r₀ • (⊤ : Submodule 𝒪 (matrixCoker X))) ≤ LinearMap.ker ψ := by
    rintro _ ⟨q, -, rfl⟩
    obtain ⟨w, rfl⟩ := matrixCokerMk_surjective X q
    rw [LinearMap.mem_ker, DistribSMul.toLinearMap_apply, LinearMap.map_smul]
    change Ideal.Quotient.mk J (r₀ * w 0) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ J (Ideal.subset_span (by simp))
  let π : (matrixCoker X ⧸ (r₀ • (⊤ : Submodule 𝒪 (matrixCoker X)))) →ₗ[𝒪] (𝒪 ⧸ J) :=
    Submodule.liftQ _ ψ hker_r
  have hπ_surj : Function.Surjective π := fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Submodule.mkQ _ (matrixCokerMk X (fun _ ↦ a)), rfl⟩
  have hπ_ker : LinearMap.ker π = ⊥ := by
    rw [eq_bot_iff]; intro q hq
    obtain ⟨q₀, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨w, rfl⟩ := matrixCokerMk_surjective X q₀
    rw [LinearMap.mem_ker] at hq
    have hmem : w 0 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hq
    rw [Ideal.mem_span_pair] at hmem
    obtain ⟨u, v, huv⟩ := hmem
    have hw : matrixCokerMk X w = r₀ • matrixCokerMk X (fun _ ↦ u) := by
      rw [← LinearMap.map_smul, ← sub_eq_zero, ← map_sub, matrixCokerMk_eq_zero_iff]
      refine ⟨fun _ ↦ v, ?_⟩
      ext i; fin_cases i
      change (X *ᵥ fun _ ↦ v) 0 = w 0 - r₀ * u
      simp only [X, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
      rw [← huv]; ring
    rw [Submodule.mem_bot, ← LinearMap.mem_ker, Submodule.ker_mkQ, hw]
    exact ⟨matrixCokerMk X (fun _ ↦ u), Submodule.mem_top, rfl⟩
  exact LinearEquiv.ofBijective π ⟨LinearMap.ker_eq_bot.mp hπ_ker, hπ_surj⟩

private noncomputable def matrixCokerOneModPolyEquiv (k : 𝒪) (r : Polynomial ℤ) :
    (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ k) ⧸
        (r • (⊤ : Submodule (Polynomial ℤ) (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ k)))))
      ≃ₗ[Polynomial ℤ]
    (𝒪 ⧸ Ideal.span {algebraMap (Polynomial ℤ) 𝒪 r, k}) :=
  (quotSMulTopPolyEquivLocal (R := 𝒪) r).trans
    ((matrixCokerOneModElemEquiv p β hβ hirr k (algebraMap (Polynomial ℤ) 𝒪 r)).restrictScalars
      (Polynomial ℤ))

private noncomputable def quotSpanNatBetaPowEquiv {m : ℕ} (hm : 1 ≤ m) :
    (𝒪 ⧸ Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β ^ m}) ≃ₐ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ m}) := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  let J : Ideal 𝒪 := Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β ^ m}
  have hm_le : (maxIdealZX p β) ^ m ≤ Ideal.span {(p : Polynomial ℤ), β ^ m} :=
    span_pair_pow_le_right (p : Polynomial ℤ) β hm
  let eqβm : (Polynomial (ZMod p) ⧸ Ideal.span {(β ^ m).map (Int.castRingHom (ZMod p))}) ≃+*
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ m}) :=
    Ideal.quotEquivOfEq (by rw [Polynomial.map_pow])
  let ψRing : 𝒪 →+* (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ m}) :=
    eqβm.toRingHom.comp ((quotSpanNatPolyEquiv p (β ^ m)).toRingHom.comp
      ((Ideal.Quotient.factor hm_le).comp
        ((LocalPieceRing.evalₐ p β m).toRingHom.comp
          (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr).toRingHom)))
  let ψ : 𝒪 →ₐ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ m}) :=
    { ψRing with
      commutes' := fun f ↦ by
        change eqβm (quotSpanNatPolyEquiv p (β ^ m) (Ideal.Quotient.factor hm_le
          (LocalPieceRing.evalₐ p β m (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f)))) = _
        rw [LocalPieceRing.evalₐ_algebraMap, Ideal.Quotient.factor_mk, quotSpanNatPolyEquiv_mk]
        change Ideal.Quotient.mk _ (f.map (Int.castRingHom (ZMod p))) = _
        rfl }
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨gbar, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨f, hf⟩ :=
      Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective gbar
    refine ⟨algebraMap (Polynomial ℤ) 𝒪 f, ?_⟩
    rw [ψ.commutes]
    change Ideal.Quotient.mk _ (f.map (Int.castRingHom (ZMod p))) = _; rw [hf]
  have hψ_ker : RingHom.ker ψ.toRingHom = J := by
    have hJ_le : J ≤ RingHom.ker ψ.toRingHom := by
      rw [Ideal.span_le]; intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ← map_natCast (algebraMap (Polynomial ℤ) 𝒪) p, ψ.commutes]
        change Ideal.Quotient.mk _ ((p : Polynomial ℤ).map (Int.castRingHom (ZMod p))) = 0
        simp
      · rw [Set.mem_singleton_iff.mp hx', SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, ← map_pow, ψ.commutes]
        change Ideal.Quotient.mk _ ((β ^ m).map (Int.castRingHom (ZMod p))) = 0
        rw [Polynomial.map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
    refine le_antisymm (fun x hx ↦ ?_) hJ_le
    let x₀ : LocalPieceRing p β := LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (LocalPieceRing.evalₐ p β m x₀)
    have hdiff_ker : x - algebraMap (Polynomial ℤ) 𝒪 f ∈ 𝔪 ^ m := by
      change LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
          (x - algebraMap (Polynomial ℤ) 𝒪 f) ∈
        (IsLocalRing.maximalIdeal (LocalPieceRing p β)) ^ m
      rw [← ker_evalₐ_localPieceRing p hirr m, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sub, AlgEquiv.commutes, map_sub,
        LocalPieceRing.evalₐ_algebraMap, hf, sub_self]
    have hpow_le : 𝔪 ^ m ≤ J := by
      have h𝔪_eq : 𝔪 = Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β} := by
        rw [← maximal_generators_eq p β hβ hirr]
        congr 1; ext y; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact or_congr eq_comm eq_comm
      rw [h𝔪_eq]
      exact span_pair_pow_le_right (p : 𝒪) (algebraMap (Polynomial ℤ) 𝒪 β) hm
    have hdiff_J : x - algebraMap (Polynomial ℤ) 𝒪 f ∈ J := hpow_le hdiff_ker
    have hf0 : ψ (algebraMap (Polynomial ℤ) 𝒪 f) = 0 := by
      have hx0 : ψ x = 0 := hx
      have hsub0 : ψ (x - algebraMap (Polynomial ℤ) 𝒪 f) = 0 := hJ_le hdiff_J
      rw [show algebraMap (Polynomial ℤ) 𝒪 f = x - (x - algebraMap (Polynomial ℤ) 𝒪 f) by abel,
        map_sub, hx0, hsub0, sub_self]
    rw [ψ.commutes] at hf0
    change Ideal.Quotient.mk _ (f.map (Int.castRingHom (ZMod p))) = 0 at hf0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← Polynomial.map_pow] at hf0
    obtain ⟨qbar, hqbar⟩ := hf0
    obtain ⟨q, rfl⟩ :=
      Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective qbar
    have hfp0 : (f - β ^ m * q).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hqbar, sub_self]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (mem_span_natCast_poly_of_map_zmod_eq_zero hfp0)
    have hf_J : algebraMap (Polynomial ℤ) 𝒪 f ∈ J := by
      rw [show f = (p : Polynomial ℤ) * u + β ^ m * q by linear_combination hu,
        map_add, map_mul, map_mul, map_natCast, map_pow]
      exact add_mem (Ideal.mul_mem_right _ J (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ J
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rw [show x = (x - algebraMap (Polynomial ℤ) 𝒪 f) + algebraMap (Polynomial ℤ) 𝒪 f by abel]
    exact add_mem hdiff_J hf_J
  exact (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) hψ_ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hψ_surj)

private noncomputable def quotIdealEquivOfEqPoly {I J : Ideal 𝒪} (h : I = J) :
    (𝒪 ⧸ I) ≃ₗ[Polynomial ℤ] (𝒪 ⧸ J) :=
  (Submodule.quotEquivOfEq (I : Submodule 𝒪 𝒪) (J : Submodule 𝒪 𝒪)
    (congrArg (fun K : Ideal 𝒪 ↦ (K : Submodule 𝒪 𝒪)) h)).restrictScalars (Polynomial ℤ)

private lemma natCard_cotangent_snd_ne_zero :
    Nat.card { u : Fin 2 → 𝔽 | u 1 ≠ 0 } = (p ^ β.natDegree) * (p ^ β.natDegree - 1) := by
  classical
  let _ : Fintype 𝔽 :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
      rw [natCard_residueField_localPieceRingBorel]
      exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have hbijS : { u : Fin 2 → 𝔽 | u 1 ≠ 0 } ≃
      ↥(Set.univ : Set 𝔽) × ↥({ c : 𝔽 | c ≠ 0 } : Set 𝔽) :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨⟨u 0, Set.mem_univ _⟩, ⟨u 1, hu⟩⟩
      invFun := fun ab ↦ ⟨![ab.1.1, ab.2.1], ab.2.2⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hcard_ne0 : Nat.card ({ c : 𝔽 | c ≠ 0 } : Set 𝔽) = p ^ β.natDegree - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun x : 𝔽 ↦ x ∈ ({ c : 𝔽 | c ≠ 0 } : Set 𝔽))) =
        Finset.univ.erase (0 : 𝔽) := by
      ext x; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ (0 : 𝔽)), Finset.card_univ,
      ← Nat.card_eq_fintype_card, natCard_residueField_localPieceRingBorel]
  rw [Nat.card_congr hbijS, Nat.card_prod, Nat.card_congr (Equiv.Set.univ 𝔽),
    natCard_residueField_localPieceRingBorel, hcard_ne0]

/-- Lemma 4.15 (`lem: CokMp_Fq`, `main.tex` lines 1290–1294): `1 × 1` ideal-Haar probability of
`matrixCoker K ⧸ (p • ⊤) ≃ₗ[ℤ[X]] 𝔽_q` equals `1 - 1 / q`. -/
theorem symMatrix_one_mod_p_iso_fq_prob :
    (symMatrixMeasure (idealHaar 𝔪) 1).real
      { K | Nonempty ((matrixCoker (K.map Subtype.val).1 ⧸
          ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ)
            (matrixCoker (K.map Subtype.val).1))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } =
      1 - 1 / ((p : ℝ) ^ β.natDegree) := by
  have hmpK := measurePreserving_symMatrixOne_eval p β hβ hirr
  let S : Set (Fin 2 → 𝔽) := { u | u 1 ≠ 0 }
  let A : Set ↥𝔪 :=
    { k | cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) k) ∈ S }
  have hpre : { K : SymMatrix ↥𝔪 1 | Nonempty ((matrixCoker (K.map Subtype.val).1 ⧸
        ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ)
          (matrixCoker (K.map Subtype.val).1))))
      ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } =
      (fun K : SymMatrix ↥𝔪 1 ↦ K.1 0 0) ⁻¹' A := by
    ext K; simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, S]
    have hmat : (K.map Subtype.val).1 = Matrix.of (fun (_ _ : Fin 1) ↦ (K.1 0 0).1) := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hmat]
    have hJ : Ideal.span {algebraMap (Polynomial ℤ) 𝒪 (p : Polynomial ℤ), (K.1 0 0).1} =
        Ideal.span {(p : 𝒪), (K.1 0 0).1} := by rw [map_natCast]
    let e1' := (matrixCokerOneModPolyEquiv p β hβ hirr (K.1 0 0).1 (p : Polynomial ℤ)).trans
      (quotIdealEquivOfEqPoly p β hβ hirr hJ)
    have hiff1 : Nonempty ((matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ (K.1 0 0).1) ⧸
          ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ)
            (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ (K.1 0 0).1)))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) ↔
        Ideal.span {(p : 𝒪), (K.1 0 0).1} = 𝔪 := by
      rw [← quot_ideal_iso_fq_iff p β hβ hirr (Ideal.span {(p : 𝒪), (K.1 0 0).1})]
      exact ⟨fun ⟨e⟩ ↦ ⟨e1'.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨e1'.trans e⟩⟩
    rw [hiff1]
    let k_p : ↥𝔪 := ⟨(p : 𝒪), natCast_mem_maximal_localPiece p β hβ hirr⟩
    have hkp_coord : cotangentEquivResidueFin2 p β hβ hirr
        (Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) k_p) = ![1, 0] := by
      have h0 := cotangentEquivResidueFin2_linearComb p β hβ hirr 1 0
      simp only [mul_one, mul_zero, add_zero, map_one, map_zero] at h0
      exact h0
    change Ideal.span {k_p.1, (K.1 0 0).1} = 𝔪 ↔ _
    rw [ideal_pair_span_eq_maximal_iff_cotangent p β hβ hirr k_p (K.1 0 0),
      cotangentCoordAddHom_apply, cotangentCoordAddHom_apply, hkp_coord,
      span_pair_fin2_eq_top_iff]
    refine ⟨fun ⟨_, hnot⟩ h1 ↦ hnot ?_, fun h1 ↦ ⟨?_, fun hmem ↦ h1 ?_⟩⟩
    · rw [Submodule.mem_span_singleton]
      refine ⟨(cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ _ (K.1 0 0))) 0, ?_⟩
      ext i; fin_cases i
      · simp
      · simpa using h1.symm
    · intro h0; exact one_ne_zero (congr_fun h0 0)
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc1 := congr_fun hc 1; simp at hc1; exact hc1.symm
  have hA_meas : MeasurableSet A := by
    have hpreA : A = cotangentCoordAddHom p β hβ hirr ⁻¹' S := by
      ext k; simp only [A, Set.mem_ofPred_eq, Set.mem_preimage]; rw [cotangentCoordAddHom_apply]
    rw [hpreA]; exact (isOpen_cotangentCoord_preimage p β hβ hirr S).measurableSet
  rw [hpre, Measure.real, hmpK.measure_preimage hA_meas.nullMeasurableSet,
    idealHaar_cotangent_preimage, natCard_cotangent_snd_ne_zero p β hβ hirr]
  have hq_pos : (0 : ℝ) < (p : ℝ) ^ β.natDegree :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hq1 : 1 ≤ p ^ β.natDegree := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_sub hq1]
  simp only [Nat.cast_pow, Nat.cast_one]
  field_simp [hq_pos.ne']

/-- Lemma 4.16 (`lem: D2`, `main.tex` lines 1312–1320): `1 × 1` ideal-Haar probability of the joint
`D_p^2` event equals `(1 / q) * (1 - 1 / q)^2`. -/
theorem symMatrix_one_d2_iso_prob :
    (symMatrixMeasure (idealHaar 𝔪) 1).real
      { K | Nonempty ((matrixCoker (K.map Subtype.val).1 ⧸
            ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ)
              (matrixCoker (K.map Subtype.val).1))))
          ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 2})) ∧
        Nonempty ((matrixCoker (K.map Subtype.val).1 ⧸
            (β • (⊤ : Submodule (Polynomial ℤ)
              (matrixCoker (K.map Subtype.val).1))))
          ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } =
      (1 / ((p : ℝ) ^ β.natDegree)) * (1 - 1 / ((p : ℝ) ^ β.natDegree)) ^ 2 := by
  have hmpK := measurePreserving_symMatrixOne_eval p β hβ hirr
  let aGen : Fin 2 → 𝒪 := ![(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β]
  have haGen : Ideal.span (Set.range aGen) = 𝔪 := maximal_generators_eq p β hβ hirr
  have hmap_gen := map_pi_ringHaar_idealSum_eq_idealHaar haGen
  let sumMap : (Fin 2 → 𝒪) → ↥𝔪 := fun H ↦
    ⟨∑ j : Fin 2, aGen j * H j,
      by rw [← SetLike.mem_coe, ← range_idealLinearComb_eq haGen]; exact ⟨H, rfl⟩⟩
  have hsumMap_meas : Measurable sumMap :=
    ((continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_apply j)).subtype_mk _).measurable
  have h𝔪_eq : 𝔪 = Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β} := by
    rw [← haGen]; congr 1; ext y
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, aGen]
    exact or_congr eq_comm eq_comm
  have hcoeff_iff : ∀ H : Fin 2 → 𝒪,
      (Nonempty ((matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ (sumMap H).1) ⧸
          ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ)
            (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ (sumMap H).1)))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 2})) ∧
      Nonempty ((matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ (sumMap H).1) ⧸
          (β • (⊤ : Submodule (Polynomial ℤ)
            (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ (sumMap H).1)))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar}))) ↔
      (H 0 ∉ 𝔪 ∧ ∃ h1 : H 1 ∈ 𝔪,
        cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ _ ⟨H 1, h1⟩) 1 ≠ 0) := by
    intro H
    have hk_eq : (sumMap H).1 = (p : 𝒪) * H 0 + algebraMap (Polynomial ℤ) 𝒪 β * H 1 := by
      simp [sumMap, aGen, Fin.sum_univ_two]
    have hcond2 : Nonempty ((matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ (sumMap H).1) ⧸
          (β • (⊤ : Submodule (Polynomial ℤ)
            (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ (sumMap H).1)))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) ↔ H 0 ∉ 𝔪 := by
      let e1 := matrixCokerOneModPolyEquiv p β hβ hirr (sumMap H).1 β
      have hJ_iff : Nonempty ((𝒪 ⧸ Ideal.span {algebraMap (Polynomial ℤ) 𝒪 β, (sumMap H).1})
          ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) ↔
          Ideal.span {algebraMap (Polynomial ℤ) 𝒪 β, (sumMap H).1} = 𝔪 :=
        quot_ideal_iso_fq_iff p β hβ hirr _
      have heqv_cond : Nonempty ((matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ (sumMap H).1) ⧸
            (β • (⊤ : Submodule (Polynomial ℤ)
              (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ (sumMap H).1)))))
          ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) ↔
          Ideal.span {algebraMap (Polynomial ℤ) 𝒪 β, (sumMap H).1} = 𝔪 := by
        rw [← hJ_iff]; exact ⟨fun ⟨e⟩ ↦ ⟨e1.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨e1.trans e⟩⟩
      rw [heqv_cond]
      let k_β : ↥𝔪 := ⟨algebraMap (Polynomial ℤ) 𝒪 β, poly_mem_maximal_localPiece p β hβ hirr⟩
      have hkβ_coord : cotangentEquivResidueFin2 p β hβ hirr
          (Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) k_β) = ![0, 1] := by
        have h1 := cotangentEquivResidueFin2_linearComb p β hβ hirr 0 1
        simp only [mul_zero, mul_one, zero_add, map_zero, map_one] at h1
        exact h1
      have hsum_coord : cotangentEquivResidueFin2 p β hβ hirr
          (Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) (sumMap H)) =
          ![IsLocalRing.residue 𝒪 (H 0), IsLocalRing.residue 𝒪 (H 1)] := by
        have hlin := cotangentEquivResidueFin2_linearComb p β hβ hirr (H 0) (H 1)
        exact (congr_arg (cotangentEquivResidueFin2 p β hβ hirr)
          (congr_arg Submodule.Quotient.mk (Subtype.ext hk_eq))).trans hlin
      change Ideal.span {k_β.1, (sumMap H).1} = 𝔪 ↔ _
      rw [ideal_pair_span_eq_maximal_iff_cotangent p β hβ hirr k_β (sumMap H),
        cotangentCoordAddHom_apply, cotangentCoordAddHom_apply, hkβ_coord, hsum_coord,
        span_pair_fin2_eq_top_iff]
      refine ⟨fun ⟨_, hnot⟩ h0_mem ↦ hnot ?_, fun h0_not ↦ ⟨?_, fun hmem ↦ h0_not ?_⟩⟩
      · rw [Submodule.mem_span_singleton]
        refine ⟨IsLocalRing.residue 𝒪 (H 1), ?_⟩
        ext i; fin_cases i
        · simp [(IsLocalRing.residue_eq_zero_iff (H 0)).mpr h0_mem]
        · simp
      · intro h0; exact one_ne_zero (congr_fun h0 1)
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        have hc0 := congr_fun hc 0; simp at hc0
        exact (IsLocalRing.residue_eq_zero_iff (H 0)).mp hc0.symm
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hH0, hH1, hcoord1⟩ ↦ ?_⟩
    · have hH0 : H 0 ∉ 𝔪 := hcond2.mp h2
      have hH1 : H 1 ∈ 𝔪 := by
        by_contra hH1_not
        let hU1 : IsUnit (H 1) := (IsLocalRing.notMem_maximalIdeal).mp hH1_not
        have hmem_k : (sumMap H).1 ∈ Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β} := by
          rw [hk_eq]
          exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        have hJ_sub : Ideal.span {(p : 𝒪), (sumMap H).1} =
            Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β} := by
          refine le_antisymm (Ideal.span_le.mpr fun x hx ↦ ?_) (Ideal.span_le.mpr fun x hx ↦ ?_)
          · rcases Set.mem_insert_iff.mp hx with rfl | hx'
            · exact Ideal.subset_span (by simp)
            · rw [Set.mem_singleton_iff.mp hx']; exact hmem_k
          · rcases Set.mem_insert_iff.mp hx with rfl | hx'
            · exact Ideal.subset_span (by simp)
            · rw [Set.mem_singleton_iff.mp hx']
              have hβ_eq : algebraMap (Polynomial ℤ) 𝒪 β =
                  ((hU1.unit⁻¹ : 𝒪ˣ) : 𝒪) * ((sumMap H).1 - (p : 𝒪) * H 0) := by
                rw [hk_eq, add_sub_cancel_left, ← mul_assoc,
                  mul_comm _ (algebraMap (Polynomial ℤ) 𝒪 β),
                  mul_assoc (algebraMap (Polynomial ℤ) 𝒪 β), hU1.val_inv_mul, mul_one]
              rw [hβ_eq]
              exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span (by simp))
                (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
        obtain ⟨e⟩ := h1
        have hp_cast : Ideal.span {algebraMap (Polynomial ℤ) 𝒪 (p : Polynomial ℤ), (sumMap H).1} =
            Ideal.span {(p : 𝒪), (sumMap H).1} := by rw [map_natCast]
        let e1 := (matrixCokerOneModPolyEquiv p β hβ hirr (sumMap H).1 (p : Polynomial ℤ)).trans
          (quotIdealEquivOfEqPoly p β hβ hirr hp_cast)
        have hJ_pow1 : Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β ^ 1} =
            Ideal.span {(p : 𝒪), (sumMap H).1} := by rw [pow_one]; exact hJ_sub.symm
        let e_fq := ((quotSpanNatBetaPowEquiv p β hβ hirr (le_refl 1)).toLinearEquiv).symm.trans
          ((quotIdealEquivOfEqPoly p β hβ hirr hJ_pow1).trans (e1.symm.trans e))
        have hcard1 : Nat.card (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 1}) =
            p ^ β.natDegree := by rw [natCard_polyZModQuot_pow p β hβ 1, pow_one]
        have hcard2 : Nat.card (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 2}) =
            (p ^ β.natDegree) ^ 2 := natCard_polyZModQuot_pow p β hβ 2
        have hce := Nat.card_congr e_fq.toEquiv
        rw [hcard1, hcard2] at hce
        have hgt1 : 1 < p ^ β.natDegree :=
          one_lt_pow₀ (Fact.out : p.Prime).one_lt
            (Nat.ne_of_gt (natDegree_pos_of_monic_irreducible_mod p hβ hirr))
        nlinarith
      refine ⟨hH0, hH1, ?_⟩
      intro hcoord0
      have hH1_lin : H 1 ∈ Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β ^ 2} := by
        have hH1_mem : H 1 ∈ Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β} := h𝔪_eq ▸ hH1
        rw [Ideal.mem_span_pair] at hH1_mem
        obtain ⟨G0, G1, hG_eq'⟩ := hH1_mem
        have hG_eq : H 1 = (p : 𝒪) * G0 + algebraMap (Polynomial ℤ) 𝒪 β * G1 := by
          linear_combination -hG_eq'
        have hG_coord : cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ _ ⟨H 1, hH1⟩) =
            ![IsLocalRing.residue 𝒪 G0, IsLocalRing.residue 𝒪 G1] := by
          have hlin := cotangentEquivResidueFin2_linearComb p β hβ hirr G0 G1
          exact (congr_arg (cotangentEquivResidueFin2 p β hβ hirr)
            (congr_arg Submodule.Quotient.mk (Subtype.ext hG_eq))).trans hlin
        have hG1_mem : G1 ∈ Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β} := by
          rw [← h𝔪_eq, ← IsLocalRing.residue_eq_zero_iff]
          rw [hG_coord] at hcoord0; simpa using hcoord0
        rw [Ideal.mem_span_pair] at hG1_mem
        obtain ⟨K0, K1, hK1_eq'⟩ := hG1_mem
        have hK1_eq : G1 = (p : 𝒪) * K0 + algebraMap (Polynomial ℤ) 𝒪 β * K1 := by
          linear_combination -hK1_eq'
        rw [hG_eq, hK1_eq]
        have hcalc : (p : 𝒪) * G0 + algebraMap (Polynomial ℤ) 𝒪 β *
            ((p : 𝒪) * K0 + algebraMap (Polynomial ℤ) 𝒪 β * K1) =
            (p : 𝒪) * (G0 + algebraMap (Polynomial ℤ) 𝒪 β * K0) +
              algebraMap (Polynomial ℤ) 𝒪 β ^ 2 * K1 := by ring
        rw [hcalc]
        exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      have hk_in : (sumMap H).1 ∈ Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β ^ 3} := by
        rw [Ideal.mem_span_pair] at hH1_lin ⊢
        obtain ⟨A, B, hAB⟩ := hH1_lin
        refine ⟨H 0 + algebraMap (Polynomial ℤ) 𝒪 β * A, B, ?_⟩
        linear_combination -hk_eq + algebraMap (Polynomial ℤ) 𝒪 β * hAB
      have hJ_le : Ideal.span {(p : 𝒪), (sumMap H).1} ≤
          Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β ^ 3} := by
        rw [Ideal.span_le]; intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact Ideal.subset_span (by simp)
        · rw [Set.mem_singleton_iff.mp hx']; exact hk_in
      obtain ⟨e⟩ := h1
      have hp_cast : Ideal.span {algebraMap (Polynomial ℤ) 𝒪 (p : Polynomial ℤ), (sumMap H).1} =
          Ideal.span {(p : 𝒪), (sumMap H).1} := by rw [map_natCast]
      let e1 := (matrixCokerOneModPolyEquiv p β hβ hirr (sumMap H).1 (p : Polynomial ℤ)).trans
        (quotIdealEquivOfEqPoly p β hβ hirr hp_cast)
      have hsurj_fac : Function.Surjective (Ideal.Quotient.factor hJ_le) :=
        Ideal.Quotient.factor_surjective hJ_le
      have hle_card : Nat.card (𝒪 ⧸ Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β ^ 3}) ≤
          Nat.card (𝒪 ⧸ Ideal.span {(p : 𝒪), (sumMap H).1}) := by
        have hfin_fq2 : Finite (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 2}) :=
          Nat.finite_of_card_ne_zero (by
            rw [natCard_polyZModQuot_pow p β hβ 2]
            exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
        have hfin_src : Finite (𝒪 ⧸ Ideal.span {(p : 𝒪), (sumMap H).1}) :=
          Finite.of_equiv _ (e1.symm.trans e).symm.toEquiv
        exact Nat.card_le_card_of_surjective _ hsurj_fac
      have hc1 : Nat.card (𝒪 ⧸ Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β ^ 3}) =
          (p ^ β.natDegree) ^ 3 := by
        rw [Nat.card_congr (quotSpanNatBetaPowEquiv p β hβ hirr (by decide : 1 ≤ 3)).toEquiv,
          natCard_polyZModQuot_pow p β hβ 3]
      have hc2 : Nat.card (𝒪 ⧸ Ideal.span {(p : 𝒪), (sumMap H).1}) = (p ^ β.natDegree) ^ 2 := by
        rw [Nat.card_congr (e1.symm.trans e).toEquiv, natCard_polyZModQuot_pow p β hβ 2]
      rw [hc1, hc2] at hle_card
      have hgt1 : 1 < p ^ β.natDegree :=
        one_lt_pow₀ (Fact.out : p.Prime).one_lt
          (Nat.ne_of_gt (natDegree_pos_of_monic_irreducible_mod p hβ hirr))
      have hp3 : (p ^ β.natDegree) ^ 3 = (p ^ β.natDegree) ^ 2 * p ^ β.natDegree := by ring
      rw [hp3] at hle_card
      have hle' : p ^ β.natDegree ≤ 1 := by
        nlinarith [pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hgt1.le) 2]
      omega
    · refine ⟨?_, hcond2.mpr hH0⟩
      have hH1_mem : H 1 ∈ Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β} := h𝔪_eq ▸ hH1
      rw [Ideal.mem_span_pair] at hH1_mem
      obtain ⟨G0, G1, hG_eq'⟩ := hH1_mem
      have hG_eq : H 1 = (p : 𝒪) * G0 + algebraMap (Polynomial ℤ) 𝒪 β * G1 := by
        linear_combination -hG_eq'
      have hG_coord : cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ _ ⟨H 1, hH1⟩) =
          ![IsLocalRing.residue 𝒪 G0, IsLocalRing.residue 𝒪 G1] := by
        have hlin := cotangentEquivResidueFin2_linearComb p β hβ hirr G0 G1
        exact (congr_arg (cotangentEquivResidueFin2 p β hβ hirr)
          (congr_arg Submodule.Quotient.mk (Subtype.ext hG_eq))).trans hlin
      have hG1_not : G1 ∉ 𝔪 := by
        intro hmem
        apply hcoord1
        rw [hG_coord]; simp [(IsLocalRing.residue_eq_zero_iff G1).mpr hmem]
      have hG1_unit : IsUnit G1 := (IsLocalRing.notMem_maximalIdeal).mp hG1_not
      have hk_β2 : (sumMap H).1 =
          (p : 𝒪) * (H 0 + algebraMap (Polynomial ℤ) 𝒪 β * G0) +
            algebraMap (Polynomial ℤ) 𝒪 β ^ 2 * G1 := by
        rw [hk_eq, hG_eq]; ring
      have hJ_eq : Ideal.span {(p : 𝒪), (sumMap H).1} =
          Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β ^ 2} := by
        refine le_antisymm (Ideal.span_le.mpr fun x hx ↦ ?_) (Ideal.span_le.mpr fun x hx ↦ ?_)
        · rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact Ideal.subset_span (by simp)
          · rw [Set.mem_singleton_iff.mp hx', hk_β2]
            exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
              (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        · rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact Ideal.subset_span (by simp)
          · rw [Set.mem_singleton_iff.mp hx']
            have hβ2 : algebraMap (Polynomial ℤ) 𝒪 β ^ 2 = ((hG1_unit.unit⁻¹ : 𝒪ˣ) : 𝒪) *
                ((sumMap H).1 - (p : 𝒪) * (H 0 + algebraMap (Polynomial ℤ) 𝒪 β * G0)) := by
              rw [hk_β2, add_sub_cancel_left, ← mul_assoc,
                mul_comm _ (algebraMap (Polynomial ℤ) 𝒪 β ^ 2),
                mul_assoc (algebraMap (Polynomial ℤ) 𝒪 β ^ 2), hG1_unit.val_inv_mul, mul_one]
            rw [hβ2]
            exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span (by simp))
              (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
      have hp_cast : Ideal.span {algebraMap (Polynomial ℤ) 𝒪 (p : Polynomial ℤ), (sumMap H).1} =
          Ideal.span {(p : 𝒪), (sumMap H).1} := by rw [map_natCast]
      let e1 := (matrixCokerOneModPolyEquiv p β hβ hirr (sumMap H).1 (p : Polynomial ℤ)).trans
        (quotIdealEquivOfEqPoly p β hβ hirr hp_cast)
      exact ⟨e1.trans ((quotIdealEquivOfEqPoly p β hβ hirr hJ_eq).trans
        (quotSpanNatBetaPowEquiv p β hβ hirr (by decide : 1 ≤ 2)).toLinearEquiv)⟩
  let E_K : Set (SymMatrix ↥𝔪 1) :=
    { K | Nonempty ((matrixCoker (K.map Subtype.val).1 ⧸
          ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ)
            (matrixCoker (K.map Subtype.val).1))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 2})) ∧
      Nonempty ((matrixCoker (K.map Subtype.val).1 ⧸
          (β • (⊤ : Submodule (Polynomial ℤ)
            (matrixCoker (K.map Subtype.val).1))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) }
  let E_m : Set ↥𝔪 :=
    { k | Nonempty ((matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ k.1) ⧸
          ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ)
            (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ k.1)))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 2})) ∧
      Nonempty ((matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ k.1) ⧸
          (β • (⊤ : Submodule (Polynomial ℤ)
            (matrixCoker (Matrix.of fun (_ _ : Fin 1) ↦ k.1)))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) }
  have hE_K_eq : E_K = (fun K : SymMatrix ↥𝔪 1 ↦ K.1 0 0) ⁻¹' E_m := by
    ext K; simp only [Set.mem_preimage, E_K, E_m, Set.mem_ofPred_eq]
    have hmat : (K.map Subtype.val).1 = Matrix.of (fun (_ _ : Fin 1) ↦ (K.1 0 0).1) := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hmat]
  let S0 : Set 𝒪 := { x : 𝒪 | x ∉ 𝔪 }
  let S1_sub : Set ↥𝔪 :=
    { k | cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ _ k) ∈ { u : Fin 2 → 𝔽 | u 1 ≠ 0 } }
  let S1 : Set 𝒪 := Subtype.val '' S1_sub
  have hS1_sub_open : IsOpen S1_sub := by
    have hpreS1 : S1_sub = cotangentCoordAddHom p β hβ hirr ⁻¹' { u : Fin 2 → 𝔽 | u 1 ≠ 0 } := by
      ext k; simp only [S1_sub, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [cotangentCoordAddHom_apply]
    rw [hpreS1]; exact isOpen_cotangentCoord_preimage p β hβ hirr _
  have hpre_H : sumMap ⁻¹' E_m = Set.univ.pi ![S0, S1] := by
    ext H; simp only [Set.mem_preimage, E_m, Set.mem_ofPred_eq, hcoeff_iff, Set.mem_pi,
      Set.mem_univ, forall_true_left, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨fun ⟨h0, h1, hc⟩ ↦ ⟨h0, ⟨H 1, h1⟩, hc, rfl⟩,
      fun ⟨h0, k1, hk1, hval⟩ ↦ ⟨h0, hval ▸ k1.2, by
        change cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ _ ⟨H 1, hval ▸ k1.2⟩) 1 ≠ 0
        have hk1_eq : (⟨H 1, hval ▸ k1.2⟩ : ↥𝔪) = k1 := Subtype.ext hval.symm
        rw [hk1_eq]; exact hk1⟩⟩
  have hE_m_meas : MeasurableSet E_m := by
    let toBig : ↥𝔪 → Matrix (Fin 1) (Fin 1) 𝒪 := fun k _ _ ↦ k.1
    have htoBig : Measurable toBig :=
      Measurable.of_eval_matrix _ fun _ _ ↦ measurable_subtype_coe
    change MeasurableSet (toBig ⁻¹' { M |
      Nonempty ((matrixCoker M ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) _)))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 2})) ∧
      Nonempty ((matrixCoker M ⧸ (β • (⊤ : Submodule (Polynomial ℤ) _)))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) })
    exact (measurableSet_matrixCoker_d2_iso p β hβ hirr 1 1).preimage htoBig
  have hE_m_val : idealHaar 𝔪 E_m = ringHaar 𝒪 S0 * ringHaar 𝒪 S1 := by
    rw [← hmap_gen, Measure.map_apply hsumMap_meas hE_m_meas, hpre_H, Measure.pi_pi,
      Fin.prod_univ_two]
    rfl
  have hS1_val : ringHaar 𝒪 S1 =
      (1 / (p ^ β.natDegree : ℝ≥0∞)) * (1 - 1 / (p ^ β.natDegree : ℝ≥0∞)) := by
    rw [ringHaar_image_maximalIdeal_coe p β hβ hirr hS1_sub_open.measurableSet,
      idealHaar_cotangent_preimage, natCard_cotangent_snd_ne_zero p β hβ hirr]
    have hq0 : (p ^ β.natDegree : ℝ≥0∞) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hq_top : (p ^ β.natDegree : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
    have hq1 : 1 ≤ p ^ β.natDegree := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hcast : ((p ^ β.natDegree * (p ^ β.natDegree - 1) : ℕ) : ℝ≥0∞) =
        (p : ℝ≥0∞) ^ β.natDegree * ((p : ℝ≥0∞) ^ β.natDegree - 1) := by
      rw [Nat.cast_mul, Nat.cast_pow]
      congr 1
      have hsum : ((p ^ β.natDegree - 1 : ℕ) : ℝ≥0∞) + 1 = (p : ℝ≥0∞) ^ β.natDegree := by
        exact_mod_cast Nat.sub_add_cancel hq1
      exact ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hsum
    rw [hcast]
    have hsub_eq : 1 - 1 / (p ^ β.natDegree : ℝ≥0∞) =
        ((p ^ β.natDegree : ℝ≥0∞) - 1) / (p ^ β.natDegree : ℝ≥0∞) := by
      rw [ENNReal.sub_div (fun _ _ ↦ hq0), ENNReal.div_self hq0 hq_top]
    rw [hsub_eq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul, pow_two]
    rw [ENNReal.mul_inv (Or.inl hq0) (Or.inl hq_top)]
    calc ((p : ℝ≥0∞) ^ β.natDegree)⁻¹ *
          (((p : ℝ≥0∞) ^ β.natDegree * ((p : ℝ≥0∞) ^ β.natDegree - 1)) *
            (((p : ℝ≥0∞) ^ β.natDegree)⁻¹ * ((p : ℝ≥0∞) ^ β.natDegree)⁻¹))
        = ((p : ℝ≥0∞) ^ β.natDegree)⁻¹ *
            ((((p : ℝ≥0∞) ^ β.natDegree - 1) *
              ((p : ℝ≥0∞) ^ β.natDegree * ((p : ℝ≥0∞) ^ β.natDegree)⁻¹)) *
              ((p : ℝ≥0∞) ^ β.natDegree)⁻¹) := by ring
      _ = ((p : ℝ≥0∞) ^ β.natDegree)⁻¹ *
            (((p : ℝ≥0∞) ^ β.natDegree - 1) * ((p : ℝ≥0∞) ^ β.natDegree)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hq0 hq_top, mul_one]
  have hS1_real : (ringHaar 𝒪 S1).toReal =
      (1 / ((p : ℝ) ^ β.natDegree)) * (1 - 1 / ((p : ℝ) ^ β.natDegree)) := by
    have hq1_le : 1 / (p ^ β.natDegree : ℝ≥0∞) ≤ 1 :=
      ENNReal.div_le_of_le_mul' (by
        have h1 : 1 ≤ (p : ℝ≥0∞) ^ β.natDegree :=
          one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
        simpa using h1)
    rw [hS1_val, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_sub_of_le hq1_le ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  change (symMatrixMeasure (idealHaar 𝔪) 1).real E_K = _
  rw [hE_K_eq, Measure.real, hmpK.measure_preimage hE_m_meas.nullMeasurableSet, hE_m_val,
    ENNReal.toReal_mul, ← Measure.real_def, ringHaar_real_notMem_maximalIdeal, hS1_real]
  ring

end BoundedDimDiscriminantProbs

end Papers.arxiv_2603_26932

end
