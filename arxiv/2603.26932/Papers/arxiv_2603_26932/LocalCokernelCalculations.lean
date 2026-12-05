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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Nakayama
public import Papers.arxiv_2603_26932.LocalPieceRings
public import Papers.arxiv_2603_26932.ProfiniteMatrixModel

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local Nakayama Rank Criteria and Cotangent-Space Haar Pushforwards

This module formalizes the local Nakayama rank criteria, cylinder measurability of local cokernel
isomorphism events, cotangent-space structure of `\widehat{\mathfrak{m}}/\widehat{\mathfrak{m}}^2`,
and local ring/ideal Haar pushforwards supporting the bounded-dimension probability evaluations in
`LocalIdealHaarProbs.lean` for Sections 4.3, 4.4, and Appendix B.2 of Nikita Lvov and Alexander
Van Werde, *On the satisfaction frequency of spectral characterization conditions*
(`arXiv:2603.26932v1`), under standard Lean axioms.

## Main declarations

* `subsingleton_matrixCoker_iff_residue_rank`,
  `subsingleton_matrixCoker_mod_natCast_iff_residue_rank`,
  `subsingleton_matrixCoker_mod_polyNatCast_iff_residue_rank`: Nakayama characterizations of
  trivial `matrixCoker X` and `matrixCoker M ⧸ p • ⊤` via full residue-field rank (`lem:
  CokMp_Trivial`), together with clopenness and measurability.
* `residue_rank_of_matrixVecCoker_iso_fq`, `measurableSet_matrixVecCoker_iso_fq`,
  `residue_rank_of_matrixCoker_mod_p_iso_fq`, `measurableSet_matrixCoker_mod_p_iso_fq`,
  `residue_rank_of_matrixCoker_d2_iso`, `measurableSet_matrixCoker_d2_iso`: necessary residue-field
  rank constraints and `mod 𝔪^2` / `mod 𝔪^3` cylinder measurability (`lem: 1D-cokernel`,
  `lem: CokMp_Fq`, `lem: D2`).
* `cotangentEquivResidueFin2`, `cotangentBasis`, `finrank_cotangent`,
  `idealHaar_cotangent_preimage`: 2-dimensional `ResidueField` vector-space structure on
  `𝔪 ⧸ (𝔪 • ⊤)` with basis `(p, β)` and uniform pushforward of `idealHaar 𝔪`.
* `span_pair_pow_le_right`, `span_pair_pow_le_left`, `natCard_polyZModQuot_pow`: ideal-power
  inclusions and cardinalities of `(ZMod p)[X] ⧸ (βbar^s)`.
* `maximal_generators_eq`, `cotangentCoordAddHom`, `isOpen_cotangentCoord_preimage`: generator
  spanning and open-coset coordinate projection onto `Fin 2 → 𝔽_q`.

## Source correspondence

* Section 4.3 (`lem: 1D-cokernel`, `eq:FunBox`): `residue_rank_of_matrixVecCoker_iso_fq`,
  `measurableSet_matrixVecCoker_iso_fq`, `cotangentBasis`, `idealHaar_cotangent_preimage`.
* Section 4.4 (`lem: CokMp_Trivial`, `lem: CokMp_Fq`, `lem: D2`):
  `subsingleton_matrixCoker_mod_natCast_iff_residue_rank`,
  `residue_rank_of_matrixCoker_mod_p_iso_fq`, `measurableSet_matrixCoker_mod_p_iso_fq`,
  `residue_rank_of_matrixCoker_d2_iso`, `measurableSet_matrixCoker_d2_iso`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix Polynomial MeasureTheory
open scoped ENNReal Topology Pointwise

universe u

/-! ### Section 1: Finite-field matrix cokernel dimension and concatenation rank bounds -/

/-- Over any field `K`, the rank of an `n × m` matrix `A` is at most `n`. -/
theorem matrix_rank_le_rows {K : Type*} [Field K] {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) :
    A.rank ≤ n := by
  have h := Submodule.finrank_le (LinearMap.range A.mulVecLin)
  rwa [Module.finrank_fin_fun K] at h

/-- Over any field `K`, `finrank K (matrixCoker A) = n - A.rank`. -/
theorem finrank_matrixCoker {K : Type*} [Field K] {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) :
    Module.finrank K (matrixCoker A) = n - A.rank := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range A.mulVecLin)
  rw [Module.finrank_fin_fun K] at h
  change Module.finrank K (matrixCoker A) + A.rank = n at h
  omega

/-- Over a field `K`, `matrixCoker A` is `Subsingleton` iff `A.rank = n`. -/
theorem subsingleton_matrixCoker_field_iff {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) K) :
    Subsingleton (matrixCoker A) ↔ A.rank = n := by
  refine ⟨fun hsub ↦ ?_, fun hrank ↦ ?_⟩
  · have : Subsingleton (matrixCoker A) := hsub
    have h0 : Module.finrank K (matrixCoker A) = 0 := Module.finrank_zero_of_subsingleton
    have h := finrank_matrixCoker A
    have hle := matrix_rank_le_rows A
    omega
  · refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)
    rw [Module.finrank_fin_fun K]; exact hrank

/-- Cardinality `(Fintype.card K) ^ (n - A.rank)` of `matrixCoker A` over a finite field `K`. -/
theorem natCard_matrixCoker_field {K : Type*} [Field K] [Fintype K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) K) :
    Nat.card (matrixCoker A) = (Fintype.card K) ^ (n - A.rank) := by
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, finrank_matrixCoker]

/-- Augmenting an `n × m` matrix `A` over a field `K` by a column `z` changes rank by `0` or `1`. -/
theorem rank_concatCols_vecToCol_bounds {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) K) (z : Fin n → K) :
    A.rank ≤ (concatCols A (vecToCol z)).rank ∧
      (concatCols A (vecToCol z)).rank ≤ A.rank + 1 := by
  let S := LinearMap.range A.mulVecLin
  let T := LinearMap.range (vecToCol z).mulVecLin
  have hsup : LinearMap.range (concatCols A (vecToCol z)).mulVecLin = S ⊔ T :=
    range_mulVecLin_concatCols A (vecToCol z)
  have hle : A.rank ≤ (concatCols A (vecToCol z)).rank := by
    change Module.finrank K S ≤ Module.finrank K (LinearMap.range (concatCols A _).mulVecLin)
    rw [hsup]; exact Submodule.finrank_mono le_sup_left
  have hT_le : Module.finrank K T ≤ 1 := by
    change Module.finrank K (LinearMap.range (vecToCol z).mulVecLin) ≤ 1
    rw [range_mulVecLin_vecToCol]
    by_cases hz : z = 0
    · rw [hz, Submodule.span_zero_singleton]; simp
    · rw [finrank_span_singleton hz]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hle1 : (concatCols A (vecToCol z)).rank ≤ A.rank + 1 := by
    change Module.finrank K (LinearMap.range (concatCols A _).mulVecLin) ≤ Module.finrank K S + 1
    rw [hsup]; omega
  exact ⟨hle, hle1⟩

/-! ### Section 2: Local Nakayama rank criteria and cylinder measurability -/

/-- Canonical `R`-linear projection from `matrixCoker X` to `matrixCoker` of the residue matrix over
any local commutative ring `R`. -/
noncomputable def matrixCokerToResidue {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) :
    matrixCoker X →ₗ[R] matrixCoker (X.map (IsLocalRing.residue R)) :=
  let φ : (Fin n → R) →ₗ[R] matrixCoker (X.map (IsLocalRing.residue R)) :=
    { toFun := fun v ↦
        matrixCokerMk (X.map (IsLocalRing.residue R)) (fun i ↦ IsLocalRing.residue R (v i))
      map_add' := fun v₁ v₂ ↦ by
        rw [show (fun i ↦ IsLocalRing.residue R ((v₁ + v₂) i)) =
          (fun i ↦ IsLocalRing.residue R (v₁ i)) + (fun i ↦ IsLocalRing.residue R (v₂ i)) from
          funext fun i ↦ map_add _ _ _, map_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        rw [show (fun i ↦ IsLocalRing.residue R ((c • v) i)) =
          IsLocalRing.residue R c • (fun i ↦ IsLocalRing.residue R (v i)) from
          funext fun i ↦ map_mul _ _ _, LinearMap.map_smul]; rfl }
  Submodule.liftQ (LinearMap.range X.mulVecLin) φ (by
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]
    change matrixCokerMk (X.map (IsLocalRing.residue R))
      (fun i ↦ IsLocalRing.residue R ((X *ᵥ u) i)) = 0
    have hmv : (fun i ↦ IsLocalRing.residue R ((X *ᵥ u) i)) =
        (X.map (IsLocalRing.residue R)) *ᵥ (fun j ↦ IsLocalRing.residue R (u j)) := by
      ext i; simp [mulVec, dotProduct]
    rw [hmv, matrixCokerMk_mulVec])

theorem surjective_matrixCokerToResidue {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) :
    Function.Surjective (matrixCokerToResidue X) := by
  intro q
  obtain ⟨w, rfl⟩ := matrixCokerMk_surjective (X.map (IsLocalRing.residue R)) q
  choose v hv using fun i ↦ Ideal.Quotient.mk_surjective (w i)
  refine ⟨matrixCokerMk X v, ?_⟩
  change matrixCokerMk (X.map (IsLocalRing.residue R)) (fun i ↦ IsLocalRing.residue R (v i)) =
    matrixCokerMk (X.map (IsLocalRing.residue R)) w
  rw [show (fun i ↦ IsLocalRing.residue R (v i)) = w from funext hv]

theorem ker_matrixCokerToResidue {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) :
    LinearMap.ker (matrixCokerToResidue X) =
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R (matrixCoker X)) := by
  apply le_antisymm
  · intro q hq
    obtain ⟨v, rfl⟩ := matrixCokerMk_surjective X q
    rw [LinearMap.mem_ker] at hq
    obtain ⟨u, hu⟩ := (matrixCokerMk_eq_zero_iff _ _).mp hq
    choose u₀ hu₀ using fun j ↦ Ideal.Quotient.mk_surjective (u j)
    have hmem : ∀ i : Fin n, (v - X *ᵥ u₀) i ∈ IsLocalRing.maximalIdeal R := fun i ↦ by
      rw [← IsLocalRing.residue_eq_zero_iff]
      have hi := congr_fun hu i
      simp only [Pi.sub_apply, map_sub, mulVec, dotProduct, map_sum, map_mul,
        Matrix.map_apply, ← hu₀] at hi ⊢
      exact sub_eq_zero.mpr hi.symm
    have hv_eq : matrixCokerMk X v = matrixCokerMk X (v - X *ᵥ u₀) := by
      rw [map_sub, matrixCokerMk_mulVec, sub_zero]
    have hsum : v - X *ᵥ u₀ = ∑ i : Fin n, ((v - X *ᵥ u₀) i) • (Pi.single i 1 : Fin n → R) := by
      ext k; simp [Pi.single_apply]
    rw [hv_eq, hsum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [LinearMap.map_smul]
    exact Submodule.smul_mem_smul (hmem i) Submodule.mem_top
  · refine Submodule.smul_le.mpr fun r hr q _ ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.map_smul]
    change IsLocalRing.residue R r • matrixCokerToResidue X q = 0
    rw [(IsLocalRing.residue_eq_zero_iff r).mpr hr, zero_smul]

/-- Canonical `R`-linear isomorphism `(matrixCoker X) ⧸ (𝔪 • ⊤) ≃ₗ[R] matrixCoker X_𝔽` over any
local commutative ring `R`. -/
noncomputable def matrixCokerQuotMaximalEquiv {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) :
    (matrixCoker X ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (matrixCoker X)))) ≃ₗ[R]
      matrixCoker (X.map (IsLocalRing.residue R)) :=
  (Submodule.quotEquivOfEq _ _ (ker_matrixCokerToResidue X).symm).trans
    ((matrixCokerToResidue X).quotKerEquivOfSurjective (surjective_matrixCokerToResidue X))

/-- Positive degree `0 < β.natDegree` when `β ∈ ℤ[X]` is monic and irreducible modulo `p`. -/
theorem natDegree_pos_of_monic_irreducible_mod (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    0 < β.natDegree := by
  rw [← hβ.natDegree_map (Int.castRingHom (ZMod p))]
  by_contra h0
  have heq1 : β.map (Int.castRingHom (ZMod p)) = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero (hβ.map _) (Nat.eq_zero_of_not_pos h0)
  exact hirr.not_isUnit (heq1 ▸ isUnit_one)

theorem maximalIdeal_le_jacobson_local {R : Type*} [CommRing R] [IsLocalRing R] :
    IsLocalRing.maximalIdeal R ≤ Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  exact le_sInf fun J hJ ↦ (IsLocalRing.eq_maximalIdeal hJ).ge

/-- Nakayama full-rank criterion over any local commutative ring `R`: `matrixCoker X` is trivial iff
the residue matrix `X.map (IsLocalRing.residue R)` has full row rank `n`. -/
theorem subsingleton_matrixCoker_local_iff {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) :
    Subsingleton (matrixCoker X) ↔ (X.map (IsLocalRing.residue R)).rank = n := by
  rw [← subsingleton_matrixCoker_field_iff (X.map (IsLocalRing.residue R))]
  refine ⟨fun _ ↦ Function.Surjective.subsingleton (surjective_matrixCokerToResidue X), fun _ ↦ ?_⟩
  have : Module.Finite R (matrixCoker X) :=
    Module.Finite.of_surjective (matrixCokerMk X) (matrixCokerMk_surjective X)
  have hle : (⊤ : Submodule R (matrixCoker X)) ≤
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R (matrixCoker X)) := fun q _ ↦ by
    rw [← ker_matrixCokerToResidue X, LinearMap.mem_ker]; exact Subsingleton.elim _ _
  have hbot : (⊤ : Submodule R (matrixCoker X)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) ⊤
      Module.Finite.fg_top hle maximalIdeal_le_jacobson_local
  exact ⟨fun x y ↦ by
    rw [(Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top : x ∈ _),
      (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top : y ∈ _)]⟩

/-- Canonical `ℤ[X]`-linear identification `N ⧸ (f • ⊤) ≃ₗ[ℤ[X]] N ⧸ (algebraMap ℤ[X] R f • ⊤)`. -/
noncomputable def quotSMulTopPolyEquivLocal {R : Type*} [CommRing R] [Algebra (Polynomial ℤ) R]
    {N : Type*} [AddCommGroup N] [Module R N] [Module (Polynomial ℤ) N]
    [IsScalarTower (Polynomial ℤ) R N] (f : Polynomial ℤ) :
    (N ⧸ (f • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      (N ⧸ ((algebraMap (Polynomial ℤ) R f) • (⊤ : Submodule R N))) :=
  Submodule.quotEquivOfEq (f • (⊤ : Submodule (Polynomial ℤ) N))
    (((algebraMap (Polynomial ℤ) R f) • (⊤ : Submodule R N)).restrictScalars (Polynomial ℤ))
    (by
      ext x; simp only [Submodule.restrictScalars_mem, Submodule.mem_smul_pointwise_iff_exists,
        Submodule.mem_top, true_and, algebraMap_smul])

/-- For any local ring `R`, `X : Matrix (Fin n) (Fin m) R`, and `r ∈ maximalIdeal R`, the quotient
`matrixCoker X ⧸ (r • ⊤)` modulo `𝔪` is canonically `R`-linearly isomorphic to
`matrixCoker (X.map (IsLocalRing.residue R))`. -/
noncomputable def matrixCokerModElemQuotMaximalEquiv {R : Type*} [CommRing R] [IsLocalRing R]
    {n m : ℕ} (X : Matrix (Fin n) (Fin m) R) {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) :
    ((matrixCoker X ⧸ (r • (⊤ : Submodule R (matrixCoker X)))) ⧸
      (IsLocalRing.maximalIdeal R •
        (⊤ : Submodule R (matrixCoker X ⧸ (r • (⊤ : Submodule R (matrixCoker X))))))) ≃ₗ[R]
      matrixCoker (X.map (IsLocalRing.residue R)) := by
  let Q := matrixCoker X ⧸ (r • (⊤ : Submodule R (matrixCoker X)))
  have hr_le : r • (⊤ : Submodule R (matrixCoker X)) ≤ LinearMap.ker (matrixCokerToResidue X) := by
    rw [ker_matrixCokerToResidue X]; rintro _ ⟨q, -, rfl⟩
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let φ : Q →ₗ[R] matrixCoker (X.map (IsLocalRing.residue R)) :=
    Submodule.liftQ _ (matrixCokerToResidue X) hr_le
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨q, rfl⟩ := surjective_matrixCokerToResidue X y; exact ⟨Submodule.mkQ _ q, rfl⟩
  have hφ_ker : LinearMap.ker φ = IsLocalRing.maximalIdeal R • (⊤ : Submodule R Q) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ x
      have hmem : q ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (matrixCoker X)) := by
        rw [← ker_matrixCokerToResidue X]; exact hx
      refine Submodule.smul_induction_on hmem (fun m hm z _ ↦ ?_)
        (fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      rw [LinearMap.map_smul]; exact Submodule.smul_mem_smul hm Submodule.mem_top
    · refine Submodule.smul_le.mpr fun m hm x _ ↦ ?_
      rw [LinearMap.mem_ker, LinearMap.map_smul]
      change IsLocalRing.residue R m • φ x = 0
      rw [(IsLocalRing.residue_eq_zero_iff m).mpr hm, zero_smul]
  exact (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (φ.quotKerEquivOfSurjective hφ_surj)

private lemma mem_ideal_smul_top_pi_iff {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ}
    (v : Fin n → R) :
    v ∈ I • (⊤ : Submodule R (Fin n → R)) ↔ ∀ i : Fin n, v i ∈ I := by
  refine ⟨fun hv i ↦ ?_, fun hv ↦ ?_⟩
  · refine Submodule.smul_induction_on hv (fun r hr w _ ↦ I.mul_mem_right (w i) hr)
      (fun _ _ ha hb ↦ add_mem ha hb)
  · rw [show v = ∑ i : Fin n, v i • (Pi.single i 1 : Fin n → R) by ext k; simp [Pi.single_apply]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hv i) Submodule.mem_top

section LocalPiece

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
  (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))

local notation "𝒪" => LocalPieceRingBorel p β hβ hirr
local notation "𝔪" => IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr)
local notation "βbar" => Polynomial.map (Int.castRingHom (ZMod p)) β

private lemma mem_maximalIdeal_pow_localPieceBorel_iff (k : ℕ) (x : 𝒪) :
    x ∈ 𝔪 ^ k ↔ LocalPieceRing.evalₐ p β k
      (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x) = 0 := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  change x ∈ 𝔪 ^ k ↔ (LocalPieceRing.evalₐ p β k).toRingHom
    (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x) = 0
  rw [← RingHom.mem_ker, ker_evalₐ_localPieceRing p hirr k]
  rfl

/-- `(p : 𝒪)` lies in the maximal ideal of `LocalPieceRingBorel p β hβ hirr`. -/
theorem natCast_mem_maximal_localPiece : (p : 𝒪) ∈ 𝔪 := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  change (p : LocalPieceRing p β) ∈ IsLocalRing.maximalIdeal (LocalPieceRing p β)
  rw [maximalIdeal_localPieceRing p hirr]; exact Ideal.subset_span (by simp)

/-- `algebraMap ℤ[X] 𝒪 β` lies in the maximal ideal of `LocalPieceRingBorel p β hβ hirr`. -/
theorem poly_mem_maximal_localPiece : algebraMap (Polynomial ℤ) 𝒪 β ∈ 𝔪 := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  change algebraMap (Polynomial ℤ) (LocalPieceRing p β) β ∈
    IsLocalRing.maximalIdeal (LocalPieceRing p β)
  rw [maximalIdeal_localPieceRing p hirr]; exact Ideal.subset_span (by simp)

/-- Nakayama full-rank criterion for `matrixCoker X` over `LocalPieceRingBorel p β hβ hirr`. -/
theorem subsingleton_matrixCoker_iff_residue_rank {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝒪) :
    Subsingleton (matrixCoker X) ↔ (X.map (IsLocalRing.residue 𝒪)).rank = n :=
  subsingleton_matrixCoker_local_iff X

/-- Lemma 4.14 (`lem: CokMp_Trivial`, `main.tex` line 1273): `matrixCoker M ⧸ ((p : 𝒪) • ⊤)` is
trivial iff the residue matrix over `𝔽_q` has full row rank `n`. -/
theorem subsingleton_matrixCoker_mod_natCast_iff_residue_rank {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) 𝒪) :
    Subsingleton (matrixCoker M ⧸ ((p : 𝒪) • (⊤ : Submodule 𝒪 (matrixCoker M)))) ↔
      (M.map (IsLocalRing.residue 𝒪)).rank = n := by
  let Q := matrixCoker M ⧸ ((p : 𝒪) • (⊤ : Submodule 𝒪 (matrixCoker M)))
  let e := matrixCokerModElemQuotMaximalEquiv M (natCast_mem_maximal_localPiece p β hβ hirr)
  rw [← subsingleton_matrixCoker_field_iff (M.map (IsLocalRing.residue 𝒪))]
  refine ⟨fun _ ↦ e.toEquiv.subsingleton_congr.mp
    (Function.Surjective.subsingleton (Submodule.mkQ_surjective _)), fun hsub ↦ ?_⟩
  have hq : Subsingleton (Q ⧸ (𝔪 • (⊤ : Submodule 𝒪 Q))) := e.toEquiv.subsingleton_congr.mpr hsub
  have : Module.Finite 𝒪 (matrixCoker M) :=
    Module.Finite.of_surjective (matrixCokerMk M) (matrixCokerMk_surjective M)
  have : Module.Finite 𝒪 Q :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hle : (⊤ : Submodule 𝒪 Q) ≤ 𝔪 • (⊤ : Submodule 𝒪 Q) := fun x _ ↦ by
    rw [← Submodule.ker_mkQ (𝔪 • (⊤ : Submodule 𝒪 Q)), LinearMap.mem_ker]
    exact @Subsingleton.elim _ hq _ _
  have hbot : (⊤ : Submodule 𝒪 Q) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 ⊤
      Module.Finite.fg_top hle maximalIdeal_le_jacobson_local
  exact ⟨fun x y ↦ by
    rw [(Submodule.mem_bot 𝒪).mp (hbot ▸ Submodule.mem_top : x ∈ _),
      (Submodule.mem_bot 𝒪).mp (hbot ▸ Submodule.mem_top : y ∈ _)]⟩

/-- `Polynomial ℤ`-scalar form of `subsingleton_matrixCoker_mod_natCast_iff_residue_rank`. -/
theorem subsingleton_matrixCoker_mod_polyNatCast_iff_residue_rank {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) 𝒪) :
    Subsingleton
      (matrixCoker M ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M)))) ↔
      (M.map (IsLocalRing.residue 𝒪)).rank = n := by
  have hp_eq : algebraMap (Polynomial ℤ) 𝒪 (p : Polynomial ℤ) = (p : 𝒪) := map_natCast _ p
  let e := (quotSMulTopPolyEquivLocal (R := 𝒪) (N := matrixCoker M) (p : Polynomial ℤ)).trans
    ((Submodule.quotEquivOfEq _ _ (by rw [hp_eq])).restrictScalars (Polynomial ℤ))
  exact e.toEquiv.subsingleton_congr.trans
    (subsingleton_matrixCoker_mod_natCast_iff_residue_rank p β hβ hirr M)

/-- Master `mod 𝔪^(j+1)` stability of `matrixCoker X ⧸ (r • ⊤)`: if `X₁ ≡ X₂ (mod 𝔪^(j+1))` and
`𝔪^j` annihilates `Q₁ := matrixCoker X₁ ⧸ (r • ⊤)`, then `Q₁ ≃ₗ[𝒪] Q₂`. -/
noncomputable def matrixCokerModCongrOfModMaximalPow {n m : ℕ}
    {X₁ X₂ : Matrix (Fin n) (Fin m) 𝒪} (r : 𝒪) (j : ℕ)
    (hcongr : ∀ (i : Fin n) (c : Fin m), X₁ i c - X₂ i c ∈ 𝔪 ^ (j + 1))
    (hkill : (𝔪 ^ j) •
      (⊤ : Submodule 𝒪 (matrixCoker X₁ ⧸ (r • (⊤ : Submodule 𝒪 (matrixCoker X₁))))) = ⊥) :
    (matrixCoker X₁ ⧸ (r • (⊤ : Submodule 𝒪 (matrixCoker X₁)))) ≃ₗ[𝒪]
      (matrixCoker X₂ ⧸ (r • (⊤ : Submodule 𝒪 (matrixCoker X₂)))) := by
  let R (X : Matrix (Fin n) (Fin m) 𝒪) : Submodule 𝒪 (matrixCoker X) := r • ⊤
  let Q (X : Matrix (Fin n) (Fin m) 𝒪) := matrixCoker X ⧸ R X
  let W (X : Matrix (Fin n) (Fin m) 𝒪) : Submodule 𝒪 (Fin n → 𝒪) :=
    LinearMap.range X.mulVecLin ⊔ (r • ⊤) ⊔ ((𝔪 ^ (j + 1)) • ⊤)
  have hquotW : ∀ X : Matrix (Fin n) (Fin m) 𝒪,
      Nonempty ((Q X ⧸ ((𝔪 ^ (j + 1)) • (⊤ : Submodule 𝒪 (Q X)))) ≃ₗ[𝒪] ((Fin n → 𝒪) ⧸ W X)) := by
    intro X
    let Mtop : Submodule 𝒪 (Q X) := (𝔪 ^ (j + 1)) • ⊤
    let π : (Fin n → 𝒪) →ₗ[𝒪] Q X ⧸ Mtop :=
      (Submodule.mkQ Mtop).comp ((Submodule.mkQ (R X)).comp (matrixCokerMk X))
    have hπ_surj : Function.Surjective π :=
      (Submodule.mkQ_surjective Mtop).comp
        ((Submodule.mkQ_surjective (R X)).comp (matrixCokerMk_surjective X))
    have hπ_ker : LinearMap.ker π = W X := by
      apply le_antisymm
      · intro v hv
        have hm1 : Submodule.mkQ (R X) (matrixCokerMk X v) ∈ Mtop := by
          rw [← Submodule.ker_mkQ Mtop]; exact hv
        have hm2 : ∃ w ∈ (𝔪 ^ (j + 1)) • (⊤ : Submodule 𝒪 (Fin n → 𝒪)),
            Submodule.mkQ (R X) (matrixCokerMk X v) =
              Submodule.mkQ (R X) (matrixCokerMk X w) := by
          refine Submodule.smul_induction_on hm1 (fun a ha q _ ↦ ?_)
            (fun _ _ ⟨w₁, hw₁, h₁⟩ ⟨w₂, hw₂, h₂⟩ ↦
              ⟨w₁ + w₂, add_mem hw₁ hw₂, by rw [h₁, h₂, ← map_add, ← map_add]⟩)
          obtain ⟨q₀, rfl⟩ := Submodule.mkQ_surjective (R X) q
          obtain ⟨u, rfl⟩ := matrixCokerMk_surjective X q₀
          exact ⟨a • u, Submodule.smul_mem_smul ha Submodule.mem_top, by
            rw [LinearMap.map_smul, LinearMap.map_smul]⟩
        obtain ⟨w, hw, heq_mk⟩ := hm2
        have hdiff_r : matrixCokerMk X (v - w) ∈ R X := by
          rw [← Submodule.ker_mkQ (R X), LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero]
          exact heq_mk
        change matrixCokerMk X (v - w) ∈ r • (⊤ : Submodule 𝒪 (matrixCoker X)) at hdiff_r
        simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] at hdiff_r
        obtain ⟨q_r, hq_r⟩ := hdiff_r
        obtain ⟨u_r, rfl⟩ := matrixCokerMk_surjective X q_r
        rw [← LinearMap.map_smul] at hq_r
        have hker_X : v - w - r • u_r ∈ LinearMap.range X.mulVecLin := by
          rw [← ker_matrixCokerMk X, LinearMap.mem_ker, map_sub, hq_r, sub_self]
        rw [show v = (v - w - r • u_r) + r • u_r + w by abel]
        refine add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hker_X)) ?_)
          (Submodule.mem_sup_right hw)
        exact Submodule.mem_sup_left (Submodule.mem_sup_right
          (by simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
              exact ⟨u_r, rfl⟩))
      · refine sup_le (sup_le ?_ ?_) ?_
        · rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]; simp [π]
        · intro v hv
          simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] at hv
          obtain ⟨u, rfl⟩ := hv; rw [LinearMap.mem_ker]
          change Submodule.mkQ Mtop (Submodule.mkQ (R X) (matrixCokerMk X (r • u))) = 0
          have hr0 : Submodule.mkQ (R X) (matrixCokerMk X (r • u)) = 0 := by
            rw [LinearMap.map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
            change r • matrixCokerMk X u ∈ r • (⊤ : Submodule 𝒪 (matrixCoker X))
            simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
            exact ⟨matrixCokerMk X u, rfl⟩
          rw [hr0, map_zero]
        · refine Submodule.smul_le.mpr fun a ha u _ ↦ ?_
          rw [LinearMap.mem_ker]
          change Submodule.mkQ Mtop (Submodule.mkQ (R X) (matrixCokerMk X (a • u))) = 0
          rw [LinearMap.map_smul, LinearMap.map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact Submodule.smul_mem_smul ha Submodule.mem_top
    exact ⟨((Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans
      (π.quotKerEquivOfSurjective hπ_surj)).symm⟩
  have hW_eq : W X₁ = W X₂ := by
    have hsymm : ∀ {A B : Matrix (Fin n) (Fin m) 𝒪},
        (∀ i c, A i c - B i c ∈ 𝔪 ^ (j + 1)) → LinearMap.range A.mulVecLin ≤ W B := by
      rintro A B hAB _ ⟨u, rfl⟩
      have hdiff : A *ᵥ u - B *ᵥ u ∈ (𝔪 ^ (j + 1)) • (⊤ : Submodule 𝒪 (Fin n → 𝒪)) := by
        rw [mem_ideal_smul_top_pi_iff]; intro i
        simp only [Pi.sub_apply, mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
        exact Ideal.sum_mem _ fun c _ ↦ Ideal.mul_mem_right (u c) _ (hAB i c)
      change A *ᵥ u ∈ W B
      rw [show A *ᵥ u = B *ᵥ u + (A *ᵥ u - B *ᵥ u) by abel]
      exact add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨u, rfl⟩))
        (Submodule.mem_sup_right hdiff)
    exact le_antisymm
      (sup_le (sup_le (hsymm hcongr) (le_sup_of_le_left le_sup_right)) le_sup_right)
      (sup_le (sup_le (hsymm fun i c ↦ by rw [← neg_sub]; exact neg_mem (hcongr i c))
        (le_sup_of_le_left le_sup_right)) le_sup_right)
  let e_mod : (Q X₁ ⧸ ((𝔪 ^ (j + 1)) • (⊤ : Submodule 𝒪 (Q X₁)))) ≃ₗ[𝒪]
      (Q X₂ ⧸ ((𝔪 ^ (j + 1)) • (⊤ : Submodule 𝒪 (Q X₂)))) :=
    (Classical.choice (hquotW X₁)).trans
      ((Submodule.quotEquivOfEq _ _ hW_eq).trans (Classical.choice (hquotW X₂)).symm)
  have hkill₁_succ : (𝔪 ^ (j + 1)) • (⊤ : Submodule 𝒪 (Q X₁)) = ⊥ :=
    le_bot_iff.mp ((Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ j))).trans_eq
      hkill)
  have hle_Q₂ : (𝔪 ^ j) • (⊤ : Submodule 𝒪 (Q X₂)) ≤
      𝔪 • ((𝔪 ^ j) • (⊤ : Submodule 𝒪 (Q X₂))) := by
    rw [← mul_smul, ← pow_succ']
    refine Submodule.smul_le.mpr fun a ha q₂ _ ↦ ?_
    rw [← Submodule.ker_mkQ ((𝔪 ^ (j + 1)) • (⊤ : Submodule 𝒪 (Q X₂))), LinearMap.mem_ker,
      LinearMap.map_smul, ← e_mod.apply_symm_apply (Submodule.mkQ _ q₂), ← e_mod.map_smul]
    obtain ⟨q₁, hq₁⟩ := Submodule.mkQ_surjective _ (e_mod.symm (Submodule.mkQ _ q₂))
    rw [← hq₁, ← LinearMap.map_smul]
    have haq₁ : a • q₁ = 0 :=
      (Submodule.mem_bot 𝒪).mp (hkill ▸ Submodule.smul_mem_smul ha Submodule.mem_top)
    rw [haq₁, map_zero, map_zero]
  have : Module.Finite 𝒪 (matrixCoker X₂) :=
    Module.Finite.of_surjective (matrixCokerMk X₂) (matrixCokerMk_surjective X₂)
  have : Module.Finite 𝒪 (Q X₂) :=
    Module.Finite.of_surjective (Submodule.mkQ (R X₂)) (Submodule.mkQ_surjective (R X₂))
  have : IsNoetherian 𝒪 (Q X₂) := isNoetherian_of_isNoetherianRing_of_finite 𝒪 (Q X₂)
  have hkill₂ : (𝔪 ^ j) • (⊤ : Submodule 𝒪 (Q X₂)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 _
      (IsNoetherian.noetherian _) hle_Q₂ maximalIdeal_le_jacobson_local
  have hkill₂_succ : (𝔪 ^ (j + 1)) • (⊤ : Submodule 𝒪 (Q X₂)) = ⊥ :=
    le_bot_iff.mp ((Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ j))).trans_eq
      hkill₂)
  exact ((Submodule.quotEquivOfEqBot _ hkill₁_succ).symm).trans
    (e_mod.trans (Submodule.quotEquivOfEqBot _ hkill₂_succ))

/-- Every set of matrices over `𝒪` invariant under entrywise congruence modulo `𝔪 ^ k` is clopen. -/
theorem isClopen_of_mod_maximal_pow_matrix {n m : ℕ} (k : ℕ)
    (E : Set (Matrix (Fin n) (Fin m) 𝒪))
    (hE : ∀ X₁ X₂ : Matrix (Fin n) (Fin m) 𝒪,
      (∀ i c, X₁ i c - X₂ i c ∈ 𝔪 ^ k) → (X₁ ∈ E ↔ X₂ ∈ E)) :
    IsClopen E := by
  let Qk := FinQuotient ⟨(maxIdealZX p β) ^ k, finite_poly_quot_pow p hβ k⟩
  let π : Matrix (Fin n) (Fin m) 𝒪 → Matrix (Fin n) (Fin m) Qk :=
    fun X ↦ X.map fun x ↦ LocalPieceRingBorel.toPiFinQuotient p β hβ hirr x k
  have hcont : Continuous π :=
    continuous_matrix fun i c ↦
      (continuous_evalₐ_localPieceRingBorel p β hβ hirr k).comp (continuous_apply_apply i c)
  have hpre : E = π ⁻¹' (π '' E) := by
    ext X; simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun hX ↦ ⟨X, hX, rfl⟩, fun ⟨Y, hY, hπ⟩ ↦ (hE Y X fun i c ↦ ?_).mp hY⟩
    rw [mem_maximalIdeal_pow_localPieceBorel_iff, map_sub, map_sub, sub_eq_zero]
    exact congr_arg (FinQuotient.equivQuotient _) (congr_fun (congr_fun hπ i) c)
  have : DiscreteTopology (Matrix (Fin n) (Fin m) Qk) :=
    inferInstanceAs (DiscreteTopology (Fin n → Fin m → Qk))
  rw [hpre]
  exact ⟨(isClosed_discrete _).preimage hcont, (isOpen_discrete _).preimage hcont⟩

/-- Openness of `{ X | Subsingleton (matrixCoker X) }` on `Matrix (Fin n) (Fin m) 𝒪`. -/
theorem isOpen_subsingleton_matrixCoker (n m : ℕ) :
    IsOpen { X : Matrix (Fin n) (Fin m) 𝒪 | Subsingleton (matrixCoker X) } := by
  refine (isClopen_of_mod_maximal_pow_matrix p β hβ hirr 1 _ fun X₁ X₂ h ↦ ?_).isOpen
  simp only [Set.mem_ofPred_eq, subsingleton_matrixCoker_iff_residue_rank]
  have heq : X₁.map (IsLocalRing.residue 𝒪) = X₂.map (IsLocalRing.residue 𝒪) := by
    ext i c; simp only [Matrix.map_apply]
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    simpa [pow_one] using h i c
  rw [heq]

/-- Measurability of `{ X | Subsingleton (matrixCoker X) }` on `Matrix (Fin n) (Fin m) 𝒪`. -/
theorem measurableSet_subsingleton_matrixCoker (n m : ℕ) :
    MeasurableSet { X : Matrix (Fin n) (Fin m) 𝒪 | Subsingleton (matrixCoker X) } :=
  (isOpen_subsingleton_matrixCoker p β hβ hirr n m).measurableSet

/-- For `1 ≤ s`, `(a, b)^s ≤ (a, b^s)` in any commutative ring. -/
theorem span_pair_pow_le_right {R : Type*} [CommRing R] (a b : R) {s : ℕ} (hs : 1 ≤ s) :
    Ideal.span ({a, b} : Set R) ^ s ≤ Ideal.span ({a, b ^ s} : Set R) := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih le_rfl).trans (Ideal.mul_le.mpr fun r hr s₁ hs₁ ↦ ?_)
      rw [Ideal.mem_span_pair] at hr hs₁ ⊢
      obtain ⟨u₁, v₁, rfl⟩ := hr
      obtain ⟨u₂, v₂, rfl⟩ := hs₁
      refine ⟨u₁ * (u₂ * a + v₂ * b) + v₁ * b ^ k * u₂, v₁ * v₂, ?_⟩
      rw [pow_succ]; ring

/-- For `1 ≤ s`, `(a, b)^s ≤ (a^s, b)` in any commutative ring. -/
theorem span_pair_pow_le_left {R : Type*} [CommRing R] (a b : R) {s : ℕ} (hs : 1 ≤ s) :
    Ideal.span ({a, b} : Set R) ^ s ≤ Ideal.span ({a ^ s, b} : Set R) := by
  rw [Set.pair_comm a b, Set.pair_comm (a ^ s) b]
  exact span_pair_pow_le_right b a hs

private lemma maximal_pow_kill_of_iso_polyZModQuot
    {N : Type*} [AddCommGroup N] [Module 𝒪 N] [Module (Polynomial ℤ) N]
    [IsScalarTower (Polynomial ℤ) 𝒪 N] {s : ℕ} (hs : 1 ≤ s)
    (hiso : Nonempty (N ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ s}))) :
    (𝔪 ^ s) • (⊤ : Submodule 𝒪 N) = ⊥ := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  obtain ⟨e⟩ := hiso
  have hp_zero : ∀ y : N, (p : 𝒪) • y = 0 := fun y ↦ by
    rw [← map_natCast (algebraMap (Polynomial ℤ) 𝒪) p, algebraMap_smul]
    apply e.injective; rw [e.map_smul, map_zero, Algebra.smul_def]
    change Ideal.Quotient.mk _ ((p : Polynomial ℤ).map (Int.castRingHom (ZMod p))) * e y = 0
    simp
  have hβs_zero : ∀ y : N, (algebraMap (Polynomial ℤ) 𝒪 β ^ s) • y = 0 := fun y ↦ by
    rw [← map_pow, algebraMap_smul]
    apply e.injective; rw [e.map_smul, map_zero, Algebra.smul_def]
    have h0 : Ideal.Quotient.mk (Ideal.span {βbar ^ s})
        ((β ^ s).map (Int.castRingHom (ZMod p))) = 0 := by
      rw [Polynomial.map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    change Ideal.Quotient.mk _ ((β ^ s).map (Int.castRingHom (ZMod p))) * e y = 0
    rw [h0, zero_mul]
  have h𝔪_eq : 𝔪 = Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β} :=
    maximalIdeal_localPieceRing p hirr
  have hpow_le : 𝔪 ^ s ≤ Ideal.span {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β ^ s} := by
    rw [h𝔪_eq]
    exact span_pair_pow_le_right (p : 𝒪) (algebraMap (Polynomial ℤ) 𝒪 β) hs
  refine le_bot_iff.mp (Submodule.smul_le.mpr fun m hm y _ ↦ ?_)
  rw [Submodule.mem_bot]
  refine Submodule.span_induction (fun x hx ↦ ?_) (zero_smul 𝒪 y)
    (fun _ _ _ _ ha hb ↦ by rw [add_smul, ha, hb, add_zero])
    (fun c _ _ hx ↦ by rw [smul_eq_mul, mul_smul, hx, smul_zero]) (hpow_le hm)
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact hp_zero y
  · rw [Set.mem_singleton_iff.mp hx]; exact hβs_zero y

private lemma isClopen_matrixCoker_mod_poly_iso {n m : ℕ} (r : Polynomial ℤ) {s : ℕ} (hs : 1 ≤ s) :
    IsClopen { M : Matrix (Fin n) (Fin m) 𝒪 |
      Nonempty ((matrixCoker M ⧸ (r • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ s})) } := by
  let r₀ : 𝒪 := algebraMap (Polynomial ℤ) 𝒪 r
  refine isClopen_of_mod_maximal_pow_matrix p β hβ hirr (s + 1) _ fun M₁ M₂ hcongr ↦ ?_
  have hsymm : ∀ {A B : Matrix (Fin n) (Fin m) 𝒪},
      (∀ i c, A i c - B i c ∈ 𝔪 ^ (s + 1)) →
      Nonempty ((matrixCoker A ⧸ (r • (⊤ : Submodule (Polynomial ℤ) (matrixCoker A))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ s})) →
      Nonempty ((matrixCoker B ⧸ (r • (⊤ : Submodule (Polynomial ℤ) (matrixCoker B))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ s})) := by
    rintro A B hAB ⟨eA⟩
    let eA' := (quotSMulTopPolyEquivLocal (R := 𝒪) (N := matrixCoker A) r).symm.trans eA
    have hkill := maximal_pow_kill_of_iso_polyZModQuot p β hβ hirr hs ⟨eA'⟩
    let eAB := matrixCokerModCongrOfModMaximalPow p β hβ hirr r₀ s hAB hkill
    exact ⟨(quotSMulTopPolyEquivLocal (R := 𝒪) (N := matrixCoker B) r).trans
      ((eAB.symm.restrictScalars (Polynomial ℤ)).trans eA')⟩
  exact ⟨hsymm hcongr, hsymm fun i c ↦ by rw [← neg_sub]; exact neg_mem (hcongr i c)⟩

/-- Cardinality `(p ^ deg β)^s` of `(ZMod p)[X] ⧸ Ideal.span {(β mod p)^s}` for monic `β`. -/
theorem natCard_polyZModQuot_pow (hβ : β.Monic) (s : ℕ) :
    Nat.card (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ s}) = (p ^ β.natDegree) ^ s := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hmon : Polynomial.Monic βbar := Polynomial.Monic.map (Int.castRingHom (ZMod p)) hβ
  rw [Nat.card_congr (polyQuotMonicLinearEquiv (hmon.pow s)).toEquiv, Nat.card_fun,
    Nat.card_fin, Nat.card_zmod, Polynomial.Monic.natDegree_pow hmon,
    Polynomial.Monic.natDegree_map hβ, mul_comm, pow_mul]

private lemma residue_corank_one_of_mod_iso_fq {n m : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin m) 𝒪) {r : 𝒪} (hr : r ∈ 𝔪)
    (hiso : Nonempty ((matrixCoker X ⧸ (r • (⊤ : Submodule 𝒪 (matrixCoker X)))) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar}))) :
    (X.map (IsLocalRing.residue 𝒪)).rank = n - 1 := by
  let Q := matrixCoker X ⧸ (r • (⊤ : Submodule 𝒪 (matrixCoker X)))
  have hpow1 : βbar ^ 1 = βbar := pow_one _
  have hiso' : Nonempty (Q ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 1})) := by
    rw [hpow1]; exact hiso
  have hkill : 𝔪 • (⊤ : Submodule 𝒪 Q) = ⊥ := by
    simpa only [pow_one] using
      maximal_pow_kill_of_iso_polyZModQuot p β hβ hirr (le_refl 1) hiso'
  let e_res : Q ≃ₗ[𝒪] matrixCoker (X.map (IsLocalRing.residue 𝒪)) :=
    (Submodule.quotEquivOfEqBot _ hkill).symm.trans (matrixCokerModElemQuotMaximalEquiv X hr)
  obtain ⟨e_fq⟩ := hiso
  have hcard_fq : Nat.card (Polynomial (ZMod p) ⧸ Ideal.span {βbar}) = p ^ β.natDegree := by
    rw [← hpow1, natCard_polyZModQuot_pow p β hβ 1, pow_one]
  have hcard_coker : Nat.card (matrixCoker (X.map (IsLocalRing.residue 𝒪))) = p ^ β.natDegree :=
    (Nat.card_congr e_res.symm.toEquiv).trans ((Nat.card_congr e_fq.toEquiv).trans hcard_fq)
  rw [natCard_matrixCoker_field, card_residueField_localPieceRingBorel] at hcard_coker
  have hgt1 : 1 < p ^ β.natDegree :=
    one_lt_pow₀ (Fact.out : p.Prime).one_lt
      (Nat.ne_of_gt (natDegree_pos_of_monic_irreducible_mod p hβ hirr))
  have hexp : n - (X.map (IsLocalRing.residue 𝒪)).rank = 1 :=
    Nat.pow_right_injective hgt1 (by simpa [pow_one] using hcard_coker)
  have hle := matrix_rank_le_rows (X.map (IsLocalRing.residue 𝒪))
  omega

/-- Necessary residue-rank condition in Lemma 4.9 (`lem: 1D-cokernel`, `main.tex` line 1065): if
`2 ≤ n` and `matrixVecCoker M ζ ≃ₗ[ℤ[X]] 𝔽_p[X] / (β mod p)`, then `rank_q(M) ∈ {n - 1, n - 2}`. -/
theorem residue_rank_of_matrixVecCoker_iso_fq {n m : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin m) 𝒪) (ζ : Fin n → 𝒪)
    (hiso : Nonempty (matrixVecCoker M ζ ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar}))) :
    (M.map (IsLocalRing.residue 𝒪)).rank = n - 1 ∨
      (M.map (IsLocalRing.residue 𝒪)).rank = n - 2 := by
  let X := concatCols M (vecToCol ζ)
  obtain ⟨e⟩ := hiso
  let e0 : (matrixCoker X ⧸ ((0 : 𝒪) • (⊤ : Submodule 𝒪 (matrixCoker X)))) ≃ₗ[Polynomial ℤ]
      matrixVecCoker M ζ :=
    (Submodule.quotEquivOfEqBot _ (zero_smul 𝒪 _)).restrictScalars (Polynomial ℤ)
  have haug_rank := residue_corank_one_of_mod_iso_fq p β hβ hirr (by omega : 1 ≤ n) X (zero_mem _)
    ⟨e0.trans e⟩
  have hmap_concat : X.map (IsLocalRing.residue 𝒪) =
      concatCols (M.map (IsLocalRing.residue 𝒪))
        (vecToCol fun i ↦ IsLocalRing.residue 𝒪 (ζ i)) := by
    ext i j; simp only [X, Matrix.map_apply, concatCols_apply]
    rcases finSumFinEquiv.symm j with j₁ | j₂ <;> rfl
  rw [hmap_concat] at haug_rank
  obtain ⟨hle1, hle2⟩ := rank_concatCols_vecToCol_bounds (M.map (IsLocalRing.residue 𝒪))
    (fun i ↦ IsLocalRing.residue 𝒪 (ζ i))
  omega

/-- Clopenness (hence measurability) of the `1D`-cokernel event `matrixVecCoker M ζ ≃ₗ[ℤ[X]] 𝔽_q`
on `Matrix (Fin n) (Fin m) 𝒪 × (Fin n → 𝒪)` (`mod 𝔪^2` cylinder event). -/
theorem measurableSet_matrixVecCoker_iso_fq (n m : ℕ) :
    MeasurableSet { Mζ : Matrix (Fin n) (Fin m) 𝒪 × (Fin n → 𝒪) |
      Nonempty (matrixVecCoker Mζ.1 Mζ.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } := by
  have hclopen := isClopen_matrixCoker_mod_poly_iso p β hβ hirr (n := n) (m := m + 1) 0 (le_refl 1)
  have hcont_aug : Continuous (fun Mζ : Matrix (Fin n) (Fin m) 𝒪 × (Fin n → 𝒪) ↦
      concatCols Mζ.1 (vecToCol Mζ.2)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [concatCols_apply]
    rcases finSumFinEquiv.symm j with j₁ | j₂
    · exact (continuous_apply_apply i j₁).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  have hpre : { Mζ : Matrix (Fin n) (Fin m) 𝒪 × (Fin n → 𝒪) |
      Nonempty (matrixVecCoker Mζ.1 Mζ.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } =
      (fun Mζ : Matrix (Fin n) (Fin m) 𝒪 × (Fin n → 𝒪) ↦ concatCols Mζ.1 (vecToCol Mζ.2)) ⁻¹'
        { X : Matrix (Fin n) (Fin (m + 1)) 𝒪 |
          Nonempty ((matrixCoker X ⧸
              ((0 : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker X))))
            ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 1})) } := by
    ext ⟨M, ζ⟩; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hpow1 : βbar ^ 1 = βbar := pow_one _
    rw [hpow1]
    let q0 : (matrixCoker (concatCols M (vecToCol ζ)) ⧸
        ((0 : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) _))) ≃ₗ[Polynomial ℤ]
        matrixVecCoker M ζ :=
      Submodule.quotEquivOfEqBot _ (zero_smul (Polynomial ℤ) _)
    exact ⟨fun ⟨e⟩ ↦ ⟨q0.trans e⟩, fun ⟨e⟩ ↦ ⟨q0.symm.trans e⟩⟩
  rw [hpre]; exact (hclopen.isOpen.preimage hcont_aug).measurableSet

/-- Symmetric-ensemble version of `measurableSet_matrixVecCoker_iso_fq`. -/
theorem measurableSet_symMatrixVecCoker_iso_fq (n : ℕ) :
    MeasurableSet { Mζ : SymMatrix 𝒪 n × (Fin n → 𝒪) |
      Nonempty (matrixVecCoker Mζ.1.1 Mζ.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } := by
  let toMat : SymMatrix 𝒪 n × (Fin n → 𝒪) → Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) :=
    fun Mζ ↦ (Mζ.1.1, Mζ.2)
  have hmeas : Measurable toMat := (measurable_subtype_coe.comp measurable_fst).prodMk
    measurable_snd
  change MeasurableSet (toMat ⁻¹' { Mζ | Nonempty (matrixVecCoker Mζ.1 Mζ.2 ≃ₗ[Polynomial ℤ]
    (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) })
  exact (measurableSet_matrixVecCoker_iso_fq p β hβ hirr n n).preimage hmeas

/-- Necessary residue-rank condition in Lemma 4.15 (`lem: CokMp_Fq`, `main.tex` line 1285): for
`1 ≤ n`, `matrixCoker M ⧸ (p • ⊤) ≃ₗ[ℤ[X]] 𝔽_q` implies `rank_q(M) = n - 1`. -/
theorem residue_rank_of_matrixCoker_mod_p_iso_fq {n m : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin m) 𝒪)
    (hiso : Nonempty ((matrixCoker M ⧸
        ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M))))
      ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar}))) :
    (M.map (IsLocalRing.residue 𝒪)).rank = n - 1 := by
  have hp_mem : algebraMap (Polynomial ℤ) 𝒪 (p : Polynomial ℤ) ∈ 𝔪 := by
    rw [map_natCast]; exact natCast_mem_maximal_localPiece p β hβ hirr
  obtain ⟨e⟩ := hiso
  exact residue_corank_one_of_mod_iso_fq p β hβ hirr hn M hp_mem
    ⟨(quotSMulTopPolyEquivLocal (R := 𝒪) (p : Polynomial ℤ)).symm.trans e⟩

/-- Measurability (`mod 𝔪^2` clopen cylinder) of `matrixCoker M ⧸ (p • ⊤) ≃ₗ[ℤ[X]] 𝔽_q`. -/
theorem measurableSet_matrixCoker_mod_p_iso_fq (n m : ℕ) :
    MeasurableSet { M : Matrix (Fin n) (Fin m) 𝒪 |
      Nonempty ((matrixCoker M ⧸
          ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } := by
  have h := (isClopen_matrixCoker_mod_poly_iso p β hβ hirr (n := n) (m := m) (p : Polynomial ℤ)
    (le_refl 1)).isOpen.measurableSet
  have hpow1 : βbar ^ 1 = βbar := pow_one _
  rwa [hpow1] at h

/-- Necessary residue-rank condition in Lemma 4.16 (`lem: D2`, `main.tex` line 1306): for `1 ≤ n`,
the joint `D_p^2` isomorphism event implies `rank_q(M) = n - 1`. -/
theorem residue_rank_of_matrixCoker_d2_iso {n m : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin m) 𝒪)
    (hiso :
      Nonempty ((matrixCoker M ⧸
          ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 2})) ∧
      Nonempty ((matrixCoker M ⧸ (β • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar}))) :
    (M.map (IsLocalRing.residue 𝒪)).rank = n - 1 := by
  obtain ⟨_, ⟨eβ⟩⟩ := hiso
  exact residue_corank_one_of_mod_iso_fq p β hβ hirr hn M (poly_mem_maximal_localPiece p β hβ hirr)
    ⟨(quotSMulTopPolyEquivLocal (R := 𝒪) β).symm.trans eβ⟩

/-- Measurability (`mod 𝔪^3` clopen cylinder) of the joint `D_p^2` local cokernel event in
Lemma 4.16 (`lem: D2`). -/
theorem measurableSet_matrixCoker_d2_iso (n m : ℕ) :
    MeasurableSet { M : Matrix (Fin n) (Fin m) 𝒪 |
      Nonempty ((matrixCoker M ⧸
          ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ 2})) ∧
      Nonempty ((matrixCoker M ⧸ (β • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M))))
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } := by
  have hm1 := (isClopen_matrixCoker_mod_poly_iso p β hβ hirr (n := n) (m := m) (p : Polynomial ℤ)
    (by decide : 1 ≤ 2)).isOpen.measurableSet
  have hm2 : MeasurableSet { M : Matrix (Fin n) (Fin m) 𝒪 |
      Nonempty ((matrixCoker M ⧸
          (β • (⊤ : Submodule (Polynomial ℤ) (matrixCoker M)))) ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } := by
    have h := (isClopen_matrixCoker_mod_poly_iso p β hβ hirr (n := n) (m := m) β
      (le_refl 1)).isOpen.measurableSet
    have hpow1 : βbar ^ 1 = βbar := pow_one _
    rwa [hpow1] at h
  exact hm1.inter hm2

end LocalPiece

/-! ### Section 3: Cotangent space `𝔪 ⧸ (𝔪 • ⊤)` and Haar pushforwards -/

private lemma poly_linear_comb_mem_maxIdealZX_sq_iff (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hβ : β.Monic) (U V : Polynomial ℤ) :
    (p : Polynomial ℤ) * U + β * V ∈ (maxIdealZX p β) ^ 2 ↔
      U ∈ maxIdealZX p β ∧ V ∈ maxIdealZX p β := by
  refine ⟨fun hmem ↦ ?_, fun ⟨hU, hV⟩ ↦ ?_⟩
  · have hV : V ∈ maxIdealZX p β := by
      have hsq_le : (maxIdealZX p β) ^ 2 ≤ Ideal.span {(p : Polynomial ℤ), β ^ 2} :=
        span_pair_pow_le_right (p : Polynomial ℤ) β (by decide : 1 ≤ 2)
      have hβV : β * V ∈ Ideal.span {(p : Polynomial ℤ), β ^ 2} := by
        have hpU : (p : Polynomial ℤ) * U ∈ Ideal.span {(p : Polynomial ℤ), β ^ 2} :=
          Ideal.mul_mem_right U _ (Ideal.subset_span (by simp))
        have hsub := sub_mem (hsq_le hmem) hpU
        rwa [add_sub_cancel_left] at hsub
      have hq0 : quotSpanNatPolyEquiv p (β ^ 2) (Ideal.Quotient.mk _ (β * V)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hβV, map_zero]
      rw [quotSpanNatPolyEquiv_mk, Polynomial.map_mul, Polynomial.map_pow,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_two] at hq0
      obtain ⟨g, hg⟩ := hq0; rw [mul_assoc] at hg
      have hdvd : β.map (Int.castRingHom (ZMod p)) ∣ V.map (Int.castRingHom (ZMod p)) :=
        ⟨g, mul_left_cancel₀ (hβ.map _).ne_zero hg⟩
      have hqV : quotMaxIdealZXEquiv p β (Ideal.Quotient.mk _ V) = 0 := by
        rw [quotMaxIdealZXEquiv_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact hdvd
      exact Ideal.Quotient.eq_zero_iff_mem.mp
        ((quotMaxIdealZXEquiv p β).injective (hqV.trans (map_zero _).symm))
    have hU : U ∈ maxIdealZX p β := by
      have hβV_sq : β * V ∈ (maxIdealZX p β) ^ 2 :=
        pow_two (maxIdealZX p β) ▸ Ideal.mul_mem_mul (poly_mem_maxIdealZX p β) hV
      have hpU_sq : (p : Polynomial ℤ) * U ∈ (maxIdealZX p β) ^ 2 := by
        have hsub := sub_mem hmem hβV_sq; rwa [add_sub_cancel_right] at hsub
      have hsq_le : (maxIdealZX p β) ^ 2 ≤ Ideal.span {(p : Polynomial ℤ) ^ 2, β} :=
        span_pair_pow_le_left (p : Polynomial ℤ) β (by decide : 1 ≤ 2)
      have hpU_mem := hsq_le hpU_sq
      rw [Ideal.span_insert, Submodule.mem_sup] at hpU_mem
      obtain ⟨a, ha, b, hb, hab⟩ := hpU_mem
      obtain ⟨A, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨B, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have hβB : β * B = (p : Polynomial ℤ) * (U - (p : Polynomial ℤ) * A) := by
        calc β * B = ((p : Polynomial ℤ) ^ 2 * A + β * B) - (p : Polynomial ℤ) ^ 2 * A := by ring
          _ = (p : Polynomial ℤ) * U - (p : Polynomial ℤ) ^ 2 * A := by rw [hab]
          _ = (p : Polynomial ℤ) * (U - (p : Polynomial ℤ) * A) := by ring
      have hB_mod :
          (β.map (Int.castRingHom (ZMod p))) * (B.map (Int.castRingHom (ZMod p))) = 0 := by
        simpa using congr_arg (Polynomial.map (Int.castRingHom (ZMod p))) hβB
      have hB0 : B.map (Int.castRingHom (ZMod p)) = 0 :=
        (mul_eq_zero.mp hB_mod).resolve_left (hβ.map _).ne_zero
      obtain ⟨B', rfl⟩ :=
        Ideal.mem_span_singleton.mp (mem_span_natCast_poly_of_map_zmod_eq_zero hB0)
      have hp_ne : (p : Polynomial ℤ) ≠ 0 := by
        rw [← Polynomial.C_eq_natCast, ne_eq, Polynomial.C_eq_zero]
        exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hcancel : β * B' = U - (p : Polynomial ℤ) * A := by
        apply mul_left_cancel₀ hp_ne
        calc (p : Polynomial ℤ) * (β * B') = β * ((p : Polynomial ℤ) * B') := by ring
          _ = (p : Polynomial ℤ) * (U - (p : Polynomial ℤ) * A) := hβB
      rw [show U = (p : Polynomial ℤ) * A + β * B' by rw [hcancel]; ring]
      exact add_mem (Ideal.mul_mem_right A _ (natCast_mem_maxIdealZX p β))
        (Ideal.mul_mem_right B' _ (poly_mem_maxIdealZX p β))
    exact ⟨hU, hV⟩
  · rw [pow_two]
    exact add_mem (Ideal.mul_mem_mul (natCast_mem_maxIdealZX p β) hU)
      (Ideal.mul_mem_mul (poly_mem_maxIdealZX p β) hV)

/-- For any ideal `I` of a commutative ring `R`, `k ∈ I • (⊤ : Submodule R ↥I)` iff `k.1 ∈ I ^ 2`.
-/
theorem mem_ideal_smul_top_iff_mem_sq {R : Type*} [CommRing R] (I : Ideal R) (k : ↥I) :
    k ∈ I • (⊤ : Submodule R ↥I) ↔ k.1 ∈ I ^ 2 := by
  rw [pow_two]
  refine ⟨fun hk ↦ Submodule.smul_induction_on hk (fun _ ha x _ ↦ Ideal.mul_mem_mul ha x.2)
    (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂), fun hk ↦ ?_⟩
  have hmem : k.1 ∈ Submodule.map (Submodule.subtype I) (I • (⊤ : Submodule R ↥I)) := by
    refine Submodule.mul_induction_on hk (fun a ha b hb ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
    exact ⟨a • ⟨b, hb⟩, Submodule.smul_mem_smul ha Submodule.mem_top, rfl⟩
  obtain ⟨x, hx, hval⟩ := hmem
  exact Subtype.ext hval ▸ hx

section CotangentAndHaar

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
  (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))

local notation "𝒪" => LocalPieceRingBorel p β hβ hirr
local notation "𝔪" => IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr)
local notation "𝔽" => IsLocalRing.ResidueField (LocalPieceRingBorel p β hβ hirr)
local notation "βbar" => Polynomial.map (Int.castRingHom (ZMod p)) β

/-- Cotangent quotient `𝔪 ⧸ (𝔪 • ⊤)` of `LocalPieceRingBorel p β hβ hirr`. -/
abbrev LocalCotangent : Type := ↥𝔪 ⧸ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪))

noncomputable instance instModuleResidueFieldLocalCotangent :
    Module 𝔽 (LocalCotangent p β hβ hirr) :=
  have hkill : ∀ r ∈ 𝔪, ∀ q : LocalCotangent p β hβ hirr, r • q = 0 := fun r hr q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) q
    rw [← LinearMap.map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  { smul := fun c q ↦ Quotient.liftOn' c (fun r : 𝒪 ↦ r • q) fun r₁ r₂ h ↦ by
      have hmk : Ideal.Quotient.mk 𝔪 r₁ = Ideal.Quotient.mk 𝔪 r₂ := Quotient.sound' h
      calc r₁ • q = (r₁ - r₂ + r₂) • q := by rw [sub_add_cancel]
        _ = (r₁ - r₂) • q + r₂ • q := add_smul _ _ _
        _ = r₂ • q := by rw [hkill (r₁ - r₂) (Ideal.Quotient.eq.mp hmk) q, zero_add]
    one_smul := fun q ↦ one_smul 𝒪 q
    mul_smul := fun c₁ c₂ q ↦ Quotient.inductionOn₂' c₁ c₂ fun r₁ r₂ ↦ mul_smul r₁ r₂ q
    smul_zero := fun c ↦ Quotient.inductionOn' c fun r ↦ smul_zero r
    smul_add := fun c q₁ q₂ ↦ Quotient.inductionOn' c fun r ↦ smul_add r q₁ q₂
    add_smul := fun c₁ c₂ q ↦ Quotient.inductionOn₂' c₁ c₂ fun r₁ r₂ ↦ add_smul r₁ r₂ q
    zero_smul := fun q ↦ zero_smul 𝒪 q }

instance instIsScalarTowerResidueFieldLocalCotangent :
    IsScalarTower 𝒪 𝔽 (LocalCotangent p β hβ hirr) :=
  ⟨fun r c q ↦ Quotient.inductionOn' c fun s ↦ mul_smul r s q⟩

/-- Key linear-independence relation for generators `(p, β)` modulo `𝔪 ^ 2` in `𝒪`:
`p * u + β * v ∈ 𝔪 ^ 2 ↔ u ∈ 𝔪 ∧ v ∈ 𝔪`. -/
theorem mem_maximalIdeal_sq_of_linear_comb (u v : 𝒪) :
    (p : 𝒪) * u + algebraMap (Polynomial ℤ) 𝒪 β * v ∈ 𝔪 ^ 2 ↔ u ∈ 𝔪 ∧ v ∈ 𝔪 := by
  let u₀ : LocalPieceRing p β := LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr u
  let v₀ : LocalPieceRing p β := LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr v
  obtain ⟨U, hU⟩ := Ideal.Quotient.mk_surjective (LocalPieceRing.evalₐ p β 2 u₀)
  obtain ⟨V, hV⟩ := Ideal.Quotient.mk_surjective (LocalPieceRing.evalₐ p β 2 v₀)
  have hmem1 : ∀ (x : 𝒪) (F : Polynomial ℤ),
      Ideal.Quotient.mk ((maxIdealZX p β) ^ 2) F =
        LocalPieceRing.evalₐ p β 2 (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x) →
      (x ∈ 𝔪 ↔ F ∈ maxIdealZX p β) := fun x F hF ↦ by
    rw [← pow_one 𝔪, mem_maximalIdeal_pow_localPieceBorel_iff p β hβ hirr 1,
      ← LocalPieceRing.factor_evalₐ p β (by decide : 1 ≤ 2), ← hF, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem, pow_one]
  have lhs_eq : LocalPieceRing.evalₐ p β 2
      (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
        ((p : 𝒪) * u + algebraMap (Polynomial ℤ) 𝒪 β * v)) =
      Ideal.Quotient.mk ((maxIdealZX p β) ^ 2) ((p : Polynomial ℤ) * U + β * V) := by
    change LocalPieceRing.evalₐ p β 2
      ((p : LocalPieceRing p β) * u₀ + algebraMap (Polynomial ℤ) (LocalPieceRing p β) β * v₀) = _
    rw [map_add, map_mul, map_mul, map_natCast, LocalPieceRing.evalₐ_algebraMap, ← hU, ← hV]
    rfl
  rw [mem_maximalIdeal_pow_localPieceBorel_iff p β hβ hirr 2, lhs_eq,
    Ideal.Quotient.eq_zero_iff_mem, poly_linear_comb_mem_maxIdealZX_sq_iff p hβ U V,
    ← hmem1 u U hU, ← hmem1 v V hV]

theorem maximal_generators_eq :
    Ideal.span (Set.range ![(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β]) = 𝔪 := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  have hrange : Set.range ![(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β] =
      {(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  rw [hrange]
  exact (maximalIdeal_localPieceRing p hirr).symm

/-- Canonical `𝔽_q`-linear isomorphism `(Fin 2 → 𝔽_q) ≃ₗ[𝔽_q] 𝔪 ⧸ (𝔪 • ⊤)` sending `(1, 0) ↦ [p]`
and `(0, 1) ↦ [β]`. -/
noncomputable def residueFin2EquivCotangent :
    (Fin 2 → 𝔽) ≃ₗ[𝔽] LocalCotangent p β hβ hirr := by
  have hp_mem : (p : 𝒪) ∈ 𝔪 := natCast_mem_maximal_localPiece p β hβ hirr
  have hβ_mem : algebraMap (Polynomial ℤ) 𝒪 β ∈ 𝔪 := poly_mem_maximal_localPiece p β hβ hirr
  let e_p : LocalCotangent p β hβ hirr := Submodule.mkQ _ ⟨(p : 𝒪), hp_mem⟩
  let e_β : LocalCotangent p β hβ hirr :=
    Submodule.mkQ _ ⟨algebraMap (Polynomial ℤ) 𝒪 β, hβ_mem⟩
  let φ : (Fin 2 → 𝔽) →ₗ[𝔽] LocalCotangent p β hβ hirr :=
    { toFun := fun c ↦ c 0 • e_p + c 1 • e_β
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, mul_smul] }
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro c hc
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (c 0)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (c 1)
    have hmk : φ ![IsLocalRing.residue 𝒪 u, IsLocalRing.residue 𝒪 v] =
        Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪))
          ⟨(p : 𝒪) * u + algebraMap (Polynomial ℤ) 𝒪 β * v,
            add_mem (Ideal.mul_mem_right u 𝔪 hp_mem) (Ideal.mul_mem_right v 𝔪 hβ_mem)⟩ := by
      change u • Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) (⟨(p : 𝒪), hp_mem⟩ : ↥𝔪) +
        v • Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪))
          (⟨algebraMap (Polynomial ℤ) 𝒪 β, hβ_mem⟩ : ↥𝔪) = _
      rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add]
      congr 1; ext; simp [mul_comm]
    have hc_eq : c = ![IsLocalRing.residue 𝒪 u, IsLocalRing.residue 𝒪 v] := by
      ext i; fin_cases i
      · exact hu.symm
      · exact hv.symm
    rw [hc_eq, hmk, ← LinearMap.mem_ker, Submodule.ker_mkQ, mem_ideal_smul_top_iff_mem_sq] at hc
    obtain ⟨hu', hv'⟩ := (mem_maximalIdeal_sq_of_linear_comb p β hβ hirr u v).mp hc
    rw [hc_eq]; ext i; fin_cases i
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr hu'
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr hv'
  · intro q
    obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ q
    have hk_range : k.1 ∈ Set.range (fun H : Fin 2 → 𝒪 ↦
        ∑ j : Fin 2, ![(p : 𝒪), algebraMap (Polynomial ℤ) 𝒪 β] j * H j) := by
      rw [range_idealLinearComb_eq (maximal_generators_eq p β hβ hirr)]; exact k.2
    obtain ⟨H, hH⟩ := hk_range
    refine ⟨![IsLocalRing.residue 𝒪 (H 0), IsLocalRing.residue 𝒪 (H 1)], ?_⟩
    change H 0 • Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) (⟨(p : 𝒪), hp_mem⟩ : ↥𝔪) +
      H 1 • Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪))
        (⟨algebraMap (Polynomial ℤ) 𝒪 β, hβ_mem⟩ : ↥𝔪) =
      Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) k
    rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add]
    congr 1; apply Subtype.ext; simpa [Fin.sum_univ_two, mul_comm] using hH

/-- Coordinate isomorphism `𝔪 ⧸ (𝔪 • ⊤) ≃ₗ[𝔽_q] (Fin 2 → 𝔽_q)` in the `(p, β)` basis. -/
noncomputable def cotangentEquivResidueFin2 :
    LocalCotangent p β hβ hirr ≃ₗ[𝔽] (Fin 2 → 𝔽) :=
  (residueFin2EquivCotangent p β hβ hirr).symm

@[simp] theorem cotangentEquivResidueFin2_linearComb (u v : 𝒪) :
    cotangentEquivResidueFin2 p β hβ hirr
      (Submodule.Quotient.mk
        ⟨(p : 𝒪) * u + algebraMap (Polynomial ℤ) 𝒪 β * v,
          add_mem (Ideal.mul_mem_right u 𝔪 (natCast_mem_maximal_localPiece p β hβ hirr))
            (Ideal.mul_mem_right v 𝔪 (poly_mem_maximal_localPiece p β hβ hirr))⟩) =
      ![IsLocalRing.residue 𝒪 u, IsLocalRing.residue 𝒪 v] := by
  apply (residueFin2EquivCotangent p β hβ hirr).injective
  have h_eq : cotangentEquivResidueFin2 p β hβ hirr =
      (residueFin2EquivCotangent p β hβ hirr).symm := rfl
  rw [h_eq, LinearEquiv.apply_symm_apply]
  have hp_mem := natCast_mem_maximal_localPiece p β hβ hirr
  have hβ_mem := poly_mem_maximal_localPiece p β hβ hirr
  have hsmul : ∀ (r : 𝒪) (x : ↥𝔪),
      IsLocalRing.residue 𝒪 r • Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) x =
        r • Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) x := fun _ _ ↦ rfl
  have hres : residueFin2EquivCotangent p β hβ hirr
      ![IsLocalRing.residue 𝒪 u, IsLocalRing.residue 𝒪 v] =
      IsLocalRing.residue 𝒪 u • Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) ⟨(p : 𝒪), hp_mem⟩ +
        IsLocalRing.residue 𝒪 v • Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪))
          ⟨algebraMap (Polynomial ℤ) 𝒪 β, hβ_mem⟩ := rfl
  rw [hres, hsmul, hsmul, ← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add]
  change Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) _ = Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) _
  congr 1; ext; simp [mul_comm]

/-- Explicit `(p, β)` `𝔽_q`-basis of `𝔪 ⧸ (𝔪 • ⊤)` (`main.tex` line 1082). -/
noncomputable def cotangentBasis :
    Module.Basis (Fin 2) 𝔽 (LocalCotangent p β hβ hirr) :=
  Module.Basis.ofRepr ((cotangentEquivResidueFin2 p β hβ hirr).trans
    (Finsupp.linearEquivFunOnFinite _ _ (Fin 2)).symm)

theorem cotangentBasis_zero :
    cotangentBasis p β hβ hirr 0 =
      Submodule.mkQ _ ⟨(p : 𝒪), natCast_mem_maximal_localPiece p β hβ hirr⟩ := by
  apply (cotangentEquivResidueFin2 p β hβ hirr).injective
  have h0 := cotangentEquivResidueFin2_linearComb p β hβ hirr 1 0
  simp only [mul_one, mul_zero, add_zero, map_one, map_zero] at h0
  change _ = cotangentEquivResidueFin2 p β hβ hirr (Submodule.Quotient.mk _)
  rw [h0]
  simp only [cotangentBasis, Module.Basis.coe_ofRepr, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp

theorem cotangentBasis_one :
    cotangentBasis p β hβ hirr 1 =
      Submodule.mkQ _ ⟨algebraMap (Polynomial ℤ) 𝒪 β, poly_mem_maximal_localPiece p β hβ hirr⟩ := by
  apply (cotangentEquivResidueFin2 p β hβ hirr).injective
  have h1 := cotangentEquivResidueFin2_linearComb p β hβ hirr 0 1
  simp only [mul_zero, mul_one, zero_add, map_zero, map_one] at h1
  change _ = cotangentEquivResidueFin2 p β hβ hirr (Submodule.Quotient.mk _)
  rw [h1]
  simp only [cotangentBasis, Module.Basis.coe_ofRepr, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp

/-- The cotangent space `𝔪 ⧸ (𝔪 • ⊤)` has `𝔽_q`-dimension `2`. -/
theorem finrank_cotangent : Module.finrank 𝔽 (LocalCotangent p β hβ hirr) = 2 := by
  rw [Module.finrank_eq_card_basis (cotangentBasis p β hβ hirr), Fintype.card_fin]

/-- Uniform pushforward of `ringHaar 𝒪` onto `IsLocalRing.ResidueField 𝒪`. -/
theorem ringHaar_residue_preimage (S : Set 𝔽) :
    ringHaar 𝒪 { x : 𝒪 | IsLocalRing.residue 𝒪 x ∈ S } =
      (Nat.card S : ℝ≥0∞) / (p ^ β.natDegree : ℝ≥0∞) := by
  have hker_open : IsOpen ((IsLocalRing.residue 𝒪).toAddMonoidHom ⁻¹' {0}) := by
    have heq : ((IsLocalRing.residue 𝒪).toAddMonoidHom ⁻¹' {0}) = ((𝔪 ^ 1 : Ideal 𝒪) : Set 𝒪) := by
      ext x
      change IsLocalRing.residue 𝒪 x = 0 ↔ x ∈ 𝔪 ^ 1
      rw [pow_one]; exact IsLocalRing.residue_eq_zero_iff x
    rw [heq]; exact isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr 1
  have h := haar_preimage_of_surjective_open_ker (ringHaar 𝒪)
    (IsLocalRing.residue 𝒪).toAddMonoidHom Ideal.Quotient.mk_surjective hker_open S
  rwa [natCard_residueField_localPieceRingBorel, Nat.cast_pow] at h

/-- `ringHaar 𝒪` assigns probability `1 / (p ^ deg β)` to `𝔪`. -/
theorem ringHaar_maximalIdeal : ringHaar 𝒪 (𝔪 : Set 𝒪) = 1 / (p ^ β.natDegree : ℝ≥0∞) := by
  have hset : (𝔪 : Set 𝒪) = { x | IsLocalRing.residue 𝒪 x ∈ ({0} : Set 𝔽) } := by
    ext x; exact (IsLocalRing.residue_eq_zero_iff x).symm
  rw [hset, ringHaar_residue_preimage, Nat.card_eq_fintype_card, Fintype.card_unique, Nat.cast_one]

theorem ringHaar_real_notMem_maximalIdeal :
    (ringHaar 𝒪).real { x : 𝒪 | x ∉ 𝔪 } = 1 - 1 / ((p : ℝ) ^ β.natDegree) := by
  have hmeas : MeasurableSet (𝔪 : Set 𝒪) := by
    simpa [pow_one] using (isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr 1).measurableSet
  rw [show { x : 𝒪 | x ∉ 𝔪 } = (𝔪 : Set 𝒪)ᶜ from rfl, probReal_compl_eq_one_sub hmeas,
    Measure.real, ringHaar_maximalIdeal, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

/-- Conditional Haar law on `𝔪`: `ringHaar 𝒪 (Subtype.val '' A) = (1 / p ^ deg β) * idealHaar 𝔪 A`.
-/
theorem ringHaar_image_maximalIdeal_coe {A : Set ↥𝔪} (_hA : MeasurableSet A) :
    ringHaar 𝒪 (Subtype.val '' A) = (1 / (p ^ β.natDegree : ℝ≥0∞)) * idealHaar 𝔪 A := by
  have h𝔪_meas : MeasurableSet (𝔪 : Set 𝒪) := by
    simpa [pow_one] using (isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr 1).measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : ↥𝔪 → 𝒪) :=
    MeasurableEmbedding.subtype_coe h𝔪_meas
  let c : ℝ≥0∞ := (p ^ β.natDegree : ℝ≥0∞)
  have hc0 : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hc_top : c ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  let ν : Measure ↥𝔪 := c • (ringHaar 𝒪).comap Subtype.val
  have hν_apply : ∀ S : Set ↥𝔪, ν S = c * ringHaar 𝒪 (Subtype.val '' S) := fun S ↦ by
    change c * (ringHaar 𝒪).comap Subtype.val S = _; rw [hemb.comap_apply]
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν_apply, Subtype.coe_image_univ, ringHaar_maximalIdeal]
    exact ENNReal.mul_div_cancel hc0 hc_top⟩
  have : ν.IsAddLeftInvariant := by
    rw [← forall_measure_preimage_add_iff]; intro k₀ S _
    rw [hν_apply, hν_apply]
    have himg : Subtype.val '' ((k₀ + ·) ⁻¹' S) = (k₀.1 + ·) ⁻¹' (Subtype.val '' S) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨fun ⟨k, hk, hky⟩ ↦ ⟨k₀ + k, hk, by subst hky; rfl⟩, fun ⟨k, hk, hky⟩ ↦ ?_⟩
      have hy_mem : y ∈ 𝔪 := by
        rw [show y = k.1 - k₀.1 from eq_sub_of_add_eq' hky.symm]; exact sub_mem k.2 k₀.2
      exact ⟨⟨y, hy_mem⟩, by rwa [show k₀ + ⟨y, hy_mem⟩ = k from Subtype.ext hky.symm], rfl⟩
    rw [himg, measure_preimage_add]
  have hval := congr_arg (fun μ : Measure ↥𝔪 ↦ μ A) (eq_idealHaar_of_isAddLeftInvariant 𝔪 ν)
  rw [hν_apply] at hval
  calc ringHaar 𝒪 (Subtype.val '' A)
      = (1 / c) * (c * ringHaar 𝒪 (Subtype.val '' A)) := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
    _ = (1 / c) * idealHaar 𝔪 A := by rw [hval]

/-- Coordinate additive homomorphism `↥𝔪 →+ (Fin 2 → 𝔽_q)` via `cotangentEquivResidueFin2`. -/
noncomputable def cotangentCoordAddHom : ↥𝔪 →+ (Fin 2 → 𝔽) :=
  (cotangentEquivResidueFin2 p β hβ hirr).toAddMonoidHom.comp
    (Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪))).toAddMonoidHom

theorem cotangentCoordAddHom_apply (k : ↥𝔪) :
    cotangentCoordAddHom p β hβ hirr k =
      cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ (𝔪 • (⊤ : Submodule 𝒪 ↥𝔪)) k) := by
  simp [cotangentCoordAddHom]

theorem surjective_cotangentCoordAddHom :
    Function.Surjective (cotangentCoordAddHom p β hβ hirr) :=
  (cotangentEquivResidueFin2 p β hβ hirr).surjective.comp (Submodule.mkQ_surjective _)

private lemma isOpen_cotangentCoord_ker : IsOpen (cotangentCoordAddHom p β hβ hirr ⁻¹' {0}) := by
  have hpre : cotangentCoordAddHom p β hβ hirr ⁻¹' {0} =
      Subtype.val ⁻¹' (((𝔪 ^ 2 : Ideal 𝒪) : Set 𝒪)) := by
    ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, cotangentCoordAddHom_apply]
    rw [map_eq_zero_iff _ (cotangentEquivResidueFin2 p β hβ hirr).injective,
      ← LinearMap.mem_ker, Submodule.ker_mkQ, mem_ideal_smul_top_iff_mem_sq]
    rfl
  rw [hpre]
  exact (isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr 2).preimage continuous_subtype_val

theorem isOpen_cotangentCoord_preimage (S : Set (Fin 2 → 𝔽)) :
    IsOpen (cotangentCoordAddHom p β hβ hirr ⁻¹' S) := by
  have heq : cotangentCoordAddHom p β hβ hirr ⁻¹' S =
      ⋃ u ∈ S, cotangentCoordAddHom p β hβ hirr ⁻¹' {u} := by ext k; simp
  rw [heq]; refine isOpen_biUnion fun u _ ↦ ?_
  obtain ⟨k₀, rfl⟩ := surjective_cotangentCoordAddHom p β hβ hirr u
  have hcoset : cotangentCoordAddHom p β hβ hirr ⁻¹' {cotangentCoordAddHom p β hβ hirr k₀} =
      (-k₀ + ·) ⁻¹' (cotangentCoordAddHom p β hβ hirr ⁻¹' {0}) := by
    ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add, map_neg, neg_add_eq_zero]
    exact eq_comm
  rw [hcoset]
  exact (isOpen_cotangentCoord_ker p β hβ hirr).preimage (continuous_const.add continuous_id)

/-- Uniform pushforward of `idealHaar 𝔪` onto `Fin 2 → 𝔽_q` along `cotangentEquivResidueFin2`. -/
theorem idealHaar_cotangent_preimage (S : Set (Fin 2 → 𝔽)) :
    idealHaar 𝔪 { k | cotangentEquivResidueFin2 p β hβ hirr (Submodule.mkQ _ k) ∈ S } =
      (Nat.card S : ℝ≥0∞) / ((p ^ β.natDegree : ℝ≥0∞) ^ 2) := by
  have h := haar_preimage_of_surjective_open_ker (idealHaar 𝔪)
    (cotangentCoordAddHom p β hβ hirr) (surjective_cotangentCoordAddHom p β hβ hirr)
    (isOpen_cotangentCoord_ker p β hβ hirr) S
  have hcard : Nat.card (Fin 2 → 𝔽) = (p ^ β.natDegree) ^ 2 := by
    rw [Nat.card_fun, Nat.card_fin, natCard_residueField_localPieceRingBorel]
  rwa [hcard, Nat.cast_pow, Nat.cast_pow] at h


end CotangentAndHaar

end Papers.arxiv_2603_26932

end
