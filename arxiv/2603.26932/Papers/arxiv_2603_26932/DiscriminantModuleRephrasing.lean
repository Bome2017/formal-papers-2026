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

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Length
public import Papers.arxiv_2603_26932.ModulePieces
public import Papers.arxiv_2603_26932.SylvesterDiscriminant

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Multiplicity
import Papers.arxiv_2603_26932.WalkModuleRephrasing
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal

/-!
# Module-Theoretic Rephrasing of the Discriminant Conditions (`arXiv:2603.26932v1`, §3.2.2)

This module formalizes Section 3.2.2 (`Connection to the cokernel`, `main.tex` lines 609–751) of
Nikita Lvov and Alexander Van Werde, *On the satisfaction frequency of spectral characterization
conditions* (`arXiv:2603.26932v1`), under standard Lean axioms, for arbitrary `n × n` integer
matrices `M : Matrix (Fin n) (Fin n) ℤ` without assuming symmetry.

## Main declarations

* `localModulePieceModP`, `localModulePieceModPEquivPolyQuot`, `charCokerModPEquiv`,
  `exists_giddyLobster_decomposition`, `exists_unripeUser_decomposition`: mod-`p` local cokernels
  and SNF / Chinese remainder decompositions (`eq:GiddyLobster`, `eq:UnripeUser`).
* `length_polyZModQuot_pow`, `emultiplicity_charpoly_mod_eq_length_localModulePieceModP`,
  `sSup_pow_dvd_charpoly_mod_eq_toNat_length`: Lemma 3.7 (`lem: DivLength`, `eq:UsefulRag`).
* `not_prime_dvd_matrixDiscriminant_iff`: Proposition 3.8 (`eq:RipeRock`).
* `charCokerModXSubCLinearEquiv`, `padicGroupPieceCharSubScalarEquiv`,
  `exactPrimeDvd_det_iff_padicGroupPiece`, `exactPrimeDvd_det_sub_scalar_iff`: `(eq:LoudCamel)` and
  Lemma 3.9 (`lem: ExactPDivisibility`, `eq:VagueInk`).
* `emultiplicity_eq_two_iff_cokerModP`, `exactPrimeDvd_matrixDiscriminant_iff`: length-`2`
  dichotomy (`eqn: ModulesLength2`) and Proposition 3.10 (`eq:RipeRockTwo`).

## Source correspondence

* Lemma 3.7 (`\label{lem: DivLength}`, lines 614–652): `exists_giddyLobster_decomposition`,
  `exists_unripeUser_decomposition`, `emultiplicity_charpoly_mod_eq_length_localModulePieceModP`,
  `sSup_pow_dvd_charpoly_mod_eq_toNat_length`.
* Proposition 3.8 (`\label{prop: ModuleRephrasingDiscriminantCondition}`, lines 654–666):
  `not_prime_dvd_matrixDiscriminant_iff`.
* Lemma 3.9 (`\label{lem: ExactPDivisibility}`, lines 669–710):
  `padicGroupPieceCharSubScalarEquiv`, `exactPrimeDvd_det_sub_scalar_iff`.
* Proposition 3.10 (`\label{prop: ModuleRephrasingDiscriminantConditionTwo}`, lines 712–751):
  `emultiplicity_eq_two_iff_cokerModP`, `exactPrimeDvd_matrixDiscriminant_iff`.
-/

public section

namespace Papers.arxiv_2603_26932

open scoped Matrix Pointwise
open Matrix Polynomial TensorProduct DirectSum

universe u

/-! ### 1. Mod-`p` local cokernel quotients and Smith normal form over `(ZMod p)[X]` -/

/-- Quotient `𝓜_{p, β} ⧸ p 𝓜_{p, β}` equipped with its canonical
`LocalPieceRing p β ⧸ Ideal.span {(p : LocalPieceRing p β)}`-, `LocalPieceRing p β`-, and
`ℤ[X]`-module structures (`main.tex` line 624). -/
@[expose] def localModulePieceModP (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] : Type u :=
  (localModulePiece p β 𝓜) ⧸
    ((p : LocalPieceRing p β) • (⊤ : Submodule (LocalPieceRing p β) (localModulePiece p β 𝓜)))

namespace localModulePieceModP

noncomputable instance instAddCommGroup (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] : AddCommGroup (localModulePieceModP p β 𝓜) :=
  inferInstanceAs (AddCommGroup ((localModulePiece p β 𝓜) ⧸ _))

noncomputable instance instModuleLocalPieceRing (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    Module (LocalPieceRing p β) (localModulePieceModP p β 𝓜) :=
  inferInstanceAs (Module (LocalPieceRing p β) ((localModulePiece p β 𝓜) ⧸ _))

noncomputable instance instModulePolyInt (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    Module (Polynomial ℤ) (localModulePieceModP p β 𝓜) :=
  inferInstanceAs (Module (Polynomial ℤ) ((localModulePiece p β 𝓜) ⧸ _))

instance instIsScalarTowerPolyIntLocalPiece (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    IsScalarTower (Polynomial ℤ) (LocalPieceRing p β) (localModulePieceModP p β 𝓜) :=
  inferInstanceAs (IsScalarTower (Polynomial ℤ) (LocalPieceRing p β) ((localModulePiece p β 𝓜) ⧸ _))

noncomputable instance instModuleQuotNatCast (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    Module (LocalPieceRing p β ⧸ Ideal.span {(p : LocalPieceRing p β)})
      (localModulePieceModP p β 𝓜) :=
  Module.IsTorsionBy.module fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk ((p : LocalPieceRing p β) • x) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨x, Submodule.mem_top, rfl⟩

instance instIsScalarTowerQuotNatCast (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    IsScalarTower (LocalPieceRing p β) (LocalPieceRing p β ⧸ Ideal.span {(p : LocalPieceRing p β)})
      (localModulePieceModP p β 𝓜) where
  smul_assoc r q x := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    change ((Ideal.Quotient.mk _ r) * (Ideal.Quotient.mk _ s)) • x =
      r • ((Ideal.Quotient.mk _ s) • x)
    rw [← map_mul]; exact mul_smul r s x

end localModulePieceModP

/-- Canonical `ℤ[X]`-linear identification between `localModulePieceModP p β 𝓜` and
`(localModulePiece p β 𝓜) ⧸ ((p : ℤ[X]) • ⊤)`. -/
noncomputable def localModulePieceModPEquivPolyQuot (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] : localModulePieceModP p β 𝓜 ≃ₗ[Polynomial ℤ]
      ((localModulePiece p β 𝓜) ⧸
        ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (localModulePiece p β 𝓜)))) := by
  have hsub : (((p : LocalPieceRing p β) •
      (⊤ : Submodule (LocalPieceRing p β) (localModulePiece p β 𝓜))).restrictScalars
        (Polynomial ℤ)) =
      ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (localModulePiece p β 𝓜))) := by
    ext x; change x ∈ (p : LocalPieceRing p β) • (⊤ : Submodule (LocalPieceRing p β) _) ↔
      x ∈ (p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) _)
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Nat.cast_smul_eq_nsmul]
  exact (Submodule.Quotient.restrictScalarsEquiv (Polynomial ℤ) _).symm.trans
    (Submodule.quotEquivOfEq _ _ hsub)

/-- First isomorphism in `eq:GiddyLobster` (`main.tex` lines 633–635):
`coker(M - X I) ⧸ p coker(M - X I) ≃ₗ[ℤ[X]] coker(M̄ - X I)` where `M̄ = M mod p`. -/
noncomputable def charCokerModPEquiv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) :
    ((matrixCoker (charLinearMatrix M)) ⧸
      ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker (charLinearMatrix M))))) ≃ₗ[
        Polynomial ℤ] matrixCoker (charLinearMatrix (M.map (Int.castRingHom (ZMod p)))) := by
  let Mbar := M.map (Int.castRingHom (ZMod p))
  let red : Polynomial ℤ →+* Polynomial (ZMod p) := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  have hred_surj : Function.Surjective red :=
    Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective
  let redVec : (Fin n → Polynomial ℤ) →ₗ[Polynomial ℤ] (Fin n → Polynomial (ZMod p)) :=
    { toFun := fun w i ↦ red (w i), map_add' := fun u v ↦ _root_.funext fun i ↦ map_add red _ _,
      map_smul' := fun f w ↦ _root_.funext fun i ↦ map_mul red f (w i) }
  let π : (Fin n → Polynomial ℤ) →ₗ[Polynomial ℤ] matrixCoker (charLinearMatrix Mbar) :=
    ((matrixCokerMk (charLinearMatrix Mbar)).restrictScalars (Polynomial ℤ)).comp redVec
  have hπ_surj : Function.Surjective π := fun y ↦ by
    obtain ⟨wbar, rfl⟩ := matrixCokerMk_surjective (charLinearMatrix Mbar) y
    choose w hw using fun i ↦ hred_surj (wbar i)
    exact ⟨w, congr_arg (matrixCokerMk (charLinearMatrix Mbar)) (_root_.funext hw)⟩
  have hmap_char (u : Fin n → Polynomial ℤ) :
      redVec (charLinearMatrix M *ᵥ u) = charLinearMatrix Mbar *ᵥ redVec u := by
    funext i; rw [charLinearMatrix_mulVec, charLinearMatrix_mulVec]
    simp [redVec, red, Mbar, Matrix.mulVec, dotProduct, Polynomial.map_sum]
  let I : Submodule (Polynomial ℤ) (Fin n → Polynomial ℤ) :=
    LinearMap.range (Matrix.mulVecLin (charLinearMatrix M))
  let P : Submodule (Polynomial ℤ) (Fin n → Polynomial ℤ) := (p : Polynomial ℤ) • ⊤
  have hπ_ker : LinearMap.ker π = I ⊔ P := by
    refine le_antisymm (fun w hw ↦ ?_) (sup_le ?_ ?_)
    · rw [LinearMap.mem_ker] at hw
      change matrixCokerMk (charLinearMatrix Mbar) (redVec w) = 0 at hw
      obtain ⟨ubar, hubar⟩ := (matrixCokerMk_eq_zero_iff (charLinearMatrix Mbar) (redVec w)).mp hw
      choose u hu using fun j ↦ hred_surj (ubar j); have hru : redVec u = ubar := _root_.funext hu
      have hmemP (i : Fin n) :
          ∃ q : Polynomial ℤ, (p : Polynomial ℤ) * q = (w - charLinearMatrix M *ᵥ u) i := by
        have hdiff : ((w - charLinearMatrix M *ᵥ u) i).map (Int.castRingHom (ZMod p)) = 0 := by
          change red (w i - (charLinearMatrix M *ᵥ u) i) = 0
          rw [map_sub, show red ((charLinearMatrix M *ᵥ u) i) = (redVec (charLinearMatrix M *ᵥ u)) i
            from rfl, hmap_char, hru, hubar]; exact sub_self _
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
          (mem_span_natCast_poly_of_map_zmod_eq_zero hdiff)
        exact ⟨q, hq.symm⟩
      choose q hq using hmemP
      exact Submodule.mem_sup.mpr ⟨charLinearMatrix M *ᵥ u, ⟨u, rfl⟩, (p : Polynomial ℤ) • q,
        (Submodule.mem_smul_pointwise_iff_exists _ (p : Polynomial ℤ) ⊤).mpr
          ⟨q, Submodule.mem_top, rfl⟩, _root_.funext fun i ↦ by simp [hq i]⟩
    · rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]
      change matrixCokerMk (charLinearMatrix Mbar) (redVec (charLinearMatrix M *ᵥ u)) = 0
      rw [hmap_char, matrixCokerMk_mulVec]
    · intro w hw
      rcases (Submodule.mem_smul_pointwise_iff_exists w (p : Polynomial ℤ) ⊤).mp hw with ⟨v, _, rfl⟩
      have h0 : redVec ((p : Polynomial ℤ) • v) = 0 := _root_.funext fun i ↦ by
        change ((p : Polynomial ℤ) * v i).map (Int.castRingHom (ZMod p)) = 0
        rw [Polynomial.map_mul, Polynomial.map_natCast, ← Polynomial.C_eq_natCast p,
          ZMod.natCast_self, map_zero, zero_mul]
      rw [LinearMap.mem_ker]
      change matrixCokerMk (charLinearMatrix Mbar) (redVec ((p : Polynomial ℤ) • v)) = 0
      rw [h0, map_zero]
  have hmap_sup : (I ⊔ P).map I.mkQ =
      ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (matrixCoker (charLinearMatrix M)))) := by
    have hI0 : I.map I.mkQ = ⊥ := by
      ext y; simp only [Submodule.mem_map, Submodule.mem_bot]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (Submodule.Quotient.mk_eq_zero I).mpr hx,
        fun hy ↦ ⟨0, zero_mem I, hy.symm ▸ map_zero I.mkQ⟩⟩
    rw [Submodule.map_sup, hI0, bot_sup_eq]; ext y
    simp only [P, Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top,
      true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨I.mkQ v, (map_smul I.mkQ (p : Polynomial ℤ) v).symm⟩
    · rintro ⟨q, rfl⟩; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective I q
      exact ⟨(p : Polynomial ℤ) • v, ⟨v, rfl⟩, map_smul I.mkQ (p : Polynomial ℤ) v⟩
  exact (Submodule.quotEquivOfEq _ _ hmap_sup.symm).trans
    ((Submodule.quotientQuotientEquivQuotient I (I ⊔ P) le_sup_left).trans
      ((Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective π hπ_surj)))

private theorem isCoprime_span_singleton_of_isCoprime {R : Type*} [CommRing R] {a b : R}
    (h : IsCoprime a b) : IsCoprime (Ideal.span {a}) (Ideal.span {b}) := by
  obtain ⟨u, v, huv⟩ := h
  exact Ideal.isCoprime_iff_exists.mpr ⟨u * a, Ideal.mul_mem_left _ u
    (Ideal.mem_span_singleton_self a), v * b, Ideal.mul_mem_left _ v
    (Ideal.mem_span_singleton_self b), huv⟩

private theorem isCoprime_monicIrredPoly_of_ne {K : Type*} [Field K]
    {β₁ β₂ : MonicIrredPoly K} (hne : β₁ ≠ β₂) : IsCoprime β₁.1 β₂.1 := by
  rw [β₁.2.2.coprime_iff_not_dvd]; intro hdvd
  exact hne (Subtype.ext
    (Polynomial.eq_of_monic_of_associated β₁.2.1 β₂.2.1 (β₁.2.2.associated_of_dvd β₂.2.2 hdvd)))

/-- Chinese remainder decomposition (`eq:GiddyLobster`, `main.tex` lines 633–638): over
`(ZMod p)[X]`, `coker(M̄ - X I)` decomposes into primary cyclic modules `(ZMod p)[X] ⧸ (β_i^λ)`
whose exponents sum to the factorization of `charpoly M mod p`. -/
theorem exists_giddyLobster_decomposition {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] (S₀ : Finset (MonicIrredPoly (ZMod p))) :
    ∃ (S : Finset (MonicIrredPoly (ZMod p))) (lam : S → Fin n → ℕ), S₀ ⊆ S ∧
      M.charpoly.map (Int.castRingHom (ZMod p)) = (∏ i : S, i.1.1 ^ (∑ j : Fin n, lam i j)) ∧
      Nonempty (matrixCoker (charLinearMatrix (M.map (Int.castRingHom (ZMod p)))) ≃ₗ[
        Polynomial (ZMod p)]
        ∀ (i : S) (j : Fin n), (Polynomial (ZMod p) ⧸ Ideal.span {i.1.1 ^ lam i j})) := by
  classical
  let B := Polynomial (ZMod p); let Mbar := M.map (Int.castRingHom (ZMod p))
  obtain ⟨L, Q, d, hL, hQ, hSNF⟩ := (charLinearMatrix Mbar).exists_mul_mul_eq_diagonal
  have hchar_det : (charLinearMatrix Mbar).det = (-1 : B) ^ n * Mbar.charpoly := by
    have hneg : charLinearMatrix Mbar = -Mbar.charmatrix := Matrix.ext fun i j ↦ by
      by_cases hij : i = j <;> simp [charLinearMatrix_apply, Matrix.charmatrix, hij]
    rw [hneg, Matrix.det_neg, Fintype.card_fin, Matrix.charpoly]
  have hd_prod_assoc : Associated (∏ j : Fin n, d j) Mbar.charpoly := by
    have hdet : L.det * (charLinearMatrix Mbar).det * Q.det = ∏ j : Fin n, d j := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, hSNF, Matrix.det_diagonal]
    rw [hchar_det] at hdet; obtain ⟨u, hu_eq⟩ := (hL.mul (isUnit_one.neg.pow n)).mul hQ
    refine ⟨u⁻¹, ?_⟩; calc (∏ j : Fin n, d j) * ↑u⁻¹
        = (Mbar.charpoly * (L.det * (-1 : B) ^ n * Q.det)) * ↑u⁻¹ := by rw [← hdet]; ring
      _ = Mbar.charpoly * (↑u * ↑u⁻¹) := by rw [hu_eq, mul_assoc]
      _ = Mbar.charpoly := by rw [Units.mul_inv, mul_one]
  have hprod_ne : (∏ j : Fin n, d j) ≠ 0 := fun h0 ↦
    (Matrix.charpoly_monic Mbar).ne_zero
      ((associated_zero_iff_eq_zero _).mp ((h0 ▸ hd_prod_assoc).symm))
  have hd_ne (j : Fin n) : d j ≠ 0 := (Finset.prod_ne_zero_iff.mp hprod_ne) j (Finset.mem_univ j)
  let g (j : Fin n) : B := d j * Polynomial.C (d j).leadingCoeff⁻¹
  have hg_mon (j : Fin n) : (g j).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hd_ne j))]
  have hg_span (j : Fin n) : Ideal.span {d j} = Ideal.span {g j} :=
    (Ideal.span_singleton_mul_right_unit (IsUnit.map Polynomial.C
      (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hd_ne j))))) (d j)).symm
  have hg_prod : (∏ j : Fin n, g j) = M.charpoly.map (Int.castRingHom (ZMod p)) := by
    obtain ⟨uc, huc⟩ : IsUnit (∏ j : Fin n, (Polynomial.C (d j).leadingCoeff⁻¹ : B)) :=
      Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun j _ ↦
        IsUnit.map Polynomial.C
          (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hd_ne j))))
    have hassoc : Associated (∏ j : Fin n, g j) Mbar.charpoly := by
      rw [show (∏ j : Fin n, g j) = (∏ j : Fin n, d j) * ↑uc by
        rw [huc, ← Finset.prod_mul_distrib]]
      exact (associated_mul_unit_right _ _ uc.isUnit).symm.trans hd_prod_assoc
    rw [← Matrix.charpoly_map]; exact Polynomial.eq_of_monic_of_associated
      (monic_prod_of_monic Finset.univ g fun j _ ↦ hg_mon j) (Matrix.charpoly_monic Mbar) hassoc
  choose s e _ hgj_eq using fun j ↦ exists_monicIrred_pow_factorization (hg_mon j)
  let S : Finset (MonicIrredPoly (ZMod p)) := S₀ ∪ Finset.univ.biUnion s
  let lam (i : S) (j : Fin n) : ℕ := if i.1 ∈ s j then e j i.1 else 0
  have hgj_finset (j : Fin n) : g j = ∏ γ ∈ S, γ.1 ^ (if γ ∈ s j then e j γ else 0) := by
    rw [hgj_eq j, Finset.prod_congr (g := fun γ ↦ γ.1 ^ (if γ ∈ s j then e j γ else 0)) rfl
      fun γ hγ ↦ by simp [hγ]]
    exact Finset.prod_subset
      (fun γ hγ ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hγ⟩))
      (fun γ _ hnot ↦ by simp [hnot])
  have hgj_S (j : Fin n) : g j = ∏ i : S, i.1.1 ^ lam i j := by
    rw [hgj_finset j, ← S.prod_coe_sort fun γ ↦ γ.1 ^ (if γ ∈ s j then e j γ else 0)]
  have hchar_prod : M.charpoly.map (Int.castRingHom (ZMod p)) =
      ∏ i : S, i.1.1 ^ (∑ j : Fin n, lam i j) := by
    rw [← hg_prod]; simp_rw [hgj_S]; rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun i _ ↦
      Finset.prod_pow_eq_pow_sum Finset.univ (fun j ↦ lam i j) i.1.1
  let eCokerSNF : matrixCoker (charLinearMatrix Mbar) ≃ₗ[B] ∀ j : Fin n, (B ⧸ Ideal.span {g j}) :=
    (matrixCokerEquivPiQuotOfSNF hL hQ hSNF).trans
      (LinearEquiv.piCongrRight fun j ↦ (Ideal.quotientEquivAlgOfEq B (hg_span j)).toLinearEquiv)
  let eCRT (j : Fin n) : (B ⧸ Ideal.span {g j}) ≃ₗ[B]
      ∀ i : S, (B ⧸ Ideal.span {i.1.1 ^ lam i j}) := by
    let J : S → Ideal B := fun i ↦ Ideal.span {i.1.1 ^ lam i j}
    have hpair : Pairwise (Function.onFun IsCoprime J) := fun i₁ i₂ hne ↦
      isCoprime_span_singleton_of_isCoprime
        (((isCoprime_monicIrredPoly_of_ne (fun h ↦ hne (Subtype.ext h))).pow_left).pow_right)
    have hpairS : (S : Set (MonicIrredPoly (ZMod p))).Pairwise
        (Function.onFun IsCoprime fun γ ↦ Ideal.span {γ.1 ^ (if γ ∈ s j then e j γ else 0)}) :=
      fun _ _ _ _ hne ↦ isCoprime_span_singleton_of_isCoprime
        (((isCoprime_monicIrredPoly_of_ne hne).pow_left).pow_right)
    have hspan : Ideal.span {g j} = ⨅ i : S, J i := by
      rw [hgj_finset j, ← Ideal.prod_span_singleton,
        Ideal.prod_eq_iInf_of_pairwise_isCoprime hpairS]
      exact le_antisymm (le_iInf fun i ↦ iInf₂_le i.1 i.2) (le_iInf₂ fun γ hγ ↦ iInf_le J ⟨γ, hγ⟩)
    let eRing : (B ⧸ Ideal.span {g j}) ≃+* ∀ i : S, (B ⧸ J i) :=
      (Ideal.quotEquivOfEq hspan).trans (Ideal.quotientInfRingEquivPiQuotient J hpair)
    exact { eRing.toAddEquiv with
      map_smul' := fun P q ↦ by
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q; ext i
        change eRing (Ideal.Quotient.mk _ (P * F)) i = P • (eRing (Ideal.Quotient.mk _ F) i)
        rw [map_mul]; rfl }
  let eSwap : (∀ (j : Fin n) (i : S), (B ⧸ Ideal.span {i.1.1 ^ lam i j})) ≃ₗ[B]
      ∀ (i : S) (j : Fin n), (B ⧸ Ideal.span {i.1.1 ^ lam i j}) :=
    { Equiv.piComm _ with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨S, lam, Finset.subset_union_left, hchar_prod,
    ⟨eCokerSNF.trans ((LinearEquiv.piCongrRight eCRT).trans eSwap)⟩⟩

/-! ### 2. Base change to `LocalPieceRing p β`, `(eq:UnripeUser)`, and Lemma 3.7 -/

/-- Surjective `ℤ[X]`-algebra projection from `LocalPieceRing p β` onto
`(ZMod p)[X] ⧸ Ideal.span {(β mod p)^k}` induced by `evalₐ p β (1 + k)`. -/
noncomputable def localPieceToPolyZModQuotPow (p : ℕ) (β : Polynomial ℤ) (k : ℕ) :
    LocalPieceRing p β →ₐ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ k}) := by
  have hle : (maxIdealZX p β) ^ (1 + k) ≤ Ideal.span {(p : Polynomial ℤ), β ^ k} := by
    have h1 := span_pair_pow_add_le (p : Polynomial ℤ) β 1 k; rwa [pow_one, ← maxIdealZX_def] at h1
  let mapPow : (Polynomial (ZMod p) ⧸ Ideal.span {(β ^ k).map (Int.castRingHom (ZMod p))}) ≃+*
      (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ k}) :=
    Ideal.quotEquivOfEq (by rw [Polynomial.map_pow])
  refine { (mapPow.toRingHom.comp ((quotSpanNatPolyEquiv p (β ^ k)).toRingHom.comp
      ((Ideal.Quotient.factor hle).comp (LocalPieceRing.evalₐ p β (1 + k)).toRingHom))) with
    commutes' := fun f ↦ by
      change mapPow (quotSpanNatPolyEquiv p (β ^ k)
        (Ideal.Quotient.factor hle (LocalPieceRing.evalₐ p β (1 + k) (algebraMap _ _ f)))) = _
      rw [LocalPieceRing.evalₐ_algebraMap, Ideal.Quotient.factor_mk, quotSpanNatPolyEquiv_mk,
        Ideal.quotEquivOfEq_mk]; rfl }

private theorem surjective_localPieceToPolyZModQuotPow (p : ℕ) (β : Polynomial ℤ) (k : ℕ) :
    Function.Surjective (localPieceToPolyZModQuotPow p β k) := fun q ↦ by
  obtain ⟨gbar, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨f, hf⟩ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective gbar
  refine ⟨algebraMap (Polynomial ℤ) (LocalPieceRing p β) f, ?_⟩
  rw [(localPieceToPolyZModQuotPow p β k).commutes]
  change Ideal.Quotient.mk _ (f.map (Int.castRingHom (ZMod p))) = _; rw [hf]

private theorem ker_localPieceToPolyZModQuotPow (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) (k : ℕ) :
    RingHom.ker (localPieceToPolyZModQuotPow p β k).toRingHom =
      Ideal.span {(p : LocalPieceRing p β),
        algebraMap (Polynomial ℤ) (LocalPieceRing p β) (β ^ k)} := by
  let R := LocalPieceRing p β; let _ : IsLocalRing R := isLocalRing_localPieceRing p hirr
  let J : Ideal R := Ideal.span {(p : R), algebraMap (Polynomial ℤ) R (β ^ k)}
  have hJ_le : J ≤ RingHom.ker (localPieceToPolyZModQuotPow p β k).toRingHom := by
    rw [Ideal.span_le]; intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast]
      change Ideal.Quotient.mk _ ((p : Polynomial (ZMod p))) = 0
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero, map_zero]
    · rw [Set.mem_singleton_iff.mp hx', SetLike.mem_coe, RingHom.mem_ker,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, (localPieceToPolyZModQuotPow p β k).commutes]
      change Ideal.Quotient.mk _ ((β ^ k).map (Int.castRingHom (ZMod p))) = 0
      rw [Polynomial.map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
  refine le_antisymm (fun r hr ↦ ?_) hJ_le
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (LocalPieceRing.evalₐ p β (1 + k) r)
  have hdiff_ker : r - algebraMap (Polynomial ℤ) R f ∈
      RingHom.ker (LocalPieceRing.evalₐ p β (1 + k)).toRingHom := by
    rw [RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      LocalPieceRing.evalₐ_algebraMap, hf, sub_self]
  rw [ker_evalₐ_localPieceRing p hirr (1 + k), maximalIdeal_localPieceRing p hirr] at hdiff_ker
  have hpow_le : (Ideal.span {(p : R), algebraMap (Polynomial ℤ) R β}) ^ (1 + k) ≤ J := by
    have h1 := span_pair_pow_add_le (p : R) (algebraMap (Polynomial ℤ) R β) 1 k
    rwa [pow_one, ← map_pow] at h1
  have hdiff_J : r - algebraMap (Polynomial ℤ) R f ∈ J := hpow_le hdiff_ker
  have hf_zero : localPieceToPolyZModQuotPow p β k (algebraMap (Polynomial ℤ) R f) = 0 := by
    have hr0 : localPieceToPolyZModQuotPow p β k r = 0 := hr
    have hsub0 : localPieceToPolyZModQuotPow p β k (r - algebraMap (Polynomial ℤ) R f) = 0 :=
      hJ_le hdiff_J
    rw [show algebraMap (Polynomial ℤ) R f = r - (r - algebraMap (Polynomial ℤ) R f) by abel,
      map_sub, hr0, hsub0, sub_self]
  rw [(localPieceToPolyZModQuotPow p β k).commutes] at hf_zero
  change Ideal.Quotient.mk _ (f.map (Int.castRingHom (ZMod p))) = 0 at hf_zero
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← Polynomial.map_pow] at hf_zero
  obtain ⟨qbar, hqbar⟩ := hf_zero
  obtain ⟨q, rfl⟩ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective qbar
  have hfp0 : (f - β ^ k * q).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hqbar, sub_self]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (mem_span_natCast_poly_of_map_zmod_eq_zero hfp0)
  have hf_J : algebraMap (Polynomial ℤ) R f ∈ J := by
    rw [show f = (p : Polynomial ℤ) * u + β ^ k * q by linear_combination hu,
      map_add, map_mul, map_mul, map_natCast]
    exact add_mem (Ideal.mul_mem_right _ J (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right _ J (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  change r ∈ J
  rw [show r = (r - algebraMap (Polynomial ℤ) R f) + algebraMap (Polynomial ℤ) R f by abel]
  exact add_mem hdiff_J hf_J

/-- Wrapper equipping `(ZMod p)[X] ⧸ Ideal.span {(β mod p)^k}` with its canonical
`LocalPieceRing p β`- and `ℤ[X]`-algebra structures. -/
@[expose] def PolyZModQuotPowPiece (p : ℕ) (β : Polynomial ℤ) (k : ℕ) : Type :=
  Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ k}

namespace PolyZModQuotPowPiece

noncomputable instance instCommRing (p : ℕ) (β : Polynomial ℤ) (k : ℕ) :
    CommRing (PolyZModQuotPowPiece p β k) := inferInstanceAs (CommRing (Polynomial (ZMod p) ⧸ _))

noncomputable instance instAlgebraPolyInt (p : ℕ) (β : Polynomial ℤ) (k : ℕ) :
    Algebra (Polynomial ℤ) (PolyZModQuotPowPiece p β k) :=
  inferInstanceAs (Algebra (Polynomial ℤ) (Polynomial (ZMod p) ⧸ _))

noncomputable instance instAlgebraLocalPieceRing (p : ℕ) (β : Polynomial ℤ) (k : ℕ) :
    Algebra (LocalPieceRing p β) (PolyZModQuotPowPiece p β k) :=
  (localPieceToPolyZModQuotPow p β k).toRingHom.toAlgebra

instance instIsScalarTowerPolyIntLocalPiece (p : ℕ) (β : Polynomial ℤ) (k : ℕ) :
    IsScalarTower (Polynomial ℤ) (LocalPieceRing p β) (PolyZModQuotPowPiece p β k) :=
  IsScalarTower.of_algebraMap_eq fun f ↦ ((localPieceToPolyZModQuotPow p β k).commutes f).symm

/-- Canonical `ℤ[X]`-linear identification with
`Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ k}`. -/
@[expose] noncomputable def equivPolyZModQuot (p : ℕ) (β : Polynomial ℤ) (k : ℕ) :
    PolyZModQuotPowPiece p β k ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ k}) :=
  LinearEquiv.refl (Polynomial ℤ) _

end PolyZModQuotPowPiece

/-- Diagonal tensor identity (`main.tex` line 639):
`((ZMod p)[X] ⧸ ((β mod p)^k)) ⊗_{ℤ[X]} R_{p, β} ≃ₗ[R_{p, β}] (ZMod p)[X] ⧸ ((β mod p)^k)`. -/
noncomputable def polyZModQuotPowTensorLocalPieceEquiv (p : ℕ) [Fact p.Prime]
    {β : Polynomial ℤ} (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) (k : ℕ) :
    localModulePiece p β
        (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ k}) ≃ₗ[
          LocalPieceRing p β] PolyZModQuotPowPiece p β k := by
  let R := LocalPieceRing p β
  let Qk := Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ k}
  let πk := localPieceToPolyZModQuotPow p β k
  have h0_tmul (r : R) : localModulePiece.tmul p β (0 : Qk) r = 0 := by
    rw [← zero_smul (Polynomial ℤ) (0 : Qk), ← localModulePiece.polyInt_smul_tmul, zero_smul]
  have htmul_alg (q : Qk) (g : Polynomial ℤ) :
      localModulePiece.tmul p β q (algebraMap (Polynomial ℤ) R g) =
        localModulePiece.tmul p β (g • q) 1 := by
    change q ⊗ₜ[Polynomial ℤ] (algebraMap (Polynomial ℤ) R g) = (g • q) ⊗ₜ[Polynomial ℤ] (1 : R)
    rw [← mul_one (algebraMap (Polynomial ℤ) R g), ← Algebra.smul_def,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  let fwdInt : localModulePiece p β Qk →ₗ[Polynomial ℤ] PolyZModQuotPowPiece p β k :=
    TensorProduct.lift
      { toFun := fun q ↦
          { toFun := fun r ↦ (q * πk r : Qk)
            map_add' := fun r₁ r₂ ↦ by
              change (q * πk (r₁ + r₂) : Qk) = q * πk r₁ + q * πk r₂; rw [map_add, mul_add]
            map_smul' := fun f r ↦ by
              change (q * πk (f • r) : Qk) = algebraMap (Polynomial ℤ) Qk f * (q * πk r)
              rw [Algebra.smul_def, map_mul, πk.commutes]; ring }
        map_add' := fun q₁ q₂ ↦ LinearMap.ext fun r ↦ add_mul q₁ q₂ (πk r)
        map_smul' := fun f q ↦ LinearMap.ext fun r ↦ by
          change (algebraMap (Polynomial ℤ) Qk f * q) * πk r =
            algebraMap (Polynomial ℤ) Qk f * (q * πk r); ring }
  let fwd : localModulePiece p β Qk →ₗ[R] PolyZModQuotPowPiece p β k :=
    { fwdInt.toAddMonoidHom with
      map_smul' := fun s x ↦ by
        change fwdInt (s • x) = s • fwdInt x; induction x using localModulePiece.induction_on with
        | tmul q r => change (q * πk (s * r) : Qk) = πk s * (q * πk r); rw [map_mul]; ring
        | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add] }
  let invHom : PolyZModQuotPowPiece p β k →+ localModulePiece p β Qk :=
    { toFun := fun q ↦ localModulePiece.tmul p β q (1 : R), map_zero' := h0_tmul 1,
      map_add' := fun q₁ q₂ ↦ TensorProduct.add_tmul q₁ q₂ (1 : R) }
  refine LinearEquiv.ofBijective fwd ⟨Function.LeftInverse.injective (g := invHom) fun x ↦ ?_,
    fun q ↦ ⟨invHom q, by let q0 : Qk := q; change (q0 * πk 1 : Qk) = q0; rw [map_one, mul_one]⟩⟩
  induction x using localModulePiece.induction_on with
  | tmul q r =>
      obtain ⟨gbar, hgbar⟩ := Ideal.Quotient.mk_surjective (πk r)
      obtain ⟨f, hf⟩ :=
        Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective gbar
      have hπf : πk (algebraMap (Polynomial ℤ) R f) = πk r := by
        rw [πk.commutes]
        change Ideal.Quotient.mk _ (f.map (Int.castRingHom (ZMod p))) = πk r; rw [hf, hgbar]
      have hker : r - algebraMap (Polynomial ℤ) R f ∈
          Ideal.span {(p : R), algebraMap (Polynomial ℤ) R (β ^ k)} := by
        rw [← ker_localPieceToPolyZModQuotPow p hirr k, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, map_sub, hπf, sub_self]
      have hkill : ∀ z ∈ Ideal.span {(p : R), algebraMap (Polynomial ℤ) R (β ^ k)},
          localModulePiece.tmul p β q z = 0 := fun z hz ↦ by
        refine Submodule.span_induction (fun y hy ↦ ?_) (TensorProduct.tmul_zero R q)
          (fun u v _ _ hu hv ↦ by
            have hadd : localModulePiece.tmul p β q (u + v) =
                localModulePiece.tmul p β q u + localModulePiece.tmul p β q v :=
              TensorProduct.tmul_add q u v
            rw [hadd, hu, hv, add_zero])
          (fun c y _ hy ↦ by change c • localModulePiece.tmul p β q y = 0; rw [hy, smul_zero]) hz
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · have hpq : (p : Polynomial ℤ) • q = 0 := by
            change Ideal.Quotient.mk _ ((p : Polynomial ℤ).map (Int.castRingHom (ZMod p))) * q = 0
            rw [Polynomial.map_natCast, ← Polynomial.C_eq_natCast, ZMod.natCast_self,
              map_zero, map_zero, zero_mul]
          rw [show (p : R) = algebraMap (Polynomial ℤ) R (p : Polynomial ℤ) by simp,
            htmul_alg q (p : Polynomial ℤ), hpq, h0_tmul]
        · rw [Set.mem_singleton_iff.mp hy', htmul_alg q (β ^ k)]
          have hβq : (β ^ k) • q = 0 := by
            change Ideal.Quotient.mk _ ((β ^ k).map (Int.castRingHom (ZMod p))) * q = 0
            rw [Polynomial.map_pow,
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]
          rw [hβq, h0_tmul]
      have hfwd : fwd (localModulePiece.tmul p β q r) = (f • q : Qk) := by
        change (q * πk r : Qk) = algebraMap (Polynomial ℤ) Qk f * q; rw [← hπf, πk.commutes]; ring
      change invHom (fwd (localModulePiece.tmul p β q r)) = localModulePiece.tmul p β q r
      rw [hfwd]; change localModulePiece.tmul p β (f • q) 1 = localModulePiece.tmul p β q r
      rw [← htmul_alg q f]
      have hadd : localModulePiece.tmul p β q r =
          localModulePiece.tmul p β q (algebraMap (Polynomial ℤ) R f) +
            localModulePiece.tmul p β q (r - algebraMap (Polynomial ℤ) R f) := by
        conv_lhs =>
          rw [show r = algebraMap (Polynomial ℤ) R f + (r - algebraMap (Polynomial ℤ) R f) by abel]
        exact TensorProduct.tmul_add q _ _
      rw [hadd, hkill _ hker, add_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

/-- Off-diagonal vanishing (`main.tex` line 640): when `γ ≠ β mod p` are monic irreducibles in
`(ZMod p)[X]`, `((ZMod p)[X] ⧸ (γ^k)) ⊗_{ℤ[X]} R_{p, β}` is trivial (`Subsingleton`). -/
theorem subsingleton_polyZModQuotPowTensorLocalPiece_of_ne (p : ℕ) [Fact p.Prime]
    {β : Polynomial ℤ} (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (γ : MonicIrredPoly (ZMod p)) (hne : γ.1 ≠ β.map (Int.castRingHom (ZMod p))) (k : ℕ) :
    Subsingleton (localModulePiece p β (Polynomial (ZMod p) ⧸ Ideal.span {γ.1 ^ k})) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; let G : Polynomial ℤ := liftMonicPoly γ.1
  have hG_map : (G ^ k).map (Int.castRingHom (ZMod p)) = γ.1 ^ k := by
    rw [Polynomial.map_pow, map_liftMonicPoly γ.1 γ.2.1]
  have hndvd : ¬ (β.map (Int.castRingHom (ZMod p)) ∣ (G ^ k).map (Int.castRingHom (ZMod p))) := by
    rw [hG_map]; intro hdvd; exact hne (Polynomial.eq_of_monic_of_associated (hβ.map _) γ.2.1
      (hirr.associated_of_dvd γ.2.2 (hirr.prime.dvd_of_dvd_pow hdvd))).symm
  obtain ⟨u, hu⟩ := isUnit_algebraMap_localPieceRing_of_not_dvd_mod p hirr hndvd
  have hann (x : localModulePiece p β (Polynomial (ZMod p) ⧸ Ideal.span {γ.1 ^ k})) :
      (G ^ k) • x = 0 := by
    induction x using localModulePiece.induction_on with
    | tmul q r =>
        rw [localModulePiece.polyInt_smul_tmul]; have hq0 : (G ^ k) • q = 0 := by
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk _ (((G ^ k).map (Int.castRingHom (ZMod p))) * f) = 0
          rw [hG_map, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right f _ (Ideal.mem_span_singleton_self _)
        rw [hq0]; exact TensorProduct.zero_tmul _ r
    | add x₁ x₂ hx₁ hx₂ => rw [smul_add, hx₁, hx₂, add_zero]
  have h0 (z : localModulePiece p β (Polynomial (ZMod p) ⧸ Ideal.span {γ.1 ^ k})) : z = 0 := by
    have hu_smul : u • z = 0 := by
      rw [Units.smul_def, hu, IsScalarTower.algebraMap_smul, hann z]
    calc z = (u⁻¹ * u) • z := by rw [inv_mul_cancel, one_smul]
      _ = u⁻¹ • (u • z) := mul_smul u⁻¹ u z
      _ = 0 := by rw [hu_smul, smul_zero]
  exact ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩

private noncomputable def localModulePieceMap (p : ℕ) (β : Polynomial ℤ)
    {𝓜₁ 𝓜₂ : Type*} [AddCommGroup 𝓜₁] [Module (Polynomial ℤ) 𝓜₁]
    [AddCommGroup 𝓜₂] [Module (Polynomial ℤ) 𝓜₂] (φ : 𝓜₁ →ₗ[Polynomial ℤ] 𝓜₂) :
    localModulePiece p β 𝓜₁ →ₗ[LocalPieceRing p β] localModulePiece p β 𝓜₂ :=
  let f : localModulePiece p β 𝓜₁ →ₗ[Polynomial ℤ] localModulePiece p β 𝓜₂ := TensorProduct.lift
    { toFun := fun m ↦
        { toFun := fun r ↦ localModulePiece.tmul p β (φ m) r
          map_add' := fun r₁ r₂ ↦ TensorProduct.tmul_add (φ m) r₁ r₂
          map_smul' := fun P r ↦ TensorProduct.tmul_smul P (φ m) r }
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun r ↦ by
        change localModulePiece.tmul p β (φ (m₁ + m₂)) r = _
        rw [map_add]; exact TensorProduct.add_tmul _ _ r
      map_smul' := fun P m ↦ LinearMap.ext fun r ↦ by
        change localModulePiece.tmul p β (φ (P • m)) r = _
        rw [map_smul]; exact (TensorProduct.smul_tmul' P (φ m) r).symm }
  have hf (m : 𝓜₁) (r : LocalPieceRing p β) :
      f (localModulePiece.tmul p β m r) = localModulePiece.tmul p β (φ m) r :=
    TensorProduct.lift.tmul m r
  { f.toAddMonoidHom with
    map_smul' := fun s x ↦ by
      change f (s • x) = s • f x; induction x using localModulePiece.induction_on with
      | tmul m r =>
          rw [localModulePiece.localPiece_smul_tmul, hf, hf, localModulePiece.localPiece_smul_tmul]
      | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add] }

private theorem localModulePieceMap_tmul (p : ℕ) (β : Polynomial ℤ)
    {𝓜₁ 𝓜₂ : Type*} [AddCommGroup 𝓜₁] [Module (Polynomial ℤ) 𝓜₁]
    [AddCommGroup 𝓜₂] [Module (Polynomial ℤ) 𝓜₂] (φ : 𝓜₁ →ₗ[Polynomial ℤ] 𝓜₂)
    (m : 𝓜₁) (r : LocalPieceRing p β) :
    localModulePieceMap p β φ (localModulePiece.tmul p β m r) =
      localModulePiece.tmul p β (φ m) r := TensorProduct.lift.tmul m r

private noncomputable def localModulePieceModPEquivPieceOfQuot (p : ℕ) (β : Polynomial ℤ)
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    localModulePieceModP p β 𝓜 ≃ₗ[LocalPieceRing p β]
      localModulePiece p β (𝓜 ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) 𝓜))) := by
  let R := LocalPieceRing p β; let P𝓜 : Submodule (Polynomial ℤ) 𝓜 := (p : Polynomial ℤ) • ⊤
  let PR : Submodule R (localModulePiece p β 𝓜) := (p : R) • ⊤
  let rawFwd : localModulePiece p β 𝓜 →ₗ[R] localModulePiece p β (𝓜 ⧸ P𝓜) :=
    localModulePieceMap p β P𝓜.mkQ
  have hker_fwd : PR ≤ LinearMap.ker rawFwd := fun x hx ↦ by
    rcases (Submodule.mem_smul_pointwise_iff_exists x (p : R) ⊤).mp hx with ⟨y, _, rfl⟩
    rw [LinearMap.mem_ker, map_smul]; generalize rawFwd y = w
    induction w using localModulePiece.induction_on with
    | tmul q r =>
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective P𝓜 q
        have hm0 : P𝓜.mkQ ((p : Polynomial ℤ) • m) = 0 := (Submodule.Quotient.mk_eq_zero P𝓜).mpr
          ((Submodule.mem_smul_pointwise_iff_exists _ (p : Polynomial ℤ) ⊤).mpr
            ⟨m, Submodule.mem_top, rfl⟩)
        rw [Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul (Polynomial ℤ),
          localModulePiece.polyInt_smul_tmul]
        change localModulePiece.tmul p β (P𝓜.mkQ ((p : Polynomial ℤ) • m)) r = 0
        rw [hm0, ← zero_smul (Polynomial ℤ) (0 : 𝓜 ⧸ P𝓜),
          ← localModulePiece.polyInt_smul_tmul, zero_smul]
    | add u v hu hv => rw [smul_add, hu, hv, add_zero]
  let fwd : localModulePieceModP p β 𝓜 →ₗ[R] localModulePiece p β (𝓜 ⧸ P𝓜) :=
    Submodule.liftQ PR rawFwd hker_fwd
  let mkZX : localModulePiece p β 𝓜 →ₗ[Polynomial ℤ] localModulePieceModP p β 𝓜 :=
    { toFun := Submodule.Quotient.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let blin0 :
      𝓜 →ₗ[Polynomial ℤ] (LocalPieceRing p β →ₗ[Polynomial ℤ] localModulePieceModP p β 𝓜) :=
    { toFun := fun m ↦
        { toFun := fun r ↦ mkZX (localModulePiece.tmul p β m r)
          map_add' := fun r₁ r₂ ↦
            (congr_arg mkZX (TensorProduct.tmul_add m r₁ r₂)).trans (map_add mkZX _ _)
          map_smul' := fun f r ↦
            (congr_arg mkZX (TensorProduct.tmul_smul f m r)).trans (map_smul mkZX f _) }
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun r ↦
        (congr_arg mkZX (TensorProduct.add_tmul m₁ m₂ r)).trans (map_add mkZX _ _)
      map_smul' := fun f m ↦ LinearMap.ext fun r ↦
        (congr_arg mkZX (localModulePiece.polyInt_smul_tmul p β f m r).symm).trans
          (map_smul mkZX f _) }
  let blinQ : (𝓜 ⧸ P𝓜) →ₗ[Polynomial ℤ]
      (LocalPieceRing p β →ₗ[Polynomial ℤ] localModulePieceModP p β 𝓜) :=
    Submodule.liftQ P𝓜 blin0 fun m hm ↦ by
      rcases (Submodule.mem_smul_pointwise_iff_exists m (p : Polynomial ℤ) ⊤).mp hm with
        ⟨m', _, rfl⟩
      rw [LinearMap.mem_ker]; ext r
      exact (Submodule.Quotient.mk_eq_zero PR).mpr
        ((Submodule.mem_smul_pointwise_iff_exists _ (p : R) ⊤).mpr
          ⟨localModulePiece.tmul p β m' r, Submodule.mem_top, by
            rw [Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul (Polynomial ℤ),
              localModulePiece.polyInt_smul_tmul]⟩)
  let invInt : localModulePiece p β (𝓜 ⧸ P𝓜) →ₗ[Polynomial ℤ] localModulePieceModP p β 𝓜 :=
    TensorProduct.lift blinQ
  have hinv (q : 𝓜 ⧸ P𝓜) (r : LocalPieceRing p β) :
      invInt (localModulePiece.tmul p β q r) = blinQ q r := TensorProduct.lift.tmul q r
  refine LinearEquiv.ofBijective fwd
    ⟨Function.LeftInverse.injective (g := invInt) fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective PR x; change invInt (rawFwd z) = mkZX z
    induction z using localModulePiece.induction_on with
    | tmul m r => rw [localModulePieceMap_tmul, hinv]; rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
  · induction y using localModulePiece.induction_on with
    | tmul q r =>
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective P𝓜 q
        exact ⟨mkZX (localModulePiece.tmul p β m r), localModulePieceMap_tmul p β P𝓜.mkQ m r⟩
    | add u v hu hv =>
        rcases hu with ⟨x₁, rfl⟩; rcases hv with ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, map_add fwd x₁ x₂⟩

private noncomputable def localModulePiecePiFintype {ι : Type*} [Fintype ι] (p : ℕ)
    (β : Polynomial ℤ) (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, Module (Polynomial ℤ) (A i)] :
    localModulePiece p β (∀ i : ι, A i) ≃ₗ[LocalPieceRing p β]
      ∀ i : ι, localModulePiece p β (A i) := by
  classical
  let proj (i : ι) : (∀ j, A j) →ₗ[Polynomial ℤ] A i :=
    { toFun := fun f ↦ f i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let single (i : ι) : A i →ₗ[Polynomial ℤ] ∀ j, A j :=
    { toFun := Pi.single i, map_add' := Pi.single_add i,
      map_smul' := fun c x ↦ Pi.single_smul i c x }
  let fwd : localModulePiece p β (∀ i, A i) →ₗ[LocalPieceRing p β]
      ∀ i, localModulePiece p β (A i) := LinearMap.pi fun i ↦ localModulePieceMap p β (proj i)
  let inv : (∀ i, localModulePiece p β (A i)) →ₗ[LocalPieceRing p β]
      localModulePiece p β (∀ i, A i) :=
    ∑ i : ι, (localModulePieceMap p β (single i)).comp (LinearMap.proj (R := LocalPieceRing p β) i)
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun g ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · ext j; simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv, LinearMap.pi_apply,
      LinearMap.sum_apply, map_sum, LinearMap.proj_apply]
    rw [Finset.sum_eq_single j]
    · generalize g j = y; induction y using localModulePiece.induction_on with
      | tmul a r => simp [localModulePieceMap_tmul, proj, single]
      | add u v hu hv => rw [map_add, map_add, hu, hv]
    · intro i _ hij; generalize g i = y; induction y using localModulePiece.induction_on with
      | tmul a r =>
          simp only [localModulePieceMap_tmul, proj, single, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.single_eq_of_ne hij.symm]
          exact TensorProduct.zero_tmul _ r
      | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction x using localModulePiece.induction_on with
    | tmul f r =>
        simp only [fwd, inv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.pi_apply, localModulePieceMap_tmul, proj, single, LinearMap.coe_mk,
          AddHom.coe_mk]
        let mkR : (∀ i, A i) →+ localModulePiece p β (∀ i, A i) :=
          { toFun := fun h ↦ localModulePiece.tmul p β h r
            map_zero' := TensorProduct.zero_tmul _ r
            map_add' := fun h₁ h₂ ↦ TensorProduct.add_tmul h₁ h₂ r }
        change ∑ i : ι, mkR (Pi.single i (f i)) = mkR f; rw [← map_sum, Finset.univ_sum_single]
    | add u v hu hv => rw [map_add, map_add, hu, hv]

private noncomputable def piSingleNonSubsingletonLinearEquiv {R ι : Type*} [Semiring R]
    [DecidableEq ι] (A : ι → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (i₀ : ι) (hsub : ∀ i : ι, i ≠ i₀ → Subsingleton (A i)) : (∀ i : ι, A i) ≃ₗ[R] A i₀ where
  toFun f := f i₀
  invFun x i := if h : i = i₀ then h ▸ x else 0
  left_inv f := _root_.funext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp
    · simp only [hi, ↓reduceDIte]; have := hsub i hi; exact Subsingleton.elim _ _
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Local primary decomposition (`eq:UnripeUser`, `main.tex` lines 643–648): for any `n × n`
integer matrix `M`, prime `p`, and monic `β ∈ ℤ[X]` with irreducible reduction `β̄ = β mod p`,
`coker(M - X I)_{p, β} ⧸ p` decomposes into `∏_{j < n} (ZMod p)[X] ⧸ (β̄^{μ_j})` with
`∑_j μ_j = emultiplicity β̄ (charpoly M mod p)`. -/
theorem exists_unripeUser_decomposition {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ} (hβ : β.Monic)
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    let N := localModulePiece p β (matrixCoker (charLinearMatrix M))
    ∃ μ : Fin n → ℕ, ((∑ j : Fin n, μ j : ℕ) : ℕ∞) =
        emultiplicity (β.map (Int.castRingHom (ZMod p)))
          (M.charpoly.map (Int.castRingHom (ZMod p))) ∧
      Nonempty (localModulePieceModP p β (matrixCoker (charLinearMatrix M)) ≃ₗ[
        LocalPieceRing p β] ∀ j : Fin n, PolyZModQuotPowPiece p β (μ j)) ∧
      Nonempty ((N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
        ∀ j : Fin n,
          (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ μ j})) := by
  classical
  intro N; let βbar := β.map (Int.castRingHom (ZMod p))
  let β₀ : MonicIrredPoly (ZMod p) := ⟨βbar, hβ.map _, hirr⟩
  obtain ⟨S, lam, hsubS, hchar_prod, ⟨eGiddyB⟩⟩ := exists_giddyLobster_decomposition M p {β₀}
  let i₀ : S := ⟨β₀, hsubS (Finset.mem_singleton_self β₀)⟩; let μ : Fin n → ℕ := lam i₀
  have hemul_prod (T : Finset S) : emultiplicity βbar (∏ i ∈ T, i.1.1 ^ (∑ j : Fin n, lam i j)) =
      ∑ i ∈ T, emultiplicity βbar (i.1.1 ^ (∑ j : Fin n, lam i j)) := by
    induction T using Finset.induction_on with
    | empty =>
        rw [Finset.prod_empty, Finset.sum_empty]
        exact emultiplicity_eq_zero.mpr (mt isUnit_iff_dvd_one.mpr hirr.not_isUnit)
    | insert a T' ha ih =>
        rw [Finset.prod_insert ha, emultiplicity_mul hirr.prime, ih, Finset.sum_insert ha]
  have hemul_eq : ((∑ j : Fin n, μ j : ℕ) : ℕ∞) =
      emultiplicity βbar (M.charpoly.map (Int.castRingHom (ZMod p))) := by
    rw [hchar_prod, hemul_prod Finset.univ, Finset.sum_eq_single i₀]
    · change _ = emultiplicity βbar (βbar ^ (∑ j : Fin n, μ j))
      rw [emultiplicity_pow_self_of_prime hirr.prime]
    · intro i _ hne; exact emultiplicity_eq_zero.mpr fun hdvd ↦ hne (Subtype.ext (Subtype.ext
        (Polynomial.eq_of_monic_of_associated (hβ.map _) i.1.2.1
          (hirr.associated_of_dvd i.1.2.2 (hirr.prime.dvd_of_dvd_pow hdvd))).symm))
    · intro habs; exact absurd (Finset.mem_univ i₀) habs
  let 𝓜 := matrixCoker (charLinearMatrix M)
  let eGiddyInt : (𝓜 ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) 𝓜))) ≃ₗ[Polynomial ℤ]
      ∀ (i : S) (j : Fin n), (Polynomial (ZMod p) ⧸ Ideal.span {i.1.1 ^ lam i j}) :=
    (charCokerModPEquiv M p).trans (eGiddyB.restrictScalars (Polynomial ℤ))
  let eTensorPi : localModulePieceModP p β 𝓜 ≃ₗ[LocalPieceRing p β] ∀ (i : S) (j : Fin n),
      localModulePiece p β (Polynomial (ZMod p) ⧸ Ideal.span {i.1.1 ^ lam i j}) :=
    (localModulePieceModPEquivPieceOfQuot p β 𝓜).trans
      ((localModulePiece.mapLinearEquiv p β eGiddyInt).trans
        ((localModulePiecePiFintype p β _).trans
          (LinearEquiv.piCongrRight fun _ ↦ localModulePiecePiFintype p β _)))
  have hother_sub (i : S) (hne : i ≠ i₀) : Subsingleton (∀ j : Fin n,
      localModulePiece p β (Polynomial (ZMod p) ⧸ Ideal.span {i.1.1 ^ lam i j})) := by
    have (j : Fin n) : Subsingleton
        (localModulePiece p β (Polynomial (ZMod p) ⧸ Ideal.span {i.1.1 ^ lam i j})) :=
      subsingleton_polyZModQuotPowTensorLocalPiece_of_ne p hβ hirr i.1
        (fun h ↦ hne (Subtype.ext (Subtype.ext h))) (lam i j)
    infer_instance
  let eUnripeR : localModulePieceModP p β 𝓜 ≃ₗ[LocalPieceRing p β]
      ∀ j : Fin n, PolyZModQuotPowPiece p β (μ j) :=
    eTensorPi.trans ((piSingleNonSubsingletonLinearEquiv _ i₀ hother_sub).trans
      (LinearEquiv.piCongrRight fun j ↦ polyZModQuotPowTensorLocalPieceEquiv p hirr (μ j)))
  let eUnripeInt : (N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      ∀ j : Fin n, (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ μ j}) :=
    (localModulePieceModPEquivPolyQuot p β 𝓜).symm.trans
      ((eUnripeR.restrictScalars (Polynomial ℤ)).trans
        (LinearEquiv.piCongrRight fun j ↦ PolyZModQuotPowPiece.equivPolyZModQuot p β (μ j)))
  exact ⟨μ, hemul_eq, ⟨eUnripeR⟩, ⟨eUnripeInt⟩⟩

private theorem length_polyZModQuot_one (p : ℕ) [Fact p.Prime] {γ : Polynomial (ZMod p)}
    (hirr : Irreducible γ) :
    Module.length (Polynomial (ZMod p)) (Polynomial (ZMod p) ⧸ Ideal.span {γ}) = 1 := by
  let _ : (Ideal.span {γ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  let _ : Field (Polynomial (ZMod p) ⧸ Ideal.span {γ}) := Ideal.Quotient.field _
  rw [Module.length_eq_of_surjective (R := Polynomial (ZMod p) ⧸ Ideal.span {γ})
    Ideal.Quotient.mk_surjective, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]

/-- Module length of `(ZMod p)[X] ⧸ Ideal.span {γ^k}` over `(ZMod p)[X]` equals `(k : ℕ∞)` for
every irreducible polynomial `γ ∈ (ZMod p)[X]` (`main.tex` line 650). -/
theorem length_polyZModQuot_pow (p : ℕ) [Fact p.Prime] {γ : Polynomial (ZMod p)}
    (hirr : Irreducible γ) (k : ℕ) :
    Module.length (Polynomial (ZMod p)) (Polynomial (ZMod p) ⧸ Ideal.span {γ ^ k}) = (k : ℕ∞) := by
  let B := Polynomial (ZMod p)
  induction k with
  | zero =>
      have : Subsingleton (B ⧸ Ideal.span {γ ^ 0}) := by
        rw [pow_zero]; exact Ideal.Quotient.subsingleton_iff.mpr Ideal.span_singleton_one
      rw [Module.length_eq_zero, Nat.cast_zero]
  | succ k ih =>
      let Ik : Ideal B := Ideal.span {γ ^ k}; let Ik1 : Ideal B := Ideal.span {γ ^ (k + 1)}
      let I1 : Ideal B := Ideal.span {γ}
      let ι : (B ⧸ Ik) →ₗ[B] (B ⧸ Ik1) :=
        Submodule.liftQ Ik (Ik1.mkQ.comp (LinearMap.lsmul B B γ)) fun f hf ↦ by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
          exact (Submodule.Quotient.mk_eq_zero Ik1).mpr (Ideal.mem_span_singleton.mpr
            ⟨q, by rw [LinearMap.lsmul_apply, smul_eq_mul, pow_succ']; ring⟩)
      have hι_inj : Function.Injective ι := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective Ik q; rw [LinearMap.mem_ker] at hq
        change Submodule.Quotient.mk (γ * f) = (0 : B ⧸ Ik1) at hq
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, pow_succ',
          mul_dvd_mul_iff_left hirr.ne_zero] at hq
        exact (Submodule.mem_bot _).mpr
          ((Submodule.Quotient.mk_eq_zero Ik).mpr (Ideal.mem_span_singleton.mpr hq))
      have hle1 : Ik1 ≤ I1 := Ideal.span_singleton_le_span_singleton.mpr ⟨γ ^ k, by rw [pow_succ']⟩
      let π : (B ⧸ Ik1) →ₗ[B] (B ⧸ I1) := (Ideal.Quotient.factorₐ B hle1).toLinearMap
      have hexact : Function.Exact ι π := fun q ↦ by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q; change Ideal.Quotient.mk I1 g = 0 ↔ _
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        refine ⟨fun ⟨f, hf⟩ ↦ ⟨Ideal.Quotient.mk Ik f, ?_⟩, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
        · change Ideal.Quotient.mk Ik1 (γ * f) = Ideal.Quotient.mk Ik1 g; rw [hf]
        · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q₀
          change Ideal.Quotient.mk Ik1 (γ * f) = Ideal.Quotient.mk Ik1 g at hq₀
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq₀)
          rw [pow_succ'] at hr; exact ⟨f - γ ^ k * r, by linear_combination -hr⟩
      rw [Module.length_eq_add_of_exact ι π hι_inj (Ideal.Quotient.factor_surjective hle1) hexact,
        ih, length_polyZModQuot_one p hirr, Nat.cast_add, Nat.cast_one]

/-- Lemma 3.7 (`lem: DivLength`, `eq:UsefulRag`, `ℕ∞` formulation): the module length of
`coker(M - X I)_{p, β} ⧸ p` over `R_{p, β} ⧸ p R_{p, β}` equals the `(β mod p)`-multiplicity of
`charpoly M mod p`. -/
theorem emultiplicity_charpoly_mod_eq_length_localModulePieceModP {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    emultiplicity (β.map (Int.castRingHom (ZMod p))) (M.charpoly.map (Int.castRingHom (ZMod p))) =
      Module.length (LocalPieceRing p β ⧸ Ideal.span {(p : LocalPieceRing p β)})
        (localModulePieceModP p β (matrixCoker (charLinearMatrix M))) := by
  obtain ⟨μ, hemul_eq, ⟨eUnripeR⟩, _⟩ := exists_unripeUser_decomposition M p hβ hirr
  have hlen_quot : Module.length (LocalPieceRing p β ⧸ Ideal.span {(p : LocalPieceRing p β)})
        (localModulePieceModP p β (matrixCoker (charLinearMatrix M))) =
      Module.length (LocalPieceRing p β)
        (localModulePieceModP p β (matrixCoker (charLinearMatrix M))) :=
    (Module.length_eq_of_surjective (S := LocalPieceRing p β)
      (R := LocalPieceRing p β ⧸ Ideal.span {(p : LocalPieceRing p β)})
      Ideal.Quotient.mk_surjective).symm
  rw [← hemul_eq, hlen_quot, eUnripeR.length_eq, Module.length_pi_of_fintype]
  have hfactor (k : ℕ) :
      Module.length (LocalPieceRing p β) (PolyZModQuotPowPiece p β k) = (k : ℕ∞) := by
    have hsurjR : Function.Surjective
        (algebraMap (LocalPieceRing p β) (PolyZModQuotPowPiece p β k)) :=
      surjective_localPieceToPolyZModQuotPow p β k
    have hsurjB : Function.Surjective (algebraMap (Polynomial (ZMod p))
        (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ k})) :=
      Ideal.Quotient.mk_surjective
    rw [Module.length_eq_of_surjective hsurjR]; change Module.length
      (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ k})
      (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ k}) = (k : ℕ∞)
    rw [← Module.length_eq_of_surjective hsurjB]; exact length_polyZModQuot_pow p hirr k
  simp_rw [hfactor]; exact Nat.cast_sum Finset.univ μ

/-- Guarded nonemptiness and boundedness of `{k : ℕ | (β mod p)^k ∣ charpoly M mod p}`, together
with Lemma 3.7 (`lem: DivLength`, `eq:UsefulRag`) in `ℕ`. -/
theorem sSup_pow_dvd_charpoly_mod_eq_toNat_length {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    let S := { k : ℕ | (β.map (Int.castRingHom (ZMod p))) ^ k ∣
      M.charpoly.map (Int.castRingHom (ZMod p)) }
    S.Nonempty ∧ BddAbove S ∧
      sSup S = (Module.length (LocalPieceRing p β ⧸ Ideal.span {(p : LocalPieceRing p β)})
        (localModulePieceModP p β (matrixCoker (charLinearMatrix M)))).toNat := by
  intro S; obtain ⟨μ, hemul_eq, _, _⟩ := exists_unripeUser_decomposition M p hβ hirr
  let K : ℕ := ∑ j : Fin n, μ j
  have hK_emul : emultiplicity (β.map (Int.castRingHom (ZMod p)))
      (M.charpoly.map (Int.castRingHom (ZMod p))) = (K : ℕ∞) := hemul_eq.symm
  have hmem_iff (k : ℕ) : k ∈ S ↔ k ≤ K := by
    change (β.map (Int.castRingHom (ZMod p))) ^ k ∣
      M.charpoly.map (Int.castRingHom (ZMod p)) ↔ k ≤ K
    rw [pow_dvd_iff_le_emultiplicity, hK_emul, Nat.cast_le]
  have hsSup : sSup S = K :=
    IsGreatest.csSup_eq ⟨(hmem_iff K).mpr le_rfl, fun k hk ↦ (hmem_iff k).mp hk⟩
  refine ⟨⟨0, (hmem_iff 0).mpr (Nat.zero_le K)⟩, ⟨K, fun k hk ↦ (hmem_iff k).mp hk⟩, ?_⟩
  rw [hsSup, ← emultiplicity_charpoly_mod_eq_length_localModulePieceModP M p hβ hirr, hK_emul]; rfl

/-! ### 3. Proposition 3.8: Prime Non-Divisibility of the Matrix Discriminant -/

private theorem squarefree_polyZMod_iff_forall_monic_irred_not_sq_dvd (p : ℕ) [Fact p.Prime]
    {P : Polynomial (ZMod p)} (hP : P.Monic) :
    Squarefree P ↔ ∀ β : Polynomial ℤ, β.Monic → Irreducible (β.map (Int.castRingHom (ZMod p))) →
      ¬ ((β.map (Int.castRingHom (ZMod p))) ^ 2 ∣ P) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun hsq β _ hirr hdvd ↦ hirr.not_isUnit (hsq _ (by rwa [← sq])), fun hall x hx ↦ ?_⟩
  by_contra hnu
  have hx0 : x ≠ 0 := by rintro rfl; rw [zero_mul, zero_dvd_iff] at hx; exact hP.ne_zero hx
  obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
  have hc : π.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hπ_irr.ne_zero
  let uc : (Polynomial (ZMod p))ˣ := Units.map Polynomial.C.toMonoidHom (Units.mk0 _ hc)⁻¹
  let γ : Polynomial (ZMod p) := π * ↑uc
  have hγ_mon : γ.Monic := by
    change (π * Polynomial.C π.leadingCoeff⁻¹).Monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      mul_inv_cancel₀ hc]
  have hγ_irr : Irreducible γ := (associated_mul_unit_right π (↑uc) uc.isUnit).irreducible hπ_irr
  have hγ_dvd_x : γ ∣ x := (associated_mul_unit_right π (↑uc) uc.isUnit).symm.dvd.trans hπ_dvd
  exact hall (liftMonicPoly γ) (monic_liftMonicPoly γ)
    (by rw [map_liftMonicPoly γ hγ_mon]; exact hγ_irr)
    (by rw [map_liftMonicPoly γ hγ_mon, sq]; exact (mul_dvd_mul hγ_dvd_x hγ_dvd_x).trans hx)

private noncomputable def piPolyZModQuotSingleEquiv {n : ℕ} (p : ℕ) (γ : Polynomial (ZMod p))
    (μ : Fin n → ℕ) (j₀ : Fin n) {k : ℕ} (hj₀ : μ j₀ = k) (hsum : ∑ i : Fin n, μ i = k) :
    (∀ j : Fin n, (Polynomial (ZMod p) ⧸ Ideal.span {γ ^ μ j})) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {γ ^ k}) := by
  classical
  have hother (j : Fin n) (hj : j ≠ j₀) :
      Subsingleton (Polynomial (ZMod p) ⧸ Ideal.span {γ ^ μ j}) := by
    have hpair : μ j₀ + μ j ≤ ∑ i : Fin n, μ i := by
      simpa [Finset.sum_pair hj.symm] using
        Finset.sum_le_sum_of_subset (f := μ) (Finset.subset_univ {j₀, j})
    rw [show μ j = 0 by omega, pow_zero]
    exact Ideal.Quotient.subsingleton_iff.mpr Ideal.span_singleton_one
  exact (piSingleNonSubsingletonLinearEquiv _ j₀ hother).trans
    (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (by rw [hj₀])).toLinearEquiv

private theorem not_sq_dvd_charpoly_mod_iff_ripeRock {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ}
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    let N := localModulePiece p β (matrixCoker (charLinearMatrix M))
    let Q := N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))
    ¬ ((β.map (Int.castRingHom (ZMod p))) ^ 2 ∣ M.charpoly.map (Int.castRingHom (ZMod p))) ↔
      Subsingleton Q ∨ Nonempty (Q ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))})) := by
  classical
  intro N Q; let βbar := β.map (Int.castRingHom (ZMod p))
  obtain ⟨μ, hemul_eq, _, ⟨eUnripeInt⟩⟩ := exists_unripeUser_decomposition M p hβ hirr
  have hdvd_iff : βbar ^ 2 ∣ M.charpoly.map (Int.castRingHom (ZMod p)) ↔ 2 ≤ ∑ j : Fin n, μ j := by
    rw [pow_dvd_iff_le_emultiplicity, ← hemul_eq]; exact_mod_cast Iff.rfl
  have hsurj_ZX : Function.Surjective (algebraMap (Polynomial ℤ) (Polynomial (ZMod p))) :=
    Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective
  have hlen_Q : Module.length (Polynomial ℤ) Q = ((∑ j : Fin n, μ j : ℕ) : ℕ∞) := by
    rw [eUnripeInt.length_eq, Module.length_eq_of_surjective hsurj_ZX, Module.length_pi_of_fintype]
    simp_rw [length_polyZModQuot_pow p hirr]; exact (Nat.cast_sum Finset.univ μ).symm
  refine ⟨fun hnot ↦ ?_, fun hripe ↦ ?_⟩
  · rw [hdvd_iff, not_le] at hnot
    rcases (by omega : (∑ j : Fin n, μ j) = 0 ∨ (∑ j : Fin n, μ j) = 1) with h0 | h1
    · left; have hall0 (j : Fin n) : μ j = 0 := by
        have := Finset.single_le_sum (f := μ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega
      have (j : Fin n) : Subsingleton (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ μ j}) := by
        rw [hall0 j, pow_zero]; exact Ideal.Quotient.subsingleton_iff.mpr Ideal.span_singleton_one
      exact eUnripeInt.toEquiv.subsingleton
    · right; obtain ⟨j₀, _⟩ : ∃ j₀ : Fin n, μ j₀ ≠ 0 := by
        by_contra hall; push Not at hall; simp [hall] at h1
      have hj₀_le := Finset.single_le_sum (f := μ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      exact ⟨eUnripeInt.trans ((piPolyZModQuotSingleEquiv p βbar μ j₀ (by omega) h1).trans
        (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (by rw [pow_one])).toLinearEquiv)⟩
  · rw [hdvd_iff]; intro hge2; rcases hripe with hsub | hnon
    · have h0 : Module.length (Polynomial ℤ) Q = 0 := Module.length_eq_zero
      rw [hlen_Q] at h0; have := Nat.cast_eq_zero.mp h0; omega
    · obtain ⟨e1⟩ := hnon; have h1 : Module.length (Polynomial ℤ) Q = 1 := by
        rw [e1.length_eq, Module.length_eq_of_surjective hsurj_ZX, length_polyZModQuot_one p hirr]
      rw [hlen_Q] at h1; have : ∑ j : Fin n, μ j = 1 := by exact_mod_cast h1
      omega

/-- Proposition 3.8 (`prop: ModuleRephrasingDiscriminantCondition`, `eq:RipeRock`,
`arXiv:2603.26932v1`): `p ∤ matrixDiscriminant M` if and only if for every monic `β ∈ ℤ[X]` with
irreducible reduction mod `p`, `coker(M - X I)_{p, β} ⧸ p` is `0` or `(ZMod p)[X] ⧸ (β mod p)`. -/
theorem not_prime_dvd_matrixDiscriminant_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] : ¬ ((p : ℤ) ∣ matrixDiscriminant M) ↔
      ∀ β : Polynomial ℤ, β.Monic → Irreducible (β.map (Int.castRingHom (ZMod p))) →
        let N := localModulePiece p β (matrixCoker (charLinearMatrix M))
        let Q := N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))
        Subsingleton Q ∨ Nonempty (Q ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))})) := by
  rw [matrixDiscriminant_def,
    not_dvd_polyDiscriminant_iff_squarefree_mod (Fact.out : p.Prime) (Matrix.charpoly_monic M),
    squarefree_polyZMod_iff_forall_monic_irred_not_sq_dvd p ((Matrix.charpoly_monic M).map _)]
  exact forall₃_congr fun β hβ hirr ↦ not_sq_dvd_charpoly_mod_iff_ripeRock M p hβ hirr

/-! ### 4. Lemma 3.9: Exact `p`-Divisibility of `det(M - a I)` -/

private theorem map_smul_top_linearEquiv {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] (e : M₁ ≃ₗ[R] M₂) (r : R) :
    (r • (⊤ : Submodule R M₁)).map e.toLinearMap = r • (⊤ : Submodule R M₂) := by
  ext y; simp only [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top,
    true_and, LinearEquiv.coe_toLinearMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, (e.map_smul r x).symm⟩
  · rintro ⟨v, rfl⟩; exact ⟨r • e.symm v, ⟨e.symm v, rfl⟩, by rw [e.map_smul, e.apply_symm_apply]⟩

/-- Evaluation cokernel isomorphism (`main.tex` line 686):
`coker(M - X I) ⧸ (X - a) coker(M - X I) ≃ₗ[ℤ] coker(M - a I)`. -/
noncomputable def charCokerModXSubCLinearEquiv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) :
    ((matrixCoker (charLinearMatrix M)) ⧸ ((Polynomial.X - Polynomial.C a : Polynomial ℤ) •
        (⊤ : Submodule (Polynomial ℤ) (matrixCoker (charLinearMatrix M))))) ≃ₗ[ℤ]
      matrixCoker (M - a • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  let eAct : matrixCoker (charLinearMatrix M) ≃ₗ[Polynomial ℤ] MatrixActionModule M :=
    (matrixActionEquivCoker M).symm
  let e₁ := Submodule.Quotient.equiv _ _ eAct
    (map_smul_top_linearEquiv eAct (Polynomial.X - Polynomial.C a))
  have haev_Xa : Polynomial.aeval M (Polynomial.X - Polynomial.C a : Polynomial ℤ) =
      M - a • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hmap_vec : (((Polynomial.X - Polynomial.C a : Polynomial ℤ) •
        (⊤ : Submodule (Polynomial ℤ) (MatrixActionModule M))).restrictScalars ℤ).map
          (MatrixActionModule.ofVec M).symm.toLinearMap =
      LinearMap.range (Matrix.mulVecLin (M - a • (1 : Matrix (Fin n) (Fin n) ℤ))) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases (Submodule.mem_smul_pointwise_iff_exists x
        (Polynomial.X - Polynomial.C a : Polynomial ℤ) ⊤).mp hx with ⟨y, _, rfl⟩
      obtain ⟨v, rfl⟩ := (MatrixActionModule.ofVec M).surjective y
      rw [MatrixActionModule.smul_ofVec, haev_Xa, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]; exact ⟨v, rfl⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨(Polynomial.X - Polynomial.C a : Polynomial ℤ) • MatrixActionModule.ofVec M v,
        (Submodule.mem_smul_pointwise_iff_exists _
          (Polynomial.X - Polynomial.C a : Polynomial ℤ) ⊤).mpr ⟨_, Submodule.mem_top, rfl⟩, ?_⟩
      rw [MatrixActionModule.smul_ofVec, haev_Xa, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]; rfl
  exact (e₁.restrictScalars ℤ).trans ((Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.trans
    (Submodule.Quotient.equiv _ _ (MatrixActionModule.ofVec M).symm hmap_vec))

private noncomputable def padicGroupPieceQuotEquiv (p : ℕ) [Fact p.Prime]
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] (f : Polynomial ℤ) :
    padicGroupPiece p (𝓜 ⧸ (f • (⊤ : Submodule (Polynomial ℤ) 𝓜))) ≃+
      ((padicGroupPiece p 𝓜) ⧸ (f • (⊤ : Submodule (Polynomial ℤ) (padicGroupPiece p 𝓜)))) := by
  let S𝓜 : Submodule (Polynomial ℤ) 𝓜 := f • ⊤
  let SP : Submodule (Polynomial ℤ) (padicGroupPiece p 𝓜) := f • ⊤
  let step (z : ℤ_[p]) : (𝓜 ⧸ S𝓜) →ₗ[ℤ] (padicGroupPiece p 𝓜 ⧸ SP) :=
    Submodule.liftQ (S𝓜.restrictScalars ℤ)
      ((SP.mkQ.restrictScalars ℤ).comp (AddMonoidHom.toIntLinearMap
        { toFun := fun m ↦ padicGroupPiece.tmul p m z,
          map_zero' := padicGroupPiece.tmul_zero_left p 𝓜 z,
          map_add' := fun m₁ m₂ ↦ padicGroupPiece.tmul_add_left p m₁ m₂ z }))
      fun m hm ↦ by
        rcases (Submodule.mem_smul_pointwise_iff_exists m f ⊤).mp hm with ⟨m', _, rfl⟩
        rw [LinearMap.mem_ker]; change Submodule.Quotient.mk (padicGroupPiece.tmul p (f • m') z) =
          (0 : padicGroupPiece p 𝓜 ⧸ SP)
        rw [← padicGroupPiece.polyInt_smul_tmul, Submodule.Quotient.mk_eq_zero]
        exact (Submodule.mem_smul_pointwise_iff_exists _ f ⊤).mpr ⟨_, Submodule.mem_top, rfl⟩
  let fwdLin : padicGroupPiece p (𝓜 ⧸ S𝓜) →ₗ[ℤ] (padicGroupPiece p 𝓜 ⧸ SP) :=
    TensorProduct.lift (AddMonoidHom.toIntLinearMap
      { toFun := fun q ↦ AddMonoidHom.toIntLinearMap
          { toFun := fun z ↦ step z q
            map_zero' := by
              obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S𝓜 q
              change SP.mkQ (padicGroupPiece.tmul p m 0) = 0
              rw [padicGroupPiece.tmul_zero_right, map_zero]
            map_add' := fun z₁ z₂ ↦ by
              obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S𝓜 q
              change SP.mkQ (padicGroupPiece.tmul p m (z₁ + z₂)) = _
              rw [padicGroupPiece.tmul_add_right, map_add]; rfl }
        map_zero' := LinearMap.ext fun z ↦ map_zero (step z)
        map_add' := fun q₁ q₂ ↦ LinearMap.ext fun z ↦ map_add (step z) q₁ q₂ })
  let rawInv : padicGroupPiece p 𝓜 →ₗ[ℤ] padicGroupPiece p (𝓜 ⧸ S𝓜) :=
    LinearMap.rTensor ℤ_[p] (S𝓜.mkQ.restrictScalars ℤ)
  have hkill (y : padicGroupPiece p 𝓜) : rawInv (f • y) = 0 := by
    induction y using padicGroupPiece.induction_on with
    | tmul m z =>
        have hm0 : S𝓜.mkQ (f • m) = 0 := (Submodule.Quotient.mk_eq_zero S𝓜).mpr
          ((Submodule.mem_smul_pointwise_iff_exists _ f ⊤).mpr ⟨m, Submodule.mem_top, rfl⟩)
        rw [padicGroupPiece.polyInt_smul_tmul]
        change padicGroupPiece.tmul p (S𝓜.mkQ (f • m)) z = 0
        rw [hm0, padicGroupPiece.tmul_zero_left]
    | add u v hu hv => rw [smul_add, map_add, hu, hv, add_zero]
  have hker_inv : ∀ x ∈ SP, rawInv x = 0 := fun x hx ↦ by
    rcases (Submodule.mem_smul_pointwise_iff_exists x f ⊤).mp hx with ⟨y, _, rfl⟩; exact hkill y
  let invHom : (padicGroupPiece p 𝓜 ⧸ SP) →+ padicGroupPiece p (𝓜 ⧸ S𝓜) :=
    QuotientAddGroup.lift SP.toAddSubgroup rawInv.toAddMonoidHom hker_inv
  refine AddEquiv.ofBijective fwdLin.toAddMonoidHom ⟨?_, fun y ↦ ?_⟩
  · refine Function.LeftInverse.injective (g := invHom) fun w ↦ ?_
    induction w using padicGroupPiece.induction_on with
    | tmul q z => obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S𝓜 q; rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective SP y; refine ⟨rawInv x, ?_⟩
    change fwdLin.toAddMonoidHom (rawInv x) = SP.mkQ x
    induction x using padicGroupPiece.induction_on with
    | tmul m z => rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv, ← map_add]

/-- Equation `eq:LoudCamel` (`main.tex` line 706):
`coker(M - a I)_p ≃+ coker(M - X I)_{p, X - a} ⧸ (X - a) coker(M - X I)_{p, X - a}`. -/
noncomputable def padicGroupPieceCharSubScalarEquiv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (a : ℤ) (p : ℕ) [Fact p.Prime] :
    let Nf := localModulePiece p (Polynomial.X - Polynomial.C a) (matrixCoker (charLinearMatrix M))
    padicGroupPiece p (matrixCoker (M - a • (1 : Matrix (Fin n) (Fin n) ℤ))) ≃+ (Nf ⧸
      ((Polynomial.X - Polynomial.C a : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) Nf))) := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; let 𝓜 := matrixCoker (charLinearMatrix M)
  have _ : Module.Finite ℤ 𝓜 := Module.Finite.equiv
    ((MatrixActionModule.ofVec M).trans ((matrixActionEquivCoker M).restrictScalars ℤ))
  let f : Polynomial ℤ := Polynomial.X - Polynomial.C a
  let F (γ : MonicIrredPoly (ZMod p)) := localModulePiece p (liftMonicPoly γ.1) 𝓜
  let eDS : padicGroupPiece p 𝓜 ≃ₗ[Polynomial ℤ] ⨁ γ : MonicIrredPoly (ZMod p), F γ :=
    padicGroupPieceEquivDirectSumLocalModulePieceLift p 𝓜
  let γ₀ : MonicIrredPoly (ZMod p) := ⟨Polynomial.X - Polynomial.C (a : ZMod p),
    Polynomial.monic_X_sub_C _, Polynomial.irreducible_X_sub_C _⟩
  have hmap_eq : (liftMonicPoly γ₀.1).map (Int.castRingHom (ZMod p)) =
      f.map (Int.castRingHom (ZMod p)) := by rw [map_liftMonicPoly γ₀.1 γ₀.2.1]; simp [γ₀, f]
  let eCongr : F γ₀ ≃ₗ[Polynomial ℤ] localModulePiece p f 𝓜 := localModulePieceCongr hmap_eq 𝓜
  let Nf := localModulePiece p f 𝓜; let Sf : Submodule (Polynomial ℤ) Nf := f • ⊤
  let SDS : Submodule (Polynomial ℤ) (⨁ γ : MonicIrredPoly (ZMod p), F γ) := f • ⊤
  have hother_surj (γ : MonicIrredPoly (ZMod p)) (hγ : γ ≠ γ₀) (x : F γ) :
      ∃ y : F γ, f • y = x := by
    have hndvd : ¬ ((liftMonicPoly γ.1).map (Int.castRingHom (ZMod p)) ∣
        f.map (Int.castRingHom (ZMod p))) := by
      rw [map_liftMonicPoly γ.1 γ.2.1]; dsimp only [f]
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_intCast]
      exact fun hdvd ↦ hγ (Subtype.ext (Polynomial.eq_of_monic_of_associated γ.2.1
        (Polynomial.monic_X_sub_C _) (γ.2.2.associated_of_dvd (Polynomial.irreducible_X_sub_C _)
          hdvd)))
    obtain ⟨u, hu⟩ := isUnit_algebraMap_localPieceRing_of_not_dvd_mod p
      (irreducible_map_liftMonicPoly γ) hndvd
    refine ⟨(↑u⁻¹ : LocalPieceRing p (liftMonicPoly γ.1)) • x, ?_⟩
    rw [← IsScalarTower.algebraMap_smul (LocalPieceRing p (liftMonicPoly γ.1)), ← hu,
      ← mul_smul, Units.mul_inv, one_smul]
  let πDS : (⨁ γ : MonicIrredPoly (ZMod p), F γ) →ₗ[Polynomial ℤ] (Nf ⧸ Sf) :=
    Sf.mkQ.comp (eCongr.toLinearMap.comp
      (DirectSum.component (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀))
  have hπDS_surj : Function.Surjective πDS := fun q ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Sf q
    exact ⟨DirectSum.lof (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀ (eCongr.symm z), by
      simp [πDS]⟩
  have haway_mem (u : ⨁ γ : MonicIrredPoly (ZMod p), F γ) :
      u - DirectSum.lof (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀ (u γ₀) ∈ SDS := by
    induction u using DirectSum.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
        rw [show (u₁ + u₂) -
            DirectSum.lof (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀ ((u₁ + u₂) γ₀) =
          (u₁ - DirectSum.lof (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀ (u₁ γ₀)) +
            (u₂ - DirectSum.lof (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀ (u₂ γ₀)) by
          rw [DirectSum.add_apply, map_add]; abel]
        exact add_mem hu₁ hu₂
    | of γ x =>
        by_cases hγ : γ = γ₀
        · subst hγ; rw [DirectSum.of_eq_same, DirectSum.lof_eq_of, sub_self]; exact zero_mem SDS
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hγ), map_zero, sub_zero,
            ← DirectSum.lof_eq_of (Polynomial ℤ)]
          obtain ⟨y, rfl⟩ := hother_surj γ hγ x; rw [map_smul]
          exact (Submodule.mem_smul_pointwise_iff_exists _ f ⊤).mpr ⟨_, Submodule.mem_top, rfl⟩
  have hπDS_ker : LinearMap.ker πDS = SDS := by
    refine le_antisymm (fun w hw ↦ ?_) fun w hw ↦ ?_
    · rw [LinearMap.mem_ker] at hw; change Sf.mkQ (eCongr (w γ₀)) = 0 at hw
      rcases (Submodule.mem_smul_pointwise_iff_exists _ f ⊤).mp
        ((Submodule.Quotient.mk_eq_zero Sf).mp hw) with ⟨z, _, hz⟩
      have hwγ₀ : w γ₀ = f • eCongr.symm z :=
        eCongr.injective (by rw [map_smul, eCongr.apply_symm_apply, hz])
      have hlof_mem :
          DirectSum.lof (Polynomial ℤ) (MonicIrredPoly (ZMod p)) F γ₀ (w γ₀) ∈ SDS := by
        rw [hwγ₀, map_smul]
        exact (Submodule.mem_smul_pointwise_iff_exists _ f ⊤).mpr ⟨_, Submodule.mem_top, rfl⟩
      simpa using add_mem (haway_mem w) hlof_mem
    · rcases (Submodule.mem_smul_pointwise_iff_exists w f ⊤).mp hw with ⟨v, _, rfl⟩
      rw [LinearMap.mem_ker, map_smul]; exact (Submodule.Quotient.mk_eq_zero Sf).mpr
        ((Submodule.mem_smul_pointwise_iff_exists _ f ⊤).mpr ⟨_, Submodule.mem_top, rfl⟩)
  let ePadicQuot : ((padicGroupPiece p 𝓜) ⧸
      (f • (⊤ : Submodule (Polynomial ℤ) (padicGroupPiece p 𝓜)))) ≃ₗ[Polynomial ℤ] (Nf ⧸ Sf) :=
    (Submodule.Quotient.equiv _ _ eDS (map_smul_top_linearEquiv eDS f)).trans
      ((Submodule.quotEquivOfEq _ _ hπDS_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective πDS hπDS_surj))
  exact (padicGroupPiece.mapAddEquiv p (charCokerModXSubCLinearEquiv M a).symm.toAddEquiv).trans
    ((padicGroupPieceQuotEquiv p 𝓜 f).trans ePadicQuot.toAddEquiv)

/-- Exact prime divisibility of a square integer matrix determinant:
`p ∥ det(N)` if and only if `coker(N)_p ≃+ ZMod p` (`main.tex` lines 680–682). -/
theorem exactPrimeDvd_det_iff_padicGroupPiece {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] :
    ExactPrimeDvd p N.det ↔ Nonempty (padicGroupPiece p (matrixCoker N) ≃+ ZMod p) := by
  let hp : p.Prime := Fact.out; let _ : NeZero p := ⟨hp.ne_zero⟩
  have hp_iff : (p : ℤ) ∣ N.det ↔ ¬ Subsingleton (padicGroupPiece p (matrixCoker N)) :=
    (not_iff_comm.mp (not_prime_dvd_det_iff_padicGroupPiece N p)).symm
  rw [exactPrimeDvd_iff, hp_iff, not_prime_sq_dvd_det_iff_padicGroupPiece N p]
  refine ⟨fun ⟨hnsub, hor⟩ ↦ hor.resolve_left hnsub, fun ⟨eZ⟩ ↦ ⟨fun hsub ↦ ?_, Or.inr ⟨eZ⟩⟩⟩
  have hsubZ : Subsingleton (ZMod p) := eZ.symm.toEquiv.subsingleton
  exact one_ne_zero (@Subsingleton.elim (ZMod p) hsubZ 1 0)

private theorem addEquivZMod_iff_polyIntLinearEquiv_of_ann (p : ℕ) [Fact p.Prime] (a : ℤ)
    {Q : Type*} [AddCommGroup Q] [Module (Polynomial ℤ) Q]
    (hann : ∀ q : Q, (Polynomial.X - Polynomial.C a : Polynomial ℤ) • q = 0) :
    Nonempty (Q ≃+ ZMod p) ↔ Nonempty (Q ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)})) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun ⟨eZ⟩ ↦ ?_, fun ⟨eLin⟩ ↦
    ⟨eLin.toAddEquiv.trans (polyZModQuotLinearAddEquivZMod p (a : ZMod p))⟩⟩
  let g₀ : Q := eZ.symm 1
  let raw : Polynomial ℤ →ₗ[Polynomial ℤ] Q := LinearMap.toSpanSingleton (Polynomial ℤ) Q g₀
  have hC_smul (b : ℤ) (x : Q) : (Polynomial.C b : Polynomial ℤ) • x = b • x := by
    change (algebraMap ℤ (Polynomial ℤ) b) • x = b • x; rw [eq_intCast, Int.cast_smul_eq_zsmul]
  have hraw_surj : Function.Surjective raw := fun y ↦ by
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (eZ y)
    refine ⟨Polynomial.C b, ?_⟩; change (Polynomial.C b : Polynomial ℤ) • g₀ = y; rw [hC_smul]
    exact eZ.injective (by rw [map_zsmul, eZ.apply_symm_apply, zsmul_eq_mul, mul_one, hb])
  have hp_ker : (p : Polynomial ℤ) ∈ LinearMap.ker raw := by
    rw [LinearMap.mem_ker]; change (p : Polynomial ℤ) • g₀ = 0; rw [Nat.cast_smul_eq_nsmul]
    exact eZ.injective (by rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  have hle_ker : maxIdealZX p (Polynomial.X - Polynomial.C a) ≤ LinearMap.ker raw := by
    rw [maxIdealZX_def, Ideal.span_le]; intro f hf; rcases Set.mem_insert_iff.mp hf with rfl | hf'
    · exact hp_ker
    · rw [Set.mem_singleton_iff.mp hf']; exact hann g₀
  have hmap_Xa : (Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p)) =
      Polynomial.X - Polynomial.C (a : ZMod p) := by simp
  have hmax : (maxIdealZX p (Polynomial.X - Polynomial.C a)).IsMaximal :=
    isMaximal_maxIdealZX p (hmap_Xa ▸ Polynomial.irreducible_X_sub_C (a : ZMod p))
  have hker_ne_top : LinearMap.ker raw ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : Polynomial ℤ) ∈ LinearMap.ker raw := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at h1; change (1 : Polynomial ℤ) • g₀ = 0 at h1; rw [one_smul] at h1
    exact one_ne_zero ((eZ.apply_symm_apply 1).symm.trans ((congr_arg eZ h1).trans (map_zero eZ)))
  let e₁ : Q ≃ₗ[Polynomial ℤ] (Polynomial ℤ ⧸ maxIdealZX p (Polynomial.X - Polynomial.C a)) :=
    (LinearMap.quotKerEquivOfSurjective raw hraw_surj).symm.trans
      (Submodule.quotEquivOfEq _ _ (hmax.eq_of_le hker_ne_top hle_ker).symm)
  let e₂ : (Polynomial (ZMod p) ⧸
      Ideal.span {((Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p)))}) ≃ₗ[
        Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)}) :=
    (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (by rw [hmap_Xa])).toLinearEquiv
  exact ⟨e₁.trans ((quotMaxIdealZXLinearEquiv p (Polynomial.X - Polynomial.C a)).trans e₂)⟩

/-- Lemma 3.9 (`lem: ExactPDivisibility`, `eq:VagueInk`, `arXiv:2603.26932v1`): for any `n × n`
integer matrix `M`, integer `a`, and prime `p`, `p ∥ det(M - a I)` if and only if
`coker(M - X I)_{p, X - a} ⧸ (X - a) ≃ₗ[ℤ[X]] (ZMod p)[X] ⧸ (X - a)`. -/
theorem exactPrimeDvd_det_sub_scalar_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ)
    (p : ℕ) [Fact p.Prime] :
    let Nf := localModulePiece p (Polynomial.X - Polynomial.C a) (matrixCoker (charLinearMatrix M))
    ExactPrimeDvd p (M - a • (1 : Matrix (Fin n) (Fin n) ℤ)).det ↔ Nonempty
      ((Nf ⧸ ((Polynomial.X - Polynomial.C a : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) Nf)))
        ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)})) := by
  intro Nf; rw [exactPrimeDvd_det_iff_padicGroupPiece]
  let eLoud := padicGroupPieceCharSubScalarEquiv M a p
  have htrans : Nonempty (padicGroupPiece p
      (matrixCoker (M - a • (1 : Matrix (Fin n) (Fin n) ℤ))) ≃+ ZMod p) ↔
      Nonempty ((Nf ⧸ ((Polynomial.X - Polynomial.C a : Polynomial ℤ) •
        (⊤ : Submodule (Polynomial ℤ) Nf))) ≃+ ZMod p) :=
    ⟨fun ⟨e⟩ ↦ ⟨eLoud.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨eLoud.trans e⟩⟩
  rw [htrans]; refine addEquivZMod_iff_polyIntLinearEquiv_of_ann p a fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change Submodule.Quotient.mk ((Polynomial.X - Polynomial.C a : Polynomial ℤ) • x) = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨x, Submodule.mem_top, rfl⟩

/-! ### 5. Length-`2` Classification (`eqn: ModulesLength2`) and Proposition 3.10 -/

/-- Length-`2` dichotomy (`eqn: ModulesLength2`, `main.tex` lines 733–740): for monic `β ∈ ℤ[X]`
with irreducible reduction `β̄ = β mod p`, the `β̄`-multiplicity of `charpoly M mod p` equals `2`
if and only if `coker(M - X I)_{p, β} ⧸ p` is isomorphic over `ℤ[X]` to
`((ZMod p)[X] ⧸ (β̄)) × ((ZMod p)[X] ⧸ (β̄))` or `(ZMod p)[X] ⧸ (β̄^2)`. -/
theorem emultiplicity_eq_two_iff_cokerModP {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] {β : Polynomial ℤ} (hβ : β.Monic)
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    let N := localModulePiece p β (matrixCoker (charLinearMatrix M))
    let Q := N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))
    emultiplicity (β.map (Int.castRingHom (ZMod p)))
        (M.charpoly.map (Int.castRingHom (ZMod p))) = 2 ↔
      Nonempty (Q ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))}) ×
          (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))})) ∨
      Nonempty (Q ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ 2})) := by
  classical
  intro N Q; let βbar := β.map (Int.castRingHom (ZMod p))
  obtain ⟨μ, hemul_eq, _, ⟨eUnripeInt⟩⟩ := exists_unripeUser_decomposition M p hβ hirr
  have hsurj_ZX : Function.Surjective (algebraMap (Polynomial ℤ) (Polynomial (ZMod p))) :=
    Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective
  have hlen_Q : Module.length (Polynomial ℤ) Q = ((∑ j : Fin n, μ j : ℕ) : ℕ∞) := by
    rw [eUnripeInt.length_eq, Module.length_eq_of_surjective hsurj_ZX, Module.length_pi_of_fintype]
    simp_rw [length_polyZModQuot_pow p hirr]; exact (Nat.cast_sum Finset.univ μ).symm
  rw [← hemul_eq]; refine ⟨fun h2_enat ↦ ?_, fun htwo ↦ ?_⟩
  · have h2 : ∑ j : Fin n, μ j = 2 := by exact_mod_cast h2_enat
    by_cases hex2 : ∃ j₀ : Fin n, 2 ≤ μ j₀
    · right; obtain ⟨j₀, hj₀_ge⟩ := hex2
      have hj₀_le := Finset.single_le_sum (f := μ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      exact ⟨eUnripeInt.trans (piPolyZModQuotSingleEquiv p βbar μ j₀ (by omega) h2)⟩
    · left; push Not at hex2
      let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ μ j = 1)
      have hsum_card : ∑ j : Fin n, μ j = T.card := by
        have hμ_ite (j : Fin n) : μ j = if μ j = 1 then 1 else 0 := by
          have := hex2 j; split_ifs <;> omega
        conv_lhs => arg 2; ext j; rw [hμ_ite]
        rw [Finset.sum_boole, Nat.cast_id]
      obtain ⟨j₁, j₂, hj₁₂, hT⟩ := Finset.card_eq_two.mp (by omega : T.card = 2)
      have hj₁_mem : j₁ ∈ T := by rw [hT]; simp
      have hj₂_mem : j₂ ∈ T := by rw [hT]; simp
      have hj₁ : μ j₁ = 1 := (Finset.mem_filter.mp hj₁_mem).2
      have hj₂ : μ j₂ = 1 := (Finset.mem_filter.mp hj₂_mem).2
      have hother_sub (j : Fin n) (h₁ : j ≠ j₁) (h₂ : j ≠ j₂) :
          Subsingleton (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ μ j}) := by
        have hnotT : j ∉ T := by rw [hT]; simp [h₁, h₂]
        have hlt := hex2 j
        have hne1 : μ j ≠ 1 := fun heq ↦ hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        rw [show μ j = 0 by omega, pow_zero]
        exact Ideal.Quotient.subsingleton_iff.mpr Ideal.span_singleton_one
      let e₁ : (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ μ j₁}) ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p) ⧸ Ideal.span {βbar}) :=
        (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (by rw [hj₁, pow_one])).toLinearEquiv
      let e₂ : (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ μ j₂}) ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p) ⧸ Ideal.span {βbar}) :=
        (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (by rw [hj₂, pow_one])).toLinearEquiv
      let proj₂ : (∀ j : Fin n, (Polynomial (ZMod p) ⧸ Ideal.span {βbar ^ μ j})) ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p) ⧸ Ideal.span {βbar}) × (Polynomial (ZMod p) ⧸ Ideal.span {βbar}) :=
        { toFun := fun f ↦ (e₁ (f j₁), e₂ (f j₂))
          invFun := fun xy j ↦ if h₁ : j = j₁ then h₁ ▸ e₁.symm xy.1
            else if h₂ : j = j₂ then h₂ ▸ e₂.symm xy.2 else 0
          left_inv := fun f ↦ _root_.funext fun j ↦ by
            by_cases h₁ : j = j₁
            · subst h₁; simp
            · by_cases h₂ : j = j₂
              · subst h₂; simp [hj₁₂.symm]
              · simp only [h₁, h₂, ↓reduceDIte]
                have := hother_sub j h₁ h₂; exact Subsingleton.elim _ _
          right_inv := fun ⟨x, y⟩ ↦ by simp [hj₁₂.symm]
          map_add' := fun f g ↦ Prod.ext (map_add e₁ _ _) (map_add e₂ _ _)
          map_smul' := fun r f ↦ Prod.ext (map_smul e₁ r _) (map_smul e₂ r _) }
      exact ⟨eUnripeInt.trans proj₂⟩
  · rcases htwo with hProd | hSq
    · obtain ⟨eProd⟩ := hProd; have hlen2 : Module.length (Polynomial ℤ) Q = 2 := by
        rw [eProd.length_eq, Module.length_prod, Module.length_eq_of_surjective hsurj_ZX,
          length_polyZModQuot_one p hirr]; norm_num
      rwa [hlen_Q] at hlen2
    · obtain ⟨eSq⟩ := hSq; have hlen2 : Module.length (Polynomial ℤ) Q = 2 := by
        rw [eSq.length_eq, Module.length_eq_of_surjective hsurj_ZX,
          length_polyZModQuot_pow p hirr 2]; rfl
      rwa [hlen_Q] at hlen2

private theorem not_simultaneous_mod_p_prod_and_mod_X_sub_C (p : ℕ) [Fact p.Prime] (a : ℤ)
    {N : Type*} [AddCommGroup N] [Module (Polynomial ℤ) N]
    (e₁ : (N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)}) ×
        (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)}))
    (e₂ : (N ⧸ ((Polynomial.X - Polynomial.C a : Polynomial ℤ) •
      (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)})) :
    False := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let Ka := Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)}
  let Sp : Submodule (Polynomial ℤ) N := (p : Polynomial ℤ) • ⊤
  let SXa : Submodule (Polynomial ℤ) N := (Polynomial.X - Polynomial.C a : Polynomial ℤ) • ⊤
  have hp_Ka (q : Ka) : (p : Polynomial ℤ) • q = 0 := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (((p : Polynomial ℤ).map (Int.castRingHom (ZMod p))) * g) = 0
    rw [Polynomial.map_natCast, ← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero, zero_mul,
      map_zero]
  have hXa_Ka (q : Ka) : (Polynomial.X - Polynomial.C a : Polynomial ℤ) • q = 0 := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _
      (((Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p))) * g) = 0
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_intCast,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right g _ (Ideal.mem_span_singleton_self _)
  have hSXa_le_Sp : SXa ≤ Sp := fun y hy ↦ by
    rcases (Submodule.mem_smul_pointwise_iff_exists y
      (Polynomial.X - Polynomial.C a : Polynomial ℤ) ⊤).mp hy with ⟨x, _, rfl⟩
    rw [← Submodule.Quotient.mk_eq_zero]; refine e₁.injective ?_; rw [map_zero]
    change e₁ ((Polynomial.X - Polynomial.C a : Polynomial ℤ) • Sp.mkQ x) = 0
    rw [e₁.map_smul]; exact Prod.ext (hXa_Ka _) (hXa_Ka _)
  have hSp_le_SXa : Sp ≤ SXa := fun y hy ↦ by
    rcases (Submodule.mem_smul_pointwise_iff_exists y (p : Polynomial ℤ) ⊤).mp hy with ⟨x, _, rfl⟩
    rw [← Submodule.Quotient.mk_eq_zero]; refine e₂.injective ?_; rw [map_zero]
    change e₂ ((p : Polynomial ℤ) • SXa.mkQ x) = 0; rw [e₂.map_smul]; exact hp_Ka _
  have hcard_Ka : Nat.card Ka = p := by
    rw [Nat.card_congr (polyZModQuotLinearAddEquivZMod p (a : ZMod p)).toEquiv, Nat.card_zmod]
  let eBad : (Ka × Ka) ≃ₗ[Polynomial ℤ] Ka :=
    e₁.symm.trans ((Submodule.quotEquivOfEq _ _ (le_antisymm hSp_le_SXa hSXa_le_Sp)).trans e₂)
  have hcard_eq : Nat.card (Ka × Ka) = Nat.card Ka := Nat.card_congr eBad.toEquiv
  rw [Nat.card_prod, hcard_Ka] at hcard_eq; have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  nlinarith

private theorem charpoly_eval_eq_sign_mul_det_sub_scalar {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) :
    M.charpoly.eval a = (-1 : ℤ) ^ n * (M - a • (1 : Matrix (Fin n) (Fin n) ℤ)).det := by
  rw [Matrix.eval_charpoly]
  have hneg : Matrix.scalar (Fin n) a - M = -(M - a • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
    ext i j; simp
  rw [hneg, Matrix.det_neg, Fintype.card_fin]

private theorem exists_quad_sqf_factor_iff_emultiplicity (p : ℕ) [Fact p.Prime]
    {P : Polynomial (ZMod p)} (hP : P.Monic) (c : ZMod p) : (∃ ξ : Polynomial (ZMod p),
      Squarefree ξ ∧ ξ.eval c ≠ 0 ∧ P = (Polynomial.X - Polynomial.C c) ^ 2 * ξ) ↔
      emultiplicity (Polynomial.X - Polynomial.C c) P = 2 ∧
        ∀ β : Polynomial ℤ, β.Monic → Irreducible (β.map (Int.castRingHom (ZMod p))) →
          β.map (Int.castRingHom (ZMod p)) ≠ Polynomial.X - Polynomial.C c →
          ¬ ((β.map (Int.castRingHom (ZMod p))) ^ 2 ∣ P) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hlin_irr : Irreducible (Polynomial.X - Polynomial.C c) := Polynomial.irreducible_X_sub_C c
  refine ⟨fun ⟨ξ, hξ_sqf, hξ_ev, hP_eq⟩ ↦ ⟨?_, ?_⟩, fun ⟨hemul2, hrest⟩ ↦ ?_⟩
  · rw [hP_eq, emultiplicity_mul hlin_irr.prime, emultiplicity_pow_self_of_prime hlin_irr.prime 2,
      emultiplicity_eq_zero.mpr (mt Polynomial.dvd_iff_isRoot.mp hξ_ev), add_zero]; rfl
  · intro β hβ hirr hne hdvd_P; rw [hP_eq] at hdvd_P
    have hcop : IsCoprime ((β.map (Int.castRingHom (ZMod p))) ^ 2)
        ((Polynomial.X - Polynomial.C c) ^ 2) :=
      ((hirr.coprime_iff_not_dvd.mpr fun hdvd ↦ hne
        (Polynomial.eq_of_monic_of_associated (hβ.map _) (Polynomial.monic_X_sub_C c)
          (hirr.associated_of_dvd hlin_irr hdvd))).pow_left).pow_right
    exact (squarefree_polyZMod_iff_forall_monic_irred_not_sq_dvd p
      (((Polynomial.monic_X_sub_C c).pow 2).of_mul_monic_left (hP_eq ▸ hP))).mp
        hξ_sqf β hβ hirr (hcop.dvd_of_dvd_mul_left hdvd_P)
  · obtain ⟨ξ, hP_eq⟩ : (Polynomial.X - Polynomial.C c) ^ 2 ∣ P := by
      rw [pow_dvd_iff_le_emultiplicity, hemul2]; exact le_rfl
    have hξ_mon : ξ.Monic := ((Polynomial.monic_X_sub_C c).pow 2).of_mul_monic_left (hP_eq ▸ hP)
    have hξ_ev : ξ.eval c ≠ 0 := fun hev0 ↦ by
      obtain ⟨η, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hev0
      have hdvd3 : (Polynomial.X - Polynomial.C c) ^ 3 ∣ P := ⟨η, by rw [hP_eq]; ring⟩
      rw [pow_dvd_iff_le_emultiplicity, hemul2] at hdvd3; norm_num at hdvd3
    refine ⟨ξ, ?_, hξ_ev, hP_eq⟩
    rw [squarefree_polyZMod_iff_forall_monic_irred_not_sq_dvd p hξ_mon]; intro β hβ hirr hdvd_ξ
    by_cases hbe : β.map (Int.castRingHom (ZMod p)) = Polynomial.X - Polynomial.C c
    · rw [hbe] at hdvd_ξ
      exact hξ_ev (Polynomial.dvd_iff_isRoot.mp ((dvd_pow_self _ (by omega : 2 ≠ 0)).trans hdvd_ξ))
    · exact hrest β hβ hirr hbe
        (hdvd_ξ.trans ⟨(Polynomial.X - Polynomial.C c) ^ 2, by rw [hP_eq]; ring⟩)

/-- Proposition 3.10 (`prop: ModuleRephrasingDiscriminantConditionTwo`, `eq:RipeRockTwo`,
`arXiv:2603.26932v1`): for any `n × n` integer matrix `M` and odd prime `p`,
`p ∥ matrixDiscriminant M` if and only if there exists `a ∈ ℤ` such that `eq:RipeRock` holds at
every `β ≢ X - a (mod p)`, `coker(M - X I)_{p, X - a} ⧸ p ≃ₗ[ℤ[X]] (ZMod p)[X] ⧸ ((X - a)^2)`,
and `coker(M - X I)_{p, X - a} ⧸ (X - a) ≃ₗ[ℤ[X]] (ZMod p)[X] ⧸ (X - a)`. -/
theorem exactPrimeDvd_matrixDiscriminant_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) : ExactPrimeDvd p (matrixDiscriminant M) ↔ ∃ a : ℤ,
      let Nf :=
        localModulePiece p (Polynomial.X - Polynomial.C a) (matrixCoker (charLinearMatrix M))
      (∀ β : Polynomial ℤ, β.Monic → Irreducible (β.map (Int.castRingHom (ZMod p))) →
        β.map (Int.castRingHom (ZMod p)) ≠ Polynomial.X - Polynomial.C (a : ZMod p) →
        let N := localModulePiece p β (matrixCoker (charLinearMatrix M))
        let Q := N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))
        Subsingleton Q ∨ Nonempty (Q ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))}))) ∧
      Nonempty ((Nf ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) Nf))) ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X - Polynomial.C (a : ZMod p)) ^ 2})) ∧
      Nonempty ((Nf ⧸ ((Polynomial.X - Polynomial.C a : Polynomial ℤ) •
        (⊤ : Submodule (Polynomial ℤ) Nf))) ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)})) := by
  let hp : p.Prime := Fact.out; let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [matrixDiscriminant_def,
    exactPrimeDvd_polyDiscriminant_iff hp hp_odd (Matrix.charpoly_monic M)]
  refine exists_congr fun a ↦ ?_
  have hmap_Xa : (Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p)) =
      Polynomial.X - Polynomial.C (a : ZMod p) := by simp
  have hXa_mon : (Polynomial.X - Polynomial.C a : Polynomial ℤ).Monic := Polynomial.monic_X_sub_C a
  have hXa_irr : Irreducible ((Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p))) :=
    hmap_Xa ▸ Polynomial.irreducible_X_sub_C (a : ZMod p)
  have hquad := exists_quad_sqf_factor_iff_emultiplicity p
    ((Matrix.charpoly_monic M).map (Int.castRingHom (ZMod p))) (a : ZMod p)
  have hemul2_iff := emultiplicity_eq_two_iff_cokerModP M p hXa_mon hXa_irr
  rw [hmap_Xa] at hemul2_iff
  have hdvd_eval_of_emul2 (hem2 : emultiplicity (Polynomial.X - Polynomial.C (a : ZMod p))
      (M.charpoly.map (Int.castRingHom (ZMod p))) = 2) : (p : ℤ) ∣ M.charpoly.eval a := by
    have hdvd1 : Polynomial.X - Polynomial.C (a : ZMod p) ∣
        M.charpoly.map (Int.castRingHom (ZMod p)) := by
      rw [← pow_one (Polynomial.X - Polynomial.C (a : ZMod p)),
        pow_dvd_iff_le_emultiplicity, hem2]; norm_num
    have hroot := Polynomial.dvd_iff_isRoot.mp hdvd1
    have hcast : ((M.charpoly.eval a : ℤ) : ZMod p) =
        (M.charpoly.map (Int.castRingHom (ZMod p))).eval (a : ZMod p) := by
      simp [Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hcast.trans hroot)
  have hexact_eval_iff (k : ℤ) :
      k ∣ M.charpoly.eval a ↔ k ∣ (M - a • (1 : Matrix (Fin n) (Fin n) ℤ)).det := by
    rw [charpoly_eval_eq_sign_mul_det_sub_scalar]; exact (isUnit_one.neg.pow n).dvd_mul_left
  let Nf := localModulePiece p (Polynomial.X - Polynomial.C a) (matrixCoker (charLinearMatrix M))
  refine ⟨fun ⟨ξ, hξ_sqf, hξ_ev, hfac, hnot_p2⟩ ↦ ?_, fun ⟨hrest_ripe, ⟨eSq⟩, ⟨eXa⟩⟩ ↦ ?_⟩
  · obtain ⟨hem2, hrest_dvd⟩ := hquad.mp ⟨ξ, hξ_sqf, hξ_ev, hfac⟩
    have hexact_det : ExactPrimeDvd p (M - a • (1 : Matrix (Fin n) (Fin n) ℤ)).det :=
      exactPrimeDvd_iff.mpr ⟨(hexact_eval_iff p).mp (hdvd_eval_of_emul2 hem2),
        mt (hexact_eval_iff ((p : ℤ) ^ 2)).mpr hnot_p2⟩
    obtain ⟨eXa⟩ := (exactPrimeDvd_det_sub_scalar_iff M a p).mp hexact_det
    have heSq : Nonempty ((Nf ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) Nf))) ≃ₗ[
        Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X - Polynomial.C (a : ZMod p)) ^ 2})) := by
      rcases hemul2_iff.mp hem2 with hProd | hsq
      · obtain ⟨eProd⟩ := hProd
        exact (not_simultaneous_mod_p_prod_and_mod_X_sub_C p a eProd eXa).elim
      · exact hsq
    exact ⟨fun β hβ hirr hne ↦
      (not_sq_dvd_charpoly_mod_iff_ripeRock M p hβ hirr).mp (hrest_dvd β hβ hirr hne),
      heSq, ⟨eXa⟩⟩
  · have hem2 : emultiplicity (Polynomial.X - Polynomial.C (a : ZMod p))
        (M.charpoly.map (Int.castRingHom (ZMod p))) = 2 := hemul2_iff.mpr (Or.inr ⟨eSq⟩)
    obtain ⟨ξ, hξ_sqf, hξ_ev, hfac⟩ := hquad.mpr ⟨hem2, fun β hβ hirr hne ↦
      (not_sq_dvd_charpoly_mod_iff_ripeRock M p hβ hirr).mpr (hrest_ripe β hβ hirr hne)⟩
    have hexact_det : ExactPrimeDvd p (M - a • (1 : Matrix (Fin n) (Fin n) ℤ)).det :=
      (exactPrimeDvd_det_sub_scalar_iff M a p).mpr ⟨eXa⟩
    exact ⟨ξ, hξ_sqf, hξ_ev, hfac,
      mt (hexact_eval_iff ((p : ℤ) ^ 2)).mp (exactPrimeDvd_iff.mp hexact_det).2⟩

end Papers.arxiv_2603_26932

end
